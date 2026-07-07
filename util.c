#ifndef _UTIL_H
#define _UTIL_H
#include <8051.h>
#include <stdbool.h>

#define NDEBUG
#ifdef __SDCC
  // real qualifiers
#else
  #define __at(x)
  #define __xdata
  #define __code
  #define __reentrant
#endif

typedef unsigned char   u8;
typedef unsigned int    u16;
typedef char            i8;
typedef int             i16;

#include "uart.c"
#define uart_newline() uart_puts("\r\n")

void assert_fail(const char *file, unsigned int line);

#ifdef NDEBUG
#define assert(cond) \
    do { \
        if (!(cond)) { \
            assert_fail(__FILE__, __LINE__); \
        } \
    } while (0)
#else
#define assert(cond)
#endif

#ifdef NDEBUG
#define dynamic_assert(cond, msg) \
    do { \
        if (!(cond)) { \
            assert_fail_message(__FILE__, __LINE__, msg); \
        } \
    } while (0)
#else
#define dynamic_assert(cond, msg) \
    do { \
        if (!(cond)) { \
            assert_fail_message("", 0, msg); \
        } \
    } while (0)
#endif

u16 strlen(const char *name) {
    u16 len = 0;
    while(*name++) {
        len++;
    }
    return len;
}

bool memcmp(const char *s0, const char *s1, u16 len) {
    while(len--) {
        if(s0[len] != s1[len]) {
            return false;
        }
    }
    return true;
}

void *memcpy(__xdata void *dst, const void *src, u16 len) {
    __xdata u8 *d = dst;
    const u8 *s = src;
    while(len--) {
        *d++ = *s++;
    }
    return dst;
}

void uart_putu(u16 v) {
    char buf[5];
    char i = 0;

    if(v == 0) {
        uart_putc('0');
        return;
    }

    while(v > 0) {
        buf[i++] = (v % 10) + '0';
        v /= 10;
    }

    while(i > 0) {
        uart_putc(buf[--i]);
    }
}

void assert_fail_message(const char *file, unsigned int line, const char *msg) {
    uart_puts("ASSERT FAIL:[");
    uart_puts(file);
    uart_putc(':');
    uart_putu(line);
    uart_putc(']');
    if(msg != 0) {
        uart_puts(": ");
        uart_puts(msg);
    }
    uart_puts("\r\n");
    while (1) { };
}

void assert_fail(const char *file, unsigned int line) {
    uart_puts("ASSERT FAIL: ");
    uart_puts(file);
    uart_putc(':');
    uart_putu(line);
    uart_puts("\r\n");
    while (1) { };
}

bool bit_ref(u8 *masks, u16 u) {
    return (masks[u >> 3] >> (u & 7)) & 1;
}

void bit_on(u8 *masks, u16 u) {
    u8 mask = (1u << (u & 7));
    masks[u >> 3] |= mask;
}

bool _peeked = false;
char _peeked_char;
char _getc() {
    if(_peeked) {
        _peeked = false;
        return _peeked_char;
    }
    char c = uart_getc();
    uart_putc(c);
    return c;
}

char _peekc() {
    if(!_peeked) {
        _peeked_char = _getc();
        _peeked = true;
    }
    return _peeked_char;
}

void _ungetc(char c) {
    dynamic_assert(!_peeked, "_ungetc buffer full");
    _peeked = true;
    _peeked_char = c;
}

void _putc(char c) {
    uart_putc(c);
}

#endif /* _UTIL_H */