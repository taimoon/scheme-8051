// 8051
#include <8051.h>
#include "util.c"

typedef i16 word_t;
typedef void (*s_func_t)(void);
void s_cont_end();

#define FIXNUM_TAG      0b00000000
#define IMM_TAG         0b00000001
#define PAIR_TAG        0b00000010
#define OBJ_TAG         0b00000011

#define PTR_MASK        0b00000011
#define PAIR_MASK       0b00000011
#define FIXNUM_MASK     0b00000011
#define FIXNUM_SHIFT    2
#define IMM_MASK        0b00000011
#define IMM_SHIFT       8
#define IMM_TAG_MASK    0b11111111

#define NIL_TAG         0b00000001
#define CHAR_MASK       0b11111111
#define CHAR_TAG        0b00000101
#define TOK_MASK        0b11111111
#define TOK_TAG         0b10000101
#define VOID_TAG        0b10000001
#define UNBOUND_TAG     0b10001001
#define BOOL_TAG        0b01111101
#define FALSE_IMM       0b01111101
#define TRUE_IMM        0b11111101
#define BOOL_MASK       0b01111111

#define OBJ_MASK        0b00000011

#define CLOS_MASK             0b11
#define STR_MASK              0b11
#define VEC_MASK              0b11

#define CLOS_TAG              0b00
#define STR_TAG               0b01
#define VEC_TAG               0b10
#define OTH_TAG               0b11
#define SYM_TAG         0b00000011

typedef struct S_ffi_sym_t {
    __xdata word_t * val;
    __xdata const word_t * name;
    __xdata const word_t * next;
} S_ffi_sym_t;

typedef struct S_ffi_str_t {
    i16 len;
    __xdata char * str;
} S_ffi_str_t;

#define HEAP_SIZE ((u16)8 << 10)
__xdata u8  HEAP[HEAP_SIZE + 3];
__xdata u8  *heap_start = HEAP;
__xdata u8  *heap_end = HEAP + HEAP_SIZE + 3;

__xdata u8 GC_MARKERS[HEAP_SIZE / (2 + 2 + 8)];
__xdata word_t *free_ptr, *scan_ptr;
__xdata word_t *fromspace_start, *fromspace_end;
__xdata word_t *tospace_start, *tospace_end;
__xdata word_t *NON_ROOT_TMPS;

#define PUSH(v) *--NON_ROOT_TMPS=v
#define POP() *NON_ROOT_TMPS++

#define align_to_multiple(align,offset) (((u16)(offset) + (align - 1)) & -align)

s_func_t NEXT;
word_t SYMBOLS;
word_t VAL;
word_t VALS;
word_t PROC;
word_t ENV;
word_t EXP;
word_t CONT;
word_t END_CONT;
word_t LAMBDA;
word_t IF;
word_t QUOTE;
word_t SET_BANG;
word_t DEFINE;
word_t BEGIN;
word_t EVAL;
__xdata word_t _TEMPS[8];
__xdata word_t *TEMPS = _TEMPS + 8;

#define PUSH_ROOT(v) *--TEMPS=v
#define POP_ROOT(v) *TEMPS++

__xdata word_t* GLOBALS[] = {
    &SYMBOLS,
    &VAL,
    &VALS,
    &PROC,
    &ENV,
    &EXP,
    &CONT,
    &END_CONT,
    &LAMBDA,
    &IF,
    &QUOTE,
    &SET_BANG,
    &DEFINE,
    &BEGIN,
    &EVAL,
};

static inline word_t s_non_heap_pred(word_t v) {
    return (v & FIXNUM_MASK) == FIXNUM_TAG || (v & IMM_MASK) == IMM_TAG;
}

void s_write(word_t v);
void s_writeln(word_t v);

word_t s_copy(word_t v) {
    if(s_non_heap_pred(v)) {
        return v;
    }
    __xdata word_t *ptr = (__xdata word_t*)(v & ~(word_t)PTR_MASK);
    u16 ptr_i = ptr - tospace_start;
    bool is_del = bit_ref(GC_MARKERS, ptr_i);
    if(is_del) {
        return ptr[0];
    }
    dynamic_assert(free_ptr < scan_ptr, "free_ptr touches scan_ptr");
    bit_on(GC_MARKERS, ptr_i);
    u8 tag = *(u8*)ptr;
    if((v & PAIR_MASK) == PAIR_TAG) {
        word_t w = (word_t)free_ptr | PAIR_TAG;
        free_ptr[0] = ptr[0];
        free_ptr[1] = ptr[1];
        free_ptr += 2;
        ptr[0] = w;
        *--scan_ptr = w;
        return w;
    }
    else if((tag & CLOS_MASK) == CLOS_TAG) {
        word_t w = (word_t)free_ptr | OBJ_TAG;
        free_ptr[0] = ptr[0];
        free_ptr[1] = ptr[1];
        i16 len = (u16)(ptr[0]) >> FIXNUM_SHIFT;
        for(i16 i = 0; i < len; ++i) {
            free_ptr[i + 2] = ptr[i + 2];
        }
        free_ptr += 2 + len;
        free_ptr = (__xdata word_t*)align_to_multiple(4, (u16)free_ptr);
        ptr[0] = w;
        *--scan_ptr = w;
        return w;
    }
    else if((tag & STR_MASK) == STR_TAG) {
        word_t w = (word_t)free_ptr | OBJ_TAG;
        free_ptr[0] = ptr[0];
        i16 len = (u16)(ptr[0]) >> FIXNUM_SHIFT;
        __xdata char *src = (__xdata char *)(ptr + 1);
        __xdata char *dst = (__xdata char *)(free_ptr + 1);
        memcpy(dst, src, len);
        free_ptr = (__xdata word_t*)((u16)free_ptr + sizeof(word_t) + len);
        free_ptr = (__xdata word_t*)align_to_multiple(4, free_ptr);
        ptr[0] = w;
        return w;
    }
    else if(tag == SYM_TAG) {
        word_t w = (word_t)free_ptr | OBJ_TAG;
        free_ptr[0] = SYM_TAG;
        free_ptr[1] = ptr[1];
        free_ptr[2] = ptr[2];
        free_ptr[3] = ptr[3];
        free_ptr += 4;
        ptr[0] = w;
        *--scan_ptr = w;
        return w;
    }
    else {
        s_writeln(v);
        assert(false);
        return v;
    }
}

void s_gc_scan() {
    while(scan_ptr < fromspace_end) {
        dynamic_assert(free_ptr < scan_ptr, "free_ptr touches scan_ptr");
        word_t v = *scan_ptr; ++scan_ptr;
        assert(!s_non_heap_pred(v));
        __xdata word_t *ptr = (__xdata word_t*)(v & ~(word_t)PTR_MASK);
        u8 tag = *(u8*)ptr;
        if((v & PAIR_MASK) == PAIR_TAG) {
            ptr[0] = s_copy(ptr[0]);
            ptr[1] = s_copy(ptr[1]);
        }
        else if((tag & CLOS_MASK) == CLOS_TAG) {
            i16 len = (u16)(ptr[0]) >> FIXNUM_SHIFT;
            for(i16 i = 0; i < len; ++i) {
                ptr[i+2] = s_copy(ptr[i+2]);
            }
        }
        else if(tag == SYM_TAG) {
            ptr[1] = s_copy(ptr[1]);
            ptr[2] = s_copy(ptr[2]);
            ptr[3] = s_copy(ptr[3]);
        }
        else{
            assert(false);
        }
    }
}

void s_gc(i16 sz) {
    assert((word_t)free_ptr % 4 == 0);
    if(sz > 0 && (u8*)fromspace_end - (u8*)free_ptr > sz) {
        return;
    }
    sz = sz < 16 ? 16 : sz;
    for(u16 i = 0; i < sizeof(GC_MARKERS)/sizeof(*GC_MARKERS); ++i) {
        GC_MARKERS[i] = 0;
    }
    __xdata word_t *tmp;
    tmp = fromspace_start;
    fromspace_start = tospace_start;
    tospace_start = tmp;
    tmp = fromspace_end;
    fromspace_end = tospace_end;
    tospace_end = tmp;
    scan_ptr = fromspace_end;
    free_ptr = fromspace_start;
    for(u8 i = 0; i < sizeof(GLOBALS)/sizeof(*GLOBALS); ++i) {
        *GLOBALS[i] = s_copy(*GLOBALS[i]);
    }
    for (__xdata word_t *ptr = TEMPS; ptr < _TEMPS + 8; ++ptr) {
        *ptr = s_copy(*ptr);
    }
    s_gc_scan();
    NON_ROOT_TMPS = tospace_end;
    uart_puts(";; free = ");
    uart_putu(fromspace_end - free_ptr);
    uart_newline();
    dynamic_assert(fromspace_end - free_ptr >= sz, "insufficient space");
}

word_t s_obj_int(i16 i) {
    return i << FIXNUM_SHIFT;
}

bool s_obj_is_int(word_t v) {
    return (v & FIXNUM_MASK) == FIXNUM_TAG;
}

i16 s_ffi_to_int(word_t v) {
    dynamic_assert(s_obj_is_int(v), "expect fixnum");
    return v >> FIXNUM_SHIFT;
}

word_t s_obj_bool(bool b) {
    return b ? TRUE_IMM : FALSE_IMM;
}

bool s_obj_is_bool(word_t v) {
    return (v & IMM_TAG_MASK) == BOOL_TAG;
}

word_t s_obj_tok(char c) {
    return ((u16)c << IMM_SHIFT) | TOK_TAG;
}

word_t s_obj_char(char c) {
    return ((u16)c << IMM_SHIFT) | CHAR_TAG;
}

bool s_obj_is_char(word_t v) {
    return (v & IMM_TAG_MASK) == CHAR_TAG;
}

char s_ffi_to_char(word_t v) {
    dynamic_assert(s_obj_is_char(v), "expect fixnum");
    return v >> IMM_SHIFT;
}

#define s_obj_null()    NIL_TAG
#define s_obj_void()    VOID_TAG
#define s_obj_unbound() UNBOUND_TAG

word_t s_obj_clos(s_func_t f, u16 len) {
    assert((u16)free_ptr % 4 == 0);
    dynamic_assert(fromspace_end - free_ptr >= 2 + len, "insufficient memory");
    word_t v = (word_t)free_ptr | OBJ_TAG;
    free_ptr[0] = (len << FIXNUM_SHIFT) | CLOS_TAG;
    free_ptr[1] = (word_t)f;
    free_ptr += 2 + len;
    free_ptr = (__xdata word_t*)align_to_multiple(4, free_ptr);
    return v;
}

word_t s_obj_clos_alloc(s_func_t f, u16 len) {
    s_gc((2 + len) * sizeof(word_t));
    return s_obj_clos(f, len);
}

bool s_obj_is_clos(word_t v) {
    return (v & OBJ_MASK) == OBJ_TAG && (*(__xdata u8*)(v - OBJ_TAG) & CLOS_MASK) == CLOS_TAG;
}

#define _s_ffi_from_clos(v) ((__xdata word_t*)(v - OBJ_TAG) + 2)

__xdata word_t *s_ffi_from_clos(word_t v) {
    dynamic_assert(s_obj_is_clos(v), "not a procedure");
    return _s_ffi_from_clos(v);
}

#define _s_ffi_clos_fptr(v) ((__xdata word_t*)(v - OBJ_TAG) + 1)

__xdata word_t *s_ffi_clos_fptr(word_t v) {
    dynamic_assert(s_obj_is_clos(v), "not a procedure");
    return _s_ffi_clos_fptr(v);
}

#define _s_apply_cont (s_func_t)*_s_ffi_clos_fptr(CONT)

word_t s_obj_str(u16 len) {
    assert((u16)free_ptr % 4 == 0);
    dynamic_assert((u8*)fromspace_end - (u8*)free_ptr >= sizeof(word_t) * 1 + len, "insufficient memory");
    word_t v = (word_t)free_ptr | OBJ_TAG;
    free_ptr[0] = (len << FIXNUM_SHIFT) | STR_TAG;
    free_ptr = (__xdata word_t*)((u16)free_ptr + sizeof(word_t) + len);
    free_ptr = (__xdata word_t*)align_to_multiple(4, free_ptr);
    return v;
}

bool s_obj_is_str(word_t v) {
    return (v & OBJ_MASK) == OBJ_TAG && (*(__xdata u8*)(v - OBJ_TAG) & STR_MASK) == STR_TAG;
}

S_ffi_str_t s_ffi_to_str(word_t v) {
    dynamic_assert(s_obj_is_str(v), "not a string");
    __xdata word_t *ptr = (__xdata word_t*)(v - OBJ_TAG);
    S_ffi_str_t s = {
        .len = ptr[0] >> FIXNUM_SHIFT,
        .str = (__xdata char*)(ptr + 1)
    };
    return s;
}

#define STR_HDR_SIZE    1
word_t s_obj_str_buf(const char *src, u16 len) {
    word_t v = s_obj_str(len);
    __xdata word_t *ptr = (__xdata word_t*)(v - OBJ_TAG);
    __xdata char* dst = (__xdata char*)(ptr + STR_HDR_SIZE);
    memcpy(dst, src, len);
    return v;
}

word_t s_obj_str_cstr(const char *src) {
    return s_obj_str_buf(src, strlen(src));
}

word_t s_obj_cons(word_t car, word_t cdr) {
    assert((u16)free_ptr % 4 == 0);
    dynamic_assert(fromspace_end - free_ptr >= 2, "insufficient memory");
    word_t v = (word_t)free_ptr | PAIR_TAG;
    free_ptr[0] = car;
    free_ptr[1] = cdr;
    free_ptr += 2;
    assert((u16)free_ptr % 4 == 0);
    return v;
}

word_t s_obj_cons_alloc(word_t car, word_t cdr) {
    PUSH_ROOT(car);
    PUSH_ROOT(cdr);
    s_gc(2 * sizeof(word_t));
    cdr = POP_ROOT();
    car = POP_ROOT();
    return s_obj_cons(car, cdr);
}

bool s_obj_is_pair(word_t v) {
    return (v & PAIR_MASK) == PAIR_TAG;
}

__xdata word_t* s_ffi_to_cons(word_t v) {
    dynamic_assert(s_obj_is_pair(v), "not a pair");
    return (__xdata word_t*)(v - PAIR_TAG);
}

#define CAR(v) *(s_ffi_to_cons(v))
#define CDR(v) *(s_ffi_to_cons(v) + 1)
#define CAAR(x) CAR(CAR(x))
#define CAAAR(x) CAR(CAR(CAR(x)))
#define CAAAAR(x) CAR(CAR(CAR(CAR(x))))
#define CDAAAR(x) CDR(CAR(CAR(CAR(x))))
#define CDAAR(x) CDR(CAR(CAR(x)))
#define CADAAR(x) CAR(CDR(CAR(CAR(x))))
#define CDDAAR(x) CDR(CDR(CAR(CAR(x))))
#define CDAR(x) CDR(CAR(x))
#define CADAR(x) CAR(CDR(CAR(x)))
#define CAADAR(x) CAR(CAR(CDR(CAR(x))))
#define CDADAR(x) CDR(CAR(CDR(CAR(x))))
#define CDDAR(x) CDR(CDR(CAR(x)))
#define CADDAR(x) CAR(CDR(CDR(CAR(x))))
#define CDDDAR(x) CDR(CDR(CDR(CAR(x))))
#define CADR(x) CAR(CDR(x))
#define CAADR(x) CAR(CAR(CDR(x)))
#define CAAADR(x) CAR(CAR(CAR(CDR(x))))
#define CDAADR(x) CDR(CAR(CAR(CDR(x))))
#define CDADR(x) CDR(CAR(CDR(x)))
#define CADADR(x) CAR(CDR(CAR(CDR(x))))
#define CDDADR(x) CDR(CDR(CAR(CDR(x))))
#define CDDR(x) CDR(CDR(x))
#define CADDR(x) CAR(CDR(CDR(x)))
#define CAADDR(x) CAR(CAR(CDR(CDR(x))))
#define CDADDR(x) CDR(CAR(CDR(CDR(x))))
#define CDDDR(x) CDR(CDR(CDR(x)))
#define CADDDR(x) CAR(CDR(CDR(CDR(x))))
#define CDDDDR(x) CDR(CDR(CDR(CDR(x))))

word_t s_find_sym(const char *name, u16 len);

word_t s_obj_sym_buf(const char *name, u16 len) {
    word_t v = s_find_sym(name, len);
    if(v != 0) { return v; }
    word_t _name = s_obj_str_buf(name, len);
    assert((u16)free_ptr % 4 == 0);
    dynamic_assert(fromspace_end - free_ptr >= 4, "insufficient memory");
    v = (word_t)free_ptr | OBJ_TAG;
    free_ptr[0] = SYM_TAG;
    free_ptr[1] = UNBOUND_TAG;
    free_ptr[2] = _name;
    free_ptr[3] = SYMBOLS;
    free_ptr += 4;
    assert((u16)free_ptr % 4 == 0);
    SYMBOLS = v;
    return v;

}

word_t s_obj_sym(word_t name) {
    S_ffi_str_t s =  s_ffi_to_str(name);
    return s_obj_sym_buf(s.str, s.len);
}

word_t s_obj_sym_cstr(const char *name) {
    return s_obj_sym_buf(name, strlen(name));
}

bool s_obj_is_sym(word_t v) {
    return (v & OBJ_MASK) == OBJ_TAG && *(__xdata u8*)(v - OBJ_TAG) == SYM_TAG;
}

S_ffi_sym_t s_ffi_to_sym(word_t v) {
    dynamic_assert(s_obj_is_sym(v), "not a symbol");
    __xdata word_t *ptr = (__xdata word_t*)(v - OBJ_TAG);
    S_ffi_sym_t s = {
        .val = ptr + 1,
        .name = ptr + 2,
        .next = ptr + 3,
    };
    return s;
}

word_t s_find_sym(const char *name, u16 len) {
    word_t curr = SYMBOLS;
    while(curr != 0) {
        S_ffi_sym_t sym = s_ffi_to_sym(curr);
        S_ffi_str_t s = s_ffi_to_str(*sym.name);
        if(s.len == len && memcmp(s.str, name, len)) {
            return curr;
        }
        curr = *sym.next;
    }
    return 0;
}

void s_add_prim(const char *name, s_func_t f) {
    *(s_ffi_to_sym(s_obj_sym_buf(name, strlen(name))).val) = s_obj_clos(f, 0);
}

// Printer

void s_write(word_t v) {
    if((v & FIXNUM_MASK) == FIXNUM_TAG) {
        i16 w = v >> FIXNUM_SHIFT;
        if(w < 0) {
            uart_putc('-');
            w = -w;
        }
        uart_putu(w);
    }
    else if(s_obj_is_pair(v)) {
        word_t car = CAR(v);
        word_t cdr = CDR(v);
        uart_putc('(');
        PUSH(cdr);
        s_write(car);
        cdr=POP();
        while(s_obj_is_pair(cdr)) {
            uart_putc(' ');
            car = CAR(cdr);
            cdr = CDR(cdr);
            PUSH(cdr);
            s_write(car);
            cdr=POP();
        }
        if(cdr == NIL_TAG) {
            uart_putc(')');
        }
        else {
            uart_puts(" . ");
            s_write(cdr);
            uart_putc(')');
        }
    }
    else if((v & TOK_MASK) == TOK_TAG) {
        uart_puts("<tok");
        uart_putc(v >> IMM_SHIFT);
        uart_puts(">");
    }
    else if((v & CHAR_MASK) == CHAR_TAG) {
        char c = v >> IMM_SHIFT;
        if(c == '\n') {
            uart_puts("#\\newline");
        }
        else if(c == '\r') {
            uart_puts("#\\return");
        }
        else {
            uart_puts("#\\");
            uart_putc(c);
        }
    }
    else if(v == VOID_TAG) {
        uart_puts("#<void>");
    }
    else if(v == TRUE_IMM) {
        uart_puts("#t");
    }
    else if(v == FALSE_IMM) {
        uart_puts("#f");
    }
    else if(v == NIL_TAG) {
        uart_puts("()");
    }
    else if(v == UNBOUND_TAG) {
        uart_puts("#<unbound>");
    }
    else if(!((v & OBJ_MASK) == OBJ_TAG)) {
        dynamic_assert(false, "unknown object");
    }
    else if(s_obj_is_clos(v)) {
        uart_puts("<procedure>");
    }
    else if(s_obj_is_str(v)) {
        S_ffi_str_t s = s_ffi_to_str(v);
        uart_putc('"');
        uart_write(s.str, s.len);
        uart_putc('"');
    }
    else if(s_obj_is_sym(v)) {
        S_ffi_str_t s = s_ffi_to_str(*(s_ffi_to_sym(v)).name);
        uart_write(s.str, s.len);
    }
    else {
        dynamic_assert(false, "unknown object");
    }
}

void s_writeln(word_t v) {
    s_write(v);
    uart_newline();
}

// Parser

bool is_id_char(char c) {
    const char extended_set[] = "!$%&*+-./:<=>?@^_~";
    if((('a' <= c) && (c <= 'z'))
       || (('A' <= c) && (c <= 'Z'))
       || (('0' <= c) && (c <= '9'))){
        return true;
    }
    for(u8 i = 0; i < sizeof(extended_set)/sizeof(extended_set[0]); ++i) {
        if(extended_set[i] == c)
            return true;
    }
    return false;
}

bool is_num_char(char c) {
    return '0' <= c && c <= '9';
}

u16 s_lex_num() {
    u16 x = 0;
    char c = _getc();
    while(is_num_char(c)) {
        x = x * 10 + (c - '0');
        c = _getc();
    }
    _ungetc(c);
    return x;
}

word_t s_next_token() {
    for(;;) {
        char c = _getc();
        if(c == ' ' || c == '\n' || c == '\t' || c == '\r') {
            while(c >= 0 && (c == ' ' || c == '\n' || c == '\t' || c == '\r')) {
                c = _getc();
            }
            _ungetc(c);
        }
        else if(c == ';') {
            while(c != '\n') {
                c = _getc();
            }
        }
        else if(is_num_char(c)) {
            _ungetc(c);
            return s_lex_num() << FIXNUM_SHIFT;
        }
        else if(c == '(' || c == ')' || c == '.') {
            return s_obj_tok(c);
        }
        else if(c == '"') {
            int i = 0;
            c = _getc();
            __xdata char* dst = (__xdata char*)(free_ptr + STR_HDR_SIZE);
            u8 len = 0;
            while(c != '"'){
                dst[len++] = c;
                c = _getc();
            }
            return s_obj_str_buf(dst, len);
        }
        else if(c == '#') {
            c = _getc();
            if(c == 't') {
                return TRUE_IMM;
            }
            else if(c == 'f') {
                return FALSE_IMM;
            }
            else {
                dynamic_assert(false, "unknown token");
            }
        }
        else if(is_id_char(c)) {
            __xdata char* dst = (__xdata char*)(free_ptr + STR_HDR_SIZE);
            u8 len = 0;
            dst[len++] = c;
            c = _getc();
            while(is_id_char(c)) {
                dst[len++] = c;
                c = _getc();
            }
            _ungetc(c);
            word_t v = s_find_sym(dst, len);
            if(v != 0) {
                return v;
            }
            return s_obj_sym_buf(dst, len);
        }
        else {
            dynamic_assert(false, "unknown token");
        }
    }
}

void s_cont_func2cont() {
    NEXT = (s_func_t)_s_ffi_from_clos(CONT)[1];
    CONT = _s_ffi_from_clos(CONT)[0];
}

word_t s_func2cont_alloc(s_func_t f, word_t cont) {
    PUSH_ROOT(cont);
    cont = s_obj_clos_alloc(s_cont_func2cont, 2);
    _s_ffi_from_clos(cont)[0] = POP_ROOT();
    _s_ffi_from_clos(cont)[1] = (word_t)f;
    return cont;
}

void s_fn_parse();
void s_fn_parse_list();

void s_fn_next_token() {
    VAL = s_next_token();
    NEXT = _s_apply_cont;
}

void s_fn_skip_token() {
    s_next_token();
    NEXT = _s_apply_cont;
}

void s_cont_parse_list_cdr() {
    VAL = s_obj_cons_alloc(_s_ffi_from_clos(CONT)[1], VAL);
    CONT = _s_ffi_from_clos(CONT)[0];
    NEXT = _s_apply_cont;
}

void s_cont_parse_list_car() {
    CONT = _s_ffi_from_clos(CONT)[0];
    PROC = s_obj_clos_alloc(s_cont_parse_list_cdr, 2);
    _s_ffi_from_clos(PROC)[0] = CONT;
    _s_ffi_from_clos(PROC)[1] = VAL;
    CONT = PROC;
    CONT = s_func2cont_alloc(s_fn_parse_list, CONT);
    NEXT = s_fn_next_token;
}

void s_fn_parse_list() {
    word_t tk = VAL;
    if(tk == s_obj_tok(')')) {
        VAL = NIL_TAG;
        NEXT = _s_apply_cont;
    }
    else if(tk == s_obj_tok('.')) {
        CONT = s_func2cont_alloc(s_fn_skip_token, CONT);
        CONT = s_func2cont_alloc(s_fn_parse, CONT);
        NEXT = s_fn_next_token;
    }
    else {
        PROC = s_obj_clos_alloc(s_cont_parse_list_car, 1);
        _s_ffi_from_clos(PROC)[0] = CONT;
        CONT = PROC;
        NEXT = s_fn_parse;
    }
}

void s_fn_parse() {
    word_t tk = VAL;
    if((tk & TOK_MASK) != TOK_TAG || (tk & OBJ_MASK) == OBJ_TAG) {
        NEXT = _s_apply_cont;
    }
    else if(tk == s_obj_tok('(')) {
        CONT = s_func2cont_alloc(s_fn_parse_list, CONT);
        NEXT = s_fn_next_token;
    }
    else {
        s_writeln(VAL);
        dynamic_assert(false, "unknown token");
    }
}

word_t s_parse() {
    CONT = END_CONT;
    VAL = s_next_token();
    NEXT = s_fn_parse;
    for(; NEXT != s_cont_end;) {
        NEXT();
    }
    return VAL;
}

// evaluators helper
word_t s_assq(word_t x, word_t xs) {
    while(s_obj_is_pair(xs)) {
        if(CAAR(xs) == x) {
            return CAR(xs);
        }
        xs = CDR(xs);
    }
    return FALSE_IMM;
}

word_t s_apply_env_maybe(word_t sym, word_t env) {
    while(s_obj_is_pair(env)) {
        word_t val = s_assq(sym, CAR(env));
        if(val != FALSE_IMM) {
            return val;
        }
        env = CDR(env);
    }
    return FALSE_IMM;
}

// evaluators
void s_eval();

void s_cont_end() {
    dynamic_assert(false, "should never reach here");
}

void s_cont_if() {
    EXP = _s_ffi_from_clos(CONT)[(VAL != FALSE_IMM ? 2 : 3)];
    ENV = _s_ffi_from_clos(CONT)[1];
    CONT = _s_ffi_from_clos(CONT)[0];
    NEXT = s_eval;
}

void s_cont_set() {
    ENV = _s_ffi_from_clos(CONT)[1];
    word_t FORM = _s_ffi_from_clos(CONT)[3];
    PROC = _s_ffi_from_clos(CONT)[2]; // name
    if(FORM == SET_BANG) {
        EXP = s_apply_env_maybe(PROC, ENV);
        if(EXP == FALSE_IMM) {
            *s_ffi_to_sym(PROC).val = VAL;
        }
        else{
            CDR(EXP) = VAL;
        }
    }
    else if(FORM == DEFINE) {
        EXP = ENV == NIL_TAG ? ENV : s_assq(PROC, CAR(ENV));
        if(ENV == NIL_TAG) {
            *s_ffi_to_sym(PROC).val = VAL;
        }
        else if(EXP != FALSE_IMM) {
            dynamic_assert(false, "rebound?");
        }
        else {
            EXP = s_obj_cons_alloc(PROC, VAL);
            EXP = s_obj_cons_alloc(EXP, CAR(ENV));
            CAR(ENV) = EXP;
        }
    }
    else {
        assert(false);
    }
    VAL = VOID_TAG;
    CONT = _s_ffi_from_clos(CONT)[0];
    NEXT = _s_apply_cont;
}

void s_cont_seq() {
    ENV = _s_ffi_from_clos(CONT)[2];
    EXP = _s_ffi_from_clos(CONT)[1];
    if(CDR(EXP) == NIL_TAG) {
        CONT = _s_ffi_from_clos(CONT)[0];
    }
    else {
        _s_ffi_from_clos(CONT)[1] = CDR(EXP);
    }
    EXP = CAR(EXP);
    NEXT = s_eval;
}

void s_apply_clos() {
    #define LCL_ENV     ENV
    #define LCL_PARAMS  EXP
    #define LCL_ARGV    VALS
    LCL_ENV = NIL_TAG;
    LCL_PARAMS = _s_ffi_from_clos(PROC)[0];
    LCL_ARGV = VAL;
    while(s_obj_is_pair(LCL_PARAMS)) {
        dynamic_assert(s_obj_is_pair(LCL_ARGV), "BAD ARGUMENTS!");
        VAL = s_obj_cons_alloc(CAR(LCL_PARAMS), CAR(LCL_ARGV));
        LCL_ENV = s_obj_cons_alloc(VAL, LCL_ENV);
        LCL_PARAMS = CDR(LCL_PARAMS);
        LCL_ARGV = CDR(LCL_ARGV);
    }
    if (LCL_PARAMS != NIL_TAG) {
        VAL = s_obj_cons_alloc(LCL_PARAMS, LCL_ARGV);
        LCL_ENV = s_obj_cons_alloc(VAL, LCL_ENV);
    }
    ENV = s_obj_cons_alloc(LCL_ENV, _s_ffi_from_clos(PROC)[2]);
    EXP = _s_ffi_from_clos(PROC)[1]; // body
    #undef LCL_ENV
    #undef LCL_PARAMS
    #undef LCL_ARGV
    NEXT = s_eval;
}

static inline void s_cont_app_nxt() {
    if(s_obj_is_pair(_s_ffi_from_clos(CONT)[3])) {
        EXP = CAR(_s_ffi_from_clos(CONT)[3]);
        _s_ffi_from_clos(CONT)[3] = CDR(_s_ffi_from_clos(CONT)[3]);
        ENV = _s_ffi_from_clos(CONT)[4];
        NEXT = s_eval;
    }
    else {
        PROC = CAR(_s_ffi_from_clos(CONT)[1]);
        VAL = CDR(_s_ffi_from_clos(CONT)[1]);
        CONT = _s_ffi_from_clos(CONT)[0];
        NEXT = (s_func_t)*s_ffi_clos_fptr(PROC);
    }
}

void s_cont_app_1() {
    EXP = s_obj_cons_alloc(VAL, NIL_TAG);
    CDR(_s_ffi_from_clos(CONT)[2]) = EXP;
    _s_ffi_from_clos(CONT)[2] = EXP;
    s_cont_app_nxt();
}

void s_cont_app_0() {
    EXP = s_obj_cons_alloc(VAL, NIL_TAG);
    _s_ffi_from_clos(CONT)[1] = EXP;
    _s_ffi_from_clos(CONT)[2] = EXP;
    *_s_ffi_clos_fptr(CONT) = (word_t)s_cont_app_1;
    s_cont_app_nxt();
}

void s_eval() {
    if((EXP & FIXNUM_MASK) == FIXNUM_TAG || (EXP & IMM_MASK) == IMM_TAG || s_obj_is_str(EXP)) {
        VAL = EXP;
        NEXT = _s_apply_cont;
    }
    else if(s_obj_is_sym(EXP)) {
        VAL = s_apply_env_maybe(EXP, ENV);
        VAL = VAL == FALSE_IMM ? *s_ffi_to_sym(EXP).val : CDR(VAL);
        if(VAL == UNBOUND_TAG) {
            s_write(EXP);
            uart_puts(" unbound!\r\n");
            while(true);
        }
        NEXT = _s_apply_cont;
    }
    else if(!s_obj_is_pair(EXP)) {
        assert(false);
    }
    else if(CAR(EXP) == QUOTE) {
        VAL = CADR(EXP);
        NEXT = _s_apply_cont;
    }
    else if(CAR(EXP) == SET_BANG || CAR(EXP) == DEFINE) {
        VAL = s_obj_clos_alloc(s_cont_set, 4);
        // (def var val)
        if(s_obj_is_sym(CADR(EXP))) {
            _s_ffi_from_clos(VAL)[0] = CONT;
            _s_ffi_from_clos(VAL)[1] = ENV;
            _s_ffi_from_clos(VAL)[2] = CADR(EXP);
            _s_ffi_from_clos(VAL)[3] = CAR(EXP);
            CONT = VAL;
            EXP = CADDR(EXP);
        }
        // (def (kw . params) . es)
        else if(s_obj_is_pair(CADR(EXP)) && s_obj_is_sym(CAADR(EXP))) {
            _s_ffi_from_clos(VAL)[0] = CONT;
            _s_ffi_from_clos(VAL)[1] = ENV;
            _s_ffi_from_clos(VAL)[2] = CAADR(EXP);
            _s_ffi_from_clos(VAL)[3] = CAR(EXP);
            CONT = VAL;
            EXP = s_obj_cons_alloc(CDADR(EXP), CDDR(EXP));
            EXP = s_obj_cons_alloc(LAMBDA, EXP);
        }
        else {
            dynamic_assert(false, "bad definition form");
        }
    }
    else if(CAR(EXP) == IF) {
        VAL = s_obj_clos_alloc(s_cont_if, 4);
        _s_ffi_from_clos(VAL)[0] = CONT;
        _s_ffi_from_clos(VAL)[1] = ENV;
        _s_ffi_from_clos(VAL)[2] = CADDR(EXP);
        _s_ffi_from_clos(VAL)[3] = CDDDR(EXP) == NIL_TAG ? VOID_TAG : CADDDR(EXP);
        CONT = VAL;
        EXP = CADR(EXP);
    }
    else if(CAR(EXP) == LAMBDA) {
        VAL = s_obj_clos_alloc(s_apply_clos, 3);
        _s_ffi_from_clos(VAL)[0] = CADR(EXP); // params
        EXP = CDDDR(EXP) == NIL_TAG ? CADDR(EXP) : s_obj_cons_alloc(BEGIN, CDDR(EXP));
        _s_ffi_from_clos(VAL)[1] = EXP; // body
        _s_ffi_from_clos(VAL)[2] = ENV;
        NEXT = _s_apply_cont;
    }
    else if(CAR(EXP) == BEGIN) {
        if(CDDR(EXP) != NIL_TAG) {
            PROC = s_obj_clos_alloc(s_cont_seq, 3);
            _s_ffi_from_clos(PROC)[0] = CONT;
            _s_ffi_from_clos(PROC)[1] = CDDR(EXP);
            _s_ffi_from_clos(PROC)[2] = ENV;
            CONT = PROC;
        }
        EXP = CADR(EXP);
    }
    else {
        PROC = s_obj_clos_alloc(s_cont_app_0, 5);
        _s_ffi_from_clos(PROC)[0] = CONT;
        _s_ffi_from_clos(PROC)[1] = NIL_TAG;
        _s_ffi_from_clos(PROC)[2] = NIL_TAG;
        _s_ffi_from_clos(PROC)[3] = CDR(EXP);
        _s_ffi_from_clos(PROC)[4] = ENV;
        CONT = PROC;
        EXP = CAR(EXP);
    }
}

void s_pr_eval();
word_t s_eval_entry(word_t exp) {
    CONT = END_CONT;
    EXP = exp;
    PROC = *s_ffi_to_sym(EVAL).val;
    if(*s_ffi_clos_fptr(PROC) == (word_t)s_pr_eval) {
        NEXT = s_eval;
    }
    else {
        VAL = s_obj_cons(EXP, NIL_TAG);
        NEXT = s_apply_clos;
    }
    for(;NEXT != s_cont_end;) {
        NEXT();
    }
    PROC = ENV = NIL_TAG;
    return VAL;
}

// Primitives
void s_pr_eval() {
    EXP = CAR(VAL);
    ENV = NIL_TAG;
    NEXT = s_eval;
}

void s_pr_apply() {
    PROC = CAR(VAL);
    VAL = CADR(VAL);
    NEXT = (s_func_t)*s_ffi_clos_fptr(PROC);
}

void explicit_ret_cont() {
    VALS = NIL_TAG;
    VAL = CAR(VAL);
    CONT = s_ffi_from_clos(PROC)[0];
    NEXT = _s_apply_cont;
}

void s_pr_callcc() {
    PROC = CAR(VAL);
    VAL = s_obj_clos_alloc(explicit_ret_cont, 1);
    _s_ffi_from_clos(VAL)[0] = CONT;
    VAL = s_obj_cons_alloc(VAL, NIL_TAG);
    NEXT = (s_func_t)*s_ffi_clos_fptr(PROC);
}

void s_pr_exit() {
    uart_puts("#exit\r\n");
    while(true);
}

void s_pr_write() {
    s_write(CAR(VAL));
    VAL = VOID_TAG;
    NEXT = _s_apply_cont;
}

void s_pr_write_char() {
    _putc(s_ffi_to_char(CAR(VAL)));
    VAL = VOID_TAG;
    NEXT = _s_apply_cont;
}

void s_pr_proc_pred() {
    VAL = s_obj_is_clos(CAR(VAL));
    NEXT = _s_apply_cont;
}

void s_pr_eq() {
    VAL = s_obj_bool(CAR(VAL) == CADR(VAL));
    NEXT = _s_apply_cont;
}

void s_pr_add() {
    word_t x = CAR(VAL);
    word_t y = CADR(VAL);
    dynamic_assert(s_obj_is_int(x) && s_obj_is_int(y), "expect integers!");
    VAL = x + y;
    NEXT = _s_apply_cont;
}

void s_pr_sub() {
    word_t x = CAR(VAL);
    word_t y = CADR(VAL);
    dynamic_assert(s_obj_is_int(x) && s_obj_is_int(y), "expect integers!");
    VAL = x - y;
    NEXT = _s_apply_cont;
}

void s_pr_mul() {
    word_t x = CAR(VAL);
    word_t y = CADR(VAL);
    dynamic_assert(s_obj_is_int(x) && s_obj_is_int(y), "expect integers!");
    VAL = (x >> FIXNUM_SHIFT) * y;
    NEXT = _s_apply_cont;
}

void s_pr_lt() {
    VAL = s_obj_bool(CAR(VAL) < CADR(VAL));
    NEXT = _s_apply_cont;
}

void s_pr_int2chr() {
    VAL = s_obj_char(s_ffi_to_int(CAR(VAL)));
    NEXT = _s_apply_cont;
}

void s_pr_chr2int() {
    VAL = s_obj_int(s_ffi_to_char(CAR(VAL)));
    NEXT = _s_apply_cont;
}

void s_pr_sym_pred() {
    VAL = s_obj_bool(s_obj_is_sym(CAR(VAL)));
    NEXT = _s_apply_cont;
}

void s_pr_pair_pred() {
    VAL = s_obj_bool(s_obj_is_pair(CAR(VAL)));
    NEXT = _s_apply_cont;
}

void s_pr_cons() {
    CDR(VAL) = CADR(VAL);
    NEXT = _s_apply_cont;
}

void s_pr_car() {
    VAL = CAAR(VAL);
    NEXT = _s_apply_cont;
}

void s_pr_cdr() {
    VAL = CDAR(VAL);
    NEXT = _s_apply_cont;
}

void main(void) {
    uart_init();
    uart_puts("Kobito Scheme REPL\r\n");
    fromspace_start = (__xdata word_t*)align_to_multiple(4, HEAP);
    fromspace_end = fromspace_start + ((HEAP_SIZE / 2) / sizeof(word_t));
    tospace_start = fromspace_end;
    tospace_end = tospace_start + ((HEAP_SIZE / 2) / sizeof(word_t));
    assert((u16)fromspace_start % 4 == 0);
    assert((u16)tospace_end - (u16)fromspace_start == HEAP_SIZE);
    free_ptr = fromspace_start;
    NON_ROOT_TMPS = tospace_end;
    SYMBOLS = 0;
    QUOTE = s_obj_sym_cstr("quote");
    LAMBDA = s_obj_sym_cstr("lambda");
    IF = s_obj_sym_cstr("if");
    SET_BANG = s_obj_sym_cstr("set!");
    DEFINE = s_obj_sym_cstr("define");
    BEGIN = s_obj_sym_cstr("begin");
    EVAL = s_obj_sym_cstr("eval");
    END_CONT = s_obj_clos(s_cont_end, 0);
    s_add_prim("exit", s_pr_exit);
    s_add_prim("apply", s_pr_apply);
    s_add_prim("eval", s_pr_eval);
    s_add_prim("write", s_pr_write);
    s_add_prim("write-char", s_pr_write_char);
    s_add_prim("integer->char", s_pr_int2chr);
    s_add_prim("char->integer", s_pr_chr2int);
    s_add_prim("procedure?", s_pr_proc_pred);
    s_add_prim("eq?", s_pr_eq);
    s_add_prim("call/cc", s_pr_callcc);
    s_add_prim("+", s_pr_add);
    s_add_prim("-", s_pr_sub);
    s_add_prim("*", s_pr_mul);
    s_add_prim("<", s_pr_lt);
    s_add_prim("symbol?", s_pr_sym_pred);
    s_add_prim("pair?", s_pr_pair_pred);
    s_add_prim("cons", s_pr_cons);
    s_add_prim("car", s_pr_car);
    s_add_prim("cdr", s_pr_cdr);
    while(true) {
        s_gc(-1);
        uart_puts(";; free = ");
        uart_putu(fromspace_end - free_ptr);
        uart_newline();
        uart_puts("> ");
        EXP = s_parse();
        if(_peekc() == '\n') {
            _getc();
        }
        else {
            uart_newline();
        }
        // s_writeln(EXP);
        VAL = s_eval_entry(EXP);
        if(VAL != VOID_TAG) {
            s_writeln(VAL);
        }
        VAL = VOID_TAG;
    }
    while(true);
}