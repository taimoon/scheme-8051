/*
 * Interrupt-driven, FIFO-buffered UART driver for 8051 (SDCC syntax).
 *
 * - RX bytes are pulled out of SBUF by the ISR and pushed into a ring buffer.
 * - TX bytes are pushed into a ring buffer by uart_putc() and drained by the
 *   ISR one byte at a time as the hardware becomes ready.
 * - Buffer sizes must be powers of two (mask-based indexing, no division).
 *
 * Baud rate: 9600 @ 11.0592 MHz crystal, Timer1 Mode 2 (same as your original).
 *
 * Build, e.g.:
 *   sdcc --model-small -c uart_fifo.c
 *   sdcc --model-small main.rel uart_fifo.rel -o firmware.ihx
 */

#include <8051.h>   /* SDCC's SFR header; use <mcs51/8051.h> if your
                       install namespaces it under mcs51/ */

/* ---------------- configuration ---------------- */
#define UART_RX_BUF_SIZE   128u   /* must be power of 2 */
#define UART_TX_BUF_SIZE   32u   /* must be power of 2 */

#define UART_RX_MASK  (UART_RX_BUF_SIZE - 1u)
#define UART_TX_MASK  (UART_TX_BUF_SIZE - 1u)

/* ---------------- RX FIFO state ---------------- */
static volatile unsigned char rx_buf[UART_RX_BUF_SIZE];
static volatile unsigned char rx_head;   /* next write index (ISR writes)   */
static volatile unsigned char rx_tail;   /* next read index (app reads)     */
static volatile unsigned char rx_count;  /* bytes currently buffered        */
static volatile unsigned char rx_overflow; /* dropped-byte counter, optional */

/* ---------------- TX FIFO state ---------------- */
static volatile unsigned char tx_buf[UART_TX_BUF_SIZE];
static volatile unsigned char tx_head;   /* next write index (app writes)   */
static volatile unsigned char tx_tail;   /* next read index (ISR reads)     */
static volatile unsigned char tx_count;  /* bytes currently buffered        */
static volatile __bit tx_busy;             /* 1 while hardware is shifting out */

/* ---------------------------------------------------------------------- */
void uart_init(void)
{
    rx_head = rx_tail = rx_count = rx_overflow = 0;
    tx_head = tx_tail = tx_count = 0;
    tx_busy = 0;

    SCON = 0x50;    /* 8-bit UART (mode 1), enable receiver (REN=1) */
    TMOD |= 0x20;   /* Timer1, Mode 2 (8-bit auto-reload) */
    TH1  = 0xFD;    /* 9600 baud @ 11.0592 MHz, SMOD=0 */
    TL1  = 0xFD;
    TR1  = 1;       /* start Timer1 */

    RI = 0;
    TI = 0;

    ES = 1;         /* enable serial interrupt */
    EA = 1;         /* enable interrupts globally */
}

/* ---------------------------------------------------------------------- */
/* Serial port ISR — interrupt number 4, fires on RI or TI being set.
   __using(1) puts the ISR on register bank 1 so it doesn't clobber
   whatever bank main() is using — optional but good practice; drop it
   if you're not using register banks. */
void uart_isr(void) __interrupt(4) __using(1)
{
    if (RI) {
        RI = 0;
        if (rx_count < UART_RX_BUF_SIZE) {
            rx_buf[rx_head] = SBUF;
            rx_head = (rx_head + 1) & UART_RX_MASK;
            rx_count++;
        } else {
            /* FIFO full: drop the byte, just clear it out of SBUF implicitly */
            rx_overflow++;
        }
    }

    if (TI) {
        TI = 0;
        if (tx_count > 0) {
            SBUF = tx_buf[tx_tail];
            tx_tail = (tx_tail + 1) & UART_TX_MASK;
            tx_count--;
        } else {
            tx_busy = 0;   /* nothing left to send, go idle */
        }
    }
}

/* ---------------------------------------------------------------------- */
/* Blocking write: queues the byte, waits if the TX FIFO is full.         */
void uart_putc(char c)
{
    while (tx_count >= UART_TX_BUF_SIZE)
        ;   /* wait for room in the FIFO */

    ES = 0; /* protect shared state from the ISR while we touch it */
    tx_buf[tx_head] = (unsigned char)c;
    tx_head = (tx_head + 1) & UART_TX_MASK;
    tx_count++;

    if (!tx_busy) {
        /* Nothing currently shifting out — kick off transmission by hand.
           The ISR takes over from here for every subsequent byte. */
        tx_busy = 1;
        SBUF = tx_buf[tx_tail];
        tx_tail = (tx_tail + 1) & UART_TX_MASK;
        tx_count--;
    }
    ES = 1;
}

void uart_puts(const char *s)
{
    while (*s) {
        uart_putc(*s++);
    }
}

void uart_write(const char *s, u16 len)
{
    while (len > 0) {
        uart_putc(*s++);
        len--;
    }
}

/* ---------------------------------------------------------------------- */
/* Blocking read: waits until a byte is available, then pops it.          */
char uart_getc(void)
{
    char c;

    while (rx_count == 0)
        ;   /* wait for a byte to arrive */

    ES = 0;
    c = (char)rx_buf[rx_tail];
    rx_tail = (rx_tail + 1) & UART_RX_MASK;
    rx_count--;
    ES = 1;

    return c;
}

/* Push a byte back onto the front of the RX FIFO so the next uart_getc()
   (or uart_peekc()) returns it again. Useful for one-token lookahead
   parsers ("read a byte, decide it belongs to the next token, put it
   back"). Returns 1 on success, 0 if the FIFO is full and there's no
   room to push back without overwriting unread data. */
__bit uart_ungetc(char c)
{
    if (rx_count >= UART_RX_BUF_SIZE) {
        return 0;
    }
    ES = 0;
    rx_tail = (rx_tail - 1) & UART_RX_MASK;   /* step tail backward one slot */
    rx_buf[rx_tail] = (unsigned char)c;
    rx_count++;
    ES = 1;
    return 1;
}

/* Non-blocking read. Returns 1 and fills *c if a byte was available,
   returns 0 immediately otherwise. Lets you poll without stalling. */
__bit uart_getc_nb(char *c)
{
    if (rx_count == 0) {
        return 0;
    }
    ES = 0;
    *c = (char)rx_buf[rx_tail];
    rx_tail = (rx_tail + 1) & UART_RX_MASK;
    rx_count--;
    ES = 1;
    return 1;
}

/* Peek at the next byte without removing it from the FIFO. Blocking. */
char uart_peekc(void)
{
    while (rx_count == 0)
        ;
    return (char)rx_buf[rx_tail];
}

/* How many bytes are currently sitting in the RX FIFO. */
unsigned char uart_available(void)
{
    return rx_count;
}

/* How many bytes have been silently dropped due to RX FIFO overflow. */
unsigned char uart_rx_overflow_count(void)
{
    return rx_overflow;
}