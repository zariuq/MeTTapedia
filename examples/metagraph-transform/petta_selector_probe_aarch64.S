/* Start the freestanding ABI probe on the emulator's virt board. */
.section .text.boot,"ax",%progbits
.p2align 2
.globl _start
.type _start,%function
_start:
    ldr x0, =__probe_stack_top
    mov sp, x0
    b probe_start
.size _start, .-_start
