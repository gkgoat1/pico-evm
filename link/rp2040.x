/* RP2040 placement. The image QEMU runs uses crates/evm-fw/memory.x instead,
   because the emulator has no boot2 and maps flash at address 0. */
MEMORY
{
  FLASH : ORIGIN = 0x10000000, LENGTH = 2048K
  RAM   : ORIGIN = 0x20000000, LENGTH = 264K
}

_stack_size = 48K;
