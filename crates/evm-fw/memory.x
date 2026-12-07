MEMORY
{
  /* QEMU MPS2 AN385 maps the image at 0. A real RP2040 image is link/rp2040.x. */
  FLASH : ORIGIN = 0x00000000, LENGTH = 1024K
  RAM   : ORIGIN = 0x20000000, LENGTH = 264K
}

_stack_size = 48K;
