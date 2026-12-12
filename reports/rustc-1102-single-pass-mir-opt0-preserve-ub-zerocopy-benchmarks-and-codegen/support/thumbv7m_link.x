MEMORY
{
  FLASH (rx) : ORIGIN = 0x08000000, LENGTH = 256K
  RAM  (rwx) : ORIGIN = 0x20000000, LENGTH = 64K
}
ENTRY(_start)
SECTIONS
{
  .text : {
    *(.text._start)
    *(.text .text.*)
  } > FLASH
  .rodata : {
    *(.rodata .rodata.*)
  } > FLASH
  .data : {
    *(.data .data.*)
  } > RAM AT > FLASH
  .bss : {
    *(.bss .bss.*)
  } > RAM
  /DISCARD/ : {
    *(.ARM.exidx*)
    *(.ARM.extab*)
  }
}
