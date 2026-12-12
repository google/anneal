#![no_std]

//! `#![no_std]` 12-symbol codegen probe exercising `google/zerocopy` (`0.8.66`)
//! and `core` unsafe primitives across `x86_64-unknown-linux-gnu` and
//! `thumbv7m-none-eabi`. Compile as `crate-type = ["staticlib"]` with
//! `panic = "abort"` and `zerocopy = { version = "0.8.66", default-features = false, features = ["derive"] }`.

use core::panic::PanicInfo;
use zerocopy::{FromBytes, Immutable, IntoBytes, KnownLayout, TryFromBytes};

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    loop {}
}

#[derive(FromBytes, IntoBytes, KnownLayout, Immutable, Clone, Copy)]
#[repr(C)]
pub struct AlignedHdr {
    pub a: u64,
    pub b: u64,
    pub c: u32,
    pub d: u32,
}

#[derive(TryFromBytes, KnownLayout, Immutable, Clone, Copy)]
#[repr(u8)]
pub enum PacketKind {
    Data = 1,
    Ack = 2,
    Reset = 3,
}

#[derive(TryFromBytes, KnownLayout, Immutable, Clone, Copy)]
#[repr(C)]
pub struct TaggedPacket {
    pub kind: PacketKind,
    pub flags: u8,
    pub tag: [u8; 2],
}

#[unsafe(no_mangle)]
pub extern "C" fn zc_ref_from_bytes_aligned(ptr: *const u8, len: usize) -> u64 {
    let slice = unsafe { core::slice::from_raw_parts(ptr, len) };
    match AlignedHdr::ref_from_bytes(slice) {
        Ok(h) => h.a.wrapping_add(h.b).wrapping_add(h.c as u64).wrapping_add(h.d as u64),
        Err(_) => 0,
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn zc_mut_from_bytes_aligned(ptr: *mut u8, len: usize, delta: u64) -> u64 {
    let slice = unsafe { core::slice::from_raw_parts_mut(ptr, len) };
    match AlignedHdr::mut_from_bytes(slice) {
        Ok(h) => {
            h.a = h.a.wrapping_add(delta);
            h.a
        }
        Err(_) => 0,
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn zc_read_from_bytes_unaligned(ptr: *const u8, len: usize) -> u64 {
    let slice = unsafe { core::slice::from_raw_parts(ptr, len) };
    match AlignedHdr::read_from_bytes(slice) {
        Ok(h) => h.a ^ h.b,
        Err(_) => 0,
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn zc_as_bytes(h: &AlignedHdr) -> u8 {
    let b = h.as_bytes();
    b[0].wrapping_add(b[23])
}

#[unsafe(no_mangle)]
pub extern "C" fn zc_transmute_ref(arr: &[u32; 4]) -> u8 {
    let bytes: &[u8; 16] = zerocopy::transmute_ref!(arr);
    bytes[0] ^ bytes[15]
}

#[unsafe(no_mangle)]
pub extern "C" fn zc_try_ref_from_bytes_enum(ptr: *const u8, len: usize) -> u8 {
    let slice = unsafe { core::slice::from_raw_parts(ptr, len) };
    match TaggedPacket::try_ref_from_bytes(slice) {
        Ok(p) => p.flags.wrapping_add(p.tag[0]),
        Err(_) => 0xFF,
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn zc_slice_ref_from_bytes(ptr: *const u8, len: usize) -> u64 {
    let slice = unsafe { core::slice::from_raw_parts(ptr, len) };
    match <[AlignedHdr]>::ref_from_bytes(slice) {
        Ok(elems) => {
            let mut acc = 0u64;
            for e in elems {
                acc = acc.wrapping_add(e.a);
            }
            acc
        }
        Err(_) => 0,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn core_slice_from_raw_parts(ptr: *const u32, len: usize) -> usize {
    let s = unsafe { core::slice::from_raw_parts(ptr, len) };
    s.len()
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn core_ptr_read(ptr: *const u64) -> u64 {
    unsafe { core::ptr::read(ptr) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn core_slice_get_unchecked(ptr: *const u64, len: usize, idx: usize) -> u64 {
    let s = unsafe { core::slice::from_raw_parts(ptr, len) };
    unsafe { *s.get_unchecked(idx) }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn core_ptr_copy_nonoverlapping(src: *const u8, dst: *mut u8, count: usize) {
    unsafe { core::ptr::copy_nonoverlapping(src, dst, count) }
}

#[unsafe(no_mangle)]
pub extern "C" fn place_mention_only(r: &u64) -> u64 {
    let _ = *r;
    match *r {
        _ => (*r).wrapping_add(1),
    }
}
