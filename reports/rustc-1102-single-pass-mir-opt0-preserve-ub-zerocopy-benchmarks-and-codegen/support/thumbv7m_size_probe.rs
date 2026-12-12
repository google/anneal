#![no_std]
#![no_main]

//! `#![no_std]` bare-metal `thumbv7m-none-eabi` binary-size probe exercising
//! `google/zerocopy` (`0.8.66`), `zc_helper`, and `slice::get_unchecked`.

use core::panic::PanicInfo;
use zc_helper::{mix_u64, parse_hdr_sum, PacketHdr};
use zerocopy::byteorder::big_endian::{U16, U32};
use zerocopy::{FromBytes, Immutable, IntoBytes, KnownLayout, TryFromBytes, Unaligned};

#[panic_handler]
fn panic(_info: &PanicInfo) -> ! {
    loop {}
}

#[derive(TryFromBytes, KnownLayout, Immutable, Clone, Copy)]
#[repr(u8)]
pub enum Kind {
    A = 1,
    B = 2,
    C = 3,
}

#[derive(FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy)]
#[repr(C)]
struct WireFrameHdr {
    version_flags: U16,
    payload_len: U16,
    seq: U32,
    checksum: U32,
}

#[unsafe(no_mangle)]
pub extern "C" fn _start(buf_ptr: *mut u8, len: usize, idx: usize) -> u64 {
    let slice = unsafe { core::slice::from_raw_parts(buf_ptr as *const u8, len) };
    let mut acc = parse_hdr_sum(slice);
    if let Ok(h) = PacketHdr::read_from_bytes(slice) {
        let bytes = h.as_bytes();
        acc = mix_u64(acc, bytes[0] as u64);
    }
    if let Ok(arr) = <[u32; 4]>::ref_from_bytes(slice) {
        let b: &[u8; 16] = zerocopy::transmute_ref!(arr);
        acc ^= b[15] as u64;
    }
    if let Ok((hdr, payload)) = WireFrameHdr::ref_from_prefix(slice) {
        let mut s1 = 1u32;
        let mut s2 = 0u32;
        for &b in payload {
            s1 = s1.wrapping_add(b as u32);
            s2 = s2.wrapping_add(s1);
        }
        acc = acc.wrapping_add((s2 ^ hdr.seq.get()) as u64);
    }
    if let Ok(k) = Kind::try_ref_from_bytes(&slice[..1]) {
        acc ^= (*k as u8) as u64;
    }
    if idx < slice.len() {
        acc = acc.wrapping_add(unsafe { *slice.get_unchecked(idx) } as u64);
    }
    let mslice = unsafe { core::slice::from_raw_parts_mut(buf_ptr, len) };
    if let Ok(h) = PacketHdr::mut_from_bytes(mslice) {
        h.c = h.c.wrapping_add(1);
        acc = acc.wrapping_add(h.c as u64);
    }
    acc
}
