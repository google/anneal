#![no_std]

//! Non-`#[inline]` cross-crate helper library used to measure cross-crate MIR
//! `Inline` pass loss under `-Z mir-opt-level=0` without LTO vs. `-C lto=thin`.

use zerocopy::{FromBytes, Immutable, IntoBytes, KnownLayout};

#[derive(FromBytes, IntoBytes, KnownLayout, Immutable, Clone, Copy)]
#[repr(C)]
pub struct PacketHdr {
    pub a: u64,
    pub b: u64,
    pub c: u32,
    pub d: u32,
}

pub fn parse_hdr_sum(bytes: &[u8]) -> u64 {
    match PacketHdr::ref_from_bytes(bytes) {
        Ok(h) => h.a.wrapping_add(h.b).wrapping_add(h.c as u64).wrapping_add(h.d as u64),
        Err(_) => 0,
    }
}

pub fn mix_u64(acc: u64, v: u64) -> u64 {
    acc.wrapping_mul(6364136223846793005).wrapping_add(v ^ (v >> 17))
}
