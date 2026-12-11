// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Pure-Rust integration coverage for `anneal_mir_eval::memory`: layout
//! helpers, alignment/bounds guards, stack allocation and deallocation, integer
//! endian codecs, and caller-memory extraction.

#![forbid(unsafe_code)]

use anneal_mir_eval::{
    ir::{IntWidth, Mutability},
    memory::{
        Allocation, CallerMemory, LayoutData, MemPlace, MemoryState, TargetEndian, decode_uint,
        encode_uint, int_layout, offset_is_aligned, overflow_pair_layout,
    },
    value::{AllocByte, FaultKind, UbClass},
};

fn init_bytes(raw: &[u8]) -> Vec<AllocByte> {
    raw.iter().copied().map(|byte| AllocByte::Init { byte, prov: None }).collect()
}

#[test]
fn int_and_overflow_pair_layouts_and_alignment_boundaries() {
    let cases = [
        (IntWidth::I8, 1, 0),
        (IntWidth::I16, 2, 1),
        (IntWidth::I32, 4, 2),
        (IntWidth::I64, 8, 3),
        (IntWidth::Isize, 8, 3),
        (IntWidth::I128, 16, 4),
    ];
    for (width, size, align_log2) in cases {
        assert_eq!(int_layout(width), LayoutData { size, align_log2 });
        assert_eq!(overflow_pair_layout(width), LayoutData { size: 2 * size, align_log2 });
    }

    assert_eq!(TargetEndian::from_manifest_str("little"), Some(TargetEndian::Little));
    assert_eq!(TargetEndian::from_manifest_str("big"), Some(TargetEndian::Big));
    assert_eq!(TargetEndian::from_manifest_str("Little"), None);
    assert_eq!(TargetEndian::from_manifest_str(""), None);

    // Alignment covers `0..=4`, large shifts (`>= 64`), and `u64::MAX`.
    assert!(offset_is_aligned(0, 0));
    assert!(offset_is_aligned(0, 4));
    assert!(offset_is_aligned(0, 64));
    assert!(!offset_is_aligned(1, 64));
    assert!(offset_is_aligned(u64::MAX, 0));
    assert!(!offset_is_aligned(u64::MAX, 1));
    assert!(offset_is_aligned(u64::MAX - 15, 4));
    assert!(!offset_is_aligned(u64::MAX - 7, 4));
    for log2 in 1..=4u32 {
        let step = 1u64 << log2;
        assert!(offset_is_aligned(step * 3, log2));
        assert!(!offset_is_aligned(step * 3 + 1, log2));
    }
}

#[test]
fn memory_state_stack_lifecycle_bounds_and_allocation_alignment() {
    let mut mem = MemoryState::entry_memory();
    let p1 = mem.allocate_stack(int_layout(IntWidth::I32));
    let p2 = mem.allocate_stack(int_layout(IntWidth::I16));
    assert_eq!(p1, MemPlace { alloc_id: 2, offset: 0 });
    assert_eq!(p2, MemPlace { alloc_id: 3, offset: 0 });

    let a2 = mem.find(p2.alloc_id).unwrap();
    assert!(a2.live);
    assert_eq!(a2.mutability, Mutability::Mut);
    assert_eq!(a2.bytes, vec![AllocByte::Uninit; 2]);

    // `is_in_bounds` enforces exact `[offset, offset + size <= len]` without
    // overflowing `u64`.
    assert!(MemoryState::is_in_bounds(a2, 0, 2));
    assert!(MemoryState::is_in_bounds(a2, 2, 0));
    assert!(!MemoryState::is_in_bounds(a2, 1, 2));
    assert!(!MemoryState::is_in_bounds(a2, 2, 1));
    assert!(!MemoryState::is_in_bounds(a2, u64::MAX, 1));
    assert!(!MemoryState::is_in_bounds(a2, u64::MAX - 1, 2));

    // `is_aligned` checks BOTH allocation alignment (`align_log2`) and offset.
    assert!(MemoryState::is_aligned(a2, 0, 1));
    assert!(MemoryState::is_aligned(a2, 2, 1));
    assert!(!MemoryState::is_aligned(a2, 1, 1));
    assert!(!MemoryState::is_aligned(a2, 8, 2));

    // Reject exhausted allocation id space, non-zero offset, missing, double
    // free, and immutable rodata deallocation.
    let near_max = CallerMemory {
        allocations: vec![Allocation {
            alloc_id: u64::MAX - 1,
            align_log2: 0,
            mutability: Mutability::Shared,
            bytes: init_bytes(&[1]),
            live: true,
        }],
    };
    let mut mem_full = MemoryState::entry_memory_with_caller(&near_max).unwrap();
    let id_err = mem_full.try_allocate_stack(int_layout(IntWidth::I8)).unwrap_err();
    assert_eq!(id_err.kind, FaultKind::Unsupported);
    assert!(id_err.reason.contains("exhausted"), "{id_err:?}");

    let nz_err = mem.deallocate_stack(MemPlace { alloc_id: p1.alloc_id, offset: 1 }).unwrap_err();
    assert_eq!(nz_err.ub_class, Some(UbClass::DanglingOrUnknownAllocAccess));

    let miss_err = mem.deallocate_stack(MemPlace { alloc_id: 999, offset: 0 }).unwrap_err();
    assert_eq!(miss_err.ub_class, Some(UbClass::DanglingOrUnknownAllocAccess));

    let ro_id = mem.try_allocate_rodata(init_bytes(&[1, 2, 3, 4]), 2).unwrap();
    let ro_err = mem.deallocate_stack(MemPlace { alloc_id: ro_id, offset: 0 }).unwrap_err();
    assert_eq!(ro_err.ub_class, Some(UbClass::WriteToReadOnlyMemory));

    mem.deallocate_stack(p1).unwrap();
    assert!(!mem.find(p1.alloc_id).unwrap().live);
    let dbl_err = mem.deallocate_stack(p1).unwrap_err();
    assert_eq!(dbl_err.ub_class, Some(UbClass::DanglingOrUnknownAllocAccess));

    // Reading > 0 bytes after deallocation fails, whereas 0-byte aligned read
    // skips liveness check.
    let uaf = mem.read_bytes(p1, 4, 2).unwrap_err();
    assert_eq!(uaf.ub_class, Some(UbClass::DanglingOrUnknownAllocAccess));
    assert!(mem.read_bytes(p1, 0, 2).unwrap().is_empty());
}

#[test]
fn encode_and_decode_uint_preserve_endianness_zero_extension_and_width_caps() {
    let val: u128 = 0x0102_0304_0506_0708_090a_0b0c_0d0e_0f10;

    assert!(encode_uint(TargetEndian::Little, 0, val).is_empty());
    assert!(encode_uint(TargetEndian::Big, 0, val).is_empty());
    assert_eq!(decode_uint(TargetEndian::Little, &[]), 0);
    assert_eq!(decode_uint(TargetEndian::Big, &[]), 0);

    for (n, le_expected, be_expected) in [
        (1usize, &[0x10][..], &[0x10][..]),
        (2usize, &[0x10, 0x0f][..], &[0x0f, 0x10][..]),
        (4usize, &[0x10, 0x0f, 0x0e, 0x0d][..], &[0x0d, 0x0e, 0x0f, 0x10][..]),
    ] {
        let le = encode_uint(TargetEndian::Little, n, val);
        let be = encode_uint(TargetEndian::Big, n, val);
        assert_eq!(le.as_slice(), le_expected);
        assert_eq!(be.as_slice(), be_expected);
        let expected_u128 = val & ((1u128 << (n * 8)) - 1);
        assert_eq!(decode_uint(TargetEndian::Little, &le), expected_u128);
        assert_eq!(decode_uint(TargetEndian::Big, &be), expected_u128);
    }

    let le16 = encode_uint(TargetEndian::Little, 16, val);
    let be16 = encode_uint(TargetEndian::Big, 16, val);
    assert_eq!(le16[0], 0x10);
    assert_eq!(le16[15], 0x01);
    assert_eq!(be16[0], 0x01);
    assert_eq!(be16[15], 0x10);
    assert_eq!(decode_uint(TargetEndian::Little, &le16), val);
    assert_eq!(decode_uint(TargetEndian::Big, &be16), val);

    // Zero-extension above 16 bytes and little-endian ignore past 16 bytes.
    let le20 = encode_uint(TargetEndian::Little, 20, 0xabcd);
    assert_eq!(le20.len(), 20);
    assert_eq!(le20[0..2], [0xcd, 0xab]);
    assert_eq!(&le20[2..], &[0u8; 18]);
    let mut extra_le = le16;
    extra_le.extend_from_slice(&[0xff, 0xff, 0xff, 0xff]);
    assert_eq!(decode_uint(TargetEndian::Little, &extra_le), val);

    let be20 = encode_uint(TargetEndian::Big, 20, 0xabcd);
    assert_eq!(be20.len(), 20);
    assert_eq!(&be20[..18], &[0u8; 18]);
    assert_eq!(be20[18..20], [0xab, 0xcd]);
    assert_eq!(decode_uint(TargetEndian::Big, &be20), 0xabcd);
}

#[test]
fn extract_caller_memory_preserves_caller_order_and_drops_callee_stack_allocs() {
    let caller = CallerMemory {
        allocations: vec![
            Allocation {
                alloc_id: 20,
                align_log2: 2,
                mutability: Mutability::Mut,
                bytes: init_bytes(&[1, 2, 3, 4]),
                live: true,
            },
            Allocation {
                alloc_id: 7,
                align_log2: 0,
                mutability: Mutability::Shared,
                bytes: init_bytes(&[9, 8]),
                live: true,
            },
        ],
    };

    let mut mem = MemoryState::entry_memory_with_caller(&caller).unwrap();
    // Next fresh allocation advances cleanly past `max_alloc_id = 20`.
    let stack_place = mem.allocate_stack(int_layout(IntWidth::I64));
    assert_eq!(stack_place.alloc_id, 21);
    let _ro = mem.try_allocate_rodata(init_bytes(&[0xaa]), 0).unwrap();

    // Mutate caller allocation `20` and verify `extract_caller_memory` returns
    // updated bytes in original order `[20, 7]`, excluding callee `21` and ro.
    mem.write_bytes(
        MemPlace { alloc_id: 20, offset: 0 },
        2,
        &init_bytes(&[0x11, 0x22, 0x33, 0x44]),
    )
    .unwrap();
    let extracted = mem.extract_caller_memory(&caller);
    assert_eq!(extracted.allocations.len(), 2);
    assert_eq!(extracted.allocations[0].alloc_id, 20);
    assert_eq!(extracted.allocations[0].bytes, init_bytes(&[0x11, 0x22, 0x33, 0x44]));
    assert_eq!(extracted.allocations[1].alloc_id, 7);
    assert_eq!(extracted.allocations[1].bytes, init_bytes(&[9, 8]));

    // Caller allocation with `u64::MAX` fails closed on `next_alloc_id` check.
    let overflow_caller = CallerMemory {
        allocations: vec![Allocation {
            alloc_id: u64::MAX,
            align_log2: 0,
            mutability: Mutability::Shared,
            bytes: init_bytes(&[1]),
            live: true,
        }],
    };
    let err = MemoryState::entry_memory_with_caller(&overflow_caller).unwrap_err();
    assert_eq!(err.kind, FaultKind::Unsupported);
    assert!(err.reason.contains("overflows next_alloc_id"), "{err:?}");
}
