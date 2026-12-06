// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Section 12: the direct `verifyAndCollectCorrLocals` probe of alternate
//! ordering between `.sysrootFoundation` and `.foundation` modules.

use super::*;

/// Runs section 12.
pub(super) fn checks_sysroot_alternate_order(mut checker: Checker, stage: PathBuf) {
    // 12. Direct `verifyAndCollectCorrLocals` probe confirming that
    //     `buildStoredRoleMap` checks a late `.foundation` alternate's edges
    //     under `.foundation` even when an earlier `.sysrootFoundation` module
    //     also alternates.
    let probe_dir = stage.join("p2-sysroot-alt-order");
    fs::create_dir_all(&probe_dir).unwrap();
    if checker.admitted().is_err() {
        checker.tool_admission().unwrap();
    }
    checker
        .inspect(InspectorRequest::Headers { sources: Vec::new() })
        .unwrap();
    let mut probe_src = String::from("import TrustedBoundary\n");
    fixtures_and_sysroot_order::append_setup_and_sysroot_order(&mut probe_src, &probe_dir);
    repo_and_collision_checks::append_repo_and_collision_checks(&mut probe_src);
    let probe_path = stage.join("CheckSysrootAlternatesOrder.lean");
    fs::write(&probe_path, probe_src).unwrap();
    let control_dir = stage.join("control");
    checker
        .process_with_path(
            "check-sysroot-alternates-order",
            &[probe_path.to_string_lossy().into_owned()],
            Some(control_dir.as_os_str()),
        )
        .unwrap();
}

#[path = "sysroot_alternate_order/fixtures_and_sysroot_order.rs"]
mod fixtures_and_sysroot_order;
#[path = "sysroot_alternate_order/repo_and_collision_checks.rs"]
mod repo_and_collision_checks;
