// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved
//
// Checked arithmetic: SST materializes the overflow obligation as
// `Assert (HasType (Int (U 32)) …)` and the value as a truncating clip.
use vstd::prelude::*;

verus! {

fn add_checked(a: u32, b: u32) -> (r: u32)
    requires a + b < 0x1000_0000,
    ensures r == a + b,
{
    a + b
}

}
