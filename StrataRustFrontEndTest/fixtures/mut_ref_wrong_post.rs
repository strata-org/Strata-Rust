// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved
//
// A `&mut` postcondition that does not hold: if the prophecy were left
// unpinned, `*final(x)` would be unconstrained and this could pass.
use vstd::prelude::*;

verus! {

fn incr(x: &mut u32)
    requires *old(x) < 100,
    ensures *final(x) == *old(x) + 2,
{
    *x = *x + 1;
}

}
