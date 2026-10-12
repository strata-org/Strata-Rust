// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved
//
// A `while` loop with invariants and a decreases measure.
use vstd::prelude::*;

verus! {

fn count_to(n: u32) -> (r: u32)
    requires n < 1000,
    ensures r == n,
{
    let mut i: u32 = 0;
    while i < n
        invariant i <= n,
        decreases n - i,
    {
        i = i + 1;
    }
    i
}

}
