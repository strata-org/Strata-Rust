// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved
//
// A call through a `&mut` argument: SST materializes the borrow pair.
use vstd::prelude::*;

verus! {

fn incr(x: &mut u32)
    requires *old(x) < 100,
    ensures *final(x) == *old(x) + 1,
{
    *x = *x + 1;
}

fn caller() -> (r: u32)
    ensures r == 6,
{
    let mut y: u32 = 5;
    incr(&mut y);
    y
}

}
