// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved
//
// A `&mut` parameter: one `MutRef` Core input holding the prophecy pair,
// with the prophecy pinned by SST's resolution assume.
use vstd::prelude::*;

verus! {

fn incr(x: &mut u32)
    requires *old(x) < 100,
    ensures *final(x) == *old(x) + 1,
{
    *x = *x + 1;
}

}
