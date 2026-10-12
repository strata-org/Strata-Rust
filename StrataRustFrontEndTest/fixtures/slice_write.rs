// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved
//
// A slice element write: an `Index` step in the l-value path, lowered as
// a `Sequence.update` — the same functional-update shape a field write
// has.
use vstd::prelude::*;

verus! {

fn slice_write(s: &mut [u32], i: usize)
    requires i < old(s).len(),
{
    s[i] = 7;
}

}
