// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved
//
// A slice parameter: `[T]` lowers to Core's `Sequence T`, and `s.len()`
// to `Sequence.length` (through vstd's uninterpreted `spec_slice_len`,
// which is definitionally that operation).
use vstd::prelude::*;

verus! {

fn slice_get(s: &[u32], i: usize) -> (r: u32)
    requires i < s.len(),
{
    s[i]
}

}
