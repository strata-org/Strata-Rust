// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved
//
// An exec `len()`, so the spec-level and exec-level lengths must agree.
use vstd::prelude::*;

verus! {

fn slice_len(s: &[u32]) -> (r: usize)
    ensures r == s.len(),
{
    s.len()
}

}
