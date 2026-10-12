// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved
//
// `as nat` is Verus's `nClip`: always non-negative, and the identity on a
// value that is already non-negative.
use vstd::prelude::*;

verus! {

proof fn cast_nat(x: int)
    ensures x as nat >= 0, x >= 0 ==> x as nat == x,
{
}

}
