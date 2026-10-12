// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: unproved
//
// `as nat` is not the identity on a negative value.
use vstd::prelude::*;

verus! {

proof fn cast_nat_not_identity(x: int)
    ensures x as nat == x,
{
}

}
