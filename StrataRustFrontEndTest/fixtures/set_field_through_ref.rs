// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved
//
// A field write through a `&mut`: the l-value path is
// `Field(MutRefCurrent(VarLoc p))`, so the dereference is a step along
// the path rather than the whole of it.
use vstd::prelude::*;

verus! {

#[verifier::ext_equal]
struct Pair { a: u32, b: u32 }

fn set_field_through_ref(p: &mut Pair)
    requires old(p).a < 100,
    ensures final(p).a == old(p).a + 1, final(p).b == old(p).b,
{
    p.a = p.a + 1;
}

}
