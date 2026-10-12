// Copyright Strata Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
// expect: proved
//
// A quantified precondition, a spec-function application inside it, and a
// chained comparison — which SST renders as `Bnd Let` binders, so this
// also pins `let` lowering (an `app` of an `abs`) *under* a quantifier,
// where the de Bruijn closure has to count through both binder kinds.
// The spec function itself becomes a Core `func` with a definition.
use vstd::prelude::*;

verus! {

spec fn ok(x: u32) -> bool { x < 50 }

proof fn quant_demo(n: u32)
    requires forall|i: u32| 0 <= i < n ==> ok(i),
    ensures n == 0 || ok(0),
{
}

}
