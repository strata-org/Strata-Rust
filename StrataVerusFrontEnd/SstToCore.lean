/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataVerusFrontEnd.SstAst
public import Strata.Languages.Core.Program

/-! # VIR-SST → Strata Core translation -/

public section

namespace Strata.Verus.Sst

namespace ToCore

open Lambda (LMonoTy LExpr)

/-! ## Errors

A failed translation is one of two very different things, and callers need
to tell them apart: either this front-end does not reach the construct yet,
or an invariant it relies on did not hold. The category therefore lives in
the error *type* rather than in the wording of the message -- the CLI maps
it straight onto an exit code, so recovering it by grepping the prose would
put the exit code one careless rephrasing away from being wrong. -/

/-- Why a translation failed. -/
inductive Err where
  /-- A construct outside the translated fragment. The SST is valid and so
      is the Rust it came from; this front-end just does not cover it yet.
      `msg` names the construct, without repeating the category. -/
  | unsupported (msg : String)
  /-- An invariant of this translation did not hold -- a write to a field
      its variant does not declare, a call to something that should have
      been a procedure. Verus does not emit such an SST, so the bug is
      here. -/
  | internal (msg : String)
  deriving Repr, BEq, Inhabited

/-- The bare message, without the category. -/
private def Err.msg : Err → String
  | .unsupported m | .internal m => m

/-- Attribute an error to an enclosing declaration, keeping its category.
    Flattening to a string here is what used to lose the category. -/
def Err.withContext (ctx : String) : Err → Err
  | .unsupported m => .unsupported s!"{ctx}: {m}"
  | .internal m => .internal s!"{ctx}: {m}"

/-- Renders the category with the message, so a diagnostic never has to
    restate it (and never contradicts it). -/
instance : ToString Err where
  toString
    | .unsupported m => s!"outside the translated fragment: {m}"
    | .internal m => s!"internal error: {m}"

/-! ## Target-side helpers

Naming, Core datatype declarations, operator application, span metadata and
range conditions: everything below is about the *target*, so it is
independent of which VIR stage the source came from. -/
/-- Identifier sanitization for Core (name-based idents). Mirrors the
    Laurel translator: `::` path separators become `.`, and the `~`/`%`
    sigils Verus puts in paths (`tuple%2`, `impl&%0`) become `_` so every
    emitted name is identifier-legal. -/
/- TODO: I'm certain this isn't properly injective
    and can cause identifier collisions. -/
private def sanitize (s : String) : String :=
  (((s.replace "::" ".").replace "~" "_").replace "%" "_")

/-- A Core identifier from a (sanitized) name. -/
private def cid (name : String) : Core.CoreIdent := ⟨sanitize name, ()⟩

/-! ## Datatype naming

Core auto-generates a constructor function, a tester `T..is<Ctor>`, and
per-field selectors `T..<field>` / `T..<field>!` (bang = unchecked) from
a `datatype` declaration. We choose collision-free names — the datatype
name prefixes the constructor, and the variant prefixes the field — so
distinct datatypes and same-named fields across variants never clash,
mirroring the scheme the Laurel target used. -/

/-- The constructor function name (datatype-prefixed for global uniqueness). -/
private def ctorName (dt variant : String) : String := s!"{sanitize dt}_{sanitize variant}"

/-- The field name inside a constructor (variant-prefixed so same-named
    fields of different variants get distinct selectors). -/
private def fieldName (variant field : String) : String := s!"{sanitize variant}_{field}"

/-- The tester reference `T..is<Ctor>`. -/
private def testerRef (dt variant : String) : String := s!"{sanitize dt}..is{ctorName dt variant}"

/-- The unchecked (bang) selector reference `T..<field>!`. -/
private def selectorRef (dt variant field : String) : String :=
  s!"{sanitize dt}..{fieldName variant field}!"

/-- Substitute type parameters in a VIR type. -/
private def substTyp (θ : List (String × Typ)) : Typ → Typ
  | .typParam n => ((θ.lookup n).getD (.typParam n))
  | .datatype dt args => .datatype dt (args.map (substTyp θ))
  | .decorate d inner => .decorate d (substTyp θ inner)
  | .slice elem => .slice (substTyp θ elem)
  | .boxed inner => .boxed (substTyp θ inner)
  | .mutRef inner => .mutRef (substTyp θ inner)
  | t => t

/-- Is a VIR type free of type parameters? -/
private def typGround : Typ → Bool
  | .typParam _ => false
  | .datatype _ args => args.attach.all fun ⟨a, _⟩ => typGround a
  | .slice elem => typGround elem
  | .decorate _ inner => typGround inner
  | .boxed inner => typGround inner
  | .mutRef inner => typGround inner
  | _ => true

/-- Instance suffix for a ground type instantiation (deterministic;
    shared by instance emission and call-site mangling). -/
private def instSuffix (tys : List Typ) : String :=
  if tys.isEmpty then "" else s!"_inst{(toString (repr tys)).hash}"

/-- The (possibly instance-mangled) procedure name for a call: a call to
    a polymorphic procedure at ground type arguments targets the
    monomorphized instance (Core procedures cannot stay polymorphic
    through CallElim — type variables would leak into the VCs). -/
private def monoCallName (fn : String) (tys : List Typ) : String :=
  if tys.isEmpty || !tys.all typGround then sanitize fn
  else sanitize fn ++ instSuffix tys


/-- Core metadata carrying a VIR source span (`file.rs:1:2: 1:9`). The
    Verus printer gives line:column form, not byte offsets, so the span
    text travels as the location's URI (with the macro-context suffix
    dropped) — diagnostics then show the original Rust position. -/
private def mdOf (sp : VirSpan) : Imperative.MetaData Core.Expression :=
  if sp.span.isEmpty then ∅
  else
    Imperative.MetaData.ofProvenance
      (.loc (.file ((sp.span.splitOn " (#").headD sp.span)) .none)

/-- Bitvector width and signedness of a fixed-width integer type. -/
def bvWidthC (t : Typ) : Except Err (Nat × Bool) :=
  match t.core with
  | .int (.u w) => .ok (w, false)
  | .int (.i w) => .ok (w, true)
  | .int r =>
    .error (.unsupported s!"by(bit_vector) over the non-fixed-width \
      integer type {repr r}")
  | t' => .error (.unsupported s!"by(bit_vector) over the non-integer \
      type {repr t'}")

/-- Apply a binary Core operator: `op l r` = `(op l) r`. -/
private def bin (op : Core.CoreOp) (l r : Core.Expression.Expr) : Core.Expression.Expr :=
  .app () (.app () (Core.coreOpExpr op) l) r

/-- Apply a unary Core operator. -/
private def un (op : Core.CoreOp) (e : Core.Expression.Expr) : Core.Expression.Expr :=
  .app () (Core.coreOpExpr op) e

/-- A numeric (integer) binary operator expression. -/
private def numBin (k : Core.NumericOpKind) (l r : Core.Expression.Expr) : Core.Expression.Expr :=
  bin (.numeric ⟨.int, k⟩) l r

/-- Apply a named Core function (constructor / tester / selector, or any
    generated `op`) to arguments, left to right. Zero args yields the bare
    symbol (a nullary constructor). -/
private def callFn (name : String) (args : List Core.Expression.Expr) : Core.Expression.Expr :=
  args.foldl (fun acc a => .app () acc a) (.op () name none)

/-- Inclusive `(lo?, hi?)` bounds of a VIR integer range, at word width
    `ab` (for `usize`/`isize`). -/
private def rangeBounds (ab : Nat) : IntRange → (Option Int × Option Int)
  | .int => (none, none)
  | .nat => (some 0, none)
  | .u b => (some 0, some (2 ^ b - 1))
  | .i b => (some (-(2 ^ (b - 1))), some (2 ^ (b - 1) - 1))
  | .usize => (some 0, some (2 ^ ab - 1))
  | .isize => (some (-(2 ^ (ab - 1))), some (2 ^ (ab - 1) - 1))
  | .char => (some 0, some 1114111)  -- Unicode scalar values (0..=0x10FFFF)

/-- `lo <= e && e <= hi` (or the applicable one-sided part) for a range. -/
private def rangeCond (ab : Nat) (r : IntRange) (e : Core.Expression.Expr) : Option Core.Expression.Expr :=
  let (lo?, hi?) := rangeBounds ab r
  let loC := lo?.map (fun lo => numBin .Le (.intConst () lo) e)
  let hiC := hi?.map (fun hi => numBin .Le e (.intConst () hi))
  match loC, hiC with
  | some l, some h => some (bin (.bool .And) l h)
  | some l, none => some l
  | none, some h => some h
  | none, none => none

/-- Is this the unit type? -/
private def isUnitRet (t : Typ) : Bool :=
  match t.core with
  /- Rust's unit is the 0-arity tuple, which Verus names `tuple%0` (`def.rs`). -/
  | .datatype path _ => path.endsWith "tuple%0"
  | _ => false

/-- Close a named free variable into a bound variable (locally nameless).
TODO: this strategy is quadratic in binder depth
-/
private def closeFvar (x : Core.CoreIdent) (k : Nat) : Core.Expression.Expr → Core.Expression.Expr
  | .fvar m y ty => if y == x then .bvar m k else .fvar m y ty
  | .app m f a => .app m (closeFvar x k f) (closeFvar x k a)
  | .ite m c t e => .ite m (closeFvar x k c) (closeFvar x k t) (closeFvar x k e)
  | .eq m a b => .eq m (closeFvar x k a) (closeFvar x k b)
  | .abs m n ty b => .abs m n ty (closeFvar x (k + 1) b)
  | .quant m qk n ty tr b => .quant m qk n ty (closeFvar x (k + 1) tr) (closeFvar x (k + 1) b)
  | e => e

/-- Two's-complement bitvector literal at the given width. -/
private def bvLit (i : Int) (w : Nat) : Core.Expression.Expr :=
  let m : Int := 2 ^ w
  let v := ((i % m) + m) % m
  .const () (.bitvecConst w (BitVec.ofNat w v.toNat))

/-! ## Names

`sanitize` is right for *paths* (function, datatype, variant
and field names, which are Rust identifiers) and is reused for them, so
the generated constructor/tester/selector names agree with
`datatypeDef`'s. It is not enough for SST *variables*: it leaves `!`,
`@`, `$` and `&` alone and maps `%` to `_`, which would fuse the distinct
locals `x!` and `x@`. `vname` escapes each sigil to a distinct
`_`-prefixed digraph and doubles a literal `_`, so it is injective — and
so the derived `_cur`/`_fut`/`_c` suffixes cannot collide with a user
variable either (a source `x_cur` escapes to `x__cur`). -/
private def vname (s : String) : String :=
  let s := s.replace "_" "__"
  let s := (s.replace "::" ".").replace "~" "_t"
  let s := (s.replace "%" "_p").replace "!" "_x"
  let s := (s.replace "@" "_s").replace "$" "_d"
  let s := (s.replace "&" "_r").replace "?" "_q"
  match s.toList with
  | c :: _ => if c.isAlpha then s else "v" ++ s
  | [] => "v"

/-- A Core identifier for an SST variable. -/
private def vid (v : String) : Core.CoreIdent := ⟨vname v, ()⟩

/-- The body-local copy of a *mutable* parameter. Core procedure inputs
    are immutable, so a parameter SST declares `mutable` gets a local
    seeded from the input; the contract keeps naming the input, which is
    the pre-state value. (This has nothing to do with references — a
    `fn f(mut x: u32)` needs it for the same reason.) -/
private def runId (v : String) : Core.CoreIdent := ⟨vname v ++ "_c", ()⟩

/-- How to render a variable at the current position: the identity in a
    contract (`FuncDeclSst` states `requires` and `ensures` over the
    pre-state parameters, i.e. the inputs), and `runId` for a mutable
    parameter inside a body, where writes land. -/
private abbrev VarPos := String → Core.CoreIdent

/-- The types of the variables in scope (parameters, return, locals). -/
private abbrev TEnv := String → Option Typ

/-! ## Mutable references are ordinary values

A `&mut T` is Verus's prophecy pair — the value the reference holds now
and the value it will hold when the borrow expires — and SST hands that
pair over as a single value: it materializes the pair at the borrow site,
passes it as one argument, and reads out of it with `MutRefCurrent` /
`MutRefFuture`. So the pair is modelled as one Core datatype value, and
every use of it is an ordinary use: a bare occurrence is just the
variable, `*p` is a projection like a field read, `*p = e` is a functional
update like a field write, and passing `&mut y` is passing one argument.

This keeps `&mut` out of the translation's structure entirely; the only
`&mut`-specific code left is the two projections and the type
invariant. -/

/-- The datatype a `&mut T` becomes: `(current, future)` as one value.
    A Rust path always sanitizes to contain a `.` (Verus prints paths as
    `krate::segments`), so the bare name cannot collide with a user
    datatype. -/
private def mutRefName : String := "MutRef"

/-- The `&mut` pair's declaration, emitted when the module uses one. -/
private def mutRefDatatype : Datatype :=
  { name := mutRefName, typParams := ["T"],
    variants := [{ name := mutRefName,
                   fields := [("cur", .typParam "T"), ("fut", .typParam "T")] }] }

/-- `MutRef(cur, fut)`. -/
private def mutRefMk (cur fut : Core.Expression.Expr) : Core.Expression.Expr :=
  callFn (ctorName mutRefName mutRefName) [cur, fut]

/-- `*e` — the value the reference holds at this point. -/
private def mutRefCur (e : Core.Expression.Expr) : Core.Expression.Expr :=
  callFn (selectorRef mutRefName mutRefName "cur") [e]

/-- `*final(e)` — the prophesied value at the end of the borrow. -/
private def mutRefFut (e : Core.Expression.Expr) : Core.Expression.Expr :=
  callFn (selectorRef mutRefName mutRefName "fut") [e]

/-! ## Extensional equality

Verus's `=~=` (and `=~~=`, its deep variant) is equivalent to `==`,
but rather than inlining it as `==`, Verus uses uninterpreted functions
for triggering purposes, and all the relevant properties of `=~=`/`=~~=`
are provided by axioms. So for our purposes, we can just treat them
like any other uninterpreted functions. -/

/-- The reserved name for `=~=` at a given depth. `verus_`-prefixed like
    the ambient bitwise operators, so it cannot collide with a Rust path
    (which always sanitizes to contain a `.`). -/
private def extEqName (deep : Bool) : String :=
  if deep then "verus_ext_eq_deep" else "verus_ext_eq"

/-- The reserved name for an ambient `Shl`. Sign- and zero-extending
    shifts are *different* integer functions, so they get different
    symbols: sharing one would assert that they agree. -/
private def shlName (signExtend : Bool) : String :=
  if signExtend then "verus_bit_shl_signed" else "verus_bit_shl"

/-- `ext_eq(l, r)` at the requested depth. -/
private def extEq (deep : Bool) (l r : Core.Expression.Expr) : Core.Expression.Expr :=
  callFn (extEqName deep) [l, r]

/-! ## Slices are sequences

A `[T]` slice is a mathematical sequence of `T`, which Core has as a
built-in sort (`Sequence`) with a length, an element selection, and a
functional update. That makes every slice operation an ordinary use of
those: `s.len()` is `Sequence.length`, `s[i]` a selection, and `s[i] = v`
a `Sequence.update` — the same functional-update shape a field write has.

Selection uses the *unchecked* `Sequence.select!` rather than
`Sequence.select`, whose precondition would generate a bounds obligation
per use: SST has already materialized the bounds check as an `Assert`
statement (Verus reports it as "index in bounds for this access"), so the
checked variant would double-count it. This is the same discipline as
field reads, which use the unchecked selector for the same reason. -/

/-- Core's built-in sequence sort (`Core.seqTy`, spelled out here so this
    module does not depend on the factory). -/
private def seqTy (elem : LMonoTy) : LMonoTy := .tcons "Sequence" [elem]

/-- `Sequence.length(s)`. -/
private def seqLength (s : Core.Expression.Expr) : Core.Expression.Expr :=
  callFn "Sequence.length" [s]

/-- `Sequence.select!(s, i)` — total, with the bounds obligation coming
    from SST's own `Assert`. -/
private def seqSelect (s i : Core.Expression.Expr) : Core.Expression.Expr :=
  callFn "Sequence.select!" [s, i]

/-- `Sequence.update(s, i, v)`. -/
private def seqUpdate (s i v : Core.Expression.Expr) : Core.Expression.Expr :=
  callFn "Sequence.update" [s, i, v]

/-- vstd's *uninterpreted* slice primitives, given their Core sequence
    meaning. `vstd/slice.rs` declares `spec_slice_len`, `spec_slice_index`
    and `spec_slice_update` with no body and states what they mean in
    broadcast axioms relating them to `slice@`'s `Seq` operations — so
    these three *are* the sequence operations, and interpreting them is
    strictly more informative than leaving them uninterpreted.

    This is what connects specifications to bodies. `s.len()` in a
    `requires` routes through `spec_slice_len`, while the bounds `Assert`
    that SST materializes inside the body uses `Length`; without the shim
    the two are unrelated symbols and no slice access can be shown in
    bounds. Specifications written over `s@` instead reach Core through
    `vstd::seq`, which has no shim yet. -/
private def slicePrim (fn : String) (args : List Core.Expression.Expr) :
    Option Core.Expression.Expr :=
  match fn, args with
  | "vstd::slice::spec_slice_len", [s] => some (seqLength s)
  | "vstd::slice::spec_slice_index", [s, i] => some (seqSelect s i)
  | "vstd::slice::spec_slice_update", [s, i, v] => some (seqUpdate s i v)
  | _, _ => none

/-- Types. Every VIR integer type maps to Core's mathematical `int`, with
    the range re-entering as a condition; decorations and boxing identify
    with their core; a `&mut T` is the pair datatype. (`VirToCore.typ`
    refuses `&mut` outside parameter position, which is the difference
    that makes this a separate function rather than a reuse.) -/
private def typ : Typ → Except Err LMonoTy
  | .bool => .ok (.tcons "bool" [])
  | .int _ => .ok (.tcons "int" [])
  | .decorate _ t | .boxed t => typ t
  | .typParam n => .ok (.ftvar (sanitize n))
  | .datatype path args => do return .tcons (sanitize path) (← args.mapM typ)
  | .slice elem => do return seqTy (← typ elem)
  | .mutRef inner => do return .tcons mutRefName [← typ inner]

/-- Build a Core datatype declaration from a VIR datatype. An
    external_body / opaque datatype (no visible constructors) becomes a
    Core *abstract* type (`TypeDecl.con`) — an uninterpreted sort. This
    is the door for `Vec`/`Seq`: their operations arrive as
    (external_body / spec) functions with contracts, and the type itself
    is left uninterpreted, so no unsound structure is invented. -/
private def datatypeDef (d : Datatype) : Except Err Core.TypeDecl := do
  if d.variants.isEmpty then
    return .con { name := sanitize d.name, params := d.typParams.map sanitize }
  let constrs ← d.variants.mapM fun v => do
    let args ← v.fields.mapM fun (fname, ty) => do
      return ((cid (fieldName v.name fname)), (← typ ty))
    -- testerName must match `testerRef` (the DDM convention
    -- `dt..is<ctor>`); LConstr's default (`is<ctor>`) diverges, which
    -- broke variant tests post-translation (finding #13).
    return ({ name := cid (ctorName d.name v.name), args,
              testerName := testerRef d.name v.name } : Lambda.LConstr Unit)
  if h : constrs.length != 0 then
    .ok (.data [{ name := sanitize d.name,
                  typeArgs := d.typParams.map sanitize,
                  constrs, constrs_ne := h }])
  else
    -- Unreachable: the empty case returned above, and `mapM` preserves
    -- length, so `constrs` is non-empty here. The branch exists only to
    -- discharge `constrs_ne`; a Verus datatype with no variants is the
    -- abstract type above, not an error.
    .error (.internal s!"datatype {d.name}: no constructor built from \
      {d.variants.length} variant(s)")

/-- Does any of these types mention a `&mut`? Gates the declaration. -/
private def usesMutRef : Typ → Bool
  | .mutRef _ => true
  | .datatype _ args => args.attach.any fun ⟨a, _⟩ => usesMutRef a
  | .slice elem => usesMutRef elem
  | .decorate _ t | .boxed t => usesMutRef t
  | _ => false

/-- Signed truncation to `b` bits, matching M0's `IntRange.wrap`: with
    `r := iv mod 2^b` (euclidean, non-negative), the value is `r` below
    the sign boundary and `r - 2^b` above it. -/
private def signedWrap (iv : Core.Expression.Expr) (b : Nat) : Core.Expression.Expr :=
  let m : Int := 2 ^ b
  let r := numBin .Mod iv (.intConst () m)
  .ite () (numBin .Lt r (.intConst () (2 ^ (b - 1)))) r
    (numBin .Sub r (.intConst () m))

/-- The type parameters a type mentions. -/
private def typParamsOf : Typ → List String
  | .typParam n => [n]
  | .datatype _ args => args.flatMap typParamsOf
  | .decorate _ t | .boxed t | .mutRef t | .slice t => typParamsOf t
  | _ => []

/-! ## Expressions -/

/-- `let x = v in body` as `(fun x => body) v`, with `x` closed into a de
    Bruijn index — the same locally-nameless move `mkQuant` makes, and the
    reason no substitution is needed: the binder survives into Core rather
    than being eliminated on the SST side.

    The name arrives *unescaped*, as in `mkQuant`: one `vname` has to
    produce both the printed binder label and the free variable
    `closeFvar` looks for. -/
private def mkLet (n : String) (ty : LMonoTy) (v body : Core.Expression.Expr) :
    Core.Expression.Expr :=
  .app () (.abs () (vname n) (some ty) (closeFvar (vid n) 0 body)) v

/-- `∀`/`∃` over binders (no triggers; the fragment drops SST's). Binder
    names arrive *unescaped*, because the same `vname` must produce both
    the printed binder label and the free variable `closeFvar` looks for —
    escaping twice would leave the body's occurrences open. -/
private def mkQuant (qk : Lambda.QuantifierKind) (binders : List (String × LMonoTy))
    (body : Core.Expression.Expr) : Core.Expression.Expr :=
  binders.foldr (fun (n, ty) acc =>
    .quant () qk (vname n) (some ty) (LExpr.noTrigger ())
      (closeFvar (vid n) 0 acc)) body

/-- The type invariant of `t` at an already-translated Core expression: a
    bounded integer is in range, a `&mut` is invariant in both
    projections, and everything else is unconstrained here (a datatype's
    field ranges come from `dtInvariantAxioms` instead). Shared by
    `HasType` and the range preconditions on parameters. -/
private def typInvOf (ab : Nat) : Typ → Core.Expression.Expr →
    Core.Expression.Expr
  -- Matching `t`'s own constructors, with the two decoration wrappers
  -- stripped here, rather than matching `t.core`: the result is the same,
  -- but the recursion is then structural, so this needs no `partial`.
  | .decorate _ inner, e | .boxed inner, e => typInvOf ab inner e
  | .int r, e => (rangeCond ab r e).getD (.true ())
  | .mutRef inner, e =>
    -- Both projections satisfy the referent's invariant: the current
    -- value by Rust's typing, and the prophecy because it *is* the final
    -- value of a well-typed place.
    bin (.bool .And) (typInvOf ab inner (mutRefCur e))
      (typInvOf ab inner (mutRefFut e))
  | _, _ => .true ()

/-- The type invariant of `t` at `e`, expanded *through datatype fields*.

    This is the entry-level counterpart of `typInvOf`: where a value comes
    in from outside — a parameter, or a variable a loop havocs — Rust's
    typing says not only that a bounded integer is in range but that every
    bounded integer *reachable* in the value is. Without it nothing can be
    proved about arithmetic on a struct field, since a field read is only a
    selector application whose result type is Core's unbounded `int`.

    It has to be an assumption at entry rather than a global axiom about
    the datatype sort. A sort-wide axiom (`∀ x : T. 0 <= x.a`) is
    *inconsistent*: Core datatypes are freely generated over `int`, so
    `T_mk(-1)` inhabits the sort, and an inconsistent context proves
    everything. An earlier version of this front-end emitted exactly that
    axiom, and every obligation in a module declaring such a struct passed
    vacuously.

    `fuel` bounds the expansion so that a recursive datatype terminates;
    stopping early only loses facts. -/
private def typInvDeep (ab : Nat) (dts : String → Option Datatype)
    (fuel : Nat) (t : Typ) (e : Core.Expression.Expr) :
    Core.Expression.Expr :=
  let conj := fun (a b : Core.Expression.Expr) =>
    match a, b with
    | .const _ _, x => x                     -- drop a `true` conjunct
    | x, .const _ _ => x
    | a, b => bin (.bool .And) a b
  -- Matching `t` with the decoration wrappers stripped here rather than
  -- matching `t.core`, so the recursion is visibly on `t` (see
  -- `typInvOf`). The measure is lexicographic: a decoration or a `&mut`
  -- shrinks the type at fixed fuel, a datatype field spends fuel.
  match t with
  | .decorate _ inner | .boxed inner => typInvDeep ab dts fuel inner e
  | .int r => (rangeCond ab r e).getD (.true ())
  | .mutRef inner =>
    conj (typInvDeep ab dts fuel inner (mutRefCur e))
      (typInvDeep ab dts fuel inner (mutRefFut e))
  | .datatype path _ =>
    match fuel, dts path with
    | fuel' + 1, some d =>
      d.variants.foldl (fun acc v =>
        let flds := v.fields.foldl (fun facc (fn, ft) =>
          conj facc (typInvDeep ab dts fuel' ft
            (callFn (selectorRef path v.name fn) [e]))) (.true ())
        match flds with
        | .const _ _ => acc
        -- A single-variant datatype needs no guard; otherwise a selector
        -- is only meaningful on its own variant.
        | _ =>
          if d.variants.length == 1 then conj acc flds
          else conj acc
            (.ite () (callFn (testerRef path v.name) [e]) flds (.true ()))) (.true ())
    | _, _ => .true ()
  | _ => .true ()
termination_by (fuel, t)

mutual

/-- Translate an SST expression.
    `ab` is the architecture word width (for `usize`/`isize` clips). -/
private def expr (ab : Nat) (env : TEnv) (cur : VarPos) :
    Exp → Except Err Core.Expression.Expr
  | e@(.mk _ ety x) =>
    match x with
    | .const (.bool b) => .ok (if b then .true () else .false ())
    | .const (.int i) => .ok (.intConst () i)
    | .var v | .varLoc v => .ok (.fvar () (cur v) none)
    -- `old(x)` is the pre-state value, which for a parameter is the
    -- procedure input — the name a contract uses, never the body copy.
    | .varAtPre v => .ok (.fvar () (vid v) none)
    | .loc l => expr ab env cur l
    -- A `static`/`const` item: a nullary Core function symbol.
    | .staticVar p => .ok (callFn (sanitize p) [])
    | .call fn _ args => do
      -- A call in expression position is a spec-function application:
      -- Verus never applies an exec function in spec position, and SST
      -- makes every exec/proof call a statement.
      let args' ← exprs ab env cur args
      match slicePrim fn.path args' with
      | some e => .ok e
      | none => .ok (callFn (sanitize fn.path) args')
    | .ctor dt variant args => do
      -- SST emits constructor arguments in field-declaration order,
      -- which is the order Core's generated constructor expects.
      .ok (callFn (ctorName dt variant)
        (← exprsPairs ab env cur args))
    | .unary op a => unary ab env cur op a
    | .unaryOpr op a => unaryOpr ab env cur op a
    | .binary op l r => do
      let l' ← expr ab env cur l
      let r' ← expr ab env cur r
      match op with
      | .add => .ok (numBin .Add l' r')
      | .sub => .ok (numBin .Sub l' r')
      | .mul => .ok (numBin .Mul l' r')
      | .euclideanDiv => .ok (numBin .Div l' r')
      | .euclideanMod => .ok (numBin .Mod l' r')
      | .le => .ok (numBin .Le l' r')
      | .lt => .ok (numBin .Lt l' r')
      | .ge => .ok (numBin .Ge l' r')
      | .gt => .ok (numBin .Gt l' r')
      | .eq => .ok (.eq () l' r')
      | .ne => .ok (un (.bool .Not) (.eq () l' r'))
      | .xor => .ok (un (.bool .Not) (.eq () l' r'))
      | .and => .ok (bin (.bool .And) l' r')
      | .or => .ok (bin (.bool .Or) l' r')
      | .implies => .ok (bin (.bool .Implies) l' r')
      | .index => .ok (seqSelect l' r')
      | .bitAnd | .bitOr | .bitXor | .shr => do
        -- Ambient bitwise: an uninterpreted per-operator function taking
        -- the operand width — Verus's own ambient treatment (bitwise
        -- facts come from `by(bit_vector)` queries, whose conclusions are
        -- assumed at the site in this same rendering).
        let (w, _) ← bvWidthC l.typ
        let opName := match op with
          | .bitAnd => "bitand" | .bitOr => "bitor" | _ => "bitxor"
        .ok (callFn s!"verus_bit_{opName}" [.intConst () w, l', r'])
      | .shl width signExtend => do
        -- `Shl` carries its own width and extension, so neither is
        -- re-derived from the operand type: the width says where the
        -- shift truncates, and `signExtend` says which of the two
        -- functions above this is.
        let w := width.bits ab
        -- Verus does not derive one from the other either -- it checks
        -- them against the expression's type and calls a mismatch an
        -- internal error (`sst_to_air::check_bitwidth_typ_matches`). Same
        -- here: disagreement means this reader built the node wrongly, so
        -- it is a bug rather than a fragment limit.
        let (tw, tSigned) ← bvWidthC ety
        unless tw == w && tSigned == signExtend do
          .error (.internal s!"Shl shifts within {w} bits with \
            sign-extend {signExtend}, but its result type {repr ety.core} \
            is {tw} bits with signedness {tSigned}")
        .ok (callFn (shlName signExtend) [.intConst () w, l', r'])
    | .binaryOpr (.extEq deep _) l r => do
      -- The compared type is carried by the operands, so the reserved
      -- function stays polymorphic and needs no instantiation here.
      return extEq deep (← expr ab env cur l) (← expr ab env cur r)
    | .ite c t f => do
      return .ite () (← expr ab env cur c) (← expr ab env cur t)
        (← expr ab env cur f)
    | .letBind bs body => do
      -- `let x = v in b` becomes `(fun x => b) v`. `sst::BndX::Let` binds
      -- a list, which nests innermost-first; SST names are unique, so a
      -- later value cannot capture an earlier binder and the nesting order
      -- is immaterial.
      let env' : TEnv := fun v =>
        match bs.lookup v with
        | some bound => some bound.typ
        | none => env v
      mkLets ab env cur bs (← expr ab env' cur body)
    | .quant k bs body => do
      let binders ← bs.mapM fun (n, t) => do return (n, ← typ t)
      let env' : TEnv := fun v =>
        match bs.lookup v with | some t => some t | none => env v
      let body' ← expr ab env' cur body
      let _ := e
      return mkQuant (match k with | .forall' => .all | .exists' => .exist)
        binders body'

/-- Translate an expression list left to right. -/
private def exprs (ab : Nat) (env : TEnv) (cur : VarPos) :
    List Exp → Except Err (List Core.Expression.Expr)
  | [] => pure []
  | e :: es => do
    let n ← expr ab env cur e
    return n :: (← exprs ab env cur es)

/-- `exprs` over a named-field payload (`ctor` fields). Written as an
    explicit recursion because recursing through the pair's `.2` under a
    list combinator leaves a termination goal `attach` does not close. -/
private def exprsPairs (ab : Nat) (env : TEnv) (cur : VarPos) :
    List (String × Exp) → Except Err (List Core.Expression.Expr)
  | [] => pure []
  | (_, e) :: es => do
    let n ← expr ab env cur e
    return n :: (← exprsPairs ab env cur es)

/-- Wrap `body` in `bs`'s binders, the head of `bs` outermost, which is
    the nesting `sst::BndX::Let` means. The binder *values* are translated
    in `env`, not in the extended environment: SST names are unique, so a
    later value cannot capture an earlier binder. -/
private def mkLets (ab : Nat) (env : TEnv) (cur : VarPos) :
    List (String × Exp) → Core.Expression.Expr →
    Except Err Core.Expression.Expr
  | [], body => pure body
  | (n, v) :: rest, body => do
    let inner ← mkLets ab env cur rest body
    return mkLet n (← typ v.typ) (← expr ab env cur v) inner

/-- `ast::UnaryOp` applied to its operand. -/
private def unary (ab : Nat) (env : TEnv) (cur : VarPos) (op : UnOp) (a : Exp) :
    Except Err Core.Expression.Expr := do
  match op with
  | .not => return un (.bool .Not) (← expr ab env cur a)
  | .clip range true =>
    -- A truncating clip is Rust's wrapping cast/arithmetic.
    let iv ← expr ab env cur a
    match range with
    | .int | .nat => return iv
    | .char => return iv
    | .u b => return numBin .Mod iv (.intConst () (2 ^ b))
    | .usize => return numBin .Mod iv (.intConst () (2 ^ ab))
    | .i b => return signedWrap iv b
    | .isize => return signedWrap iv ab
  | .clip _ false =>
    -- A non-truncating clip asserts its operand is already in range, and
    -- SST has already materialized that obligation as an `Assert
    -- (HasType …)` statement — so on values the clip is the identity.
    expr ab env cur a
  | .bitNot w =>
    -- Flip every bit of the two's-complement representation (`-x - 1`),
    -- then clip to `w` bits when a width is given.
    let iv ← expr ab env cur a
    let flipped := numBin .Sub (.intConst () (-1)) iv
    match w with
    | none => return flipped
    | some b => return numBin .Mod flipped (.intConst () (2 ^ b))
  -- The two projections out of the prophecy pair. Both are ordinary
  -- selector applications, so the operand can be any expression of `&mut`
  -- type -- a variable, a field, the result of a call.
  | .mutRefCurrent => return mutRefCur (← expr ab env cur a)
  | .mutRefFuture => return mutRefFut (← expr ab env cur a)
  | .length => return seqLength (← expr ab env cur a)

/-- `ast::UnaryOpr` applied to its operand. -/
private def unaryOpr (ab : Nat) (env : TEnv) (cur : VarPos) (op : UnOpr)
    (a : Exp) : Except Err Core.Expression.Expr := do
  match op with
  | .isVariant dt v => return callFn (testerRef dt v) [← expr ab env cur a]
  | .field dt v f =>
    -- The unchecked (bang) selector: SST's field read is total, with an
    -- unspecified value off-variant (a variant test guards every read
    -- that needs one, and a union read is refused by the reader).
    return callFn (selectorRef dt v f) [← expr ab env cur a]
  | .hasType t => hasTypeCond ab env cur t a
  | .hasResolved t => hasResolvedCond ab env cur t a

/-- `HasType(t)(e)`: the type invariant of `t` at `e` (see `typInvOf`).
    For a bounded integer this *is* Verus's overflow/range obligation, so a
    type whose invariant this encoding does not model is refused rather
    than weakened to `true`: a weakened *assert* would silently stop
    checking an obligation. -/
private def hasTypeCond (ab : Nat) (env : TEnv) (cur : VarPos) (t : Typ)
    (a : Exp) : Except Err Core.Expression.Expr := do
  match t.core with
  | .int _ | .bool | .mutRef _ => return typInvOf ab t (← expr ab env cur a)
  | _ =>
    .error (.unsupported s!"type invariant of {repr t.core}")

/-- `HasResolved(t)(e)`: every mutable reference reachable in `e` has
    resolved. For a `&mut T` that is "the prophecy equals the current
    value" — the statement that fulfills the prophecy when the borrow
    expires. For a type with no mutable references it is trivially
    true. -/
private def hasResolvedCond (ab : Nat) (env : TEnv) (cur : VarPos) (t : Typ)
    (a : Exp) : Except Err Core.Expression.Expr := do
  match t.core with
  | .mutRef _ =>
    let e ← expr ab env cur a
    return .eq () (mutRefFut e) (mutRefCur e)
  | _ =>
    let _ ← expr ab env cur a
    return .true ()

end

/-- The hypotheses and conclusions of an isolated query, read off its
    body: `Assume`s are what the query may take for granted, `Assert`s
    are what it must prove. Any other statement means the query is not a
    pure implication and cannot be moved into its own procedure. -/
private def queryParts : Stm → Except Err (List Exp × List Exp)
  | .mk _ x =>
    match x with
    | .assume e => .ok ([e], [])
    | .assert e => .ok ([], [e])
    | .noop _ => .ok ([], [])
    | .block ss =>
      ss.foldlM (fun (acc : List Exp × List Exp) s => do
        let (r, e) ← queryParts s
        return (acc.1 ++ r, acc.2 ++ e)) ([], [])
    | _ => .error (.unsupported "a query body that is not a pure \
        implication")

/-- The variables a statement writes: assignment targets and call
    destinations. A write through `*p` names `p` (its running current is
    what changes). -/
private def assignedInStm : Stm → List String
  | .mk _ x =>
    match x with
    | .assign lhs _ => [lhs.place.root]
    | .call _ _ _ dest =>
      match dest with
      | some d => [d.place.root]
      | none => []
    | .ret _ _ => []
    | .block ss => ss.attach.flatMap fun ⟨s, _⟩ => assignedInStm s
    | .ite _ t e =>
      assignedInStm t ++ (e.attach.map fun ⟨s, _⟩ => assignedInStm s).getD []
    | .deadEnd b => assignedInStm b
    | .assertQuery _ _ b => assignedInStm b
    | .loop pre _ b _ _ _ =>
      (pre.attach.flatMap fun ⟨s, _⟩ => assignedInStm s) ++ assignedInStm b
    | _ => []

/-! ## Statements -/

/-- What the statement translation needs beyond the expression
    translation. -/
private structure Ctx where
  /-- Architecture word width for `usize`/`isize`. -/
  ab : Nat
  env : TEnv
  /-- The crate's datatype declarations, by name: a write to a field
      rebuilds the enclosing constructor, so it needs the variant's full
      field list. -/
  dts : String → Option Datatype
  /-- How a variable renders in this body: `runId` for a mutable
      parameter, the identity otherwise (see `VarPos`). -/
  cur : VarPos
  /-- The Core output holding the return value (`none` for a unit
      return). -/
  ret : Option Core.CoreIdent
  /-- The callee-facing postconditions, already translated at body
      position: asserted at an *early* `Return`, whose path SST cuts with
      a following `assume false` (so Core's exit check cannot see it). -/
  ensAsserts : List (Core.Expression.Expr × VirSpan)
  /-- Is this name an exec/proof function (a Core procedure)? -/
  isProc : String → Bool

/-! ## L-values

A write to an l-value *path* (`o.b.c = 7`, `(*o).a = 3`) is a functional
update of the variable at the path's root: rebuild each enclosing
constructor with one argument replaced, innermost first. That is how
`sst_to_air.rs` lowers it too, and it is the only option here — Core
generates constructors, testers and selectors from a datatype declaration,
but no field updater. -/

/-- The r-value of an l-value path. `Ctx.cur` renders the root, so inside a
    body a mutable parameter reads its running copy. -/
private def placeRead (c : Ctx) :
    Place → Except Err Core.Expression.Expr
  | .local v => .ok (.fvar () (c.cur v) none)
  | .deref base => do return mutRefCur (← placeRead c base)
  | .field dt variant fld base => do
    return callFn (selectorRef dt variant fld) [← placeRead c base]
  | .index base idx => do
    return seqSelect (← placeRead c base) (← expr c.ab c.env c.cur idx)

/-- The write `place := val`, as the variable at the root of the path and
    the value that variable takes.

    Below the root, each step rebuilds its container with one component
    replaced: a `field` step rebuilds the variant's constructor, and a
    `deref` step rebuilds the `&mut` pair with a new current value and the
    prophecy untouched — the prophecy is fixed for the life of the borrow,
    and preserving it is what makes the `ensures` about `*final(p)`
    provable. The variant a `field` step rebuilds is the one the
    `FieldOpr` named, which is faithful exactly when the value really is of
    that variant: Rust's typing guarantees it for a struct field, and for
    an enum accessor Verus attaches a variant check whose
    soundness-relevant `Union` form the reader refuses. -/
private def placeWrite (c : Ctx) :
    Place → Core.Expression.Expr →
    Except Err (Core.CoreIdent × Core.Expression.Expr)
  | .local v, val => .ok (c.cur v, val)
  | .deref base, val => do
    let baseE ← placeRead c base
    placeWrite c base (mutRefMk val (mutRefFut baseE))
  | .field dt variant fld base, val => do
    let some d := c.dts dt
      | .error (.unsupported s!"write to field {fld} of datatype {dt}, \
          which this log does not declare")
    let some vdef := d.variants.find? (·.name == variant)
      | .error (.unsupported s!"write to field {fld} of datatype {dt}, \
          which declares no variant {variant}; an abstract datatype has no \
          fields to rebuild")
    unless vdef.fields.any (·.1 == fld) do
      -- Verus type-checked this write, so the field exists in the source;
      -- if it is missing here, the ingested datatype is wrong.
      .error (.internal s!"variant {variant} of {dt} has no field {fld}")
    let baseE ← placeRead c base
    let args := vdef.fields.map fun (fn, _) =>
      if fn == fld then val
      else callFn (selectorRef dt variant fn) [baseE]
    placeWrite c base (callFn (ctorName dt variant) args)
  | .index base idx, val => do
    -- A slice element write is a functional update of the sequence, in the
    -- same shape as a field write rebuilding its constructor.
    let baseE ← placeRead c base
    placeWrite c base (seqUpdate baseE (← expr c.ab c.env c.cur idx) val)

mutual

/-- Translate an SST statement to Core statements. -/
private def stm (c : Ctx) : Stm → Except Err (List Core.Statement)
  | .mk sp x =>
    let md := mdOf sp
    let ex := expr c.ab c.env c.cur
    match x with
    | .block ss => stms c ss
    | .noop _ => .ok []
    | .assert e => do return [Core.Statement.assert "assert" (← ex e) md]
    | .assume e => do return [Core.Statement.assume "assume" (← ex e) md]
    | .assign lhs rhs => assign c md lhs rhs
    | .ite cond thn els => do
      let t ← stm c thn
      let f ← match els with
        | some s => stm c s
        | none => pure []
      return [.ite (.det (← ex cond)) t f md]
    | .deadEnd b => do
      -- The body is checked but its effects must not escape. A
      -- nondeterministic branch whose taken side ends in `assume false`
      -- checks the body on one path and contributes nothing on the join.
      let b' ← stm c b
      return [.ite .nondet (b' ++ [Core.Statement.assume "dead_end"
        (.false ()) md]) [] md]
    | .ret retExp insideBody => do
      let setRet : List Core.Statement ← match c.ret, retExp with
        | some r, some v => pure [Core.Statement.set r (← ex v) md]
        | _, _ => pure []
      let checks := if !insideBody then [] else
        c.ensAsserts.mapIdx fun i (e, esp) =>
          Core.Statement.assert s!"ensures_{i}" e (mdOf esp)
      return setRet ++ checks
    | .call fn typArgs args dest => do
      unless c.isProc fn do
        -- SST only makes exec/proof calls statements, and an undeclared
        -- callee is stubbed as a procedure, so this cannot be reached.
        .error (.internal s!"call to {fn}, which is not an exec/proof \
          procedure")
      let inArgs ← args.mapM fun a => do
        return Core.CallArg.inArg (← ex a)
      -- Core's `outArg` binds a variable, not a path, so a call whose
      -- destination is one (`x.f = g()`) binds a temporary and does the
      -- functional update afterwards. The temporary is named by the call
      -- site's span, which is unique per site.
      let (pre, outArgs, post) ←
        (match dest with
         | none => pure ([], [], [])
         | some d =>
           match d.place with
           | .local v => pure ([], [Core.CallArg.outArg (c.cur v)], [])
           | p => do
             let tmp := vid s!"dest%{sp.span.hash}"
             let (root, whole) ← placeWrite c p (.fvar () tmp none)
             pure ([Core.Statement.init tmp (.forAll [] (← typ d.typ))
                      .nondet md],
                   [Core.CallArg.outArg tmp],
                   [Core.Statement.set root whole md]) :
          Except Err (List Core.Statement ×
                         List (Core.CallArg Core.Expression) ×
                         List Core.Statement))
      return pre ++ [Core.Statement.call (monoCallName fn typArgs)
        (inArgs ++ outArgs) md] ++ post
    | .loop preStms cond body invs decrease typInvVars => do
      let pre ← stms c preStms
      let guard : Imperative.ExprOrNondet Core.Expression ← match cond with
        | some g => (Imperative.ExprOrNondet.det ·) <$> ex g
        | none =>
          -- A "complex" loop (SST's `cond = None`). The reader refuses
          -- `break`/`continue`, so a loop that got this far has no
          -- non-local exit and a nondeterministic guard is a sound
          -- over-approximation of its termination test.
          pure Imperative.ExprOrNondet.nondet
      let measure ← match decrease with
        | [] => pure none
        | [d] => (some ·) <$> ex d
        | _ =>
          .error (.unsupported "a loop with multiple decreases \
            measures")
      -- Only an invariant that holds *at entry* is a Core loop
      -- invariant. `ensures`-kind entries (`at_entry := false`) are not,
      -- and assuming one on entry would be unsound; dropping them only
      -- weakens what the code after the loop may assume.
      let entryInvs := invs.filter (·.atEntry)
      let invExprs ← entryInvs.mapM (fun i => ex i.inv)
      -- Core's loop elimination havocs the variables the body writes,
      -- which drops their Rust type invariant — the very fact an overflow
      -- check inside the body needs. Restate the range of each bounded
      -- written variable as an invariant: it holds on entry and is
      -- maintained (it is Rust's typing), so it is checked, not assumed.
      -- `typ_inv_vars` is Verus's own record of the same set, but it is
      -- populated only for an isolated loop query, so the written set is
      -- the reliable source and the two are merged.
      let written := (assignedInStm body ++ typInvVars.map (·.1)).eraseDups
      let ranges := written.filterMap fun v =>
        match c.env v with
        | none => none
        | some t =>
          match typInvDeep c.ab c.dts 4 t (.fvar () (c.cur v) none) with
          | .const _ _ => none      -- `true`: nothing to restate
          | cnd => some cnd
      let invariants :=
        (invExprs.mapIdx fun i e => (s!"loop_inv_{i}", e)) ++
        (ranges.mapIdx fun i e => (s!"loop_range_{i}", e))
      let body' ← stm c body
      return pre ++ [.loop guard measure invariants body' md]
    | .assertQuery _ _ _ =>
      -- Contributes nothing to this path: the obligation is discharged by
      -- its own contract-only procedure, emitted by the crate-level scan
      -- (`queryProcOf`), and the query's conclusion reaches the
      -- surrounding proof through the `Assume` SST already materializes
      -- beside this statement. Verus does exactly the same -- its AIR
      -- generation pushes a separate solver query and returns no ambient
      -- statements here.
      .ok []

/-- Translate a statement list (mutual with `stm` for structural
    termination). -/
private def stms (c : Ctx) : List Stm → Except Err (List Core.Statement)
  | [] => pure []
  | s :: ss => do
    let cs ← stm c s
    return cs ++ (← stms c ss)

/-- `StmX::Assign`. A `&mut`-typed assignment moves both projections. -/
private def assign (c : Ctx) (md : Imperative.MetaData Core.Expression)
    (lhs : Dest) (rhs : Exp) : Except Err (List Core.Statement) := do
  let val ← expr c.ab c.env c.cur rhs
  let (root, whole) ← placeWrite c lhs.place val
  return [Core.Statement.set root whole md]

end

/-! ## Collectors

Crate-level scans over the SST fragment: which functions are called
(with which type arguments), which queries occur, and whether ambient
bitwise operators are used. -/

mutual

/-- Spec-function applications with their type arguments. -/
private def callsInExp : Exp → List (String × List Typ × List Typ × Typ)
  | .mk _ ty x =>
    match x with
    | .call fn tys args =>
      (fn.path, tys, args.map (·.typ), ty) ::
        (args.attach.flatMap fun ⟨a, _⟩ => callsInExp a)
    | .ctor _ _ args => callsInExpPairs args
    | .unary _ e | .unaryOpr _ e | .loc e => callsInExp e
    | .binary _ l r | .binaryOpr _ l r => callsInExp l ++ callsInExp r
    | .ite a b c => callsInExp a ++ callsInExp b ++ callsInExp c
    | .letBind bs b => callsInExpPairs bs ++ callsInExp b
    | .quant _ _ b => callsInExp b
    | _ => []

/-- `callsInExp` over a named-field payload (`ctor` fields, `let`
    binders). Written as an explicit recursion because recursing through
    the pair's `.2` under a list combinator leaves a termination goal that
    `attach` does not close. -/
private def callsInExpPairs :
    List (String × Exp) → List (String × List Typ × List Typ × Typ)
  | [] => []
  | (_, e) :: rest => callsInExp e ++ callsInExpPairs rest

/-- Exec/proof calls (`StmX::Call`) with their type arguments, argument
    types and result type (`none` for a unit-returning call). -/
private def callsInStm : Stm → List (String × List Typ × List Typ × Option Typ)
  | .mk _ x =>
    match x with
    | .call fn tys args dest =>
      [(fn, tys, args.map (·.typ), dest.map (·.typ))]
    | .block ss => ss.attach.flatMap fun ⟨s, _⟩ => callsInStm s
    | .ite _ t e =>
      callsInStm t ++ (e.attach.map fun ⟨s, _⟩ => callsInStm s).getD []
    | .deadEnd b => callsInStm b
    | .assertQuery _ _ b => callsInStm b
    | .loop pre _ b _ _ _ =>
      (pre.attach.flatMap fun ⟨s, _⟩ => callsInStm s) ++ callsInStm b
    | _ => []

/-- Spec-function applications anywhere inside a statement. -/
private def specCallsInStm : Stm → List (String × List Typ × List Typ × Typ)
  | .mk _ x =>
    match x with
    | .assert e | .assume e => callsInExp e
    | .assign _ r => callsInExp r
    | .ret r _ => (r.attach.map fun ⟨e, _⟩ => callsInExp e).getD []
    | .call _ _ args _ => args.attach.flatMap fun ⟨a, _⟩ => callsInExp a
    | .block ss => ss.attach.flatMap fun ⟨s, _⟩ => specCallsInStm s
    | .ite c t e =>
      callsInExp c ++ specCallsInStm t ++
        (e.attach.map fun ⟨s, _⟩ => specCallsInStm s).getD []
    | .deadEnd b => specCallsInStm b
    | .assertQuery _ _ b => specCallsInStm b
    | .loop pre cnd b invs decs _ =>
      (pre.attach.flatMap fun ⟨s, _⟩ => specCallsInStm s) ++
      (cnd.attach.map fun ⟨e, _⟩ => callsInExp e).getD [] ++
      specCallsInStm b ++
      (invs.attach.flatMap fun ⟨i, _⟩ => callsInExp i.inv) ++
      (decs.attach.flatMap fun ⟨e, _⟩ => callsInExp e)
    | .noop _ => []

/-- Isolated queries inside a statement (bitvector flag, hypotheses,
    conclusions). -/
private def queriesInStm : Stm → List (Bool × List Exp × List Exp)
  | .mk _ x =>
    match x with
    | .assertQuery m _ b =>
      match queryParts b with
      | .ok (r, e) => [(m == .bitVector, r, e)]
      | .error _ => []
    | .block ss => ss.attach.flatMap fun ⟨s, _⟩ => queriesInStm s
    | .ite _ t e =>
      queriesInStm t ++ (e.attach.map fun ⟨s, _⟩ => queriesInStm s).getD []
    | .deadEnd b => queriesInStm b
    | .loop pre _ b _ _ _ =>
      (pre.attach.flatMap fun ⟨s, _⟩ => queriesInStm s) ++ queriesInStm b
    | _ => []

/-- Does an expression use an ambient bitwise operator? -/
private def usesBitsExp : Exp → Bool
  | .mk _ _ x =>
    match x with
    | .binary op l r =>
      (match op with
       | .bitAnd | .bitOr | .bitXor | .shl _ _ | .shr => true
       | _ => false) || usesBitsExp l || usesBitsExp r
    | .unary (.bitNot _) _ => true
    | .binaryOpr _ l r => usesBitsExp l || usesBitsExp r
    | .unary _ e | .unaryOpr _ e | .loc e => usesBitsExp e
    | .ite a b c => usesBitsExp a || usesBitsExp b || usesBitsExp c
    | .call _ _ args => args.attach.any fun ⟨a, _⟩ => usesBitsExp a
    | .ctor _ _ args => usesBitsExpPairs args
    | .letBind bs b => usesBitsExpPairs bs || usesBitsExp b
    | .quant _ _ b => usesBitsExp b
    | _ => false

/-- `usesBitsExp` over a named-field payload (see `callsInExpPairs`). -/
private def usesBitsExpPairs : List (String × Exp) → Bool
  | [] => false
  | (_, e) :: rest => usesBitsExp e || usesBitsExpPairs rest

/-- Which extensional-equality depths an expression uses. -/
private def extEqsInExp : Exp → List Bool
  | .mk _ _ x =>
    match x with
    | .binaryOpr (.extEq deep _) l r =>
      deep :: (extEqsInExp l ++ extEqsInExp r)
    | .binary _ l r => extEqsInExp l ++ extEqsInExp r
    | .unary _ e | .unaryOpr _ e | .loc e => extEqsInExp e
    | .ite a b c => extEqsInExp a ++ extEqsInExp b ++ extEqsInExp c
    | .call _ _ args => args.attach.flatMap fun ⟨a, _⟩ => extEqsInExp a
    | .ctor _ _ args => extEqsInExpPairs args
    | .letBind bs b => extEqsInExpPairs bs ++ extEqsInExp b
    | .quant _ _ b => extEqsInExp b
    | _ => []

/-- `extEqsInExp` over a named-field payload (see `callsInExpPairs`). -/
private def extEqsInExpPairs : List (String × Exp) → List Bool
  | [] => []
  | (_, e) :: rest => extEqsInExp e ++ extEqsInExpPairs rest

/-- Does a statement use an ambient bitwise operator? -/
private def usesBitsStm : Stm → Bool
  | .mk _ x =>
    match x with
    | .assert e | .assume e => usesBitsExp e
    | .assign _ r => usesBitsExp r
    | .ret r _ => (r.attach.map fun ⟨e, _⟩ => usesBitsExp e).getD false
    | .call _ _ args _ => args.attach.any fun ⟨a, _⟩ => usesBitsExp a
    | .block ss => ss.attach.any fun ⟨s, _⟩ => usesBitsStm s
    | .ite c t e =>
      usesBitsExp c || usesBitsStm t ||
        (e.attach.map fun ⟨s, _⟩ => usesBitsStm s).getD false
    | .deadEnd b => usesBitsStm b
    | .assertQuery _ _ b => usesBitsStm b
    | .loop pre cnd b invs decs _ =>
      (pre.attach.any fun ⟨s, _⟩ => usesBitsStm s) ||
      (cnd.attach.map fun ⟨e, _⟩ => usesBitsExp e).getD false ||
      usesBitsStm b ||
      (invs.attach.any fun ⟨i, _⟩ => usesBitsExp i.inv) ||
      (decs.attach.any fun ⟨e, _⟩ => usesBitsExp e)
    | .noop _ => false

end

/-- Which extensional-equality depths a statement uses. -/
private def extEqsInStm : Stm → List Bool
  | .mk _ x =>
    match x with
    | .assert e | .assume e => extEqsInExp e
    | .assign _ r => extEqsInExp r
    | .ret r _ => (r.map extEqsInExp).getD []
    | .call _ _ args _ => args.flatMap extEqsInExp
    | .block ss => ss.attach.flatMap fun ⟨s, _⟩ => extEqsInStm s
    | .ite c t e =>
      extEqsInExp c ++ extEqsInStm t ++
        (e.attach.map fun ⟨s, _⟩ => extEqsInStm s).getD []
    | .deadEnd b => extEqsInStm b
    | .assertQuery _ _ b => extEqsInStm b
    | .loop pre cnd b invs decs _ =>
      pre.flatMap extEqsInStm ++ (cnd.map extEqsInExp).getD [] ++
      extEqsInStm b ++ invs.flatMap (fun i => extEqsInExp i.inv) ++
      decs.flatMap extEqsInExp
    | .noop _ => []

/-- Every expression a function states or runs (contracts, spec body,
    broadcast conclusion). -/
private def exprsOf (f : Function) : List Exp :=
  f.decl.reqs ++ f.decl.enss ++ (f.specBody.map ([·])).getD [] ++
  (f.broadcastAxiom.map (fun b => [b.2])).getD [] ++
  (f.check.map (fun c => c.reqs ++ c.postCondition.ensExps)).getD []

/-- Every function a function references: the spec functions its
    contracts and definition apply, and the exec/proof procedures its body
    calls. Used for reachability pruning under `--only`. -/
def refsOf (f : Function) : List String :=
  ((exprsOf f).flatMap callsInExp |>.map (·.1)) ++
  (f.check.map (fun c =>
    (specCallsInStm c.body |>.map (·.1)) ++ (callsInStm c.body |>.map (·.1))
  )).getD []
    |>.eraseDups

/-- Every spec-function application the crate makes. -/
private def allSpecCalls (k : Krate) : List (String × List Typ × List Typ × Typ) :=
  k.functions.flatMap fun f =>
    (exprsOf f).flatMap callsInExp ++
      (f.check.map (fun c => specCallsInStm c.body)).getD []

/-- Every exec/proof call the crate makes. -/
private def allProcCalls (k : Krate) :
    List (String × List Typ × List Typ × Option Typ) :=
  k.functions.flatMap fun f =>
    (f.check.map (fun c => callsInStm c.body)).getD []

/-! ## Declarations -/

/-- The type environment of a function: parameters, return, locals. -/
private def envOf (f : Function) : TEnv :=
  let entries :=
    f.pars.map (fun p => (p.name, p.typ)) ++ [(f.ret.name, f.ret.typ)] ++
    (f.check.map (fun c => c.localDecls.map (fun d => (d.ident, d.typ)))).getD []
  fun v => entries.lookup v

/-- Range preconditions from each parameter's type invariant, so that the
    body may rely on Rust's typing. For a `&mut` that covers both
    projections: the current value trivially, and the prophecy because it
    *is* the final value of a well-typed place. A caller can discharge
    either — SST materializes an `assume has_type(&mut T)(tmp)` before
    every `&mut` argument. -/
private def rangePres (ab : Nat) (dts : String → Option Datatype) (f : Function) :
    List (Core.CoreLabel × Core.Procedure.Check) :=
  f.pars.filterMap fun p =>
    match typInvDeep ab dts 4 p.typ (.fvar () (vid p.name) none) with
    | .const _ _ => none            -- `true`: nothing worth requiring
    | cnd => some (s!"{sanitize f.name}_range_{vname p.name}",
        ({ expr := cnd } : Core.Procedure.Check))

/-- The free range postcondition of a bounded return: in range by Rust's
    typing, which is the type invariant Verus provides at call sites. -/
private def rangePosts (ab : Nat) (f : Function) :
    List (Core.CoreLabel × Core.Procedure.Check) :=
  match f.ret.typ.core with
  | .int r =>
    match rangeCond ab r (.fvar () (vid f.ret.name) none) with
    | some cnd => [(s!"{sanitize f.name}_ret_range",
        ({ expr := cnd, attr := .Free } : Core.Procedure.Check))]
    | none => []
  | _ => []

/-- Declarations a body needs: one Core local per SST local, and one more
    per *mutable* parameter, because Core inputs are immutable (`runId`).
    Immutable parameters and the return variable are already the
    procedure's inputs and output. -/
private def localDecls (f : Function) (c : FuncCheck) :
    Except Err (List Core.Statement) := do
  let mut out : List Core.Statement := []
  for d in c.localDecls do
    match d.kind with
    | .ret => pure ()
    | .param mutable =>
      if mutable then
        out := out ++
          [Core.Statement.init (runId d.ident) (.forAll [] (← typ d.typ))
            (.det (.fvar () (vid d.ident) none)) ∅]
    | .other _ =>
      if d.ident == f.ret.name then pure () else
      out := out ++
        [Core.Statement.init (vid d.ident) (.forAll [] (← typ d.typ)) .nondet ∅]
  return out

/-- The parameters SST declares `mutable`, which are the ones the body
    reads and writes through a local copy. -/
private def mutParams (f : Function) : List String :=
  (f.check.map fun c => c.localDecls.filterMap fun d =>
    match d.kind with
    | .param true => some d.ident
    | _ => none).getD []

/-- Translate an exec/proof function to a Core procedure.

    Parameters map one-to-one onto inputs, `&mut` included: SST hands a
    reference over as a single prophecy-pair value, and its caller has
    already linked the current component to the borrowed variable and
    assigned the future component back to it — so a contract relating the
    two components of one input is exactly what the caller needs, and no
    extra output is involved. A parameter SST declares `mutable` gets a
    body-local copy (`runId`) because Core inputs are immutable; the
    contract keeps naming the input, which is the pre-state value. -/
def procedureOf (ab : Nat) (dts : String → Option Datatype)
    (isProc : String → Bool) (f : Function) :
    Except Err Core.Procedure := do
  let inputs ← f.pars.mapM fun p => do return (vid p.name, ← typ p.typ)
  let outputs : List (Core.CoreIdent × LMonoTy) ←
    if isUnitRet f.ret.typ then pure []
    else pure [(vid f.ret.name, ← typ f.ret.typ)]
  -- Contracts are stated over the pre-state parameters, i.e. the inputs,
  -- so they render every variable as itself.
  let env := envOf f
  let preExprs ← f.decl.reqs.mapM (expr ab env vid)
  let postExprs ← f.decl.enss.mapM (expr ab env vid)
  -- A function with no body to check (`external_body`, or a trusted
  -- declaration from elsewhere) is trusted: its postconditions are free.
  let ensAttr : Core.Procedure.CheckAttr :=
    if f.check.isNone then .Free else .Default
  let nm := sanitize f.name
  let preconditions := rangePres ab dts f ++
    (preExprs.zip f.decl.reqs).mapIdx fun i q =>
      (s!"{nm}_requires_{i}", ({ expr := q.1, md := mdOf q.2.span } :
        Core.Procedure.Check))
  let postconditions := rangePosts ab f ++
    (postExprs.zip f.decl.enss).mapIdx fun i q =>
      (s!"{nm}_ensures_{i}",
        ({ expr := q.1, attr := ensAttr, md := mdOf q.2.span } :
          Core.Procedure.Check))
  let body : List Core.Statement ← match f.check with
    | none => pure []
    | some chk =>
      let muts := mutParams f
      let cur : VarPos := fun v => if muts.contains v then runId v else vid v
      let ensAsserts ← chk.postCondition.ensExps.mapM fun e => do
        return (← expr ab env cur e, e.span)
      let ctx : Ctx :=
        { ab, env, dts, cur, isProc, ensAsserts,
          ret := if isUnitRet f.ret.typ then none else some (vid f.ret.name) }
      pure ((← localDecls f chk) ++ (← stm ctx chk.body))
  return { header := { name := cid f.name, typeArgs := [], inputs, outputs },
           spec := { preconditions, postconditions },
           body := .structured body }

/-- Translate a spec function to a Core (pure) function: uninterpreted
    when it has no definition (`uninterp spec fn`), definitional
    otherwise. Spec functions are the ones applied inside contracts, so
    they must be Core function symbols rather than procedures. -/
private def funcOf (ab : Nat) (f : Function) : Except Err Core.Function := do
  let inputs ← f.pars.mapM fun p => do return (vid p.name, ← typ p.typ)
  let output ← typ f.ret.typ
  let body ← match f.specBody with
    | none => pure none
    | some b => pure (some (← expr ab (envOf f) vid b))
  return { name := cid f.name, typeArgs := f.typParams.map sanitize,
           isConstr := false, inputs, output, body }

/-- A spec function becomes a Core `func`; an exec/proof function becomes
    a procedure. -/
private def declOf (ab : Nat) (dts : String → Option Datatype)
    (isProc : String → Bool) (f : Function) : Except Err Core.Decl := do
  if f.mode == .spec then
    return Core.Decl.func (← funcOf ab f) (mdOf f.span)
  else
    return Core.Decl.proc (← procedureOf ab dts isProc f) (mdOf f.span)

/-! ## Undeclared callees

An SST log covers the module Verus was verifying, so calls into other
modules and into `vstd` have no declaration in it. Every SST expression
carries its type, so the signature is recoverable from the call site: a
spec application becomes an *uninterpreted* Core function and an
exec/proof call a *contract-free* Core procedure. Neither invents an
assumption — the result is unconstrained — so the effect is imprecision,
never a wrong verdict. -/

/-- Uninterpreted Core functions for the spec applications the crate
    makes but does not declare. The first observed signature wins; a
    later, differently-typed occurrence of the same name is reported. -/
private def stubFuncs (k : Krate) (declared : String → Bool) :
    Except Err (List Core.Decl × List String) := do
  let mut out : List Core.Decl := []
  let mut seen : List String := []
  let mut notes : List String := []
  for (fn, _, argTys, resTy) in allSpecCalls k do
    if declared fn || seen.contains fn then continue
    seen := seen ++ [fn]
    match (do
      let inputs ← argTys.zipIdx.mapM fun (t, i) => do
        return (cid s!"a{i}", ← typ t)
      let output ← typ resTy
      let tvs := (argTys ++ [resTy]).flatMap typParamsOf |>.eraseDups
      return Core.Decl.func
        { name := cid fn, typeArgs := tvs.map sanitize,
          isConstr := false, inputs, output, body := none } ∅ :
        Except Err Core.Decl) with
    | .ok d => out := out ++ [d]
    | .error e => notes := notes ++ [s!"{fn}: {e}"]
  return (out, notes)

/-- Contract-free Core procedures for the exec/proof calls the crate
    makes but does not declare. -/
private def stubProcs (k : Krate) (declared : String → Bool) :
    Except Err (List Core.Decl × List String) := do
  let mut out : List Core.Decl := []
  let mut seen : List String := []
  let mut notes : List String := []
  for (fn, tys, argTys, resTy) in allProcCalls k do
    let name := monoCallName fn tys
    if declared fn || seen.contains name then continue
    seen := seen ++ [name]
    match (do
      let inputs ← argTys.zipIdx.mapM fun (t, i) => do
        return (cid s!"a{i}", ← typ t)
      -- The call site binds its destination as an `outArg`, so the stub
      -- must declare the matching output; its type is the destination's
      -- annotation (`Dest.typ`).
      let outputs : List (Core.CoreIdent × LMonoTy) ← match resTy with
        | none => pure []
        | some t => pure [(cid "res", ← typ t)]
      return Core.Decl.proc
        { header := { name := cid name, typeArgs := [], inputs, outputs },
          spec := { preconditions := [], postconditions := [] },
          body := .structured [] } ∅ :
        Except Err Core.Decl) with
    | .ok d => out := out ++ [d]
    | .error e => notes := notes ++ [s!"{fn}: {e}"]
  return (out, notes)

/-! ## Ordering, axioms and queries -/

/-- Order spec functions so that a definition precedes its users (Core
    resolves references in declaration order). -/
private def topoOrder (fns : List Function) : List Function := Id.run do
  let names := fns.map (·.name)
  let deps := fun (f : Function) =>
    (exprsOf f).flatMap callsInExp |>.map (·.1) |>.filter (names.contains ·)
      |>.filter (· != f.name)
  let mut out : List Function := []
  let mut emitted : List String := []
  let mut remaining := fns
  for _ in [0:fns.length] do
    if remaining.isEmpty then break
    let (ready, rest) := remaining.partition fun f =>
      (deps f).all (emitted.contains ·)
    if ready.isEmpty then break
    out := out ++ ready
    emitted := emitted ++ ready.map (·.name)
    remaining := rest
  return out ++ remaining

/-- The ground type instantiations of a polymorphic broadcast lemma,
    taken from call sites (anywhere in the crate) of the functions its
    conclusion mentions. Core axioms are monomorphic; a lemma with no
    ground instance contributes nothing, which is sound. -/
private def axiomInstances (k : Krate) (f : Function) (body : Exp) :
    List (List (String × Typ)) := Id.run do
  let pats := (callsInExp body).filterMap fun (fn, tys, _, _) =>
    let names := tys.filterMap fun t =>
      match t with | .typParam n => some n | _ => none
    if names.length == tys.length && tys.length > 0 then some (fn, names)
    else none
  let grounds := (allSpecCalls k).filter fun (_, tys, _, _) =>
    !tys.isEmpty && tys.all typGround
  let mut out : List (List (String × Typ)) := []
  for (fn, names) in pats do
    for (gfn, gtys, _, _) in grounds do
      if fn == gfn && gtys.length == names.length then
        let θ := names.zip gtys
        if f.typParams.all (fun n => (θ.lookup n).isSome) && !out.contains θ then
          out := out ++ [θ]
  return out

/-- Core axioms for a `broadcast proof fn`, whose conclusion Verus
    assumes globally: one universally quantified axiom per ground type
    instantiation (or one outright when the lemma is monomorphic). -/
private def axiomsOf (ab : Nat) (k : Krate) (f : Function) :
    Except Err (List Core.Decl) := do
  let some (bps, body) := f.broadcastAxiom | return []
  let env : TEnv := fun v => (bps.map (fun p => (p.name, p.typ))).lookup v
  let bodyE ← expr ab env vid body
  let insts :=
    if f.typParams.isEmpty then [([] : List (String × Typ))]
    else axiomInstances k f body
  insts.zipIdx.mapM fun (θ, i) => do
    let binders ← bps.mapM fun p => do
      return (p.name, ← typ (substTyp θ p.typ))
    return Core.Decl.ax { name := s!"{sanitize f.name}%{i}",
                          e := mkQuant .all binders bodyE } ∅

/-- Definitional axioms for a *polymorphic* spec function with a body:
    SMT has no polymorphic `define-fun`, so the function is emitted
    uninterpreted and its definition becomes one universally quantified
    axiom per ground instantiation observed at a call site. -/
private def defAxiomsOf (ab : Nat) (k : Krate) (f : Function) :
    Except Err (List Core.Decl) := do
  let some b := f.specBody | return []
  let env := envOf f
  let bodyE ← expr ab env vid b
  let appF := callFn (sanitize f.name)
    (f.pars.map fun p => .fvar () (vid p.name) none)
  let insts := (allSpecCalls k).filter
      (fun (fn, tys, _, _) => fn == f.name &&
        tys.length == f.typParams.length && tys.all typGround)
    |>.map (·.2.1) |>.eraseDups
  insts.zipIdx.mapM fun (tys, i) => do
    let θ := f.typParams.zip tys
    let binders ← f.pars.mapM fun p => do
      return (p.name, ← typ (substTyp θ p.typ))
    return Core.Decl.ax
      { name := s!"{sanitize f.name}%def%{i}",
        e := mkQuant .all binders (.eq () appF bodyE) } ∅

mutual

/-- Every variable occurrence in the query fragment, in the order the
    traversal meets them, with the type its occurrence is annotated
    with. `freeVarsQ` is the deduplicated view. -/
private def varOccursQ : Exp → List (String × Typ)
  | .mk _ ty x =>
    match x with
    | .var v | .varLoc v | .varAtPre v => [(v, ty)]
    | .unary _ e | .unaryOpr _ e | .loc e => varOccursQ e
    | .binary _ l r | .binaryOpr _ l r => varOccursQ l ++ varOccursQ r
    | .ite a b c => varOccursQ a ++ varOccursQ b ++ varOccursQ c
    | .call _ _ args => args.attach.flatMap fun ⟨a, _⟩ => varOccursQ a
    | .ctor _ _ args => varOccursQPairs args
    | _ => []

/-- `varOccursQ` over a named-field payload (see `callsInExpPairs`). -/
private def varOccursQPairs : List (String × Exp) → List (String × Typ)
  | [] => []
  | (_, e) :: rest => varOccursQ e ++ varOccursQPairs rest

end

/-- Free variables (with their SST types) of the query fragment: the
    occurrences, first one per name wins.

    Written as occurrences-then-dedupe rather than as a traversal carrying
    the accumulator, so that the recursion is plainly structural: with an
    accumulator no parameter stays fixed, and the termination checker has
    nothing to descend on. -/
private def freeVarsQ (acc : List (String × Typ)) (e : Exp) : List (String × Typ) :=
  (varOccursQ e).foldl
    (fun seen (v, ty) => if seen.any (·.1 == v) then seen else seen ++ [(v, ty)])
    acc

/-- The `Bv<w>.<Op>` factory op for a binary operator at the operand
    type. -/
private def bvBinOpName (ab : Nat) (op : BinOp) (operandTy : Typ) :
    Except Err String := do
  let (opndW, signed) ← bvWidthC operandTy
  -- `Shl` truncates within the width *it* carries, so that is the width of
  -- the Core operator; every other operator works at its operands' width.
  let w := match op with
    | .shl width _ => width.bits ab
    | _ => opndW
  let suffix ← match op, signed with
    | .add, _ => pure "Add"
    | .sub, _ => pure "Sub"
    | .mul, _ => pure "Mul"
    | .bitAnd, _ => pure "And"
    | .bitOr, _ => pure "Or"
    | .bitXor, _ => pure "Xor"
    | .shl _ _, _ => pure "Shl"
    | .shr, false => pure "UShr"
    | .shr, true =>
      .error (.unsupported "by(bit_vector) arithmetic shift-right")
    | .le, false => pure "ULe" | .le, true => pure "SLe"
    | .lt, false => pure "ULt" | .lt, true => pure "SLt"
    | .ge, false => pure "UGe" | .ge, true => pure "SGe"
    | .gt, false => pure "UGt" | .gt, true => pure "SGt"
    | o, _ =>
      .error (.unsupported s!"by(bit_vector) operator {repr o}")
  return s!"Bv{w}.{suffix}"

/-- Bitvector-mode rendering: variables keep their names (the query
    procedure retypes them), constants become two's-complement literals
    at their annotated width, and operators the width- and
    signedness-explicit `Bv<w>.*` factory ops. A same-width clip is the
    identity, since those ops are already modular at the width. -/
private def exprBv (ab : Nat) : Exp → Except Err Core.Expression.Expr
  | e@(.mk _ ty x) =>
    match x with
    | .const (.bool b) => .ok (if b then .true () else .false ())
    | .const (.int i) => do
      let (w, _) ← bvWidthC ty
      return bvLit i w
    | .var v | .varLoc v | .varAtPre v => .ok (.fvar () (vid v) none)
    | .loc l => exprBv ab l
    | .unary .not a => do return un (.bool .Not) (← exprBv ab a)
    | .unary (.clip range _) a => do
      let (wa, _) ← bvWidthC a.typ
      let wc ← match range with
        | .u w | .i w => pure w
        | r => .error (.unsupported s!"by(bit_vector) clip to {repr r}")
      if wa != wc then
        .error (.unsupported "by(bit_vector) width-changing cast")
      exprBv ab a
    | .binary .eq l r => do return .eq () (← exprBv ab l) (← exprBv ab r)
    | .binary .ne l r => do
      return un (.bool .Not) (.eq () (← exprBv ab l) (← exprBv ab r))
    | .binary .and l r => do return .ite () (← exprBv ab l) (← exprBv ab r) (.false ())
    | .binary .or l r => do return .ite () (← exprBv ab l) (.true ()) (← exprBv ab r)
    | .binary .implies l r => do
      return .ite () (← exprBv ab l) (← exprBv ab r) (.true ())
    | .binary op l r => do
      return callFn (← bvBinOpName ab op l.typ) [← exprBv ab l, ← exprBv ab r]
    | .ite a b c => do
      return .ite () (← exprBv ab a) (← exprBv ab b) (← exprBv ab c)
    | _ =>
      .error (.unsupported s!"by(bit_vector) expression \
        {(repr e).pretty}")


/-- Deterministic name for a query, so the site and the emitted procedure
    agree by content with no translation state. -/
private def queryName (bv : Bool) (reqs enss : List Exp) : String :=
  let kind := if bv then "bv" else "nl"
  s!"verus_{kind}_query_{(toString (repr (reqs, enss))).hash}"

/-- The isolated query procedure: inputs are the query's free variables,
    requires the hypotheses, checked ensures the conclusions, and the
    body empty — so the VCG proves the implication from nothing else. -/
private def queryProcOf (ab : Nat) (bv : Bool) (reqs enss : List Exp) :
    Except Err Core.Decl := do
  let fvs := (reqs ++ enss).foldl freeVarsQ []
  let inputs ← fvs.mapM fun (v, t) => do
    let ty ← if bv then
        match t.core with
        | .bool => pure LMonoTy.bool
        | _ => do let (w, _) ← bvWidthC t; pure (LMonoTy.bitvec w)
      else typ t
    return (vid v, ty)
  let render := if bv then exprBv ab else expr ab (fun _ => none) vid
  let pres ← reqs.mapM render
  let posts ← enss.mapM render
  -- Range hypotheses for an ambient (nonlinear) query: a fixed-width
  -- variable is in range, exactly as Verus's encoding provides.
  let ranges := if bv then [] else fvs.filterMap fun (v, t) =>
    match t.core with
    | .int r => rangeCond ab r (.fvar () (vid v) none)
    | _ => none
  let name := queryName bv reqs enss
  return Core.Decl.proc {
    header := { name := cid name, typeArgs := [], inputs, outputs := [] },
    spec := {
      preconditions := (ranges ++ pres).mapIdx fun i e =>
        (s!"{name}_hyp_{i}", ({ expr := e } : Core.Procedure.Check)),
      postconditions := posts.mapIdx fun i e =>
        (s!"{name}_concl_{i}", ({ expr := e } : Core.Procedure.Check)) },
    body := .structured [] } ∅

/-! ## The crate -/

/-- Translate an ingested SST module to a Core program, returning the
    program and the names of declarations that were *demoted* rather than
    translated faithfully.

    `ab` is the architecture word width for `usize`/`isize` (SST logs
    carry no architecture marker, so it comes from `--arch`).
    `demotable n` marks a name as out of scope: rather than failing the
    whole run, an out-of-scope spec function keeps its contract surface
    and loses its definition, and an out-of-scope broadcast lemma is
    dropped. Both weaken the assumption set — only provability can
    suffer, never a wrong verdict — and both are reported. -/
def krate (k : Krate) (ab : Nat := 64)
    (demotable : String → Bool := fun _ => false) :
    Except Err (Core.Program × List String) := do
  let declared : String → Bool := fun n =>
    k.functions.any fun f => f.name == n || sanitize f.name == n
  let isProc : String → Bool := fun n =>
    match k.functions.find? (fun f => f.name == n) with
    | some f => f.mode != .spec
    -- An undeclared callee of a `StmX::Call` is an exec/proof function by
    -- construction (SST only makes those calls statements); it gets a
    -- contract-free stub procedure.
    | none => true
  -- The `&mut` prophecy-pair datatype, declared only when the module uses
  -- a reference, and declared first because a datatype field may be one.
  let anyMut := k.functions.any fun f =>
    f.pars.any (fun p => usesMutRef p.typ) || usesMutRef f.ret.typ ||
      (f.check.map fun c => c.localDecls.any (fun d => usesMutRef d.typ)).getD false
  -- One declaration per datatype name.
  let allDts := ((if anyMut then [mutRefDatatype] else []) ++
      k.datatypes).foldl (fun (acc : List Datatype) d =>
    if acc.any (·.name == d.name) then acc else acc ++ [d]) []
  let dts : String → Option Datatype := fun n => allDts.find? (·.name == n)
  let tyDecls ← allDts.mapM fun d => do
    return Core.Decl.type (← datatypeDef d) ∅
  -- Ambient bitwise operators (uninterpreted), declared only when used.
  let anyBits := k.functions.any fun f =>
    (exprsOf f).any usesBitsExp ||
      (f.check.map (fun c => usesBitsStm c.body)).getD false
  let bitOpDecls : List Core.Decl :=
    if !anyBits then [] else
    ["bitand", "bitor", "bitxor", "shl", "shl_signed", "shr"].map fun n =>
      Core.Decl.func { name := cid s!"verus_bit_{n}", typeArgs := [],
                       isConstr := false,
                       inputs := [(cid "w", .int), (cid "x", .int),
                                  (cid "y", .int)],
                       output := .int, body := none } ∅
  -- Extensional equality: one uninterpreted, polymorphic function per
  -- depth actually used (see `extEqName`).
  let extEqDepths := (k.functions.flatMap fun f =>
      (exprsOf f).flatMap extEqsInExp ++
        (f.check.map (fun c => extEqsInStm c.body)).getD []).eraseDups
  let extEqDecls : List Core.Decl := extEqDepths.map fun deep =>
    Core.Decl.func { name := cid (extEqName deep), typeArgs := ["a"],
                     isConstr := false,
                     inputs := [(cid "x", .ftvar "a"), (cid "y", .ftvar "a")],
                     output := .bool, body := none } ∅
  -- Isolated queries become their own contract-only procedures.
  let queryTriples := k.functions.flatMap fun f =>
    (f.check.map (fun c => queriesInStm c.body)).getD []
  let queryDecls ← do
    let mut out : List Core.Decl := []
    let mut seen : List String := []
    for (bv, reqs, enss) in queryTriples do
      let n := queryName bv reqs enss
      if !seen.contains n then
        seen := seen ++ [n]
        out := out ++ [← queryProcOf ab bv reqs enss]
    pure out
  -- A `broadcast proof fn`'s conclusion becomes a global axiom. It is
  -- *also* declared as an ordinary procedure, so that a broadcast lemma
  -- whose proof body is in this log gets that body checked rather than
  -- taken on faith; a lemma from elsewhere has no body and its ensures
  -- are free, which costs nothing.
  let bcast := k.functions.filter (fun f => f.broadcastAxiom.isSome)
  let plain := k.functions
  let axiomsAndNotes ← bcast.mapM fun f =>
    match axiomsOf ab k f with
    | .ok ds => .ok (ds, none)
    | .error e =>
      if demotable f.name then .ok ([], some f.name)
      else .error (e.withContext f.name)
  let axioms := (axiomsAndNotes.map (·.1)).flatten
  let axNotes := axiomsAndNotes.filterMap (·.2)
  -- Definitional axioms for polymorphic spec functions with bodies.
  let polySpec := plain.filter fun f =>
    f.mode == .spec && !f.typParams.isEmpty && f.specBody.isSome
  let defAxiomsAndNotes ← polySpec.mapM fun f =>
    match defAxiomsOf ab k f with
    | .ok ds => .ok (ds, none)
    | .error e =>
      if demotable f.name then .ok ([], some f.name)
      else .error (e.withContext f.name)
  let defAxioms := (defAxiomsAndNotes.map (·.1)).flatten
  let defAxNotes := defAxiomsAndNotes.filterMap (·.2)
  -- Monomorphized procedure instances: Core procedures cannot stay
  -- polymorphic through CallElim (type variables would leak into the
  -- VCs), so a polymorphic exec/proof function called at ground type
  -- arguments gets a per-instantiation instance, which the call sites
  -- target via `monoCallName`.
  let procInsts : List Function := Id.run do
    let groundCalls := (allProcCalls k).filter
      (fun (_, tys, _, _) => !tys.isEmpty && tys.all typGround)
      |>.map (fun (fn, tys, _, _) => (fn, tys)) |>.eraseDups
    let mut out : List Function := []
    for (fn, tys) in groundCalls do
      match plain.find? (fun f => f.name == fn) with
      | some f =>
        if f.mode != .spec && f.typParams.length == tys.length then
          let θ := f.typParams.zip tys
          out := out ++ [{ f with
            name := f.name ++ instSuffix tys,
            typParams := [],
            pars := f.pars.map (fun p => { p with typ := substTyp θ p.typ }),
            ret := { f.ret with typ := substTyp θ f.ret.typ } }]
      | none => pure ()
    return out
  let declsAndNotes ← (topoOrder (plain ++ procInsts)).mapM fun f =>
    -- A polymorphic spec function with a body is emitted uninterpreted;
    -- its definition arrives as the per-instance axioms above.
    let f := if f.mode == .spec && !f.typParams.isEmpty && f.specBody.isSome
      then { f with specBody := none } else f
    match declOf ab dts isProc f with
    | .ok d => .ok (d, none)
    | .error e =>
      if demotable f.name then
        -- The `vstd` door: keep the contract surface, drop the body (a
        -- spec function's definition, an exec/proof function's statements)
        -- so that callers still type-check against the declaration.
        match declOf ab dts isProc { f with specBody := none, check := none } with
        | .ok d => .ok (d, some f.name)
        | .error e' => .error (e'.withContext f.name)
      else .error (e.withContext f.name)
  let decls := declsAndNotes.map (·.1)
  let demoted := declsAndNotes.filterMap (·.2)
  let (stubF, stubFNotes) ← stubFuncs k declared
  let (stubP, stubPNotes) ← stubProcs k declared
  -- Declaration order matters twice: references resolve in order (funcs
  -- before their users), and axioms enter the assumption context in
  -- order, so they must precede the procedures they serve.
  let (funcDecls, procDecls) := decls.partition fun d =>
    match d with
    | .func _ _ => true
    | _ => false
  return ({ decls := tyDecls ++ bitOpDecls ++ extEqDecls ++ stubF ++ funcDecls ++ defAxioms ++ axioms ++ stubP ++
              procDecls ++ queryDecls },
          demoted ++ axNotes ++ defAxNotes ++ stubFNotes ++ stubPNotes)

end ToCore

end Strata.Verus.Sst
