/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module

public import StrataRustFrontEnd.SstAst
public import StrataRustFrontEnd.Names
public import Strata.Languages.Core.Program
public import Std.Data.HashMap
public import Std.Data.HashSet

/-! # VIR-SST → Strata Core translation -/

/- A `String` is no Core identifier here: every identifier is the `cid` of
   a `Names.Ident` or `Names.Local` (or a name Core derives, `derived`), so
   the coercions from `String` are erased for this file, and a string in an
   identifier position fails to elaborate. -/
attribute [-instance] Core.instCoeStringCoreIdent Lambda.instCoeStringIdentifierOfInhabited

public section

namespace Strata.Verus.Sst

namespace ToCore

open Lambda (LMonoTy LExpr)
open Strata.Verus.Names

/-! ## The indexed module

A `Krate` with the lookups the translation makes per call site, per impl
and per witness query built once, so each is a hash lookup rather than a
scan of the module. Its list fields have `Krate`'s names, so code reading
`k.functions` reads either. -/

/-- Group `xs` by `key`, keeping each group in `xs`'s order. -/
private def groupBy {α : Type} (xs : List α) (key : α → Option String) :
    Std.HashMap String (List α) :=
  (xs.foldl (fun (m : Std.HashMap String (Array α)) x =>
    match key x with
    | some k' => m.insert k' ((m.getD k' #[]).push x)
    | none => m) {}).map fun _ a => a.toList

structure KrateIx where
  datatypes : List Datatype
  functions : List Function
  traits : List Trait
  traitImpls : List TraitImpl
  assocTypeImpls : List AssocTypeImpl
  archWordBits : ArchWordBits
  /-- Each function by name; the first, as `List.find?` would give. -/
  fnByName : Std.HashMap String Function
  /-- Every function's name. -/
  fnNames : Std.HashSet String
  /-- Each impl's methods, including the stubs for inherited defaults. -/
  methodsOfImpl : Std.HashMap String (List Function)
  /-- Each trait's method declarations. -/
  declsOfTrait : Std.HashMap String (List Function)
  /-- Each trait's impls. -/
  implsOfTrait : Std.HashMap String (List TraitImpl)
  /-- Each trait's associated-type impls. -/
  assocImplsOfTrait : Std.HashMap String (List AssocTypeImpl)

instance : Inhabited KrateIx :=
  ⟨{ datatypes := [], functions := [], traits := [], traitImpls := [],
     assocTypeImpls := [], archWordBits := .either32Or64, fnByName := {},
     fnNames := {}, methodsOfImpl := {}, declsOfTrait := {}, implsOfTrait := {},
     assocImplsOfTrait := {} }⟩

def KrateIx.toKrate (k : KrateIx) : Krate :=
  { datatypes := k.datatypes, functions := k.functions, traits := k.traits,
    traitImpls := k.traitImpls, assocTypeImpls := k.assocTypeImpls,
    archWordBits := k.archWordBits }

/-- The function named `n`, if the module declares one. -/
def KrateIx.fn? (k : KrateIx) (n : String) : Option Function := k.fnByName.get? n

/-- The impls of `tr`. -/
def KrateIx.implsOf (k : KrateIx) : TraitId → List TraitImpl
  | .path p => k.implsOfTrait.getD p []
  | .sized | .metaSized => []


/-! ## Errors -/

/-- Why a translation failed.
    We want to distinguish unsupported features from internal errors in the
    exit code, so distinguish these cases by the `Err` variant.
-/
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

/-- Attribute an error to an enclosing declaration, keeping its category. -/
def Err.withContext (ctx : String) : Err → Err
  | .unsupported m => .unsupported s!"{ctx}: {m}"
  | .internal m => .internal s!"{ctx}: {m}"

/-- Renders the category with the message, so a diagnostic never has to
    restate it (and never contradicts it). -/
instance : ToString Err where
  toString
    | .unsupported m => s!"outside the translated fragment: {m}"
    | .internal m => s!"internal error: {m}"

/-! ## Target-side helpers -/

/-- `k`, indexed (`KrateIx`). -/
def _root_.Strata.Verus.Sst.Krate.index (k : Krate) : KrateIx :=
  { datatypes := k.datatypes, functions := k.functions, traits := k.traits,
    traitImpls := k.traitImpls, assocTypeImpls := k.assocTypeImpls,
    archWordBits := k.archWordBits,
    fnByName := k.functions.foldl (fun m f =>
      if m.contains f.name then m else m.insert f.name f) {},
    fnNames := k.functions.foldl (fun m f => m.insert f.name) {},
    methodsOfImpl := groupBy k.functions (·.implPath?),
    declsOfTrait := groupBy k.functions fun f =>
      match f.kind with
      | .traitMethodDecl tp => some tp
      | .static | .traitMethodImpl .. => none,
    implsOfTrait := groupBy k.traitImpls (some ·.traitPath),
    assocImplsOfTrait := groupBy k.assocTypeImpls (some ·.traitPath) }

/-- The location of every expression this translation builds. Core
    expressions carry a source location; these are synthesized, since the
    VIR spans are carried on statements and obligations instead. -/
private abbrev verusLoc : ExprSourceLoc := ExprSourceLoc.synthesized "verus"

/-- The SST name of the `&mut` pair's datatype (`mutRefDatatype`). -/
private def mutRefName : String := "MutRef"

/-- A top-level name as a Core identifier. -/
private def cid (i : Ident) : Core.CoreIdent := i.cid

/-- A generated binder as a Core identifier. -/
private def gid (b : Gen) (i : Nat := 0) : Core.CoreIdent := (Local.gen b i).cid

/-! ## Datatype naming

Core auto-generates a constructor function, a tester `T..is<Ctor>`, and
per-field selectors `T..<field>` / `T..<field>!` (bang = unchecked) from
a `datatype` declaration (`Names.tester`, `Names.selector`). -/

/-- The datatype an SST datatype name denotes: the `&mut` pair, which the
    translation declares under `mutRefName` (`mutRefDatatype`), or a Verus
    datatype. `translateKrate` rejects a module declaring a datatype of
    that name itself, so the two never meet. -/
private def dtOf (n : String) : DtName :=
  if n == mutRefName then .mutRef else .path n

/-- The constructor of `variant` of the datatype SST names `dt`. -/
private def ctorOf (dt variant : String) : Ident := (dtOf dt).ctor variant

/-- The tester reference `T..is<Ctor>`. -/
private def testerRef (dt variant : String) : Core.CoreIdent :=
  derived (tester (dtOf dt).sort (ctorOf dt variant))

/-- The unchecked (bang) selector reference `T..<field>!`.
    This has the same semantics as the Verus field selector: if the input
    is outside the correct variant, it returns an arbitrary element of the
    target type.
    (TODO: I think this may be vulnerable to the same unsoundness issue from
    https://github.com/verus-lang/verus/issues/1366; revisit this later.)
-/
private def selectorRef (dt variant field : String) : Core.CoreIdent :=
  derived (selector (dtOf dt).sort variant field)

/-- Substitute type parameters in a VIR type. -/
private def substTyp (θ : List (String × Typ)) : Typ → Typ
  | .typParam n => ((θ.lookup n).getD (.typParam n))
  | .datatype dt args => .datatype dt (args.map (substTyp θ))
  -- A smart pointer's allocator is a type too.
  | .decorate (.box (some a)) inner =>
    .decorate (.box (some (substTyp θ a))) (substTyp θ inner)
  | .decorate (.rc (some a)) inner =>
    .decorate (.rc (some (substTyp θ a))) (substTyp θ inner)
  | .decorate (.arc (some a)) inner =>
    .decorate (.arc (some (substTyp θ a))) (substTyp θ inner)
  | .decorate d inner => .decorate d (substTyp θ inner)
  | .slice elem => .slice (substTyp θ elem)
  | .mutRef inner => .mutRef (substTyp θ inner)
  -- The resolved implementation is a name, not a type, so it is carried
  -- through untouched.
  | .fnDef f args r => .fnDef f (args.map (substTyp θ)) r
  | .projection tr n args => .projection tr n (args.map (substTyp θ))
  | .array e l => .array (substTyp θ e) (substTyp θ l)
  | .ptr t => .ptr (substTyp θ t)
  | .pointeeMetadata t => .pointeeMetadata (substTyp θ t)
  | .specFn args ret =>
    .specFn (args.map (substTyp θ)) (substTyp θ ret)
  | t@.bool | t@(.int _) | t@(.constInt _) => t

/-- Is a VIR type free of type parameters? -/
private def typGround : Typ → Bool
  | .typParam _ => false
  | .datatype _ args => args.attach.all fun ⟨a, _⟩ => typGround a
  | .slice elem => typGround elem
  | .decorate (.box (some a)) inner | .decorate (.rc (some a)) inner
  | .decorate (.arc (some a)) inner => typGround a && typGround inner
  | .decorate _ inner => typGround inner
  | .mutRef inner => typGround inner
  | .fnDef _ args _ | .projection _ _ args =>
    args.attach.all fun ⟨a, _⟩ => typGround a
  | .array e l => typGround e && typGround l
  | .ptr t | .pointeeMetadata t => typGround t
  | .specFn args ret =>
    (args.attach.all fun ⟨a, _⟩ => typGround a) && typGround ret
  | .bool | .int _ | .constInt _ => true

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
    .error (.unsupported s!"a bitwise operator over the non-fixed-width \
      integer type {repr r}")
  | t'@.bool | t'@(.typParam _) | t'@(.decorate _ _)
  | t'@(.datatype _ _) | t'@(.slice _) | t'@(.mutRef _)
  | t'@(.fnDef _ _ _) | t'@(.projection _ _ _) | t'@(.constInt _)
  | t'@(.array _ _) | t'@(.ptr _) | t'@(.specFn _ _)
  | t'@(.pointeeMetadata _) =>
    .error (.unsupported s!"a bitwise operator over the non-integer \
      type {repr t'}")

/-- Apply a binary Core operator: `op l r` = `(op l) r`. -/
private def bin (op : Core.CoreOp) (l r : Core.Expression.Expr) : Core.Expression.Expr :=
  .app verusLoc (.app verusLoc (Core.coreOpExpr op) l) r

/-- Apply a unary Core operator. -/
private def un (op : Core.CoreOp) (e : Core.Expression.Expr) : Core.Expression.Expr :=
  .app verusLoc (Core.coreOpExpr op) e

/-- A numeric (integer) binary operator expression. -/
private def numBin (k : Core.NumericOpKind) (l r : Core.Expression.Expr) : Core.Expression.Expr :=
  bin (.numeric ⟨.int, k⟩) l r

/-- Apply a named Core function (constructor / tester / selector, or any
    generated `op`) to arguments, left to right. Zero args yields the bare
    symbol (a nullary constructor). -/
private def callId (name : Core.CoreIdent) (args : List Core.Expression.Expr) :
    Core.Expression.Expr :=
  args.foldl (fun acc a => .app verusLoc acc a) (.op verusLoc name none)

/-- `callId` at a top-level name. -/
private def callFn (name : Ident) (args : List Core.Expression.Expr) : Core.Expression.Expr :=
  callId name.cid args

/-- `callId` at one of Strata's own operators. -/
private def callOp (op : StrataOp) (args : List Core.Expression.Expr) : Core.Expression.Expr :=
  callId op.cid args

/-- The surrogate code points `0xD800..=0xDFFF`, the one gap in the
    Unicode scalar values `0..=0x10FFFF` a `char` ranges over. -/
private def surrogateLo : Int := 0xD800
private def surrogateHi : Int := 0xDFFF

/-- Inclusive `(lo?, hi?)` bounds of a VIR integer range, at word width
    `ab` (for `usize`/`isize`). For `char` these are the outer bounds only;
    `rangeCond` also excludes the surrogates. -/
private def rangeBounds (ab : Nat) : IntRange → (Option Int × Option Int)
  | .int => (none, none)
  | .nat => (some 0, none)
  | .u b => (some 0, some (2 ^ b - 1))
  | .i b => (some (-(2 ^ (b - 1))), some (2 ^ (b - 1) - 1))
  | .usize => (some 0, some (2 ^ ab - 1))
  | .isize => (some (-(2 ^ (ab - 1))), some (2 ^ (ab - 1) - 1))
  | .char => (some 0, some 1114111)  -- Unicode scalar values (0..=0x10FFFF)

/-- `lo <= e && e <= hi` (or the applicable one-sided part) for a range,
    and for `char` also `!(surrogateLo <= e && e <= surrogateHi)`. -/
private def rangeCond (ab : Nat) (r : IntRange) (e : Core.Expression.Expr) : Option Core.Expression.Expr :=
  let (lo?, hi?) := rangeBounds ab r
  let loC := lo?.map (fun lo => numBin .Le (.intConst verusLoc lo) e)
  let hiC := hi?.map (fun hi => numBin .Le e (.intConst verusLoc hi))
  let bounds := match loC, hiC with
    | some l, some h => some (bin (.bool .And) l h)
    | some l, none => some l
    | none, some h => some h
    | none, none => none
  match r, bounds with
  | .char, some b =>
    let surrogate := bin (.bool .And) (numBin .Le (.intConst verusLoc surrogateLo) e)
      (numBin .Le e (.intConst verusLoc surrogateHi))
    some (bin (.bool .And) b (un (.bool .Not) surrogate))
  | _, b => b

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

/-- A Core identifier for an SST variable. -/
private def vid (v : String) : Core.CoreIdent := (Local.sst v).cid

/-- The body-local copy of a *mutable* parameter. Core procedure inputs
    are immutable, so a parameter SST declares `mutable` gets a local
    seeded from the input; the contract keeps naming the input, which is
    the pre-state value. (This has nothing to do with references — a
    `fn f(mut x: u32)` needs it for the same reason.) -/
private def runId (v : String) : Core.CoreIdent := (Local.mutCopy v).cid

/-- How to render a variable at the current position: the identity in a
    contract (`FuncDeclSst` states `requires` and `ensures` over the
    pre-state parameters, i.e. the inputs), and `runId` for a mutable
    parameter inside a body, where writes land. -/
private abbrev VarPos := String → Core.CoreIdent

/-- What the expression translation needs to look up: the types of the
    variables in scope (parameters, return, locals), and the *declared*
    signature of a callee.

    The signature is what decides where a `box`/`unbox` goes: a parameter
    the callee declares at a bare type parameter is a `Poly`, so an argument
    of concrete type has to be boxed, and a result has to be unboxed. Only
    the callee's declaration knows which of its positions those are -- the
    actual argument types at the call site do not say. -/
private structure TEnv where
  var : String → Option Typ
  sig : String → Option Function := fun _ => none
  /-- The module's datatype declarations. A field declared at a type
      parameter is a `Poly`, so reading or building one needs a coercion,
      and only the declaration says which fields those are. -/
  dts : String → Option Datatype := fun _ => none
  /-- The witness for a bound, already instantiated: either a parameter of
      the enclosing function or an `impl`'s constant. A *lookup* rather than
      the impl list itself, both to match the other fields and because
      inductive data here defeats the expression translation's structural
      recursion. -/
  witness : TraitId → List Typ → Option Core.Expression.Expr :=
    fun _ _ => none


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

/-- The `&mut` pair's declaration, emitted when the module uses one: the
    datatype a `&mut T` becomes, `(current, future)` as one value. -/
private def mutRefDatatype : Datatype :=
  { name := mutRefName, typParams := ["T"],
    variants := [{ name := mutRefName,
                   fields := [("cur", .typParam "T"), ("fut", .typParam "T")] }] }

/-- `MutRef(cur, fut)`. -/
private def mutRefMk (cur fut : Core.Expression.Expr) : Core.Expression.Expr :=
  callFn (ctorOf mutRefName mutRefName) [cur, fut]

/-- `*e` as the pair stores it: a `Poly`, since the pair's fields are type
    arguments and those are erased. `mutRefCur` is the coercing form. -/
private def mutRefCurRaw (e : Core.Expression.Expr) : Core.Expression.Expr :=
  callId (selectorRef mutRefName mutRefName "cur") [e]

/-- `*final(e)` as the pair stores it; see `mutRefCurRaw`. -/
private def mutRefFutRaw (e : Core.Expression.Expr) : Core.Expression.Expr :=
  callId (selectorRef mutRefName mutRefName "fut") [e]

/-! ## Types as values

Generic code needs to talk about its type arguments, which means a type has
to be a *term* and not only a Core type. So the translation emits a Core
datatype whose values are Verus types, and every generic function and
procedure takes one parameter of that datatype per type parameter.

Decorations get ordinary constructors here (`Ref`, `Box`, …) rather than
Verus's separate "decoration" sort, so a decorated type is one `Type` value
and nothing has to pair a decoration with a core type.

Being a *datatype* is what makes this useful: Core datatypes are freely
generated, so distinct constructors are automatically distinct values and
each is injective. `ty!Ref(ty!Int) ≠ ty!Box(ty!Int)` and
`ty!Dt!t.Pair(A) = ty!Dt!t.Pair(B) → A = B` need no axioms. That is
exactly what deciding which `impl` applies will rest on. -/

/-- `VerusType` as a Core *type*, for signatures. -/
private def verusTypeTy : LMonoTy := .tcons (Ident.prelude .verusType).name []

/-! ### Function-item types

Rust gives each function item its own singleton type, which VIR carries as
`TypX::FnDef`. Nothing inspects its structure, so it becomes an opaque
sort keyed by the path, with one constant inhabiting it -- the function
itself, as a value. The type arguments still matter: the `FnOnce` instance
Verus derives for a function is stated over them. -/

/-- The opaque sort of the function item `path`'s type, as a Core type. -/
private def fnDefTy (path : String) : LMonoTy :=
  .tcons (Ident.fnDefSort path).name []

/-! ### Spec-function values

A `spec_fn([A], B)` is a *function value* in the ghost world. Core has
function types, so the obvious lowering is `A -> B` -- but a `spec_fn`
reaches us as a datatype's field (`Seq::new` stores one), and a Core
datatype field cannot be a function type. So it lowers to an opaque sort
instead, one per *arity*, together with an uninterpreted `apply` function. -/

/-- The opaque sort of an `n`-argument spec function, as a Core type. Its
    `VerusType` constructor (`TyCtor.specFn`) carries the argument types and
    then the result type, and application at arity `n` is
    `apply<n>(f, a0, …) : Poly` (`Ident.specFnApply`). -/
private def specFnTy (n : Nat) : LMonoTy :=
  .tcons (Ident.specFnSort n).name []

/-- vstd's `PtrData<T>`: model of a raw pointer, a struct containing
    an address, a provenance, and the pointee's metadata.
    We lower `*const T` and `*mut T` to this rather than creating a separate
    type. (If we made a separate type, we'd just have to establish an isomorpism
    to `PtrData<T>` anyway.) -/
private def ptrDataPath : String := "vstd::t%raw_ptr::t%PtrData"

/-- `Pointee::Metadata` as a function on `VerusType`: `usize` for a slice,
    unit for a sized type (`pointeeMetadataAxioms`).
    For `dyn` types (not yet supported) it's a vtable pointer. -/
private def pointeeMetadataName : Ident := .prelude .pointeeMetadata

/-- The function giving a trait's associated type: `Tr::X` at the types
    the instance covers, `Self` first. Which type it is comes from the
    impl (`assocTypeAxioms`); the witness is not an argument because the
    types already determine the instance. -/
private def assocTypeName (traitPath name : String) : Ident :=
  .assocType traitPath name

/-- Whether to keep a trait impl. Verus derives the `Fn`/`FnMut`/`FnOnce`
    instances of a trait method's function item *twice*: once at the trait,
    generic in `Self%`, and once per `impl` at that impl's `Self`.
    We filter out the per-impl ones.
    (TODO: the extra impls are erroneous; fix in upstream Verus, then remove this.)
-/
private def keepTraitImpl (ti : TraitImpl) : Bool :=
  match ti.traitTypArgs.head? with
  | none => true
  | some selfTy =>
    match Typ.core selfTy with
    | .fnDef path _ _ => ti.implPath.startsWith s!"{path}::"
    | .bool | .int _ | .typParam _ | .decorate _ _ | .datatype _ _
    | .slice _ | .mutRef _ | .projection _ _ _ | .constInt _
    | .array _ _ | .ptr _ | .specFn _ _ | .pointeeMetadata _ => true

/-- `FnOnce` trait, which has `call_requires`/`call_ensures` spec functions
    (treated the same as user-defined trait spec functions). -/
private def fnOnceTrait : String := "core::t%ops::t%function::t%FnOnce"

/-- The function a `call_requires`/`call_ensures` is. -/
private def callReqEnsName (ens : Bool) : Ident :=
  .prelude (if ens then .callEnsures else .callRequires)

/-- The variant for an integer range. Distinguishing the ranges matters:
    `u8` and `u32` are different types, so `impl` selection must see them
    as different values even though both erase to Core's `int`. -/
private def rangeVariant : IntRange → TyCtor
  | .int => .int
  | .nat => .nat
  | .u _ => .u
  | .i _ => .i
  | .usize => .usize
  | .isize => .isize
  | .char => .char

/-- An integer range as its type predicate is keyed. -/
private def intKind : IntRange → IntKind
  | .int => .int | .nat => .nat | .u w => .u w | .i w => .i w
  | .usize => .usize | .isize => .isize | .char => .char

/-- A decoration's `VerusType` variant. -/
private def decorationKind : Decoration → TyCtor
  | .ref => .ref | .box _ => .box | .rc _ => .rc | .arc _ => .arc
  | .ghost => .ghost | .tracked => .tracked | .never => .never
  | .constPtr => .constPtr

/-- Does resolution pass through the decoration -- does resolving a value
    resolve the one it decorates?
    e.g., true for `Box<T>` `(has_resolved(x) ==> has_resolved(*x))`
    but the same isn't true for `&T`. -/
private def resolvesThrough : Decoration → Bool
  | .box _ | .tracked => true
  | .ref | .rc _ | .arc _ | .ghost | .never | .constPtr => false

/-- The allocator type a smart-pointer decoration carries. -/
private def decorationAllocator : Decoration → Option Typ
  | .box a | .rc a | .arc a => a
  | _ => none

/-- The `VerusType` declaration. `dts` is the set of datatypes the module
    declares, one constructor each, so every datatype a type argument can
    mention has a constructor; `fnDefs` does the same for the function
    items whose type it mentions, each with its own arity. A smart
    pointer's allocator, when its log gives none (which Verus tolerates,
    see `Decoration.box`), is `NoAllocator`, so that it equals no real
    allocator. -/
private def verusTypeDecl (dts : List Datatype)
    (fnDefs : List (String × Nat) := [])
    (specFns : List Nat := []) : Core.TypeDecl :=
  let self := verusTypeTy
  let ctor := fun (c : TyCtor) (fields : List (String × LMonoTy)) =>
    ({ name := (Ident.tyCtor c).cid,
       args := fields.map fun (f, t) => (tyFieldName c f, t),
       testerName := tester (.prelude .verusType) (.tyCtor c) } :
      Lambda.LConstr Unit)
  let un := fun (c : TyCtor) => ctor c [("inner", self)]
  let bin := fun (c : TyCtor) => ctor c [("inner", self), ("alloc", self)]
  let args := fun (n : Nat) => (List.range n).map fun i => (s!"a{i}", self)
  let constrs :=
    -- the integer ranges, each once
    [ ctor .int [], ctor .nat [], ctor .u [("bits", .int)],
      ctor .i [("bits", .int)], ctor .usize [], ctor .isize [], ctor .char [],
      ctor .bool [],
      -- decorations, as ordinary constructors; a smart pointer's
      -- second field is its allocator
      un .ref, bin .box, bin .rc, bin .arc, un .ghost, un .tracked,
      un .never, un .constPtr, ctor .noAllocator [],
      -- the remaining type formers
      un .slice, un .mutRef,
      -- An array carries its length, and a const generic's value is a
      -- type here, so `VerusType` needs both.
      ctor .array [("elem", self), ("len", self)],
      ctor .constInt [("n", .int)],
      ctor .ptr [("pointee", self)] ] ++
    dts.map (fun d => ctor (dtOf d.name).tyCtor (args d.typParams.length)) ++
    fnDefs.map (fun (path, arity) => ctor (.fnDef path) (args arity)) ++
    -- The argument types, then the result type.
    specFns.map fun n => ctor (.specFn n) (args (n + 1))
  .data [{ name := (Ident.prelude .verusType).name, typeArgs := [], constrs,
           constrs_ne := by simp [constrs] }]

/-- A type parameter as a value variable. -/
private def tyId (n : String) : Core.CoreIdent := (Local.tyParam n).cid

/-- The leading `VerusType` parameters a generic declaration binds, one per
    Verus type parameter, in declaration order. Call sites pass them in the
    same order. -/
private def tyParams (typParams : List String) :
    List (Core.CoreIdent × LMonoTy) :=
  typParams.map fun n => (tyId n, verusTypeTy)

/-- The same, for a declaration with no type-parameter *names* to use: a
    stub, whose arity has to come from the number of type arguments the call
    sites pass. Taking it from the type variables in the value types instead
    would undercount, since a call at a ground type (`f::<u32>(…)`) leaves no
    type variable behind yet still passes a type argument. -/
private def tyParamsPositional (n : Nat) :
    List (Core.CoreIdent × LMonoTy) :=
  (List.range n).map fun i => (gid .ty i, verusTypeTy)

/-- The `n` of a `ConstInt`: a const generic's value. -/
private def constIntN : Core.CoreIdent := derived (tySelector .constInt "n")

/-- `VerusType` constructor application. -/
private def tyCon (variant : TyCtor)
    (args : List Core.Expression.Expr) : Core.Expression.Expr :=
  callFn (.tyCtor variant) args

/-- A Verus type as a Core value of type `VerusType`. -/
private partial def typeExpr : Typ → Core.Expression.Expr
  | .bool => tyCon .bool []
  | .int r =>
    let v := rangeVariant r
    match r with
    | .u w | .i w => tyCon v [.intConst verusLoc w]
    | _ => tyCon v []
  | .typParam n => .fvar verusLoc (tyId n) none
  | .decorate d inner =>
    -- A `Box`/`Rc`/`Arc` carries its allocator: `Box<T, A>` and
    -- `Box<T, B>` are different types, and an impl may cover only one.
    let alloc := match d with
      | .box a | .rc a | .arc a =>
        [(a.map typeExpr).getD (tyCon .noAllocator [])]
      | _ => []
    tyCon (decorationKind d) (typeExpr inner :: alloc)
  | .slice elem => tyCon .slice [typeExpr elem]
  | .mutRef inner => tyCon .mutRef [typeExpr inner]
  | .datatype path args => tyCon (dtOf path).tyCtor (args.map typeExpr)
  -- The resolved implementation is not part of the type's identity (see
  -- `matchImplArg`), so two `FnDef`s differing only in it are one value.
  | .fnDef path args _ => tyCon (.fnDef path) (args.map typeExpr)
  | .projection tr n args =>
    callFn (assocTypeName tr n) (args.map typeExpr)
  | .constInt n => tyCon .constInt [.intConst verusLoc n]
  | .ptr t => tyCon .ptr [typeExpr t]
  | .pointeeMetadata t => callFn pointeeMetadataName [typeExpr t]
  | .array e l => tyCon .array [typeExpr e, typeExpr l]
  | .specFn args ret =>
    tyCon (.specFn args.length) ((args ++ [ret]).map typeExpr)

/-- A type-equality bound `<args as Tr>::X == T` as a proposition: the
    associated-type function at `args` is `T`. -/
private def typEqProp (b : TypEqBound) : Core.Expression.Expr :=
  .eq verusLoc (callFn (assocTypeName b.traitPath b.name) (b.args.map typeExpr))
    (typeExpr b.typ)

/-- The free variables of an already-translated expression. After the
    quantifier builders have closed the binders (which turns a matching
    `fvar` into a `bvar`), what is left is what the surrounding scope has
    to supply -- so this is how an axiom is checked for dangling
    references before it is emitted. -/
private partial def freeIdents :
    Core.Expression.Expr → List Core.CoreIdent
  | .fvar _ y _ => [y]
  | .app _ f a => freeIdents f ++ freeIdents a
  | .ite _ c t e => freeIdents c ++ freeIdents t ++ freeIdents e
  | .eq _ a b => freeIdents a ++ freeIdents b
  | .abs _ _ _ b => freeIdents b
  | .quant _ _ _ _ tr b => freeIdents tr ++ freeIdents b
  | _ => []

/-- Rewrite the free variables of an already-translated expression. `σ`
    returns the replacement for a name, and is not applied inside what it
    returns, so a replacement may mention the variable it replaces. -/
private partial def mapFVars
    (σ : Core.CoreIdent → Option Core.Expression.Expr) :
    Core.Expression.Expr → Core.Expression.Expr
  | .fvar m y ty => (σ y).getD (.fvar m y ty)
  | .app m f a => .app m (mapFVars σ f) (mapFVars σ a)
  | .ite m c t e =>
    .ite m (mapFVars σ c) (mapFVars σ t) (mapFVars σ e)
  | .eq m a b => .eq m (mapFVars σ a) (mapFVars σ b)
  | .abs m n ty b => .abs m n ty (mapFVars σ b)
  | .quant m qk n ty tr b =>
    .quant m qk n ty (mapFVars σ tr) (mapFVars σ b)
  | e => e

/-! ## `Poly`: one sort for a boxed value

Verus's `poly` pass erases the type of a value in a generic position to a
single sort `Poly`, with `box`/`unbox` moving between it and a concrete
sort. That lets a polymorphic declaration be *monomorphic* at the
solver level, which in turn is what lets its definition be stated once
rather than once per instantiation. This is close to what Verus does
(see `vir/src/poly.rs` in Verus for an overview of Verus's strategy and rationale).
This also has the advantage that it lets us quantify over types, which is used
by Verus's broadcast axioms.

We define functions `box` and `unbox` to coerce to and from the `Poly` type,
and define `has_type : VerusType → Poly → Bool` to indicate that a `Poly`
value has the given type and can be unboxed at that type.
We provide two axioms:
  * `unbox(box(x)) == x`
  * `has_type ==> box(unbox(x)) == x`
Both directions are stated once per type *head*, quantified over the
head's type arguments (`polyRoundTripAt`); the leaf `has_type`
equivalences, which are about particular types, are stated per ground type
(`polyAxiomsAt`). -/

/-- `Poly`, the sort of a value whose type has been erased, as a Core
    type. -/
private def polyTy : LMonoTy := .tcons (Ident.prelude .poly).name []

/-- `Poly`'s declaration: an uninterpreted sort, so nothing is assumed
    about it beyond the axioms below. -/
private def polyDecl : Core.TypeDecl :=
  .con { name := (Ident.prelude .poly).name, params := [] }

private def hasTypeName : Ident := .prelude .hasType

private def hasResolvedName : Ident := .prelude .hasResolved

/-- `has_type(t, p)` — `p` is the erasure of a value of type `t`. -/
private def polyHasType (t p : Core.Expression.Expr) : Core.Expression.Expr :=
  callFn hasTypeName [t, p]

/-- `has_resolved(t, p)` — every mutable reference reachable in `p`, a
    value of type `t`, has resolved. -/
private def polyHasResolved (t p : Core.Expression.Expr) :
    Core.Expression.Expr :=
  callFn hasResolvedName [t, p]

/-! ## Extensional equality

Verus's `=~=` (and `=~~=`, its deep variant) is equivalent to `==`,
but rather than inlining it as `==`, Verus uses uninterpreted functions
for triggering purposes, and all the relevant properties of `=~=`/`=~~=`
are provided by axioms. So for our purposes, we can just treat them
like any other uninterpreted functions. -/

/-- The function `=~=` is at a given depth. -/
private def extEqName (deep : Bool) : Ident :=
  .prelude (if deep then .extEqDeep else .extEq)

/-- The function an ambient `Shl` is. Sign- and zero-extending shifts are
    *different* integer functions, so they get different symbols: sharing
    one would assert that they agree. -/
private def shlName (signExtend : Bool) : Ident :=
  .prelude (if signExtend then .bitShlSigned else .bitShl)

/-- `ext_eq(l, r)` at the requested depth. -/
private def extEq (deep : Bool) (l r : Core.Expression.Expr) : Core.Expression.Expr :=
  callFn (extEqName deep) [l, r]

/-! ## Slices and `vstd::seq::Seq`

We lower both `[T]` and `Seq<T>` to Core's `Sequence` type.
In Verus, there's a bijective mapping from `[T]` to `Seq<T>`
(`<[T] as View>::view`) which we specify here as the identity function.
Other operations on sequences (length, element selection, update)
can be mapped to Core builtin operators on `Sequence`.

Thus, we don't emit a Core datatype declaration for `vstd::seq::Seq`
(even though it is technically a "datatype" in Verus) but we do treat
it like a datatype in other ways (e.g., by giving it a `VerusType` variant
just like any other datatype).)

Selection uses the *unchecked* `Sequence.select!` rather than
`Sequence.select`, whose precondition would generate a bounds obligation
per use: SST has already materialized the bounds check as an `Assert`
statement (Verus reports it as "index in bounds for this access"), so the
checked variant would double-count it. This is the same discipline as
field reads, which use the unchecked selector for the same reason. -/

/-- Core's built-in sequence sort (`Core.seqTy`, spelled out here so this
    module does not depend on the factory). -/
private def seqTy (elem : LMonoTy) : LMonoTy := .tcons strataSeqSort [elem]

/-- vstd's spec-level sequence, which is Core's `Sequence`. -/
private def seqPath : String := "vstd::t%seq::t%Seq"

/-- `Sequence.length(s)`. -/
private def seqLength (s : Core.Expression.Expr) : Core.Expression.Expr :=
  callOp .seqLength [s]

/-- `Sequence.select!(s, i)` — total, with the bounds obligation coming
    from SST's own `Assert`. -/
private def seqSelect (s i : Core.Expression.Expr) : Core.Expression.Expr :=
  callOp .seqSelect [s, i]

/-! ### A total functional update

Core's `Sequence.update` carries a bounds *precondition*, so every use of
it raises an out-of-bounds obligation. Verus's `Seq::update` carries none
(as explained above, any preconditions will materialize as separate `assert`
statements).)

Core has no unchecked `update` to pair with `select!`, so this declares
one: an uninterpreted `verus!seq_update` over `Sequence Poly`, with the
three axioms that characterize it. -/

/-- The total functional update. -/
private def seqUpdateName : Ident := .prelude .seqUpdate

/-! ### Integer type bounds

`unsigned_max(n)`, `signed_min(n)` and `signed_max(n)` are the bounds of
an `n`-bit integer type, and `arch_word_bits()` is the architecture word
width. These are all represented by the `IntegerTypeBound` unary operators in VIR.

(`arch_word_bits` really should be a nullary operator; its single operand is ignored)

To compute the bound operators, we need a `pow2` function:
  * `unsigned_max(n) = pow2(n) - 1`
  * `signed_max(n) = pow2(n-1) - 1`
  * `signed_min(n) = -pow2(n-1)`.

Thus, to specify these functions, we first define a `pow2` function
(recursively) and then emit axioms for concrete values at 8, 16, 32, 64, 128. -/

/-- The recursive power-of-two function the bounds are defined over. -/
private def pow2Name : Ident := .prelude .pow2

private def unsignedMaxName : Ident := .prelude .unsignedMax
private def signedMinName : Ident := .prelude .signedMin
private def signedMaxName : Ident := .prelude .signedMax

/-- The widths `pow2` is pinned at. The integer widths Rust has, and each
    one *minus one* because a signed bound is a power of two at one bit less. -/
private def pow2Widths : List Nat :=
  [8, 16, 32, 64, 128].flatMap fun w => [w - 1, w]

/-- `pow2`, the three bound functions, and the ground axioms that give `pow2` its
    values at the widths that matter. -/
private def intBoundDecls : List Core.Decl :=
  let n : Core.Expression.Expr := .fvar verusLoc (gid .n) none
  let pow2 := fun (e : Core.Expression.Expr) => callFn pow2Name [e]
  let fn := fun (name : Ident) (body : Core.Expression.Expr) =>
    Core.Decl.func
      { name := name.cid, typeArgs := [], isConstr := false,
        inputs := [(gid .n, .int)], output := .int,
        body := some body } ∅
  -- `pow2(n) = if n <= 0 then 1 else 2 * pow2(n - 1)`, total on all of
  -- `int` so that no caller has to establish `n >= 0` first.
  Core.Decl.recFuncBlock
    [{ name := pow2Name.cid, typeArgs := [], isConstr := false,
       isRecursive := true,
       inputs := [(gid .n, .int)], output := .int,
       body := some
         (.ite verusLoc (numBin .Le n (.intConst verusLoc 0)) (.intConst verusLoc 1)
           (numBin .Mul (.intConst verusLoc 2) (pow2 (numBin .Sub n (.intConst verusLoc 1))))),
       measure := some n }] ∅ ::
  fn unsignedMaxName (numBin .Sub (pow2 n) (.intConst verusLoc 1)) ::
  fn signedMaxName
    (numBin .Sub (pow2 (numBin .Sub n (.intConst verusLoc 1))) (.intConst verusLoc 1)) ::
  fn signedMinName
    (numBin .Sub (.intConst verusLoc 0) (pow2 (numBin .Sub n (.intConst verusLoc 1)))) ::
  pow2Widths.map fun w =>
    Core.Decl.ax
      { name := (Ident.pow2At w).name,
        e := .eq verusLoc (pow2 (.intConst verusLoc (Int.ofNat w)))
          (.intConst verusLoc (Int.ofNat (2 ^ w))) } ∅

/-- `verus!seq_update(s, i, v)` — `s` with index `i` set to `v`, total. -/
private def seqUpdate (s i v : Core.Expression.Expr) : Core.Expression.Expr :=
  callFn seqUpdateName [s, i, v]

/-- `Sequence.build(s, v)` — `s` with `v` appended, i.e. `Seq::push`. -/
private def seqBuild (s v : Core.Expression.Expr) : Core.Expression.Expr :=
  callOp .seqBuild [s, v]

/-- `Sequence.append(s1, s2)` — i.e. `Seq::add`. -/
private def seqAppend (s1 s2 : Core.Expression.Expr) : Core.Expression.Expr :=
  callOp .seqAppend [s1, s2]

/-- `Sequence.empty` at `Poly` elements. Nullary and polymorphic, so it
    carries its result type: left to inference it would leave a type
    variable behind, which Core's SMT encoder rejects. -/
private def seqEmpty : Core.Expression.Expr :=
  .op verusLoc StrataOp.seqEmpty.cid (some (seqTy polyTy))

/-- The vstd functions `seqPrim` interprets. Spelled out separately so
    that a declaration can be suppressed (`krate`) on exactly the names an
    application of which never survives into Core. -/
private def seqPrimNames : List String :=
  [ "vstd::t%slice::spec_slice_len",
    "vstd::t%slice::spec_slice_index",
    "vstd::t%slice::spec_slice_update",
    s!"{seqPath}::empty", s!"{seqPath}::len", s!"{seqPath}::index",
    s!"{seqPath}::update", s!"{seqPath}::push", s!"{seqPath}::add" ]

/-- Whether every application of `fn` is replaced by a Core sequence
    operation, so `fn` needs no Core declaration of its own. -/
private def isSeqPrim (fn : String) : Bool := seqPrimNames.contains fn

/-- Map each Verus type to a Core sort. -/
private def sortOf : Typ → LMonoTy
  | .bool => .bool
  | .int _ => .int
  | .decorate _ t => sortOf t
  | .typParam _ => polyTy
  | .datatype path args =>
      -- Special case `vstd::seq::Seq`, as explained above
    if path == seqPath then seqTy polyTy
      -- Normal datatypes
      -- Every *type argument* is `Poly`, so the type can be instantiated generically.
    else .tcons (dtOf path).sort.name (args.map fun _ => polyTy)
  | .slice _ => seqTy polyTy
  | .mutRef _ => .tcons (Ident.prelude .mutRef).name [polyTy]
  | .fnDef path _ _ => fnDefTy path
  -- Which type an associated type stands for is not known here, so it is
  -- erased exactly as a type parameter is.
  | .projection _ _ _ => polyTy
  -- An array is a sequence, exactly as a slice is; its length lives in
  -- its type invariant (`hasTypeAxioms`), not its sort.
  | .array _ _ => seqTy polyTy
  -- Never a value's type: a const generic is only ever a type argument.
  | .constInt _ => polyTy
  -- A pointer *is* its `PtrData`, so it shares that sort.
  | .ptr _ => .tcons (Ident.item ptrDataPath).name [polyTy]
  -- Which type the metadata is depends on the pointee, so it is erased
  -- exactly as an associated type is.
  | .pointeeMetadata _ => polyTy
  -- An opaque sort per arity: the argument and result types are erased, so
  -- two spec functions of the same arity share a sort.
  | .specFn args _ => specFnTy args.length

/-- `sortOf`, in the error monad the rest of the translation runs in. It
    cannot actually fail: with all type arguments erased there is no type
    this translation has no sort for. -/
private def typ (t : Typ) : Except Err LMonoTy := .ok (sortOf t)

/-- The stub for an undeclared callee `fn`, called with `nTy` type
    arguments at values of these types: one stub per Core signature, since
    a stub is not polymorphic and a generic callee may be called at several
    sorts. Named from the signature, so the call site and the declaration
    (`stubFuncs`, `stubProcs`) agree. -/
private def stubName (fn : String) (nTy : Nat) (argTys : List Typ)
    (resTy : Option Typ) : Ident :=
  Ident.stubAt fn nTy (argTys.map sortOf) (resTy.map sortOf)

/-- An integer type as `typeTag` writes it. -/
private def intKey : IntRange → String
  | .int => "int" | .nat => "nat" | .u w => s!"u{w}" | .i w => s!"i{w}"
  | .usize => "usize" | .isize => "isize" | .char => "char"

/-- A decoration as a `typeTag` head. -/
private partial def decorationTag (typeTag : Typ → String) : Decoration → String
  | .ref => "ref"
  | .box a => match a with | some a => s!"box[{typeTag a}]" | none => "box"
  | .rc a => match a with | some a => s!"rc[{typeTag a}]" | none => "rc"
  | .arc a => match a with | some a => s!"arc[{typeTag a}]" | none => "arc"
  | .ghost => "ghost"
  | .tracked => "tracked"
  | .never => "never"
  | .constPtr => "constptr"

/-- A Verus type written out unambiguously, for `witnessId`: each kind of
    type has its own head, a path is kept as written, and every argument
    list is bracketed, so two distinct types never render alike --
    `Foo<u8>` is `dt:m::Foo<int:u8>` and a struct `Foo_u8` is
    `dt:m::Foo_u8<>`. It is not an identifier; `Local.witness` makes it
    one. -/
private partial def typeTag : Typ → String
  | .bool => "bool"
  | .int r => s!"int:{intKey r}"
  | .typParam n => s!"tp:{n}"
  | .decorate d inner => s!"{decorationTag typeTag d}<{typeTag inner}>"
  | .slice elem => s!"slice<{typeTag elem}>"
  | .mutRef inner => s!"mutref<{typeTag inner}>"
  | .datatype path args => s!"dt:{path}<{String.intercalate "," (args.map typeTag)}>"
  | .fnDef path args _ => s!"fndef:{path}<{String.intercalate "," (args.map typeTag)}>"
  | .projection tr n args =>
    s!"assoc:{tr}#{n}<{String.intercalate "," (args.map typeTag)}>"
  | .constInt n => s!"const:{n}"
  | .array e l => s!"array<{typeTag e},{typeTag l}>"
  | .ptr t => s!"ptr<{typeTag t}>"
  | .pointeeMetadata t => s!"pointee_metadata<{typeTag t}>"
  | .specFn args ret =>
    s!"specfn{args.length}<{String.intercalate "," ((args ++ [ret]).map typeTag)}>"

/-! ### `box`/`unbox`, keyed on the type's *head*

We need a `box`/`unbox` pair for every Core sort that is used
to represent a Verus value, so that any type can be represented
generically.

A pair is named after the type's head and takes that head's
type arguments as leading `VerusType` values: `box!dt!tuple$1(ty!0, x!0)`,
`box!dt!tuple$2(ty!0, ty!1, x!0)`, `box!fndef!t.t$Tr.foo(ty!0, x!0)`. A head
with no arguments takes the value alone, `box!int(x!0)`.

Note that if two types share a sort (like `u8` and `u16` and `&u8` all
getting mapped to Core's `Int` type), we can can use the same `box`/`unbox`
pair for them. (Though `has_type` will be different, since different int types
carry different range invariants. So for example `box!int(300)` would satisfy
`verus!has_type(ty!U(16), _)` but not `verus!has_type(ty!U(8), _)`).)

Since `&T` always gets the same sort for `T`, and similarly for any other
"decoration" type, decorations are always ignored for the sake of boxing and unboxing.
(In Verus's IR, the coercions between types that differ only in decoration
are always implicit anyway; so if we tried to represent them with different sorts,
everything would break.)
-/

/-- A Verus type split into the key naming its `box`/`unbox` pair and the
    type arguments that pair takes.

    Decorations are erased, as they are by `sortOf`, so `X` and `&X` share
    a pair. -/
private def boxKey : Typ → Head × List Typ
  | .bool => (.bool, [])
  -- Every integer type is Core's `int`, so all share one pair; their
  -- ranges are `has_type`'s (`polyAxiomsAt`).
  | .int _ => (.int, [])
  -- unreachable: a bare type parameter is already a `Poly`, so
  -- `boxIfNeeded` never asks for its pair.
  | .typParam n => (.tyParam n, [])
  | .decorate _ inner => boxKey inner
  | .slice elem => (.slice, [elem])
  | .mutRef inner => (.mutRef, [inner])
  | .datatype path args => (.dt path, args)
  | .fnDef path args _ => (.fnDef path, args)
  -- unreachable for the same reason as a type parameter: erased to
  -- `Poly`, so never boxed.
  | .projection tr n _ => (.assoc tr n, [])
  | .array e l => (.array, [e, l])
  | .ptr t => (.dt ptrDataPath, [t])
  -- unreachable: erased, so never boxed.
  | .pointeeMetadata _ => (.pointeeMetadata, [])
  -- unreachable: not a value's type.
  | .constInt n => (.constInt n, [])
  | .specFn args ret => (.specFn args.length, args ++ [ret])

private def boxAt (t : Typ) : Ident := .box (boxKey t).1
private def unboxAt (t : Typ) : Ident := .unbox (boxKey t).1

/-- The head's type arguments, as the `VerusType` values its `box`/`unbox`
    pair takes ahead of the value. -/
private def boxTyArgs (t : Typ) : List Core.Expression.Expr :=
  (boxKey t).2.map typeExpr

/-- `box_<head>(tyargs…, x)` — the value `x`, of Verus type `t`, erased to
    `Poly`. -/
private def polyBox (t : Typ) (x : Core.Expression.Expr) :
    Core.Expression.Expr :=
  callFn (boxAt t) (boxTyArgs t ++ [x])

/-- `unbox_<head>(tyargs…, p)` — `p` read back at Verus type `t`. -/
private def polyUnbox (t : Typ) (p : Core.Expression.Expr) :
    Core.Expression.Expr :=
  callFn (unboxAt t) (boxTyArgs t ++ [p])

/-- Declarations for `has_type` and `has_resolved`. -/
private def hasTypeDecls : List Core.Decl :=
  ([hasTypeName, hasResolvedName].map fun n =>
    Core.Decl.func
      { name := n.cid, typeArgs := [], isConstr := false,
        inputs := [(gid .ty, verusTypeTy), (gid .p, polyTy)],
        output := .bool, body := none } ∅)

/-- The box/unbox pair at one sort. -/
private def polyDeclsAt (t : Typ) : List Core.Decl :=
  -- One leading `VerusType` input per type argument of the head, so that
  -- one pair serves every instantiation (`boxKey`).
  let tyIns := (List.range (boxKey t).2.length).map fun i =>
    (gid .ty i, verusTypeTy)
  [ Core.Decl.func
      { name := (boxAt t).cid, typeArgs := [], isConstr := false,
        inputs := tyIns ++ [(gid .x, sortOf t)], output := polyTy,
        body := none } ∅,
    Core.Decl.func
      { name := (unboxAt t).cid, typeArgs := [], isConstr := false,
        inputs := tyIns ++ [(gid .p, polyTy)], output := sortOf t,
        body := none } ∅ ]

/-- A `&mut T`'s `T`. -/
private def mutRefInner? : Typ → Option Typ
  | .mutRef inner => some inner
  | _ => none

/-- A spec function type's arity. -/
private def specFnArity? : Typ → Option Nat
  | .specFn args _ => some args.length
  | _ => none

/-- An integer type's range. -/
private def intRange? : Typ → Option IntRange
  | .int r => some r
  | _ => none

/-- Is this a slice or vstd's `Seq`, which share Core's `Sequence`? -/
private def isSliceOrSeq : Typ → Bool
  | .slice _ => true
  | .datatype p _ => p == seqPath
  | _ => false

/-- Is this an array type? -/
private def isArrayTyp : Typ → Bool
  | .array _ _ => true
  | _ => false

/-- Is this type a bare type parameter, ignoring decorations? -/
private def isTypParam (t : Typ) : Bool :=
  match t.core with
  | .typParam _ => true
  -- An associated type and a pointee's metadata are erased to `Poly` as
  -- well (`sortOf`), so every place that asks "is this already a `Poly`?"
  -- must say yes for them too.
  | .projection _ _ _ | .pointeeMetadata _ => true
  | .bool | .int _ | .decorate _ _ | .datatype _ _ | .slice _
  | .mutRef _ | .fnDef _ _ _ | .constInt _ | .array _ _ | .ptr _
  | .specFn _ _ => false

/-- Box `e`, whose Verus type is `t`, unless it is already a `Poly` (which
    it is exactly when `t` is a type parameter: those positions are erased,
    so nothing there was ever native). -/
private def boxIfNeeded (t : Typ) (e : Core.Expression.Expr) :
    Core.Expression.Expr :=
  if isTypParam t then e else polyBox t e

/-- Read `e`, a `Poly`, back at its Verus type `t`. -/
private def unboxIfNeeded (t : Typ) (e : Core.Expression.Expr) :
    Core.Expression.Expr :=
  if isTypParam t then e else polyUnbox t e

/-! ### Type invariants

Every Verus type `t` is mapped to a some Core sort `s`, but (depending on `t`)
the valid domain for variables of type `t` may be a subset of valid `s` values.
Thus for each type we also describe a "type invariant" as predicate over `s`:
 * A `nat` becomes Core's `int` and is required to be `>= 0`
 * a `u8` also becomes an `int` and is required to be in the range `[0, 256)`
 * an array `[T; N]` is a `Sequence`, so it needs an invariant that the length is `N`

 We also need a way to talk about the type invariant generically, so we have
 a function `has_type : VerusType -> Poly -> Bool` where `has_type(t, x)` means:
 * `x` can unbox to a value in the sort of `t` AND
 * that value satisfies the type invariant for `t`.
 -/

/-! ### Type predicates at a value's own sort

A value at its native sort -- a `u8` at `int`, a datatype at its Core
datatype -- has its type invariant stated by a predicate *on that sort*,
one per head type whose invariant says anything:

```
function has_type!u!8 (x!0 : int) : bool { 0 <= x!0 && x!0 <= 255 }
function has_type!dt!t.t$Pair (tp!T : verus!VerusType, x!0 : t.t$Pair verus!Poly) : bool;
axiom [def!has_type!dt!t.t$Pair]: forall tp!T, x!0 :: { has_type!dt!t.t$Pair(tp!T, x!0) }
  has_type!dt!t.t$Pair(tp!T, x!0) <==>
    has_type!u!8(t.t$Pair..Pair.a!(x!0)) && verus!has_type(tp!T, t.t$Pair..Pair.b!(x!0))
```

Many types are "structural", meaning their type invariants are just
the conjunction of the type invariants of their children:
* A datatype predicate is just its fields' predicates
  (using the generic `has_type` for fields that are erased to `Poly`)
* A slice/sequence predicate is the predicate of all its elements
* An array predicate is the sequence predicate plus the length being
  the expected length.
 -/

/-- The type predicate of an integer type. -/
private def intHasTypeName (r : IntRange) : Ident := .hasType (.int (intKind r))

/-- The type predicate of a datatype. -/
private def dtHasTypeName (path : String) : Ident :=
  .hasType (dtOf path).predHead

/-- The type predicate of a slice, and of vstd's `Seq`. -/
private def seqHasTypeName : Ident := .hasType .slice

/-- The type predicate of an array. -/
private def arrayHasTypeName : Ident := .hasType .array

/-- The type predicate of an `n`-argument spec function. -/
private def specFnHasTypeName (n : Nat) : Ident := .hasType (.specFn n)

mutual

/-- Is `t`'s type invariant trivial, i.e. does every value of its sort
    satisfy it? `int`, `bool`, function items and const generics are; a
    datatype is when every field's type is (looked up in `dts`, `seen`
    being the datatypes already being looked through), and a raw pointer
    when its data datatype is. `Seq`, every other integer type, and types
    erased to `Poly` are not. -/
private partial def typInvTrivial (dts : String → Option Datatype)
    (seen : List String) (t : Typ) : Bool :=
  match t.core with
  | .int r => r == .int
  | .bool | .fnDef _ _ _ | .constInt _ => true
  | .datatype path _ => path != seqPath && dtInvTrivial dts seen path
  | .ptr _ => dtInvTrivial dts seen ptrDataPath
  | .typParam _ | .decorate _ _ | .slice _ | .mutRef _
  | .projection _ _ _ | .array _ _ | .specFn _ _ | .pointeeMetadata _ => false

/-- `typInvTrivial` of a declared datatype: is every field's invariant
    trivial? A datatype already being looked through counts as trivial,
    since any invariant it has is found on the path that first reached
    it, and so does one `dts` does not declare. -/
private partial def dtInvTrivial (dts : String → Option Datatype)
    (seen : List String) (path : String) : Bool :=
  if seen.contains path then true else
  match dts path with
  | none => true
  | some d => d.variants.all fun v =>
    v.fields.all fun (_, ft) => typInvTrivial dts (path :: seen) ft
end

/-- Type invariant for a value of Verus type `t` when represented as `Poly`.
    This returns `None` if the type has a trivial type invariant,
    so this is only useful if you already know that the given value
    unboxes to the right sort. -/
private def hasTypeGuardPoly (dts : String → Option Datatype) (t : Typ)
    (p : Core.Expression.Expr) : Option Core.Expression.Expr :=
  if typInvTrivial dts [] t then none
  else some (polyHasType (typeExpr t.core) p)

/-- Does a declared datatype get a type predicate? -/
private def hasTypePred (dts : String → Option Datatype) (path : String) :
    Bool :=
  path != seqPath && (dts path).isSome && !dtInvTrivial dts [] path

/-- An integer value's type invariant, by its type predicate; `none` for
    `int`, which has none. -/
private def intGuard (t : Typ) (e : Core.Expression.Expr) :
    Option Core.Expression.Expr :=
  match t.core with
  | .int r => if r == .int then none else some (callFn (intHasTypeName r) [e])
  | .bool | .typParam _ | .decorate _ _ | .datatype _ _ | .slice _
  | .mutRef _ | .fnDef _ _ _ | .projection _ _ _ | .constInt _
  | .array _ _ | .ptr _ | .specFn _ _ | .pointeeMetadata _ => none

/-- The typing fact for `e`, a value of type `t` at `t`'s own sort: its
    type predicate, `has_type` when `t` is erased to `Poly`, or `none`
    when `t` has no invariant at all. -/
private def typeGuard (dts : String → Option Datatype) (t : Typ)
    (e : Core.Expression.Expr) : Option Core.Expression.Expr :=
  match t.core with
  | .int _ => intGuard t e
  | .bool | .fnDef _ _ _ | .constInt _ => none
  | .typParam _ | .projection _ _ _ | .pointeeMetadata _ =>
    some (polyHasType (typeExpr t.core) e)
  -- The `&mut` pair is always declared where a `&mut` is used, and always
  -- has a predicate; `has_type` stands in should it not be.
  | .mutRef a =>
    if hasTypePred dts mutRefName then
      some (callFn (dtHasTypeName mutRefName) [typeExpr a, e])
    else some (polyHasType (typeExpr t.core) (boxIfNeeded t.core e))
  | .datatype path [a] =>
    if path == seqPath then some (callFn seqHasTypeName [typeExpr a, e])
    else if hasTypePred dts path then
      some (callFn (dtHasTypeName path) [typeExpr a, e])
    else none
  | .datatype path args =>
    if hasTypePred dts path then
      some (callFn (dtHasTypeName path) (args.map typeExpr ++ [e]))
    else none
  | .slice a => some (callFn seqHasTypeName [typeExpr a, e])
  | .array a n => some (callFn arrayHasTypeName [typeExpr a, typeExpr n, e])
  | .ptr a =>
    if hasTypePred dts ptrDataPath then
      some (callFn (dtHasTypeName ptrDataPath) [typeExpr a, e])
    else none
  | .specFn args ret =>
    some (callFn (specFnHasTypeName args.length)
      (args.map typeExpr ++ [typeExpr ret, e]))
  | .decorate _ _ => none   -- unreachable: `t.core` has none

/-- The Verus type a datatype's predicate is the predicate *of*: the `&mut`
    pair's is `&mut T`, every other one's is the datatype itself. -/
private def dtSelfTy (d : Datatype) : Typ :=
  if d.name == mutRefName then .mutRef (.typParam (d.typParams.headD "T"))
  else .datatype d.name (d.typParams.map (.typParam ·))

/-! ### Resolution predicates at a value's own sort

`has_resolved` has the same shape as `has_type`: a predicate per head on
the head's native sort, wherever resolution can say anything, with a
defining equivalence and a bridge from `has_resolved` (`resolvePredAxioms`).
Many more types are trivial here: a value holding no `&mut` has nothing to
resolve -- every integer type, `bool`, a function item, a spec function --
and neither does anything behind a decoration other than `Box` and
`Tracked` (`resolvesThrough`). A `&mut`'s predicate is the prophecy being
fulfilled, plus the referent's own resolution; a datatype's is its
fields'; a slice's, `Seq`'s and array's is their elements'. -/

/-- The resolution predicate of a datatype (the `&mut` pair included). -/
private def dtHasResolvedName (path : String) : Ident :=
  .hasResolved (dtOf path).predHead

/-- The resolution predicate of a slice, a `Seq` and an array. -/
private def seqHasResolvedName : Ident := .hasResolved .slice

mutual
/-- Can resolving a value of `t` say anything -- does it hold a `&mut`
    resolution passes through to? A type erased to `Poly` might. An opaque
    datatype -- one with no declaration -- counts as not. -/
private partial def resolveNontrivial (dts : String → Option Datatype)
    (seen : List String) (t : Typ) : Bool :=
  match t with
  | .decorate d inner => resolvesThrough d && resolveNontrivial dts seen inner
  | .int _ | .bool | .fnDef _ _ _ | .constInt _ | .specFn _ _ => false
  | .mutRef _ => true
  | .slice e | .array e _ => resolveNontrivial dts seen e
  | .datatype path [e] =>
    if path == seqPath then resolveNontrivial dts seen e
    else dtResolveNontrivial dts seen path
  | .datatype path _ => dtResolveNontrivial dts seen path
  | .ptr _ => dtResolveNontrivial dts seen ptrDataPath
  | .typParam _ | .projection _ _ _ | .pointeeMetadata _ => true

/-- `resolveNontrivial` of a declared datatype: does a field's resolution
    say anything? A datatype already being looked through counts as not,
    as in `dtInvTrivial`. -/
private partial def dtResolveNontrivial (dts : String → Option Datatype)
    (seen : List String) (path : String) : Bool :=
  if seen.contains path then false else
  match dts path with
  | none => false
  | some d => d.variants.any fun v =>
    v.fields.any fun (_, ft) => resolveNontrivial dts (path :: seen) ft
end

/-- Does a declared datatype get a resolution predicate? -/
private def hasResolvedPred (dts : String → Option Datatype) (path : String) :
    Bool :=
  path != seqPath && (dts path).isSome &&
    (path == mutRefName || dtResolveNontrivial dts [] path)

/-- The `has_resolved` predicate for the given type. -/
private partial def resolveGuard (dts : String → Option Datatype) (t : Typ)
    (e : Core.Expression.Expr) : Option Core.Expression.Expr :=
  if !resolveNontrivial dts [] t then none else
  match t with
  | .decorate _ inner => resolveGuard dts inner e
  | .typParam _ | .projection _ _ _ | .pointeeMetadata _ =>
    some (polyHasResolved (typeExpr t) e)
  -- The `&mut` pair is always declared where a `&mut` is used;
  -- `has_resolved` stands in should it not be.
  | .mutRef a =>
    if hasResolvedPred dts mutRefName then
      some (callFn (dtHasResolvedName mutRefName) [typeExpr a, e])
    else some (polyHasResolved (typeExpr t) (boxIfNeeded t.core e))
  | .slice a | .array a _ => some (callFn seqHasResolvedName [typeExpr a, e])
  | .datatype path args =>
    if path == seqPath then
      some (callFn seqHasResolvedName [typeExpr (args.headD t), e])
    else if hasResolvedPred dts path then
      some (callFn (dtHasResolvedName path) (args.map typeExpr ++ [e]))
    else none
  | .ptr a =>
    if hasResolvedPred dts ptrDataPath then
      some (callFn (dtHasResolvedName ptrDataPath) [typeExpr a, e])
    else none
  | .bool | .int _ | .fnDef _ _ _ | .constInt _ | .specFn _ _ => none

/-- vstd's *uninterpreted* sequence and slice primitives, given their Core
    sequence meaning. `ety` is the type the call site expects of the
    result; each argument comes with its own Verus type.

    Verus has a bunch of uninterpreted functions and axioms over them that
    give meanings to slices and to `Seq`. (See `vstd/slice.rs` and
    `vstd/seq.rs`.) For slices this is partially because Verus has to
    coerce a slice type `[T]` to a sequence type.

    Here, both `[T]` and `Seq<T>` lower directly to a Core `Sequence`, so
    Verus's library functions that have an obvious lowering into Core's
    `Sequence` operators are given that lowering.
    are assigned that meaning. The rest
    of vstd's sequence API (`Seq::new`, `Seq::subrange`, …) stays
    uninterpreted, and we reason about them broadcast axioms defined in vstd.

    A Core sequence holds `Poly` elements (recall `sortOf` erases every type
    argument), so a value entering an element slot is boxed at its own type
    and one coming out is read back at `ety`. -/
private def seqPrim (fn : String) (ety : Typ)
    (args : List (Typ × Core.Expression.Expr)) :
    Except Err (Option Core.Expression.Expr) :=
  -- A value going into an element slot, boxed at its own type.
  let elem := fun ((t, e) : Typ × Core.Expression.Expr) => boxIfNeeded t e
  -- An element coming out, read back at the expected type.
  let out := unboxIfNeeded ety
  match fn, args with
  | "vstd::t%slice::spec_slice_len", [(_, s)] => .ok (some (seqLength s))
  | "vstd::t%slice::spec_slice_index", [(_, s), (_, i)] =>
    .ok (some (out (seqSelect s i)))
  | "vstd::t%slice::spec_slice_update", [(_, s), (_, i), v] =>
    .ok (some (seqUpdate s i (elem v)))
  | "vstd::t%seq::t%Seq::empty", [] => .ok (some seqEmpty)
  | "vstd::t%seq::t%Seq::len", [(_, s)] => .ok (some (seqLength s))
  | "vstd::t%seq::t%Seq::index", [(_, s), (_, i)] =>
    .ok (some (out (seqSelect s i)))
  | "vstd::t%seq::t%Seq::update", [(_, s), (_, i), v] =>
    .ok (some (seqUpdate s i (elem v)))
  | "vstd::t%seq::t%Seq::push", [(_, s), v] =>
    .ok (some (seqBuild s (elem v)))
  | "vstd::t%seq::t%Seq::add", [(_, s1), (_, s2)] =>
    .ok (some (seqAppend s1 s2))
  | _, _ =>
    if isSeqPrim fn then
      .error (.internal s!"{fn} is interpreted as a Core sequence \
        operation, but this log applies it to {args.length} arguments")
    else .ok none

/-- `*e` — the value the reference holds at this point, at the referent's
    own type `refTy`. -/
private def mutRefCur (refTy : Typ) (e : Core.Expression.Expr) :
    Core.Expression.Expr :=
  unboxIfNeeded refTy (mutRefCurRaw e)

/-- `*final(e)` — the prophesied value, at the referent's own type. -/
private def mutRefFut (refTy : Typ) (e : Core.Expression.Expr) :
    Core.Expression.Expr :=
  unboxIfNeeded refTy (mutRefFutRaw e)

/-- Build a Core datatype declaration from a VIR datatype. An
    external_body / opaque datatype (no visible constructors) becomes a
    Core *abstract* type (`TypeDecl.con`) — an uninterpreted sort.
    This is common for standard library types (like `Vec`) or for types
    whose implementation is private from our perspective.
-/
private def datatypeDef (d : Datatype) : Except Err Core.TypeDecl := do
  let sort := (dtOf d.name).sort
  if d.variants.isEmpty then
    return .con { name := sort.name, params := d.typParams.map tyVar }
  let constrs ← d.variants.mapM fun v => do
    let args ← v.fields.mapM fun (fname, ty) => do
      return (fieldName v.name fname, (← typ ty))
    return ({ name := (ctorOf d.name v.name).cid, args,
              testerName := tester sort (ctorOf d.name v.name) } :
              Lambda.LConstr Unit)
  if h : constrs.length != 0 then
    .ok (.data [{ name := sort.name,
                  typeArgs := d.typParams.map tyVar,
                  constrs, constrs_ne := h }])
  else
    -- Unreachable: the empty case returned above, and `mapM` preserves
    -- length, so `constrs` is non-empty here. The branch exists only to
    -- discharge `constrs_ne`; a Verus datatype with no variants is the
    -- abstract type above, not an error.
    .error (.internal s!"datatype {d.name}: no constructor built from \
      {d.variants.length} variant(s)")

/-- Do any of these types mention a `&mut`? Gates the declaration. -/
private def usesMutRef : Typ → Bool
  | .mutRef _ => true
  | .datatype _ args => args.attach.any fun ⟨a, _⟩ => usesMutRef a
  | .slice elem => usesMutRef elem
  | .decorate _ t => usesMutRef t
  | .fnDef _ args _ | .projection _ _ args =>
    args.attach.any fun ⟨a, _⟩ => usesMutRef a
  | .array e _ => usesMutRef e
  | .ptr t | .pointeeMetadata t => usesMutRef t
  | .specFn args ret =>
    (args.attach.any fun ⟨a, _⟩ => usesMutRef a) || usesMutRef ret
  | .bool | .int _ | .typParam _ | .constInt _ => false

/-! ### Clips

A clip to `nat`, to `char` or to a signed width reads its operand more than
once. Clips nest (a sum of `nat`s clips at every `+`), so writing the
operand out at each place would make the term exponential in the depth of
the nesting. Each is therefore a function of the prelude, applied to the
operand once. -/

private def natClipName : Ident := .prelude .natClip
private def charClipName : Ident := .prelude .charClip
private def signedWrapName : Ident := .prelude .signedWrap

/-- `if e < lo then lo else e`. -/
private def clampBelow (lo : Int) (e : Core.Expression.Expr) : Core.Expression.Expr :=
  .ite verusLoc (numBin .Lt e (.intConst verusLoc lo)) (.intConst verusLoc lo) e

/-- `e` clamped into the `char` range:
    * values less than `0` go to `0`
    * values above `0x10FFFF` go to `0x10FFFF`
    * a surrogate value goes down to `surrogateLo - 1`, the scalar value just below the gap.

    Verus's own `charClip` is uninterpreted apart from mapping into the range
    and fixing every value already in it, which this satisfies.
    Technically, Verus's `charClip` is "unspecified" for values outside the valid `char`
    ranges, so our definition is stronger, but it is consistent with Verus's.
  -/
private def charClamp (e : Core.Expression.Expr) : Core.Expression.Expr :=
  let hi : Int := 0x10FFFF
  let inGap := bin (.bool .And) (numBin .Le (.intConst verusLoc surrogateLo) e)
    (numBin .Le e (.intConst verusLoc surrogateHi))
  clampBelow 0 <|
    .ite verusLoc (numBin .Lt (.intConst verusLoc hi) e) (.intConst verusLoc hi) <|
      .ite verusLoc inGap (.intConst verusLoc (surrogateLo - 1)) e

/-- The three clip functions:
    * `nat_clip(x) = if x < 0 then 0 else x`
    * `char_clip(x)`, which is `charClamp`
    * `signed_wrap(x, n)`, for `x` in `[0, n)`: `x` in the lower half of the range and
      `x - n` in the upper half. -/
private def clipDecls : List Core.Decl :=
  let x : Core.Expression.Expr := .fvar verusLoc (gid .x) none
  let n : Core.Expression.Expr := .fvar verusLoc (gid .n) none
  let fn := fun (name : Ident) (inputs : List Gen) (body : Core.Expression.Expr) =>
    Core.Decl.func
      { name := name.cid, typeArgs := [], isConstr := false,
        inputs := inputs.map fun b => (gid b, .int), output := .int,
        body := some body } ∅
  [ fn natClipName [.x] (clampBelow 0 x),
    fn charClipName [.x] (charClamp x),
    fn signedWrapName [.x, .n]
      (.ite verusLoc (numBin .Lt (numBin .Add x x) n) x (numBin .Sub x n)) ]

/-- `e` clipped to `nat`. -/
private def natClip (e : Core.Expression.Expr) : Core.Expression.Expr :=
  callFn natClipName [e]

/-- `e` clipped to `char`. -/
private def charClip (e : Core.Expression.Expr) : Core.Expression.Expr :=
  callFn charClipName [e]

/-- Signed truncation to `b` bits: with `r := iv mod 2^b` (euclidean, non-negative),
    the value is `r` below the sign boundary and `r - 2^b` above it. -/
private def signedWrap (iv : Core.Expression.Expr) (b : Nat) : Core.Expression.Expr :=
  let m : Core.Expression.Expr := .intConst verusLoc (2 ^ b)
  callFn signedWrapName [numBin .Mod iv m, m]

/-! ## Expressions -/

/-- `let x = v in body` as `(fun x => body) v`, with `x` closed into a de
    Bruijn index. -/
private def mkLet (n : String) (ty : LMonoTy) (v body : Core.Expression.Expr) :
    Core.Expression.Expr :=
  .app verusLoc (.abs verusLoc (vid n).name (some ty) (closeFvar (vid n) 0 body)) v

/-! ### Triggers

Every quantifier gets a `:pattern` unless leaving it out is deliberate.
Without one the solver picks its own, and an axiom whose binders all sit
under a `box!…(...)` -- most of them, since boxing is how a generic
position is erased -- gets matched over every tuple of boxed values, which
diverges on a problem full of them (see `docs/DesignNotes.md`). Verus
patterns every quantifier in its own queries; this follows suit, and the
exceptions are listed under *Triggers* in `docs/VerusFrontend.md`.

The pattern is almost always the axiom's left-hand side -- the application
the axiom defines or the predicate it characterizes -- which is also what
Verus's prelude picks. Where no single term covers every binder, the
pattern is a group of terms that together do. -/

/-- The names bound by the `.quant` and `.abs` nodes of `e`. -/
private def boundNames : Core.Expression.Expr → List String
  | .quant _ _ n _ tr b => n :: (boundNames tr ++ boundNames b)
  | .abs _ n _ b => n :: boundNames b
  | .app _ f a => boundNames f ++ boundNames a
  | .ite _ c t e => boundNames c ++ boundNames t ++ boundNames e
  | .eq _ a b => boundNames a ++ boundNames b
  | _ => []

/-- Fails unless the binders of a quantifier have distinct names, and none
    of them is bound again inside `body` or `trigger`. `closeFvar` closes a
    binder *by name*, so of two binders named alike the inner one captures
    the outer one's occurrences too: a translated
    `forall|a, b| f(a, b) == f(b, a)` would come out as
    `forall a, b :: f(b, b) == f(b, b)`, and a quantifier over `x!0` built
    inside another over `x!0` whose body mentions the outer one would bind
    that mention to itself. By the time the outer quantifier is closed the
    inner one has already captured, so any inner binder of an outer
    binder's name is refused. The names are injective (`Names`) and Verus
    renumbers a shadowing SST binder (`x` inside `x` is `x$0`), so a name
    bound twice is a bug here. -/
private def distinctBinders (binders : List (Core.CoreIdent × LMonoTy))
    (trigger : List (List Core.Expression.Expr)) (body : Core.Expression.Expr) :
    Except Err Unit := do
  let names := binders.map (·.1.name)
  if let some n := names.find? (fun n => names.count n > 1) then
    throw (.internal s!"two binders of one quantifier are both named {n}")
  let inner := boundNames body ++ (trigger.flatten.flatMap boundNames)
  if let some n := names.find? (inner.contains ·) then
    throw (.internal s!"a quantifier binding {n} contains another binding {n}")

/-- `∀`/`∃` over binders given as identifiers, with an explicit trigger: a
    list of `:pattern` groups, each a list of pattern terms, written with
    the binders as free variables.

    The trigger hangs off the *innermost* binder, the only node where every
    binder is in scope. Core's `Factory.quant` then coalesces the chain
    into one SMT `forall`. A binder named like another, or like one bound
    inside `body`, is an internal error (`distinctBinders`). -/
def mkQuantIT (qk : Lambda.QuantifierKind)
    (binders : List (Core.CoreIdent × LMonoTy))
    (trigger : List (List Core.Expression.Expr))
    (body : Core.Expression.Expr) : Except Err Core.Expression.Expr := do
  distinctBinders binders trigger body
  match binders.reverse with
  | [] => return body
  | (n, ty) :: outerRev =>
    -- The spine Core's encoder decomposes (`isCoreTriggerListExpr`):
    -- `Triggers.addGroup` over `TriggerGroup.addTrigger`. Built by name
    -- rather than through `Core.Factory.mkTriggerExpr`, which this module
    -- does not import.
    let group := fun (ts : List Core.Expression.Expr) =>
      ts.foldl (fun g t => callOp .triggerGroupAddTrigger [t, g])
        (.op verusLoc StrataOp.triggerGroupEmpty.cid none)
    let tr := (trigger.map group).foldl
      (fun gs g => callOp .triggersAddGroup [g, gs])
      (.op verusLoc StrataOp.triggersEmpty.cid none)
    let inner : Core.Expression.Expr :=
      .quant verusLoc qk n.name (some ty) (closeFvar n 0 tr) (closeFvar n 0 body)
    return outerRev.foldl (fun acc (m, mty) =>
      .quant verusLoc qk m.name (some mty) (LExpr.noTrigger verusLoc) (closeFvar m 0 acc))
      inner

/-- `mkQuantIT` with one single-term pattern, which is the common case. -/
private def mkQuantI1 (qk : Lambda.QuantifierKind)
    (binders : List (Core.CoreIdent × LMonoTy))
    (pat : Core.Expression.Expr) (body : Core.Expression.Expr) :
    Except Err Core.Expression.Expr :=
  mkQuantIT qk binders [[pat]] body

/-! #### Verus's own triggers

Verus picks a trigger for every quantifier it emits -- the terms a
`#[trigger]` or `#![trigger …]` names, or ones it infers where nothing is
named -- and SST lists them on the quantifier (`ExpX.quant`) and on a
broadcast lemma's axiom. They are better than anything inferable here, so
each group is translated like any other term and becomes a `:pattern`.

A group can come out not mentioning every binder: Verus's `Seq::len(A, s)`
is Core's built-in `Sequence.length(s)`, which has no place for `A`. Such a
group is still emitted, as Verus gave it, and a solver then chooses for
itself; see *Triggers* in `docs/VerusFrontend.md`.
(TODO: this is probably problematic, revisit this)
-/

/-- `mkQuantI1` for generated binders. -/
private def mkQuant1 (qk : Lambda.QuantifierKind)
    (binders : List (Gen × LMonoTy)) (pat : Core.Expression.Expr)
    (body : Core.Expression.Expr) : Except Err Core.Expression.Expr :=
  mkQuantI1 qk (binders.map fun (b, ty) => (gid b, ty)) pat body

/-- `∀`/`∃` over binders given as identifiers, with *no* trigger. Only for
    the quantifiers deliberately left unpatterned (see *Triggers* in
    `docs/VerusFrontend.md`); every other quantifier takes one through
    `mkQuantIT`. Checks its binders as `mkQuantIT` does. -/
def mkQuantI (qk : Lambda.QuantifierKind)
    (binders : List (Core.CoreIdent × LMonoTy))
    (body : Core.Expression.Expr) : Except Err Core.Expression.Expr := do
  distinctBinders binders [] body
  return binders.foldr (fun (n, ty) acc =>
    .quant verusLoc qk n.name (some ty) (LExpr.noTrigger verusLoc)
      (closeFvar n 0 acc)) body

/-- The `i`th type parameter of a head's generic instance (`headGeneric`).
    `%` is not a character of a Rust identifier, so this is no Verus type
    parameter's name. -/
private def headParam (i : Nat) : String := s!"%h{i}"

/-- `t`'s head with every type argument replaced by a fresh type
    parameter, and those parameters' names: the *generic* instance of the
    head, which `boxKey` keys the same as `t`. A nullary head comes back
    unchanged, with no parameters. -/
private def headGeneric (t : Typ) : Typ × List String :=
  let ps := fun (n : Nat) => (List.range n).map headParam
  let tp := fun (n : String) => (Typ.typParam n)
  match t.core with
  | .slice _ => (.slice (tp (headParam 0)), ps 1)
  | .mutRef _ => (.mutRef (tp (headParam 0)), ps 1)
  | .ptr _ => (.ptr (tp (headParam 0)), ps 1)
  | .array _ _ => (.array (tp (headParam 0)) (tp (headParam 1)), ps 2)
  | .datatype path args =>
    (.datatype path ((ps args.length).map tp), ps args.length)
  | .fnDef path args r =>
    (.fnDef path ((ps args.length).map tp) r, ps args.length)
  | .specFn args _ =>
    let n := args.length
    (.specFn ((ps n).map tp) (tp (headParam n)), ps (n + 1))
  | c@.bool | c@(.int _) | c@(.typParam _) | c@(.decorate _ _)
  | c@(.projection _ _ _) | c@(.constInt _) | c@(.pointeeMetadata _) => (c, [])

/-- Axioms for the `box`/`unbox` "round trips".

    One pair per head type `H`, quantified over its type arguments.

    ```
    axiom [box_unbox!H]: forall ty…, x :: { box!H(ty…, x) }  unbox!H(ty…, box!H(ty…, x)) == x
    axiom [unbox_box!H]: forall ty…, p :: { verus!has_type(ty!H(ty…), p) }
      verus!has_type(ty!H(ty…), p) ==> box!H(ty…, unbox!H(ty…, p)) == p
    ```
  -/
private def polyRoundTripAt (head : Typ) : Except Err (List Core.Decl) := do
  let (g, ps) := headGeneric head
  let key := (boxKey g).1
  let tyBinders := ps.map fun n => (tyId n, verusTypeTy)
  let x : Core.Expression.Expr := .fvar verusLoc (gid .x) none
  let p : Core.Expression.Expr := .fvar verusLoc (gid .p) none
  let gE := typeExpr g
  let coreTy ← typ g
  -- On the `box` application, as Verus's `prelude_unbox_box_*` is: it
  -- fires wherever a boxed value exists, which is where it is needed.
  let boxUnbox := Core.Decl.ax
    { name := (Ident.boxRoundTrip key).name,
      e := ← mkQuantI1 .all (tyBinders ++ [(gid .x, coreTy)]) (polyBox g x)
            (.eq verusLoc (polyUnbox g (polyBox g x)) x) } ∅
  -- The integer types share one head, so the guarded direction has no one
  -- type to be guarded at: it is stated per integer type instead
  -- (`polyAxiomsAt`).
  if let .int _ := g.core then return [boxUnbox]
  return [
    boxUnbox,
    -- Only for a `Poly` that *is* an erased value of the type; unguarded it
    -- would be false, since several Verus types share one Core sort (`u32`
    -- and `int` are both `int`). On the guard, as Verus's
    -- `prelude_box_unbox_*` is.
    Core.Decl.ax
      { name := (Ident.unboxRoundTrip key).name,
        e := ← mkQuantI1 .all (tyBinders ++ [(gid .p, polyTy)])
              (polyHasType gE p)
              (bin (.bool .Implies) (polyHasType gE p)
                (.eq verusLoc (polyBox g (polyUnbox g p)) p)) } ∅ ]

/-- The per-type axioms at one ground type: the leaf `has_type`
    equivalence and an integer type's guarded round trip. The other round
    trips are per head (`polyRoundTripAt`). -/
private def polyAxiomsAt (t : Typ) (coreTy : LMonoTy) (i : Nat) :
    Except Err (List Core.Decl) := do
  -- `has_type` at a *leaf*: the kinds `hasTypeAxioms` has no structural
  -- case for, where the type predicate (`intGuard`) is the whole
  -- invariant. An equivalence, not just the forward implication, because
  -- an axiom guarded on `has_type` of a boxed integer has to be able to
  -- discharge the guard from the native value's range.
  let tE := typeExpr t
  let x : Core.Expression.Expr := .fvar verusLoc (gid .x) none
  let p : Core.Expression.Expr := .fvar verusLoc (gid .p) none
  let leafHasType ← match t.core with
    | .bool | .int _ | .fnDef _ _ _ => do
      pure [ Core.Decl.ax
          { name := (Ident.boxHasType i).name,
            e := ← mkQuant1 .all [(.x, coreTy)]
                  (polyHasType tE (polyBox t x))
                  (bin (.bool .Equiv) (polyHasType tE (polyBox t x))
                    ((intGuard t x).getD (.true verusLoc))) } ∅ ]
    | .typParam _ | .decorate _ _ | .datatype _ _ | .slice _ | .mutRef _
    | .projection _ _ _ | .constInt _ | .array _ _ | .ptr _
    | .specFn _ _ | .pointeeMetadata _ => pure []
  -- An integer type's guarded round trip: every integer type shares
  -- `box!int`, so `has_type` at *this* type is the guard, once per type.
  -- Unguarded it would be false -- not every `Poly` is a boxed integer.
  -- The other round trips hold at every instantiation of a head, so they
  -- are stated once per head (`polyRoundTripAt`). And its bridge to the
  -- type predicate, which a datatype's has once per head
  -- (`typePredAxioms`).
  let intRoundTrip ← match t.core with
    | .int _ => do
      let roundTrip := Core.Decl.ax
          { name := (Ident.unboxInt i).name,
            e := ← mkQuantI1 .all [(gid .p, polyTy)] (polyHasType tE p)
                  (bin (.bool .Implies) (polyHasType tE p)
                    (.eq verusLoc (polyBox t (polyUnbox t p)) p)) } ∅
      let bridge ← (intGuard t (polyUnbox t p)).toList.mapM fun g => do
        return Core.Decl.ax
          { name := (Ident.intBridge i).name,
            e := ← mkQuantI1 .all [(gid .p, polyTy)] (polyHasType tE p)
                  (bin (.bool .Implies) (polyHasType tE p) g) } ∅
      pure (roundTrip :: bridge)
    | .bool | .typParam _ | .decorate _ _ | .datatype _ _ | .slice _
    | .mutRef _ | .fnDef _ _ _ | .projection _ _ _ | .constInt _
    | .array _ _ | .ptr _ | .specFn _ _ | .pointeeMetadata _ => pure []
  return leafHasType ++ intRoundTrip

/-! ### Height: the order a recursion decreases in

`decreases_to!(x => y)` is VIR's `HeightCompare`, and it does not compare
values -- it compares *heights*, the well-founded order a structural
recursion goes down. A sequence's height is above its elements', a
datatype's above its fields'.

See [the Verus reference](https://verus-lang.github.io/verus/guide/reference-decreases-to.html#semantics)
for the official semantics.

Verus usually encodes this using Z3's `partial-order` feature,
but it has an alternate encoding as an opaque type with axioms,
which is compatible with CVC5. Our encoding here is based on the latter.
(See `vir/src/prelude.rs` in Verus.)

* `height_partial_order` is declared outright and made reflexive,
  antisymmetric and transitive;
* `height_lt(x, y)` is that order, strictly;
* `height_lt(height(box!int(a)), height(box!int(b)))` is `0 <= a < b`,
  which is what makes a recursion on a `nat` work.

Everything else -- that a sequence decreases to its elements, a slice to
its view -- arrives as a vstd broadcast lemma stated with `decreases_to!`,
so it becomes an axiom here like any other broadcast conclusion. -/

/-- The opaque sort heights live in. -/
private def heightTy : LMonoTy := .tcons (Ident.prelude .height).name []

/-- `height(p)`: the height of an erased value. -/
private def heightFnName : Ident := .prelude .heightFn

/-- `height_lt(x, y)`: strictly below in the height order. -/
private def heightLtName : Ident := .prelude .heightLt

/-- The partial order `height_lt` is the strict part of. Declared here
    rather than taken from the solver, which is what Verus does for cvc5. -/
private def heightOrderName : Ident := .prelude .heightOrder

/-- `height_rec_fun(p)`: the height a field *holding a recursive function*
    contributes. Uninterpreted, as in Verus -- it exists so that such a
    field can be given a height below its owner's without the function
    itself having one. -/
private def heightRecFunName : Ident := .prelude .heightRecFun

private def heightOf (p : Core.Expression.Expr) : Core.Expression.Expr :=
  callFn heightFnName [p]

/-- `Height`, the functions over it, and Verus's cvc5 axioms.
    `hasIntBox` says whether the module declared `int`'s `box`/`unbox`
    pair, which the integer-height axiom names. -/
private def heightDecls (hasIntBox : Bool) : Except Err (List Core.Decl) := do
  let x : Core.Expression.Expr := .fvar verusLoc (gid .x) none
  let y : Core.Expression.Expr := .fvar verusLoc (gid .y) none
  let z : Core.Expression.Expr := .fvar verusLoc (gid .z) none
  let cur : Core.Expression.Expr := .fvar verusLoc (gid .cur) none
  let prev : Core.Expression.Expr := .fvar verusLoc (gid .prev) none
  let po := fun (a b : Core.Expression.Expr) => callFn heightOrderName [a, b]
  let lt := fun (a b : Core.Expression.Expr) => callFn heightLtName [a, b]
  -- A recursion on an integer decreases when it goes down towards zero.
  -- `box!int` and not a per-width box: Verus states this at its one
  -- integer box, and `int` is the type a `decreases` clause is at.
  let intLt ← if !hasIntBox then pure [] else do
    pure [ Core.Decl.ax
        { name := (Ident.prelude .heightLtInt).name,
          e := ← mkQuantI1 .all [(gid .cur, .int), (gid .prev, .int)]
                (lt (heightOf (polyBox (.int .int) cur))
                    (heightOf (polyBox (.int .int) prev)))
                (bin (.bool .Equiv)
                  (lt (heightOf (polyBox (.int .int) cur))
                      (heightOf (polyBox (.int .int) prev)))
                  (bin (.bool .And) (numBin .Le (.intConst verusLoc 0) cur)
                    (numBin .Lt cur prev))) } ∅ ]
  return [ Core.Decl.type (.con { name := (Ident.prelude .height).name, params := [] }) ∅,
    Core.Decl.func
      { name := cid heightFnName, typeArgs := [], isConstr := false,
        inputs := [(gid .p, polyTy)], output := heightTy,
        body := none } ∅,
    Core.Decl.func
      { name := cid heightLtName, typeArgs := [], isConstr := false,
        inputs := [(gid .x, heightTy), (gid .y, heightTy)],
        output := .bool, body := none } ∅,
    Core.Decl.func
      { name := cid heightOrderName, typeArgs := [], isConstr := false,
        inputs := [(gid .x, heightTy), (gid .y, heightTy)],
        output := .bool, body := none } ∅,
    Core.Decl.func
      { name := cid heightRecFunName, typeArgs := [], isConstr := false,
        inputs := [(gid .p, polyTy)], output := polyTy, body := none } ∅,
    Core.Decl.ax
      { name := (Ident.prelude .heightOrderReflexive).name,
        e := ← mkQuantI1 .all [(gid .x, heightTy)] (po x x) (po x x) } ∅,
    Core.Decl.ax
      { name := (Ident.prelude .heightOrderAntisymmetric).name,
        e := ← mkQuantIT .all [(gid .x, heightTy), (gid .y, heightTy)]
              [[po x y, po y x]]
              (bin (.bool .Implies) (bin (.bool .And) (po x y) (po y x))
                (.eq verusLoc x y)) } ∅,
    Core.Decl.ax
      { name := (Ident.prelude .heightOrderTransitive).name,
        e := ← mkQuantIT .all
              [(gid .x, heightTy), (gid .y, heightTy), (gid .z, heightTy)]
              [[po x y, po y z]]
              (bin (.bool .Implies) (bin (.bool .And) (po x y) (po y z))
                (po x z)) } ∅,
    Core.Decl.ax
      { name := (Ident.prelude .heightLtIsStrict).name,
        e := ← mkQuantI1 .all [(gid .x, heightTy), (gid .y, heightTy)]
              (lt x y)
              (bin (.bool .Equiv) (lt x y)
                (bin (.bool .And) (po x y)
                  (un (.bool .Not) (.eq verusLoc x y)))) } ∅,
    ] ++ intLt

/-- `verus!seq_update`'s declaration and the three axioms that characterize
    it (see above). The length axiom is unconditional
    -- an out-of-range update preserves the length, which is what vstd's own
    `lemma_seq_update_len` says -- and the two selection axioms are guarded
    by the bounds, so nothing is claimed about an out-of-range element. -/
private def seqUpdateDecls : Except Err (List Core.Decl) := do
  let seqPolyTy := seqTy polyTy
  let s : Core.Expression.Expr := .fvar verusLoc (gid .s) none
  let i : Core.Expression.Expr := .fvar verusLoc (gid .i) none
  let n : Core.Expression.Expr := .fvar verusLoc (gid .n) none
  let v : Core.Expression.Expr := .fvar verusLoc (gid .v) none
  let upd := seqUpdate s i v
  -- `0 <= x && x < length(s)`
  let inBounds (x : Core.Expression.Expr) : Core.Expression.Expr :=
    bin (.bool .And) (numBin .Le (.intConst verusLoc 0) x)
      (numBin .Lt x (seqLength s))
  return [ Core.Decl.func
      { name := cid seqUpdateName, typeArgs := [], isConstr := false,
        inputs := [(gid .s, seqPolyTy), (gid .i, .int),
                   (gid .v, polyTy)],
        output := seqPolyTy, body := none } ∅,
    -- length(update(s, i, v)) == length(s)
    Core.Decl.ax
      { name := (Ident.prelude .seqUpdateLength).name,
        e := ← mkQuant1 .all [(.s, seqPolyTy), (.i, .int), (.v, polyTy)]
              (seqLength upd)
              (.eq verusLoc (seqLength upd) (seqLength s)) } ∅,
    -- 0 <= i < length(s) ==> select!(update(s, i, v), i) == v
    Core.Decl.ax
      { name := (Ident.prelude .seqUpdateSame).name,
        e := ← mkQuant1 .all [(.s, seqPolyTy), (.i, .int), (.v, polyTy)]
              (seqSelect upd i)
              (bin (.bool .Implies) (inBounds i)
                (.eq verusLoc (seqSelect upd i) v)) } ∅,
    -- 0 <= n < length(s) && n != i ==> select!(update(s, i, v), n) == select!(s, n)
    Core.Decl.ax
      { name := (Ident.prelude .seqUpdateOther).name,
        e := ← mkQuant1 .all [(.s, seqPolyTy), (.i, .int), (.v, polyTy),
                            (.n, .int)]
              (seqSelect upd n)
              (bin (.bool .Implies)
                (bin (.bool .And) (inBounds n)
                  (un (.bool .Not) (.eq verusLoc n i)))
                (.eq verusLoc (seqSelect upd n) (seqSelect s n))) } ∅ ]

/-- Does this trait carry specification data? `Sized` and friends do not. -/
private def traitHasSpec : TraitId → Bool
  | .path _ => true
  | _ => false

/-- The opaque sort of a trait's specification witness. -/
private def traitSpecSort (path : String) : Ident := .traitSpec path

/-- The bounds that carry a witness: those on a data-carrying trait. A
    `Sizedness` bound has no witness sort, so it contributes nothing to a
    signature. -/
private def witnessBounds (bs : List GenericBound) : List GenericBound :=
  bs.filter (traitHasSpec ·.trait)

/-- The Core type of a bound's witness. -/
private def witnessTy (b : GenericBound) : LMonoTy :=
  match b.trait with
  | .path p => .tcons (traitSpecSort p).name []
  -- unreachable: `witnessBounds` keeps only `.path` bounds
  | _ => polyTy

/-- A bound written out unambiguously (`typeTag`): the trait, then its
    arguments. -/
private def boundTag (b : GenericBound) : String :=
  let t := match b.trait with
    | .path p => p
    | .sized => ":sized"
    | .metaSized => ":metasized"
  s!"{t}<{String.intercalate "," (b.args.map typeTag)}>"

/-- The parameter holding a bound's witness. Named from the trait *and* the
    types it is applied to, so two bounds on the same trait at different
    types get distinct parameters -- `T: Tr` and `&T: Tr` included. -/
private def witnessId (b : GenericBound) : Core.CoreIdent :=
  (Local.witness (boundTag b)).cid

/-- The witness parameters a bounded declaration binds, after its
    `VerusType` parameters and before its value parameters. -/
private def witnessParams (bs : List GenericBound) :
    List (Core.CoreIdent × LMonoTy) :=
  (witnessBounds bs).map fun b => (witnessId b, witnessTy b)

/-- The constant naming an `impl`'s specification witness. An impl generic in
    its own parameters has one witness per instantiation, so the constant
    takes those types. -/
private def implWitnessName (implPath : String) : Ident := .implWitness implPath

/-- Combine two partial instantiations of an impl's type parameters. A
    parameter bound in both must be bound to the same type, or the pattern
    does not match. If a parameter appears in both input lists, they
    must agree on the instantiation. -/
private def mergeSubst (a b : List (String × Typ)) :
    Option (List (String × Typ)) :=
  if b.all (fun (n, ty) => (a.lookup n).all (· == ty)) then some (a ++ b)
  else none

/-- Match an impl's `trait_typ_args` pattern against an instantiated bound,
    returning the instantiation of the impl's own type parameters. Matching
    is one-way: the pattern may contain the impl's type parameters, the
    target may not. -/
private partial def matchImplArg (implParams : List String) :
    Typ → Typ → Option (List (String × Typ))
  | .typParam n, t =>
    if implParams.contains n then some [(n, t)]
    else match t with
      | .typParam m => if m == n then some [] else none
      | .bool | .int _ | .decorate _ _ | .datatype _ _ | .slice _
      | .mutRef _ | .fnDef _ _ _ | .projection _ _ _ | .constInt _
      | .array _ _ | .ptr _ | .specFn _ _ | .pointeeMetadata _ => none
  -- The decorations must agree, and an allocator is matched like any
  -- other argument: `impl<F, A> … for Box<F, A>` covers `Box<F, Global>`.
  | .decorate d p, .decorate d' t => do
    let a ← match decorationAllocator d, decorationAllocator d' with
      | some pa, some ta =>
        if decorationKind d == decorationKind d' then
          matchImplArg implParams pa ta
        else none
      | none, none => if d == d' then some [] else none
      | _, _ => none
    mergeSubst a (← matchImplArg implParams p t)
  | .slice p, .slice t => matchImplArg implParams p t
  | .mutRef p, .mutRef t => matchImplArg implParams p t
  | .bool, .bool => some []
  | .int r, .int r' => if r == r' then some [] else none
  | .datatype p ps, .datatype q ts =>
    if p != q || ps.length != ts.length then none
    else (ps.zip ts).foldl (fun acc (pp, tt) => do
      let a ← acc
      let b ← matchImplArg implParams pp tt
      mergeSubst a b) (some [])
  | .array pe pl, .array te tl => do
    let a ← matchImplArg implParams pe te
    let b ← matchImplArg implParams pl tl
    mergeSubst a b
  | .constInt m, .constInt n => if m == n then some [] else none
  | .ptr p, .ptr t => matchImplArg implParams p t
  | .pointeeMetadata p, .pointeeMetadata t => matchImplArg implParams p t
  | .projection p pn ps, .projection q qn ts =>
    if p != q || pn != qn || ps.length != ts.length then none
    else (ps.zip ts).foldl (fun acc (pp, tt) => do
      let a ← acc
      let b ← matchImplArg implParams pp tt
      mergeSubst a b) (some [])
  -- The resolved implementation is not part of the type's identity: the
  -- impl is stated over the generic form (`resolved = None`) and matched
  -- against a call site that has settled on one, so comparing it would
  -- make every such match fail.
  | .fnDef p ps _, .fnDef q ts _ =>
    if p != q || ps.length != ts.length then none
    else (ps.zip ts).foldl (fun acc (pp, tt) => do
      let a ← acc
      let b ← matchImplArg implParams pp tt
      mergeSubst a b) (some [])
  | .bool, _ | .int _, _ | .decorate _ _, _ | .datatype _ _, _ | .slice _, _
  | .mutRef _, _ | .fnDef _ _ _, _ | .projection _ _ _, _ | .constInt _, _
  | .array _ _, _ | .ptr _, _ | .specFn _ _, _ | .pointeeMetadata _, _ =>
    none

/-- Does this impl satisfy the bound at these types, and if so at what
    instantiation of its own type parameters? -/
private def implMatches (ti : TraitImpl) (tr : TraitId) (args : List Typ) :
    Option (List (String × Typ)) :=
  match tr with
  | .path pth =>
    if ti.traitPath != pth || ti.traitTypArgs.length != args.length then none
    else (ti.traitTypArgs.zip args).foldl (fun acc (pat, t) => do
      let a ← acc
      let b ← matchImplArg ti.typParams pat t
      mergeSubst a b) (some [])
  | _ => none

/-! ## Spec closures

In Verus, a spec closure `|t: T| e` has type `SpecFn(T) -> U`, and the
natural lowering is a Core lambda coerced to the opaque spec-function
sort -- `coerce_to_spec_fn(fun t : T => e)`. Core has lambdas and would
accept that expression, but it cannot reach the solver: SMT-LIB has no
function sort, so Core's encoder rejects any lambda that survives to
encoding ("Lambda abstractions must be eliminated ... before SMT
encoding") and rejects a function with a function-typed parameter -- which
`coerce_to_spec_fn` would be. Only a lambda *redex* is eliminated, by the
`betaReduce` phase, and a lambda handed to a coercion is not a redex.

So the lambda is named instead, which is the same construction with the
coercion done at declaration time. Each closure in the source becomes one
Core constant of its spec-function sort, taking the variables it captures
as arguments, and one axiom saying what applying it does:

```
function closure!<span> (k?s : int) : specfn!1;

axiom [def!closure!<span>]:
  forall k?s : int, a!0 : verus!Poly ::
    apply!1(closure!<span>(k?s), a!0)
      == box!int(unbox!int(a!0) + k?s)
```

The equation is a definition, so it needs no guard: `apply` is
uninterpreted until this says otherwise, and an argument that is not an
erased value of the binder's type gets a well-defined junk result rather
than an inconsistency. What the closure's *type* claims is a separate
axiom, `has_type` at the spec-function type, which is what lets
extensionality and the application-typing axiom (*Spec functions*) see
it. -/

/-- The Core constant a closure lifts to, named after the source span --
    which is unique per occurrence (an inlined closure carries its call
    site's span, and a macro expansion's hygiene marker is part of the
    span), and is also what makes the name stable between the pass that
    declares the constant and the translation that applies it. -/
private def closureName (sp : VirSpan) : Ident := .closure sp.span

mutual

/-- The variables occurring free in an expression, in the order first
    seen. Binders -- `let`, a quantifier, a closure -- are removed, so
    what comes back is what an enclosing scope has to supply. -/
private partial def freeVarsExp : Exp → List String
  | .mk _ _ x =>
    match x with
    | .var v | .varLoc v | .varAtPre v => [v]
    | .unary _ e | .unaryOpr _ e | .loc e => freeVarsExp e
    | .binary _ l r | .binaryOpr _ l r => freeVarsExp l ++ freeVarsExp r
    | .ite a b c => freeVarsExp a ++ freeVarsExp b ++ freeVarsExp c
    | .call _ _ args | .callReqEns _ _ args =>
      args.attach.flatMap fun ⟨a, _⟩ => freeVarsExp a
    | .callLambda f args =>
      freeVarsExp f ++ (args.attach.flatMap fun ⟨a, _⟩ => freeVarsExp a)
    | .ctor _ _ args => freeVarsExpPairs args
    | .letBind bs b =>
      -- A `let` binder scopes over the body *and* the later bindings, and
      -- removing it from both is what keeps a shadowed outer variable from
      -- being reported as captured.
      freeVarsExpPairs bs ++
        (freeVarsExp b).filter (fun v => !(bs.map (·.1)).contains v)
    | .quant _ bs b ts _ =>
      ((freeVarsExp b) ++ ts.attach.flatMap fun ⟨t, _⟩ => freeVarsExp t).filter fun v =>
        !(bs.map (·.1)).contains v
    | .lambda bs b =>
      (freeVarsExp b).filter fun v => !(bs.map (·.1)).contains v
    | _ => []

/-- `freeVarsExp` over a named-field payload (see `callsInExpPairs`). -/
private partial def freeVarsExpPairs : List (String × Exp) → List String
  | [] => []
  | (_, e) :: rest => freeVarsExp e ++ freeVarsExpPairs rest

end

/-- The type parameters a type mentions, in the order first seen. -/
private partial def typVarsOf : Typ → List String
  | .typParam n => [n]
  | .decorate d t =>
    ((decorationAllocator d).map typVarsOf).getD [] ++ typVarsOf t
  | .slice t | .mutRef t | .ptr t
  | .pointeeMetadata t => typVarsOf t
  | .datatype _ args | .fnDef _ args _ | .projection _ _ args =>
    args.flatMap typVarsOf
  | .array e l => typVarsOf e ++ typVarsOf l
  | .specFn args ret => (args ++ [ret]).flatMap typVarsOf
  | .bool | .int _ | .constInt _ => []

/-- Witness arguments that the trait spec function takes
    (or if this an exec function, then the arguments that the "ensures" spec function
    takes).

    Given a trait method like:

    ```
    trait Tr: Iterator {                       // supertrait: Self: Iterator
        fn m<B: Other>(&self, b: B) -> u8      // the method's own bound: B: Other
            ensures r == b.val();
    }
    ```

    there are 3 bounds in total: `Self: Tr`, `Self: Iterator`, and `B: Other`.
    In this case we would keep `Self: Tr` and `B: Other`.

    We keep `Self: Tr`, since this is the bound we're defining,
    and `B: Other` since the contract depends on it,
    but we don't need `Self: Iterator`
    since that already comes from the `Self: Tr` bound. -/
private def projBounds (traitPath : String) (f : Function) :
    List GenericBound :=
  match f.typBounds.find? (·.trait == .path traitPath) with
  | none => []
  | some own =>
    let traitParams := own.args.flatMap typVarsOf
    own :: (witnessBounds f.typBounds).filter fun b =>
      !(b.trait == own.trait && b.args == own.args) &&
        (b.args.flatMap typVarsOf).any (!traitParams.contains ·)

mutual

/-- The type parameters an expression mentions, in the order first seen. -/
private partial def typVarsInExp : Exp → List String
  | .mk _ ety x =>
    typVarsOf ety ++
    match x with
    | .unary _ e | .loc e => typVarsInExp e
    | .unaryOpr op e =>
      (match op with
       | .hasType t | .hasResolved t => typVarsOf t
       | _ => []) ++ typVarsInExp e
    | .binary _ l r => typVarsInExp l ++ typVarsInExp r
    | .binaryOpr op l r =>
      (match op with
       | .extEq _ t => typVarsOf t) ++ typVarsInExp l ++ typVarsInExp r
    | .ite a b c => typVarsInExp a ++ typVarsInExp b ++ typVarsInExp c
    | .call _ tys args | .callReqEns _ tys args =>
      tys.flatMap typVarsOf ++
        (args.attach.flatMap fun ⟨a, _⟩ => typVarsInExp a)
    | .callLambda f args =>
      typVarsInExp f ++ (args.attach.flatMap fun ⟨a, _⟩ => typVarsInExp a)
    | .ctor _ _ args => typVarsInExpPairs args
    | .letBind bs b => typVarsInExpPairs bs ++ typVarsInExp b
    | .quant _ bs b ts _ =>
      bs.flatMap (fun (_, t) => typVarsOf t) ++ typVarsInExp b ++
        ts.attach.flatMap fun ⟨t, _⟩ => typVarsInExp t
    | .lambda bs b =>
      bs.flatMap (fun (_, t) => typVarsOf t) ++ typVarsInExp b
    | .traitBound _ tys => tys.flatMap typVarsOf
    | .constTypBound t b => typVarsOf t ++ typVarsOf b
    | .typEqualityBound b => b.args.flatMap typVarsOf ++ typVarsOf b.typ
    | .constGeneric t => typVarsOf t
    | _ => []

/-- `typVarsInExp` over a named-field payload (see `callsInExpPairs`). -/
private partial def typVarsInExpPairs : List (String × Exp) → List String
  | [] => []
  | (_, e) :: rest => typVarsInExp e ++ typVarsInExpPairs rest

end

mutual

/-- The trait bounds an expression's calls need a witness for: a
    trait-method call that resolved to nothing takes the instance's
    witness, and so does a `call_requires`/`call_ensures`.

    Collected so that a lifted closure can take those witnesses as
    arguments. The bound's shape mirrors what the call translation builds
    (`Self%` first, then the trait's own arguments), because the two have
    to agree on which witness is meant. -/
private partial def boundsInExp (env : TEnv) : Exp → List GenericBound
  | .mk _ _ x =>
    match x with
    | .call fn tyArgs args =>
      (match (env.sig fn.target).map (·.kind) with
       | some (.traitMethodDecl traitPath) =>
         [{ trait := .path traitPath, args := tyArgs }]
       | _ => []) ++
        (args.attach.flatMap fun ⟨a, _⟩ => boundsInExp env a)
    | .callReqEns _ tyArgs args =>
      { trait := .path fnOnceTrait, args := tyArgs } ::
        (args.attach.flatMap fun ⟨a, _⟩ => boundsInExp env a)
    | .unary _ e | .unaryOpr _ e | .loc e => boundsInExp env e
    | .binary _ l r | .binaryOpr _ l r =>
      boundsInExp env l ++ boundsInExp env r
    | .ite a b c =>
      boundsInExp env a ++ boundsInExp env b ++ boundsInExp env c
    | .callLambda f args =>
      boundsInExp env f ++ (args.attach.flatMap fun ⟨a, _⟩ => boundsInExp env a)
    | .ctor _ _ args => boundsInExpPairs env args
    | .letBind bs b => boundsInExpPairs env bs ++ boundsInExp env b
    | .quant _ _ b ts _ =>
      boundsInExp env b ++ ts.attach.flatMap fun ⟨t, _⟩ => boundsInExp env t
    | .lambda _ b => boundsInExp env b
    | _ => []

/-- `boundsInExp` over a named-field payload (see `callsInExpPairs`). -/
private partial def boundsInExpPairs (env : TEnv) :
    List (String × Exp) → List GenericBound
  | [] => []
  | (_, e) :: rest => boundsInExp env e ++ boundsInExpPairs env rest

end

/-- The Core sort of a witness parameter, by identifier. -/
private def witnessSortsIn (k : KrateIx) : Core.CoreIdent → Option LMonoTy :=
  let tbl := (witnessBounds
      (k.functions.flatMap (·.typBounds) ++
        k.traits.flatMap (·.typBounds) ++
        k.traitImpls.flatMap (·.typBounds) ++
        k.assocTypeImpls.flatMap (·.typBounds))).map fun b =>
    (witnessId b, witnessTy b)
  fun w => (tbl.find? (·.1 == w)).map (·.2)

/-- The witness parameters a lifted closure takes: the identifiers the
    *resolved* witness of each bound its calls need actually refers to. -/
private def closureWitnesses (env : TEnv) (bnds : List GenericBound) :
    List Core.CoreIdent :=
  (bnds.flatMap fun b =>
    match env.witness b.trait b.args with
    | some w => freeIdents w
    | none => []).eraseDups

/-- Is this identifier a type parameter's (`tyId`) rather than a
    witness's (`witnessId`)? A resolved witness term carries both: an
    impl's witness takes its own type arguments too. -/
private def isTyParamId (w : Core.CoreIdent) : Bool :=
  Local.isTyParamName w.name

/-- The arguments a closure's lifted constant takes: all the captured
    variables including normal variables, type parameter variables,
    and witness variables. -/
private def closureArgs (env : TEnv) (binders : List (String × Typ))
    (body : Exp) :
    Except Err
      (List Core.CoreIdent × List Core.CoreIdent × List (String × Typ)) := do
  let tvs := (typVarsInExp body ++
    binders.flatMap (fun (_, t) => typVarsOf t)).eraseDups
  -- Deduplicated by witness identifier, which is the thing that has to be
  -- unique: two spellings of one bound would otherwise take two
  -- parameters of the same name.
  let bs := (boundsInExp env body).foldl (fun acc b =>
    if acc.any (fun a => witnessId a == witnessId b) then acc
    else acc ++ [b]) []
  let caps ←
    ((freeVarsExp body).filter (fun v => !(binders.map (·.1)).contains v))
      |>.eraseDups
      |>.mapM fun v =>
        match env.var v with
        | some t => .ok (v, t)
        | none => .error (.unsupported s!"a spec closure capturing {v}, \
            which is not a parameter or local of the enclosing function \
            (a closure nested in another closure, most likely)")
  -- A resolved witness term mentions type parameters as well as
  -- witnesses, and it may mention a type parameter the body's own types
  -- do not -- so the two lists are settled together rather than
  -- separately.
  let resolved := closureWitnesses env bs
  let tyIds := (tvs.map tyId ++ resolved.filter isTyParamId).eraseDups
  return (tyIds, resolved.filter (!isTyParamId ·), caps)

/-- The declaration of `dt` and of its variant `variant`; `what` names the
    use (`constructor V`, `field f`, `write to field f`) for the error. -/
private def variantDecl (dts : String → Option Datatype)
    (dt variant what : String) : Except Err (Datatype × DatatypeVariant) := do
  let some d := dts dt
    | .error (.unsupported s!"{what} of datatype {dt}, which this log \
        does not declare")
  let some vdef := d.variants.find? (·.name == variant)
    | .error (.unsupported s!"{what} of datatype {dt}, which declares \
        no variant {variant}; an abstract datatype declares none")
  return (d, vdef)

mutual

/-- The declared and actual type of a field. *Declared* is in terms of the
    datatype's own type parameters, which is what says whether the field is a
    `Poly`; *actual* substitutes the base's type arguments, which is what a
    coercion has to name. -/
private def fieldTys (dts : String → Option Datatype) (baseTy : Typ)
    (dt variant fld : String) : Except Err (Typ × Typ) := do
  let (d, vdef) ← variantDecl dts dt variant s!"field {fld}"
  let some (_, declared) := vdef.fields.find? (·.1 == fld)
    | .error (.internal s!"variant {variant} of {dt} has no field {fld}")
  let args := match baseTy.core with
    | .datatype _ args => args
    | .bool | .int _ | .typParam _ | .decorate _ _ | .slice _
    | .mutRef _ | .fnDef _ _ _ | .projection _ _ _ | .constInt _
    | .array _ _ | .ptr _ | .specFn _ _ | .pointeeMetadata _ => []
  return (declared, substTyp (d.typParams.zip args) declared)

/-- A bound's trait, as `Names` refers to it. -/
private def traitRef : TraitId → TraitRef
  | .sized => .sized
  | .metaSized => .metaSized
  | .path p => .path p

/-- The predicate naming a trait bound. -/
private def traitBoundName (t : TraitId) : Ident := (traitRef t).bound

/-- Is this type known to be `Sized`?

    For most types, yes, for slice types and dyn types, no.
    Be conservative and return `false` if we don't know.

    A struct is sized if and only if its last field is Sized.
    To determine if a struct is `Sized`, we recurse on the `sized_constraint`
    field in the VIR datatype entry. Recursion goes up to `fuel` and returns
    `false` if we run out of fuel. -/
private def isSized (dts : String → Option Datatype) : Nat → Typ → Bool
  | 0, _ => false
  | fuel + 1, t => isSizedAt (isSized dts fuel) t
where
  /-- One step: `rec` decides a datatype's constraint, which is a
      different (substituted) type and so spends fuel. -/
  isSizedAt (rec : Typ → Bool) : Typ → Bool
  | .datatype path args =>
    match dts path with
    | none => false
    | some d =>
      match d.sizedConstraint with
      | none => true
      | some c => rec (substTyp (d.typParams.zip args) c)
  | .slice _ => false
  | .typParam _ => false
  -- Not known: an associated type's sizedness comes from the bound its
  -- trait declares on it.
  | .projection _ _ _ => false
  -- An array of a sized type is sized, and its length is known.
  | .array e _ => isSizedAt rec e
  | .constInt _ => true
  -- A pointer is sized whether thin or fat.
  | .ptr _ => true
  -- PointeeMetadata is always sized
  | .pointeeMetadata _ => true
  -- A function item is zero-sized, which is still sized.
  -- A spec function is a ghost value of statically known layout.
  | .bool | .int _ | .decorate _ _ | .mutRef _
  | .specFn _ _ | .fnDef _ _ _ => true

/-- Whether a ground Verus type satisfies any built-in sizedness bound.
    `MetaSized` is weaker than `Sized` and holds of everything here --
    only `dyn Trait` and extern types fail it, and neither is ingested.

    A `path` bound is a real trait, whose instances are the `impl`s in the
    log, so nothing is claimed for it here. -/
private def satisfiesSizedness (dts : String → Option Datatype) :
    TraitId → Typ → Bool
  | .metaSized, _ => true
  | .sized, t => isSized dts 16 t
  | .path _, _ => false

/-- The last path segment, which is how a trait member is named inside its
    trait (`t::Tr::f` is `f` of `t::Tr`). -/
private def lastSegment (p : String) : String :=
  ((p.splitOn "::").getLast?).getD p

/-- The projection naming a trait member: a spec function's meaning, or an
    exec function's `ensures`. -/
private def traitMemberName (path member : String) (isSpec : Bool) : Ident :=
  if isSpec then .member path member else .memberEnsures path member

/-- `bound!Tr(args…)`. -/
private def traitBound (t : TraitId) (args : List Typ) :
    Core.Expression.Expr :=
  callFn (traitBoundName t) (args.map typeExpr)

/-- Coerce a value to `Poly` if necessary, e.g., when calling a generic
    function that takes a generic argument. -/
private def coerceArg (declared actual : Typ) (e : Core.Expression.Expr) :
    Except Err Core.Expression.Expr :=
  if isTypParam declared && !isTypParam actual then
    return polyBox actual e
  else return e

/-- Coerce a value to its native sort if necessary, e.g., when getting
    the return value from generic function. -/
private def coerceRet (declared actual : Typ) (e : Core.Expression.Expr) :
    Except Err Core.Expression.Expr :=
  if isTypParam declared && !isTypParam actual then
    return polyUnbox actual e
  else return e

/-- The witness arguments for a call: one per bound the callee declares,
    with each bound first substituted by the call's type arguments. An
    unresolved bound is reported, since a stub signature carries no bounds
    and so needs no witnesses. -/
private def witnessCallArgs (env : TEnv) (callee : Function)
    (tyArgs : List Typ) : Except Err (List Core.Expression.Expr) :=
  let θ := callee.typParams.zip tyArgs
  (witnessBounds callee.typBounds).mapM fun b =>
    let args := b.args.map (substTyp θ)
    match env.witness b.trait args with
    | some w => .ok w
    | none =>
      let tn := match b.trait with
        | .path pth => pth | .sized => "Sized" | .metaSized => "MetaSized"
      .error (.unsupported s!"a bound on {tn} that no impl in this log \
        satisfies and the caller cannot pass through")

/-- Coerce to or from Poly as needed -/
private def coerceVar (declared? : Option Typ) (ety : Typ)
    (e : Core.Expression.Expr) : Core.Expression.Expr :=
  match declared? with
  | some d =>
    if isTypParam ety && !isTypParam d then polyBox d e
    else if !isTypParam ety && isTypParam d then polyUnbox ety e
    else e
  | none => e

/-- Translate an SST expression.
    `ab` is the architecture word width (for `usize`/`isize` clips). -/
private def expr (ab : Nat) (env : TEnv) (cur : VarPos) :
    Exp → Except Err Core.Expression.Expr
  | e@(.mk _ ety x) =>
    match x with
    | .const (.bool b) => .ok (if b then .true verusLoc else .false verusLoc)
    | .const (.int i) => .ok (.intConst verusLoc i)
    | .var v | .varLoc v => .ok (coerceVar (env.var v) ety (.fvar verusLoc (cur v) none))
    -- `old(x)` is the pre-state value, which for a parameter is the
    -- procedure input — the name a contract uses, never the body copy.
    | .varAtPre v => .ok (coerceVar (env.var v) ety (.fvar verusLoc (vid v) none))
    | .loc l => expr ab env cur l
    | .call fn tyArgs args => do
      -- A call in expression position is a spec-function application:
      -- Verus never applies an exec function in spec position, and SST
      -- makes every exec/proof call a statement.
      let args0 ← exprs ab env cur args
      -- The callee to translate against, and the type arguments *it*
      -- declares. For a statically resolved trait method these come from
      -- the `(fun, typ_args)` pair the SST records for the resolution: the
      -- call's own `tyArgs` are the trait's and do not match the impl
      -- method's declaration.
      let target := fn.target
      let tyArgs' := fn.targetTypArgs tyArgs
      -- An interpreted sequence primitive is a Core sequence operation,
      -- not a Verus function: it takes no type arguments and no witnesses,
      -- and does its own element boxing from the actual argument types.
      match ← seqPrim target ety ((args.map (·.typ)).zip args0) with
      | some e => .ok e
      | none => do
        -- Box each argument the callee declares at a bare type parameter,
        -- and unbox the result if it returns one.
        let args' ← match env.sig target with
          | none => pure args0
          | some callee =>
            (callee.pars.zip (args.zip args0)).mapM fun (par, a, e) =>
              coerceArg par.typ a.typ e
        match env.sig target with
        | none =>
          -- An undeclared callee is stubbed with no bounds, so passes no
          -- witnesses here either; the stub is the one at this signature.
          .ok (callFn (stubName target tyArgs'.length (args.map (·.typ)) (some ety))
            (tyArgs'.map typeExpr ++ args'))
        | some callee =>
          match callee.kind with
          | .traitMethodDecl traitPath => do
            -- `Tr::m::<Self, …>(args)` → `Tr.m(Self, …, ws, args)`. This
            -- branch is only reached when the call resolved to *nothing*
            -- -- a resolution names an impl method, never the trait's own
            -- declaration -- so the call's own `tyArgs` is the trait
            -- method's list, and resolving its `projBounds` at it gives
            -- the witnesses: the impl at the caller's `Self`, and any
            -- bound of the method's own.
            let ws ← witnessCallArgs env
              { callee with typBounds := projBounds traitPath callee } tyArgs
            let projName := traitMemberName traitPath (lastSegment target) true
            -- The arguments are already boxed to match the projection's
            -- `Poly` parameters: `coerceArg` above boxes exactly the ones
            -- the callee declares at a type parameter, which is the same
            -- condition. Boxing again here boxed a `Poly`, which is what
            -- `box` takes an `int` for.
            let call := callFn projName (tyArgs.map typeExpr ++ ws ++ args')
            let ret := callee.ret.typ
            .ok (if isTypParam ret then unboxIfNeeded ety call else call)
          | _ => do
            let ws ← witnessCallArgs env callee tyArgs'
            let call := callFn (.item target)
              (tyArgs'.map typeExpr ++ ws ++ args')
            coerceRet callee.ret.typ ety call
    -- A bound is a proposition about types, so it lowers to the trait's
    -- bound predicate applied to the types as `VerusType` values.
    | .traitBound tr tys => .ok (traitBound tr tys)
    -- A const generic's value: read off the `ConstInt` its type carries.
    | .constGeneric t =>
      .ok (callId constIntN [typeExpr t])
    -- That value fits its declared integer type. Interpreted, since it is
    -- the same range condition any bounded integer carries.
    | .constTypBound t b =>
      .ok ((intGuard b
        (callId constIntN [typeExpr t])).getD
          (.true verusLoc))
    -- A type-equality bound, as Verus's `typ_equality_bound_to_air` states
    -- it: the associated type at those arguments is that type.
    | .typEqualityBound b => .ok (typEqProp b)
    -- The function item as a value: the one constant of its opaque sort.
    | .execFnByName path => .ok (callFn (.fnDefVal path) [])
    -- A spec closure: the constant it was lifted to (`closureDecls`),
    -- applied to the values it captures. The body is nowhere in sight
    -- here -- it is in the lifted constant's defining axiom.
    | .lambda bs body => do
      let (tyIds, wids, caps) ← closureArgs env bs body
      let tyArgs : List Core.Expression.Expr :=
        tyIds.map fun n => .fvar verusLoc n none
      -- The enclosing declaration's own witness parameters, which is what
      -- the body's resolved witnesses refer to (`closureWitnesses`).
      let wArgs : List Core.Expression.Expr :=
        wids.map fun w => .fvar verusLoc w none
      let capArgs : List Core.Expression.Expr :=
        caps.map fun (n, _) => .fvar verusLoc (cur n) none
      return callFn (closureName e.span) (tyArgs ++ wArgs ++ capArgs)
    -- Applying a spec-function value. The callee is opaque, so this is
    -- `apply<n>` at its arity, with every argument erased and the result
    -- read back at the type the application has.
    | .callLambda f args => do
      let .specFn ps _ := f.typ.core
        | .error (.unsupported s!"applying a value of type \
            {repr f.typ.core}, which is not a spec function")
      if ps.length != args.length then
        .error (.internal s!"a spec function of {ps.length} arguments \
          applied to {args.length}")
      let f' ← expr ab env cur f
      let args' ← exprs ab env cur args
      let boxed := ((args.map (·.typ)).zip args').map fun (t, e) =>
        boxIfNeeded t e
      return unboxIfNeeded ety (callFn (.specFnApply args.length)
        (f' :: boxed))
    -- `call_requires(f, args)` / `call_ensures(f, args, out)`: a bounded
    -- function, with the bound `F: FnOnce<Args>` supplying the witness
    -- that says what this particular callable promises. Every value
    -- argument is erased, as a type argument's would be.
    | .callReqEns ens typArgs args => do
      let args' ← exprs ab env cur args
      let boxed := ((args.map (·.typ)).zip args').map fun (t, e) =>
        boxIfNeeded t e
      match env.witness (.path fnOnceTrait) typArgs with
      | none =>
        .error (.unsupported s!"{(callReqEnsName ens).name} at a callable with no \
          {fnOnceTrait} instance in this log")
      | some w =>
        .ok (callFn (callReqEnsName ens)
          (typArgs.map typeExpr ++ [w] ++ boxed))
    | .ctor dt variant args => do
      -- SST lists the `(-> field e)` arguments in the order the source
      -- literal writes them (`S { b: 1, a: 2 }`; `S { v: 23, ..s }` puts
      -- the explicit fields first), so each argument is matched to its
      -- field by name and passed in declaration order, the order Core's
      -- generated constructor takes. For `struct S { a: int, b: int }`:
      --   `S { b: 1, a: 2 }`  ~>  `t_S_S(2, 1)`
      let (_, vdef) ← variantDecl env.dts dt variant s!"constructor {variant}"
      -- Implied by the count check and the lookup below, but names the
      -- offending field.
      if let some (f, _) := args.find? fun (f, _) =>
          !vdef.fields.any (·.1 == f) then
        .error (.internal s!"constructor {variant} of {dt} given the \
          undeclared field {f}")
      unless args.length == vdef.fields.length do
        .error (.internal s!"constructor {variant} of {dt} given \
          {args.length} arguments for its {vdef.fields.length} fields")
      let named := (args.map (·.1)).zip
        ((args.map (·.2.typ)).zip (← exprsPairs ab env cur args))
      -- A field declared at one of the datatype's type parameters holds a
      -- `Poly`, so the value going in is boxed at its own type.
      let args' ← vdef.fields.mapM fun (fn, decl) => do
        let some (t, e) := named.lookup fn
          | .error (.internal s!"constructor {variant} of {dt} given no \
              value for the field {fn}")
        coerceArg decl t e
      .ok (callFn (ctorOf dt variant) args')
    | .unary op a => unary ab env cur op a
    | .unaryOpr op a => unaryOpr ab env cur op a ety
    | .binary op l r => do
      let l' ← expr ab env cur l
      let r' ← expr ab env cur r
      -- Ambient bitwise: an uninterpreted per-operator function taking
      -- the operand width. Fully uninterpreted, so nothing about these
      -- operators can be proved. Verus's ambient encoding is the same,
      -- but it recovers the missing facts from `by(bit_vector)` queries,
      -- which this fragment does not ingest.
      -- TODO: These operators should not take the bitwidth.
      let ambientBit (op : Prelude) := do
        let (w, _) ← bvWidthC l.typ
        .ok (callFn (.prelude op) [.intConst verusLoc w, l', r'])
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
      | .eq => .ok (.eq verusLoc l' r')
      | .ne => .ok (un (.bool .Not) (.eq verusLoc l' r'))
      | .xor => .ok (un (.bool .Not) (.eq verusLoc l' r'))
      | .and => .ok (bin (.bool .And) l' r')
      | .or => .ok (bin (.bool .Or) l' r')
      | .implies => .ok (bin (.bool .Implies) l' r')
      -- A sequence's element type is a type argument, so the element read
      -- back out is a `Poly`; `ety` is what it should be read back at.
      | .index => .ok (unboxIfNeeded ety (seqSelect l' r'))
      -- `decreases_to!(r => l)`: heights, not values, so both operands are
      -- erased first. A field holding a recursive function goes through
      -- `height_rec_fun` on the way, which is what `recFunField` marks.
      | .heightCompare strictlyLt recFunField =>
        let lh := heightOf (boxIfNeeded l.typ.core l')
        let rp := boxIfNeeded r.typ.core r'
        let rh := heightOf
          (if recFunField then callFn heightRecFunName [rp] else rp)
        .ok (if strictlyLt then callFn heightLtName [lh, rh]
             else .eq verusLoc lh rh)
      | .bitAnd => ambientBit .bitAnd
      | .bitOr => ambientBit .bitOr
      | .bitXor => ambientBit .bitXor
      | .shr => ambientBit .bitShr
      | .shl width signExtend => do
        let w := width.bits ab
        -- TODO: This check is not necessary.
        let (tw, tSigned) ← bvWidthC ety
        unless tw == w && tSigned == signExtend do
          .error (.internal s!"Shl shifts within {w} bits with \
            sign-extend {signExtend}, but its result type {repr ety.core} \
            is {tw} bits with signedness {tSigned}")
        .ok (callFn (shlName signExtend) [.intConst verusLoc w, l', r'])
    | .binaryOpr (.extEq deep _) l r => do
      -- The compared type is carried by the operands, so the reserved
      -- function stays polymorphic and needs no instantiation here.
      return extEq deep (← expr ab env cur l) (← expr ab env cur r)
    | .ite c t f => do
      return .ite verusLoc (← expr ab env cur c) (← expr ab env cur t)
        (← expr ab env cur f)
    | .letBind bs body => do
      -- `let x = v in b` becomes `(fun x => b) v`. `sst::BndX::Let` binds
      -- a list, which nests innermost-first (see `mkLets`).
      let env' : TEnv := { env with var := (fun v =>
        match bs.lookup v with
        | some bound => some bound.typ
        | none => env.var v) }
      mkLets ab env cur bs (← expr ab env' cur body)
    | .quant k bs body trigs sizes => do
      let binders ← bs.mapM fun (n, t) => do return (n, ← typ t)
      let env' : TEnv := { env with var := (fun v =>
        match bs.lookup v with | some t => some t | none => env.var v) }
      let body' ← expr ab env' cur body
      -- A bound variable carries its type invariant, and dropping it is
      -- wrong in both directions: `forall |x: nat|` erases to a `forall`
      -- over all of `int`, which is *harder* to prove than what Verus
      -- wrote, and *stronger* than it wherever such a `forall` is
      -- assumed. So each binder is bounded by `has_type` at its own type:
      -- as a hypothesis under `forall`, as a conjunct under `exists`.
      let guards := bs.filterMap fun (n, t) =>
        typeGuard env.dts t (.fvar verusLoc (vid n) none)
      let guarded := match k, guards with
        | _, [] => body'
        | .forall', g :: gs =>
          bin (.bool .Implies)
            (gs.foldl (fun acc x => bin (.bool .And) acc x) g) body'
        | .exists', g :: gs =>
          (gs.foldl (fun acc x => bin (.bool .And) acc x) g
            |> fun all => bin (.bool .And) all body')
      -- Verus's own trigger groups.
      let pats := regroup sizes (← exprs ab env' cur trigs)
      mkQuantIT (match k with | .forall' => .all | .exists' => .exist)
        (binders.map fun (n, ty) => (vid n, ty)) pats guarded

/-- Translate an expression list left to right. -/
private def exprs (ab : Nat) (env : TEnv) (cur : VarPos) :
    List Exp → Except Err (List Core.Expression.Expr)
  | [] => pure []
  | e :: es => do
    let n ← expr ab env cur e
    return n :: (← exprs ab env cur es)

/-- `exprs` over a named-field payload (`ctor` fields). -/
private def exprsPairs (ab : Nat) (env : TEnv) (cur : VarPos) :
    List (String × Exp) → Except Err (List Core.Expression.Expr)
  | [] => pure []
  | (_, e) :: es => do
    let n ← expr ab env cur e
    return n :: (← exprsPairs ab env cur es)

/-- Wrap `body` in `bs`'s binders, the head of `bs` outermost, which is
    the nesting `sst::BndX::Let` means. The binder *values* are translated
    in `env`, not in the extended environment: SST names are unique, so a
    later value cannot capture an earlier binder.
    (TODO: This is false; SST names are not unique. Need to check that this
    properly handles shadowing.)
     -/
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
  | .clip range =>
    -- A truncating clip is Rust's wrapping cast/arithmetic. `nat` and
    -- `char` have no wrapping; Verus's `nClip`/`charClip` only promise a
    -- value in range that equals the operand whenever the operand is
    -- already in range, and clamping is such a value.
    let iv ← expr ab env cur a
    match range with
    | .int => return iv
    | .nat => return natClip iv
    | .char => return charClip iv
    | .u b => return numBin .Mod iv (.intConst verusLoc (2 ^ b))
    | .usize => return numBin .Mod iv (.intConst verusLoc (2 ^ ab))
    | .i b => return signedWrap iv b
    | .isize => return signedWrap iv ab
  | .bitNot w =>
    -- Flip every bit of the two's-complement representation (`-x - 1`),
    -- then clip to `w` bits when a width is given.
    let iv ← expr ab env cur a
    let flipped := numBin .Sub (.intConst verusLoc (-1)) iv
    match w with
    | none => return flipped
    | some b => return numBin .Mod flipped (.intConst verusLoc (2 ^ b))
  -- The two projections out of the prophecy pair. Both are ordinary
  -- selector applications, so the operand can be any expression of `&mut`
  -- type -- a variable, a field, the result of a call.
  | .mutRefCurrent =>
    -- The referent's type is what the projection yields, and it is what the
    -- `Poly` the pair stores has to be read back at.
    let some refTy := mutRefInner? a.typ.core
      | .error (.internal s!"`*e` applied at the non-reference type \
          {repr a.typ.core}")
    return mutRefCur refTy (← expr ab env cur a)
  | .mutRefFuture =>
    let some refTy := mutRefInner? a.typ.core
      | .error (.internal s!"`*final(e)` applied at the non-reference type \
          {repr a.typ.core}")
    return mutRefFut refTy (← expr ab env cur a)
  | .length => return seqLength (← expr ab env cur a)
  -- The term a height comparison's operand becomes (`heightCompare`).
  | .heightTrigger =>
    return heightOf (boxIfNeeded a.typ.core (← expr ab env cur a))
  | .castToInteger =>
    let iv ← expr ab env cur a
    match a.typ.core with
    -- At a concrete integer type the cast is the identity: every Verus
    -- integer type is already Core's `int`.
    | .int _ => return iv
    -- At a type parameter or an associated type the value is erased, so
    -- the integer has to be read back out of the `Poly`. Which integer
    -- type it was boxed at need not be known: every one boxes through
    -- `box!int`.
    | .typParam _ | .projection _ _ _ => return polyUnbox (.int .int) iv
    | other =>
      .error (.unsupported s!"`as int` at the non-integer type \
        {repr other}")

/-- `ast::UnaryOpr` applied to its operand. -/
private def unaryOpr (ab : Nat) (env : TEnv) (cur : VarPos) (op : UnOpr)
    (a : Exp) (resTy : Typ) : Except Err Core.Expression.Expr := do
  match op with
  | .isVariant dt v => return callId (testerRef dt v) [← expr ab env cur a]
  | .field dt v f => do
    -- The unchecked (bang) selector: SST's field read is total, with an
    -- unspecified value off-variant (a variant test guards every read
    -- that needs one, and a union read is refused by the reader).
    let sel := callId (selectorRef dt v f) [← expr ab env cur a]
    -- `resTy` is the type the read yields, which is what a `Poly` field has
    -- to be read back at.
    let (decl, _) ← fieldTys env.dts a.typ dt v f
    return if isTypParam decl then unboxIfNeeded resTy sel else sel
  | .hasType t => hasTypeCond ab env cur t a
  | .hasResolved t => hasResolvedCond ab env cur t a
  -- `arch_word_bits()` *is* the width, so it ignores its argument (VIR
  -- applies the operator to a placeholder).
  | .integerTypeBound .archWordBits => return .intConst verusLoc ab
  | .integerTypeBound k =>
    let name := match k with
      | .unsignedMax => unsignedMaxName
      | .signedMin => signedMinName
      | .signedMax => signedMaxName
      | .archWordBits => pow2Name   -- unreachable: handled above
    return callFn name [← expr ab env cur a]

/-- `HasType(t)(e)`: the typing fact of `e`, a value of type `t`
    (`typeGuard`), or `true` for a type with no invariant. SST asserts it
    as the overflow check of an arithmetic result, and assumes it of a
    `&mut` argument before a call. Every type has a case: a predicate whose
    meaning an axiom states, `has_type` of a `Poly`, or none because there
    is no invariant to check. -/
private def hasTypeCond (ab : Nat) (env : TEnv) (cur : VarPos) (t : Typ)
    (a : Exp) : Except Err Core.Expression.Expr := do
  return (typeGuard env.dts t (← expr ab env cur a)).getD (.true verusLoc)

/-- `HasResolved(t)(e)`: every mutable reference reachable in `e` has
    resolved. For a `&mut T` that is "the prophecy equals the current
    value" — the statement that fulfills the prophecy when the borrow
    expires. For a type with no mutable references it is trivially
    true.
    TODO: must be updated for generics
    -/
private def hasResolvedCond (ab : Nat) (env : TEnv) (cur : VarPos) (t : Typ)
    (a : Exp) : Except Err Core.Expression.Expr := do
  -- Unlike `HasType` this is only ever *assumed*, so a type with no case
  -- in `hasTypeAxioms` leaves it unconstrained rather than unsound -- and
  -- a type holding no `&mut` has nothing to say anyway.
  --
  -- At the type *with* its decorations, which `has_resolved` is not
  -- transparent to: resolving a `&&mut T` does not resolve the `&mut`.
  -- A type whose resolution says nothing resolves trivially.
  return (resolveGuard env.dts t (← expr ab env cur a)).getD (.true verusLoc)

end

/-- The variables a statement writes: assignment targets and call
    destinations. A write through `*p` names `p` (its running current is
    what changes). -/
private def assignedInStm : Stm → List String
  | .mk _ x =>
    match x with
    | .assign lhs _ => [lhs.place.root]
    | .call _ _ _ _ dest =>
      match dest with
      | some d => [d.place.root]
      | none => []
    | .ret _ _ => []
    | .breakOrContinue _ _ _ => []
    | .block ss => ss.attach.flatMap fun ⟨s, _⟩ => assignedInStm s
    | .ite _ t e =>
      assignedInStm t ++ (e.attach.map fun ⟨s, _⟩ => assignedInStm s).getD []
    | .deadEnd b => assignedInStm b
    | .loop _ _ pre _ b _ _ _ =>
      (pre.attach.flatMap fun ⟨s, _⟩ => assignedInStm s) ++ assignedInStm b
    | _ => []

/-! ## Statements -/

/-- What a `break` or `continue` needs to know about the loop it leaves.

    A loop translates to two labelled blocks (see the `.loop` case of
    `stm`): `brk` around the loop, `cont` around the body. A `break` is an
    `exit brk` and a `continue` an `exit cont` -- Core's `exit` leaves the
    named block from the current state, which is exactly the jump.

    `exitInvs` are what a `break` checks first: the loop's `at_exit`
    invariants for an isolated loop, none for a non-isolated one. -/
private structure LoopTarget where
  labelId : Nat
  brk : String
  cont : String
  exitInvs : List Core.Expression.Expr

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
  /-- The enclosing loops, innermost first, for resolving `break` and
      `continue` (`LoopTarget`). -/
  loops : List LoopTarget := []
  /-- Where the statement being translated is in the body: the indices of
      the statements enclosing it, outermost first. Unique per statement,
      so it names a call's temporary (`Local.callDest`). -/
  pos : List Nat := []

/-- The context of the `i`th statement under the current one. -/
private def Ctx.sub (c : Ctx) (i : Nat) : Ctx := { c with pos := c.pos ++ [i] }

/-! ## L-values

A write to an l-value *path* (`o.b.c = 7`, `(*o).a = 3`) is a functional
update of the variable at the path's root: rebuild each enclosing
constructor with one argument replaced, innermost first. That is how
`sst_to_air.rs` lowers it too, and it is the only option here — Core
generates constructors, testers and selectors from a datatype declaration,
but no field updater. -/

/-- The type of an l-value path. `Place` carries no types, and the
    coercions need them: what a `Poly` has to be read back at is the type of
    the thing being read. -/
private def placeTyp (c : Ctx) : Place → Except Err Typ
  | .local v =>
    match c.env.var v with
    | some t => .ok t
    | none => .error (.internal s!"no type in scope for the variable {v}")
  | .deref base => do
    match (← placeTyp c base).core with
    | .mutRef inner => .ok inner
    | t =>
      .error (.internal s!"`*p` at the non-reference type {repr t}")
  | .field dt variant fld base => do
    return (← fieldTys c.dts (← placeTyp c base) dt variant fld).2
  | .index base _ => do
    match (← placeTyp c base).core with
    | .slice elem | .array elem _ => .ok elem
    | .datatype _ (elem :: _) => .ok elem
    | t =>
      .error (.internal s!"`p[i]` at the non-indexable type {repr t}")

/-- The r-value of an l-value path. `Ctx.cur` renders the root, so inside a
    body a mutable parameter reads its running copy. -/
private def placeRead (c : Ctx) :
    Place → Except Err Core.Expression.Expr
  | .local v => .ok (.fvar verusLoc (c.cur v) none)
  | .deref base => do
    let refTy ← placeTyp c (.deref base)
    return mutRefCur refTy (← placeRead c base)
  | .field dt variant fld base => do
    let (decl, act) ← fieldTys c.dts (← placeTyp c base) dt variant fld
    let sel := callId (selectorRef dt variant fld) [← placeRead c base]
    -- A field declared at a type parameter holds a `Poly`; one declared at a
    -- concrete type is native and needs nothing.
    return if isTypParam decl then unboxIfNeeded act sel else sel
  | .index base idx => do
    let elemTy ← placeTyp c (.index base idx)
    return unboxIfNeeded elemTy
      (seqSelect (← placeRead c base) (← expr c.ab c.env c.cur idx))

/-- The write `place := val`, as the variable at the root of the path and
    the value that variable takes.

    Below the root, each step rebuilds its container with one component
    replaced: a `field` step rebuilds the variant's constructor, and a
    `deref` step rebuilds the `&mut` pair with a new current value and the
    prophecy untouched.
    The variant a `field` step rebuilds is the one the
    `FieldOpr` named, which is faithful exactly when the value really is of
    that variant. (Verus never generates a write to a variant if the value
    isn't already known to be in that variant.)
 -/
private def placeWrite (c : Ctx) :
    Place → Core.Expression.Expr →
    Except Err (Core.CoreIdent × Core.Expression.Expr)
  | .local v, val => .ok (c.cur v, val)
  | .deref base, val => do
    let baseE ← placeRead c base
    let refTy ← placeTyp c (.deref base)
    -- The pair's fields are `Poly`, so the new current value is boxed and
    -- the prophecy is carried over untouched, already boxed.
    placeWrite c base
      (mutRefMk (boxIfNeeded refTy val) (mutRefFutRaw baseE))
  | .field dt variant fld base, val => do
    let (_, vdef) ← variantDecl c.dts dt variant s!"write to field {fld}"
    unless vdef.fields.any (·.1 == fld) do
      -- Verus type-checked this write, so the field exists in the source;
      -- if it is missing here, the ingested datatype is wrong.
      .error (.internal s!"variant {variant} of {dt} has no field {fld}")
    let baseE ← placeRead c base
    let (decl, act) ← fieldTys c.dts (← placeTyp c base) dt variant fld
    -- The other fields are read straight back out, so they are already in
    -- whatever form the constructor wants; only the new value crosses the
    -- boundary, and only when this field holds a `Poly`.
    let newVal := if isTypParam decl then boxIfNeeded act val else val
    let args := vdef.fields.map fun (fn, _) =>
      if fn == fld then newVal
      else callId (selectorRef dt variant fn) [baseE]
    placeWrite c base (callFn (ctorOf dt variant) args)
  | .index base idx, val => do
    -- A slice element write is a functional update of the sequence, in the
    -- same shape as a field write rebuilding its constructor. A sequence's
    -- element type is a type argument, so it is always `Poly`.
    let baseE ← placeRead c base
    let elemTy ← placeTyp c (.index base idx)
    placeWrite c base (seqUpdate baseE (← expr c.ab c.env c.cur idx)
      (boxIfNeeded elemTy val))


mutual

/-- Translate an SST statement to Core statements. -/
private def stm (c : Ctx) : Stm → Except Err (List Core.Statement)
  | .mk sp x =>
    let md := mdOf sp
    let ex := expr c.ab c.env c.cur
    match x with
    | .block ss => stms c 0 ss
    -- A jump out of the loop (`break`) or to the end of the iteration
    -- (`continue`): an `exit` from the block the loop translation placed
    -- for it. Statements after it are dead in Core exactly as in Rust, so
    -- nothing needs to follow.
    | .breakOrContinue isBreak labelId label => do
      let some t := c.loops.find? (·.labelId == labelId)
        | .error (.internal s!"a {if isBreak then "break" else "continue"}\
            {match label with | some l => s!" to {l}" | none => ""} with no \
            enclosing loop of label id {labelId}")
      -- The state at the jump is the state after the loop (`break`) or at
      -- the end of the iteration (`continue`). A `break` from an isolated
      -- loop first asserts the loop's `at_exit` invariants, as Verus does
      -- (`StmX::BreakOrContinue` in sst_to_air.rs), and then assumes them:
      -- Verus assumes them after the loop, so a failed one is reported
      -- once, at the `break`, and not again at what follows the loop.
      -- From a non-isolated loop a `break` checks nothing. A `continue`'s
      -- check is the loop's own end-of-iteration invariant check.
      let checks := if isBreak then
        (t.exitInvs.mapIdx fun i e =>
          [Core.Statement.assert (Label.loopExitInv i).name e md,
           Core.Statement.assume (Label.loopExitInv i).name e md]).flatten
        else []
      return checks ++ [.exit (if isBreak then t.brk else t.cont) md]
    | .noop _ => .ok []
    | .assert e => do return [Core.Statement.assert Label.assert.name (← ex e) md]
    | .assume e => do return [Core.Statement.assume Label.assume.name (← ex e) md]
    | .assign lhs rhs => assign c md lhs rhs
    | .ite cond thn els => do
      let t ← stm (c.sub 0) thn
      let f ← match els with
        | some s => stm (c.sub 1) s
        | none => pure []
      return [.ite (.det (← ex cond)) t f md]
    | .deadEnd b => do
      -- The body is checked but its effects must not escape. A
      -- nondeterministic branch whose taken side ends in `assume false`
      -- checks the body on one path and contributes nothing on the join.
      let b' ← stm (c.sub 0) b
      return [.ite .nondet (b' ++ [Core.Statement.assume Label.deadEnd.name
        (.false verusLoc) md]) [] md]
    | .ret retExp insideBody => do
      let setRet : List Core.Statement ← match c.ret, retExp with
        | some r, some v => pure [Core.Statement.set r (← ex v) md]
        | _, _ => pure []
      let checks := if !insideBody then [] else
        c.ensAsserts.mapIdx fun i (e, esp) =>
          Core.Statement.assert (Label.retEnsures i).name e (mdOf esp)
      return setRet ++ checks
    | .call fn0 typArgs0 resolved args dest => do
      -- The callee to translate against, and the type arguments *it*
      -- declares. For a statically resolved trait method both come from
      -- the SST's own `resolved_method` pair: `x.foo()` on a concrete `X`
      -- resolves to `impl&%0::foo`, which binds no type parameters, while
      -- the call node still carries the trait's `Self% = X`.
      let fn := Resolved.targetPath resolved fn0
      let typArgs := Resolved.targetTypArgs resolved typArgs0
      unless c.isProc fn do
        -- SST only makes exec/proof calls statements, and an undeclared
        -- callee is stubbed as a procedure, so this cannot be reached.
        .error (.internal s!"call to {fn}, which is not an exec/proof \
          procedure")
      let callee := c.env.sig fn
      let inArgs ← match callee with
        | none => args.mapM fun a => do return Imperative.CallArg.inArg (← ex a)
        | some cf =>
          (cf.pars.zip args).mapM fun (par, a) => do
            return Imperative.CallArg.inArg (← coerceArg par.typ a.typ (← ex a))
      -- Core's `outArg` binds a variable, not a path, so a call whose
      -- destination is one (`x.f = g()`) binds a temporary and does the
      -- functional update afterwards. The temporary is named by the
      -- call's position in the body (`Local.callDest`), which no other
      -- statement has.
      --
      -- A callee returning a bare type parameter returns a `Poly`, which
      -- cannot be written straight into a destination of concrete type.
      -- `outArg` takes a variable and not an expression, so there is no
      -- place to put the `unbox`: the call writes a `Poly` temporary and the
      -- destination is assigned from `unbox` of it afterwards. That is the
      -- same shape as the path case, so the two share it.
      let unboxRet : Option Typ := match callee, dest with
        | some cf, some d =>
          if isTypParam cf.ret.typ && !isTypParam d.typ then some d.typ
          else none
        | _, _ => none
      let (pre, outArgs, post) ←
        (match dest with
         | none => pure ([], [], [])
         | some d =>
           match unboxRet, d.place with
           | none, .local v => pure ([], [Imperative.CallArg.outArg (c.cur v)], [])
           | _, p => do
             let tmp := (Local.callDest c.pos).cid
             -- the temporary's type is the callee's, boxed or not
             let tmpTy ← match unboxRet with
               | some _ => pure polyTy
               | none => typ d.typ
             let held : Core.Expression.Expr ← match unboxRet with
               | some dty =>
                 pure (polyUnbox dty (.fvar verusLoc tmp none))
               | none => pure (.fvar verusLoc tmp none)
             let (root, whole) ← placeWrite c p held
             pure ([Core.Statement.init tmp (.forAll [] tmpTy) .nondet md],
                   [Imperative.CallArg.outArg tmp],
                   [Core.Statement.set root whole md]) :
          Except Err (List Core.Statement ×
                         List (Imperative.CallArg Core.Expression) ×
                         List Core.Statement))
      -- The callee binds one `VerusType` input per type parameter and one
      -- witness per bound, ahead of its value parameters.
      let tyArgs' := typArgs.map fun t => Imperative.CallArg.inArg (typeExpr t)
      let witnessArgs : List (Imperative.CallArg Core.Expression) ← match callee with
        | none => pure []
        | some cf => do
          let ws ← witnessCallArgs c.env cf typArgs
          pure (ws.map Imperative.CallArg.inArg)
      -- An undeclared callee's stub is the one at this call's signature.
      let target := match callee with
        | some _ => (Ident.item fn).name
        | none => (stubName fn typArgs.length (args.map (·.typ)) (dest.map (·.typ))).name
      -- The call's type arguments are left for Core's type checker to record
      -- (`none`); the callee's `VerusType` parameters are passed as values.
      return pre ++ [Core.Statement.call target none
        (tyArgs' ++ witnessArgs ++ inArgs ++ outArgs) md] ++ post
    | .loop labelId isolated preStms cond body invs decrease typInvVars => do
      let pre ← stms (c.sub 0) 0 preStms
      let guard : Imperative.ExprOrNondet Core.Expression ← match cond with
        | some g => (Imperative.ExprOrNondet.det ·) <$> ex g
        -- A "complex" loop (SST's `cond = None`), left only through
        -- `break`. Its guard is nondeterministic, and the exit that gives
        -- it is cut below.
        | none => pure Imperative.ExprOrNondet.nondet
      let measure ← match decrease with
        | [] => pure none
        | [d] => (some ·) <$> ex d
        | _ =>
          .error (.unsupported "a loop with multiple decreases \
            measures")
      -- The encoding is Verus's for a non-isolated loop
      -- (`loop_isolation(false)`, sst_to_air.rs), roughly:
      --
      --   assert invs_entry
      --   breakable { havoc modified; assume invs_entry; body; assert invs_entry; assume false }
      --
      -- which is Core's loop with the `at_entry` invariants as its
      -- invariants: checked at entry and after each iteration, assumed
      -- mid-loop. Facts from before the loop survive for what the body
      -- does not write, a `break` is a jump (`breakOrContinue`), and
      -- nothing is assumed after the loop beyond the state the exit was
      -- taken in.
      --
      -- An isolated loop (`loop_isolation(true)`) is encoded the same way,
      -- except that a `break` first asserts, then assumes, the `at_exit`
      -- invariants (its `ensures` and every `invariant`), which Verus
      -- checks there and assumes after the loop. That gives it Verus's obligations: entry,
      -- end of iteration and `continue` check `invs_entry`, a `break`
      -- checks `invs_exit`, and a `while` loop's normal exit checks
      -- nothing (its invariants are all both, and Core assumes them with
      -- the negated condition there, as Verus does). What differs is only
      -- what each obligation may assume: Verus proves an isolated body
      -- knowing only the invariants, and the code after the loop knowing
      -- only `invs_exit`, where here the facts from before the loop and
      -- the state at the exit are kept. So this proves everything Verus
      -- proves, and can prove more.
      --
      -- A non-isolated loop's `at_exit` invariants are not checked
      -- anywhere, as in Verus, which needs
      -- `#[verifier::allow_complex_invariants]` to accept them there.
      let entryInvs := invs.filter (·.atEntry)
      let invExprs ← entryInvs.mapM (fun i => ex i.inv)
      let exitInvs ← if isolated then
          (invs.filter (·.atExit)).mapM (fun i => ex i.inv)
        else pure []
      -- Core's loop elimination havocs the variables the body writes,
      -- which drops their Rust type invariant -- the very fact an overflow
      -- check inside the body needs. Verus puts it back by *assuming* it
      -- right after its own havoc (`havoc modified_vars; assume
      -- typ_inv(modified_vars)`, sst_to_air.rs); it is never an
      -- obligation, because whatever a `u64` variable holds, Rust's typing
      -- makes it a `u64` -- assigned yet or not.
      --
      -- Core has no assumed-only invariant, so the range is an ordinary
      -- invariant, which Core then assumes at exactly the right places: at
      -- the arbitrary mid-loop state, *before* the measure's lower-bound
      -- check (which a body-start `assume` would come too late for), and
      -- at exit. What it also does is *check* it on entry, and that is
      -- false for a variable the loop itself first assigns -- a body-local
      -- `let`, or a `for` loop's `VERUS__loop__val`/`VERUS__loop__next`
      -- and its loop variable, all unassigned Core locals at entry. So the
      -- range is assumed immediately before the loop as well: the same
      -- typing fact Verus assumes, at the point the entry check reads it.
      -- The maintenance check stays, and holds -- every assignment in the
      -- body is already range-checked.
      -- `typ_inv_vars` is Verus's own record of the written set, but it is
      -- not always populated, so the written set is the reliable source
      -- and the two are merged.
      let written := (assignedInStm body ++ typInvVars.map (·.1)).eraseDups
      -- Each written variable's typing fact (`typeGuard`), which is also
      -- what a definition's guard asks for (`defAxiomsOf`). A parameter
      -- carries it as a free precondition; a local reassigned in a loop
      -- has nothing else to give it back after the havoc.
      let facts := written.flatMap fun v =>
        match c.env.var v with
        | none => []
        | some t =>
          let x : Core.Expression.Expr := .fvar verusLoc (c.cur v) none
          (typeGuard c.dts t x).toList.map fun e => (v, e)
      let invariants :=
        (invExprs.mapIdx fun i e => ((Label.loopInv i).name, e)) ++
        (facts.mapIdx fun i (_, e) => ((Label.loopTypInv i).name, e))
      let typing : List Core.Statement := facts.mapIdx fun i (v, e) =>
        Core.Statement.assume (Label.loopVarTyp v i).name e md
      -- `break` and `continue` are `exit`s from these two blocks: `brk`
      -- around the loop, `cont` around the body. Core's loop elimination
      -- runs the body inside a block of its own and permits an `exit` out
      -- of it, so a `break` leaves from the state at the jump, skipping the
      -- end-of-iteration invariant and measure checks -- which is what a
      -- `break` does. Named after the label id, which is unique per loop
      -- within a function.
      let brk := (Label.loopBreak labelId).name
      let cont := (Label.loopContinue labelId).name
      let target : LoopTarget :=
        { labelId, brk, cont, exitInvs }
      let body' ← stm ({ c with loops := target :: c.loops }.sub 1) body
      -- The normal exit. For a loop with a condition it is real, and Core
      -- assumes the invariants and the negated condition there. A loop
      -- without one is left only by `break`, so the exit Core gives its
      -- nondeterministic guard is cut.
      let normalExit : List Core.Statement := match cond with
        | some _ => []
        | none => [Core.Statement.assume Label.loopNoNormalExit.name (.false verusLoc) md]
      -- After the loop, by whichever exit: the written variables' typing
      -- facts, which Rust's typing gives whatever path was taken.
      let after : List Core.Statement :=
        facts.mapIdx fun i (v, e) =>
          Core.Statement.assume (Label.loopVarTyp v i).name e md
      return pre ++ typing ++
        [.block brk
          ([.loop guard measure invariants [.block cont body' md] md] ++
            normalExit) md] ++
        after

/-- Translate a statement list (mutual with `stm` for structural
    termination). -/
private def stms (c : Ctx) (i : Nat) : List Stm → Except Err (List Core.Statement)
  | [] => pure []
  | s :: ss => do
    let cs ← stm (c.sub i) s
    return cs ++ (← stms c (i + 1) ss)

/-- `StmX::Assign`. A `&mut`-typed assignment moves both projections. -/
private def assign (c : Ctx) (md : Imperative.MetaData Core.Expression)
    (lhs : Dest) (rhs : Exp) : Except Err (List Core.Statement) := do
  let val ← expr c.ab c.env c.cur rhs
  let (root, whole) ← placeWrite c lhs.place val
  return [Core.Statement.set root whole md]

end

/-! ## Collectors

Crate-level scans over the SST fragment: which functions are called
(with which type arguments), and whether ambient bitwise operators or
extensional equality are used. -/

mutual

/-- Spec-function applications with their type arguments. -/
private def callsInExp : Exp → List (String × List Typ × List Typ × Typ)
  | .mk _ ty x =>
    match x with
    -- The *target* and the type arguments it declares, so that a stub's
    -- arity and an instantiation's types match what the call emits.
    | .call fn tys args =>
      (fn.target, fn.targetTypArgs tys, args.map (·.typ), ty) ::
        (args.attach.flatMap fun ⟨a, _⟩ => callsInExp a)
    | .callReqEns _ _ args =>
      args.attach.flatMap fun ⟨a, _⟩ => callsInExp a
    | .ctor _ _ args => callsInExpPairs args
    | .unary _ e | .unaryOpr _ e | .loc e => callsInExp e
    | .binary _ l r | .binaryOpr _ l r => callsInExp l ++ callsInExp r
    | .ite a b c => callsInExp a ++ callsInExp b ++ callsInExp c
    | .letBind bs b => callsInExpPairs bs ++ callsInExp b
    | .quant _ _ b ts _ =>
      callsInExp b ++ ts.attach.flatMap fun ⟨t, _⟩ => callsInExp t
    -- A spec closure's body, and an application of a closure value, which
    -- is often the result of a call: `shifted(k)(4)` calls `shifted`.
    | .lambda _ b => callsInExp b
    | .callLambda f args =>
      callsInExp f ++ args.attach.flatMap fun ⟨a, _⟩ => callsInExp a
    | .const _ | .var _ | .varLoc _ | .varAtPre _ | .traitBound _ _
    | .constTypBound _ _ | .typEqualityBound _ | .constGeneric _
    | .execFnByName _ => []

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
    | .call fn tys resolved args dest =>
      [(Resolved.targetPath resolved fn, Resolved.targetTypArgs resolved tys,
        args.map (·.typ), dest.map (·.typ))]
    | .block ss => ss.attach.flatMap fun ⟨s, _⟩ => callsInStm s
    | .ite _ t e =>
      callsInStm t ++ (e.attach.map fun ⟨s, _⟩ => callsInStm s).getD []
    | .deadEnd b => callsInStm b
    | .loop _ _ pre _ b _ _ _ =>
      (pre.attach.flatMap fun ⟨s, _⟩ => callsInStm s) ++ callsInStm b
    | _ => []

/-- Spec-function applications anywhere inside a statement. -/
private def specCallsInStm : Stm → List (String × List Typ × List Typ × Typ)
  | .mk _ x =>
    match x with
    | .assert e | .assume e => callsInExp e
    | .assign _ r => callsInExp r
    | .ret r _ => (r.attach.map fun ⟨e, _⟩ => callsInExp e).getD []
    | .call _ _ _ args _ => args.attach.flatMap fun ⟨a, _⟩ => callsInExp a
    | .block ss => ss.attach.flatMap fun ⟨s, _⟩ => specCallsInStm s
    | .ite c t e =>
      callsInExp c ++ specCallsInStm t ++
        (e.attach.map fun ⟨s, _⟩ => specCallsInStm s).getD []
    | .deadEnd b => specCallsInStm b
    | .loop _ _ pre cnd b invs decs _ =>
      (pre.attach.flatMap fun ⟨s, _⟩ => specCallsInStm s) ++
      (cnd.attach.map fun ⟨e, _⟩ => callsInExp e).getD [] ++
      specCallsInStm b ++
      (invs.attach.flatMap fun ⟨i, _⟩ => callsInExp i.inv) ++
      (decs.attach.flatMap fun ⟨e, _⟩ => callsInExp e)
    | .noop _ | .breakOrContinue _ _ _ => []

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
    | .call _ _ args | .callReqEns _ _ args =>
      args.attach.any fun ⟨a, _⟩ => usesBitsExp a
    | .ctor _ _ args => usesBitsExpPairs args
    | .letBind bs b => usesBitsExpPairs bs || usesBitsExp b
    | .quant _ _ b ts _ =>
      usesBitsExp b || ts.attach.any fun ⟨t, _⟩ => usesBitsExp t
    | _ => false

/-- `usesBitsExp` over a named-field payload (see `callsInExpPairs`). -/
private def usesBitsExpPairs : List (String × Exp) → Bool
  | [] => false
  | (_, e) :: rest => usesBitsExp e || usesBitsExpPairs rest

/-- Does an expression use an integer type bound (`unsigned_max` and
    friends)? What that gates is `pow2`, whose `decreases` carries a
    termination obligation -- so emitting it unconditionally would put two
    obligations into the report of every program, including the programs
    that never mention a bound. -/
private def usesIntBoundExp : Exp → Bool
  | .mk _ _ x =>
    match x with
    | .unaryOpr (.integerTypeBound _) _ => true
    | .binary _ l r | .binaryOpr _ l r =>
      usesIntBoundExp l || usesIntBoundExp r
    | .unary _ e | .unaryOpr _ e | .loc e => usesIntBoundExp e
    | .ite a b c =>
      usesIntBoundExp a || usesIntBoundExp b || usesIntBoundExp c
    | .call _ _ args | .callReqEns _ _ args =>
      args.attach.any fun ⟨a, _⟩ => usesIntBoundExp a
    | .ctor _ _ args => usesIntBoundExpPairs args
    | .letBind bs b => usesIntBoundExpPairs bs || usesIntBoundExp b
    | .quant _ _ b ts _ =>
      usesIntBoundExp b || ts.attach.any fun ⟨t, _⟩ => usesIntBoundExp t
    | _ => false

/-- `usesIntBoundExp` over a named-field payload (see `callsInExpPairs`). -/
private def usesIntBoundExpPairs : List (String × Exp) → Bool
  | [] => false
  | (_, e) :: rest => usesIntBoundExp e || usesIntBoundExpPairs rest

/-- Does a statement use an integer type bound? -/
private def usesIntBoundStm : Stm → Bool
  | .mk _ x =>
    match x with
    | .assert e | .assume e => usesIntBoundExp e
    | .assign _ r => usesIntBoundExp r
    | .ret r _ => (r.attach.map fun ⟨e, _⟩ => usesIntBoundExp e).getD false
    | .call _ _ _ args _ => args.attach.any fun ⟨a, _⟩ => usesIntBoundExp a
    | .block ss => ss.attach.any fun ⟨s, _⟩ => usesIntBoundStm s
    | .ite c t e =>
      usesIntBoundExp c || usesIntBoundStm t ||
        (e.attach.map fun ⟨s, _⟩ => usesIntBoundStm s).getD false
    | .deadEnd b => usesIntBoundStm b
    | .loop _ _ pre cnd b invs decs _ =>
      (pre.attach.any fun ⟨s, _⟩ => usesIntBoundStm s) ||
      (cnd.attach.map fun ⟨e, _⟩ => usesIntBoundExp e).getD false ||
      usesIntBoundStm b ||
      (invs.attach.any fun ⟨i, _⟩ => usesIntBoundExp i.inv) ||
      (decs.attach.any fun ⟨e, _⟩ => usesIntBoundExp e)
    | .noop _ | .breakOrContinue _ _ _ => false

/-- Does an expression clip to `nat`, to `char` or to a signed width? Those
    are the clips the prelude has a function for (`clipDecls`). -/
private def usesClipExp : Exp → Bool
  | .mk _ _ x =>
    match x with
    | .unary (.clip r) e =>
      (match r with
       | .nat | .char | .i _ | .isize => true
       | _ => false) || usesClipExp e
    | .binary _ l r | .binaryOpr _ l r => usesClipExp l || usesClipExp r
    | .unary _ e | .unaryOpr _ e | .loc e | .lambda _ e => usesClipExp e
    | .ite a b c => usesClipExp a || usesClipExp b || usesClipExp c
    | .call _ _ args | .callReqEns _ _ args =>
      args.attach.any fun ⟨a, _⟩ => usesClipExp a
    | .callLambda f args =>
      usesClipExp f || args.attach.any fun ⟨a, _⟩ => usesClipExp a
    | .ctor _ _ args => usesClipExpPairs args
    | .letBind bs b => usesClipExpPairs bs || usesClipExp b
    | .quant _ _ b ts _ =>
      usesClipExp b || ts.attach.any fun ⟨t, _⟩ => usesClipExp t
    | _ => false

/-- `usesClipExp` over a named-field payload (see `callsInExpPairs`). -/
private def usesClipExpPairs : List (String × Exp) → Bool
  | [] => false
  | (_, e) :: rest => usesClipExp e || usesClipExpPairs rest

/-- `usesClipExp` over the indices of an l-value. -/
private def usesClipPlace : Place → Bool
  | .local _ => false
  | .deref b | .field _ _ _ b => usesClipPlace b
  | .index b i => usesClipPlace b || usesClipExp i

/-- Does a statement clip to `nat`, to `char` or to a signed width? -/
private def usesClipStm : Stm → Bool
  | .mk _ x =>
    match x with
    | .assert e | .assume e => usesClipExp e
    | .assign l r => usesClipPlace l.place || usesClipExp r
    | .ret r _ => (r.attach.map fun ⟨e, _⟩ => usesClipExp e).getD false
    | .call _ _ _ args dest =>
      (args.attach.any fun ⟨a, _⟩ => usesClipExp a) ||
        (dest.map fun d => usesClipPlace d.place).getD false
    | .block ss => ss.attach.any fun ⟨s, _⟩ => usesClipStm s
    | .ite c t e =>
      usesClipExp c || usesClipStm t ||
        (e.attach.map fun ⟨s, _⟩ => usesClipStm s).getD false
    | .deadEnd b => usesClipStm b
    | .loop _ _ pre cnd b invs decs _ =>
      (pre.attach.any fun ⟨s, _⟩ => usesClipStm s) ||
      (cnd.attach.map fun ⟨e, _⟩ => usesClipExp e).getD false ||
      usesClipStm b ||
      (invs.attach.any fun ⟨i, _⟩ => usesClipExp i.inv) ||
      (decs.attach.any fun ⟨e, _⟩ => usesClipExp e)
    | .noop _ | .breakOrContinue _ _ _ => false

/-- Which extensional-equality depths an expression uses. -/
private def extEqsInExp : Exp → List (Bool × Typ)
  | .mk _ _ x =>
    match x with
    | .binaryOpr (.extEq deep t) l r =>
      (deep, t) :: (extEqsInExp l ++ extEqsInExp r)
    | .binary _ l r => extEqsInExp l ++ extEqsInExp r
    | .unary _ e | .unaryOpr _ e | .loc e => extEqsInExp e
    | .ite a b c => extEqsInExp a ++ extEqsInExp b ++ extEqsInExp c
    | .call _ _ args | .callReqEns _ _ args =>
      args.attach.flatMap fun ⟨a, _⟩ => extEqsInExp a
    | .ctor _ _ args => extEqsInExpPairs args
    | .letBind bs b => extEqsInExpPairs bs ++ extEqsInExp b
    | .quant _ _ b ts _ =>
      extEqsInExp b ++ ts.attach.flatMap fun ⟨t, _⟩ => extEqsInExp t
    | _ => []

/-- `extEqsInExp` over a named-field payload (see `callsInExpPairs`). -/
private def extEqsInExpPairs : List (String × Exp) → List (Bool × Typ)
  | [] => []
  | (_, e) :: rest => extEqsInExp e ++ extEqsInExpPairs rest

/-- Does a statement use an ambient bitwise operator? -/
private def usesBitsStm : Stm → Bool
  | .mk _ x =>
    match x with
    | .assert e | .assume e => usesBitsExp e
    | .assign _ r => usesBitsExp r
    | .ret r _ => (r.attach.map fun ⟨e, _⟩ => usesBitsExp e).getD false
    | .call _ _ _ args _ => args.attach.any fun ⟨a, _⟩ => usesBitsExp a
    | .block ss => ss.attach.any fun ⟨s, _⟩ => usesBitsStm s
    | .ite c t e =>
      usesBitsExp c || usesBitsStm t ||
        (e.attach.map fun ⟨s, _⟩ => usesBitsStm s).getD false
    | .deadEnd b => usesBitsStm b
    | .loop _ _ pre cnd b invs decs _ =>
      (pre.attach.any fun ⟨s, _⟩ => usesBitsStm s) ||
      (cnd.attach.map fun ⟨e, _⟩ => usesBitsExp e).getD false ||
      usesBitsStm b ||
      (invs.attach.any fun ⟨i, _⟩ => usesBitsExp i.inv) ||
      (decs.attach.any fun ⟨e, _⟩ => usesBitsExp e)
    | .noop _ | .breakOrContinue _ _ _ => false

/-- The type arguments `[F, Args]` of each `call_ensures` in an
    expression. Collected rather than merely detected: a Core axiom has no
    type binders, so the instance's meaning is stated once per ground
    instantiation, taken from where it is used. -/
private def callEnsuresInExp : Exp → List (List Typ)
  | .mk _ _ x =>
    match x with
    | .callReqEns _ tys args =>
      tys :: (args.attach.flatMap fun ⟨a, _⟩ => callEnsuresInExp a)
    | .binary _ l r | .binaryOpr _ l r =>
      callEnsuresInExp l ++ callEnsuresInExp r
    | .unary _ e | .unaryOpr _ e | .loc e => callEnsuresInExp e
    | .ite a b c =>
      callEnsuresInExp a ++ callEnsuresInExp b ++ callEnsuresInExp c
    | .call _ _ args => args.attach.flatMap fun ⟨a, _⟩ => callEnsuresInExp a
    | .ctor _ _ args => callEnsuresInExpPairs args
    | .letBind bs b => callEnsuresInExpPairs bs ++ callEnsuresInExp b
    | .quant _ _ b ts _ =>
      callEnsuresInExp b ++ ts.attach.flatMap fun ⟨t, _⟩ => callEnsuresInExp t
    | _ => []

/-- `callEnsuresInExp` over a named-field payload (see `callsInExpPairs`). -/
private def callEnsuresInExpPairs : List (String × Exp) → List (List Typ)
  | [] => []
  | (_, e) :: rest => callEnsuresInExp e ++ callEnsuresInExpPairs rest

/-- The types a quantifier binds. Each gets a `has_type` bound, so each
    needs its `box`/`unbox` pair -- and a binder type appears nowhere in a
    signature, a local or a call. -/
private def quantTypesInExp : Exp → List Typ
  | .mk _ _ x =>
    match x with
    | .quant _ bs b ts _ =>
      bs.map (·.2) ++ quantTypesInExp b ++
        ts.attach.flatMap fun ⟨t, _⟩ => quantTypesInExp t
    | .binary _ l r | .binaryOpr _ l r =>
      quantTypesInExp l ++ quantTypesInExp r
    | .unary _ e | .unaryOpr _ e | .loc e => quantTypesInExp e
    | .ite a b c =>
      quantTypesInExp a ++ quantTypesInExp b ++ quantTypesInExp c
    | .call _ _ args | .callReqEns _ _ args =>
      args.attach.flatMap fun ⟨a, _⟩ => quantTypesInExp a
    | .ctor _ _ args => quantTypesInExpPairs args
    | .letBind bs b => quantTypesInExpPairs bs ++ quantTypesInExp b
    | _ => []

/-- `quantTypesInExp` over a named-field payload (see `callsInExpPairs`). -/
private def quantTypesInExpPairs : List (String × Exp) → List Typ
  | [] => []
  | (_, e) :: rest => quantTypesInExp e ++ quantTypesInExpPairs rest

/-- `quantTypesInExp` anywhere inside a statement. -/
private def quantTypesInStm : Stm → List Typ
  | .mk _ x =>
    match x with
    | .assert e | .assume e => quantTypesInExp e
    | .assign _ r => quantTypesInExp r
    | .ret r _ => (r.attach.map fun ⟨e, _⟩ => quantTypesInExp e).getD []
    | .call _ _ _ args _ =>
      args.attach.flatMap fun ⟨a, _⟩ => quantTypesInExp a
    | .block ss => ss.attach.flatMap fun ⟨s, _⟩ => quantTypesInStm s
    | .ite c t e =>
      quantTypesInExp c ++ quantTypesInStm t ++
        (e.attach.map fun ⟨s, _⟩ => quantTypesInStm s).getD []
    | .deadEnd b => quantTypesInStm b
    | .loop _ _ pre cnd b invs decs _ =>
      (pre.attach.flatMap fun ⟨s, _⟩ => quantTypesInStm s) ++
      (cnd.attach.map fun ⟨e, _⟩ => quantTypesInExp e).getD [] ++
      quantTypesInStm b ++
      (invs.attach.flatMap fun ⟨i, _⟩ => quantTypesInExp i.inv) ++
      (decs.attach.flatMap fun ⟨e, _⟩ => quantTypesInExp e)
    | .noop _ | .breakOrContinue _ _ _ => []

/-- `callEnsuresInExp` anywhere inside a statement. -/
private def callEnsuresInStm : Stm → List (List Typ)
  | .mk _ x =>
    match x with
    | .assert e | .assume e => callEnsuresInExp e
    | .assign _ r => callEnsuresInExp r
    | .ret r _ => (r.attach.map fun ⟨e, _⟩ => callEnsuresInExp e).getD []
    | .call _ _ _ args _ =>
      args.attach.flatMap fun ⟨a, _⟩ => callEnsuresInExp a
    | .block ss => ss.attach.flatMap fun ⟨s, _⟩ => callEnsuresInStm s
    | .ite c t e =>
      callEnsuresInExp c ++ callEnsuresInStm t ++
        (e.attach.map fun ⟨s, _⟩ => callEnsuresInStm s).getD []
    | .deadEnd b => callEnsuresInStm b
    | .loop _ _ pre cnd b invs decs _ =>
      (pre.attach.flatMap fun ⟨s, _⟩ => callEnsuresInStm s) ++
      (cnd.attach.map fun ⟨e, _⟩ => callEnsuresInExp e).getD [] ++
      callEnsuresInStm b ++
      (invs.attach.flatMap fun ⟨i, _⟩ => callEnsuresInExp i.inv) ++
      (decs.attach.flatMap fun ⟨e, _⟩ => callEnsuresInExp e)
    | .noop _ | .breakOrContinue _ _ _ => []

end

mutual

/-- The operand types of every height comparison (`decreases_to!`) in an
    expression. -/
private partial def heightTypesInExp : Exp → List Typ
  | .mk _ _ x =>
    match x with
    | .binary (.heightCompare _ _) l r =>
      l.typ :: r.typ :: (heightTypesInExp l ++ heightTypesInExp r)
    | .unary .heightTrigger e => e.typ :: heightTypesInExp e
    | .binary _ l r | .binaryOpr _ l r =>
      heightTypesInExp l ++ heightTypesInExp r
    | .unary _ e | .unaryOpr _ e | .loc e => heightTypesInExp e
    | .ite a b c =>
      heightTypesInExp a ++ heightTypesInExp b ++ heightTypesInExp c
    | .call _ _ args | .callReqEns _ _ args =>
      args.attach.flatMap fun ⟨a, _⟩ => heightTypesInExp a
    | .callLambda f args =>
      heightTypesInExp f ++
        (args.attach.flatMap fun ⟨a, _⟩ => heightTypesInExp a)
    | .ctor _ _ args => heightTypesInExpPairs args
    | .letBind bs b => heightTypesInExpPairs bs ++ heightTypesInExp b
    | .quant _ _ b ts _ =>
      heightTypesInExp b ++ ts.attach.flatMap fun ⟨t, _⟩ => heightTypesInExp t
    | .lambda _ b => heightTypesInExp b
    | _ => []

/-- `heightTypesInExp` over a named-field payload. -/
private partial def heightTypesInExpPairs : List (String × Exp) → List Typ
  | [] => []
  | (_, e) :: rest => heightTypesInExp e ++ heightTypesInExpPairs rest

end

/-- `heightTypesInExp` over a statement. -/
private def heightTypesInStm : Stm → List Typ
  | .mk _ x =>
    match x with
    | .assert e | .assume e => heightTypesInExp e
    | .assign _ r => heightTypesInExp r
    | .ret r _ => (r.attach.map fun ⟨e, _⟩ => heightTypesInExp e).getD []
    | .call _ _ _ args _ =>
      args.attach.flatMap fun ⟨a, _⟩ => heightTypesInExp a
    | .block ss => ss.attach.flatMap fun ⟨s, _⟩ => heightTypesInStm s
    | .ite c t e =>
      heightTypesInExp c ++ heightTypesInStm t ++
        (e.attach.map fun ⟨s, _⟩ => heightTypesInStm s).getD []
    | .deadEnd b => heightTypesInStm b
    | .loop _ _ pre cnd b invs decs _ =>
      (pre.attach.flatMap fun ⟨s, _⟩ => heightTypesInStm s) ++
      (cnd.attach.map fun ⟨e, _⟩ => heightTypesInExp e).getD [] ++
      heightTypesInStm b ++
      (invs.attach.flatMap fun ⟨i, _⟩ => heightTypesInExp i.inv) ++
      (decs.attach.flatMap fun ⟨e, _⟩ => heightTypesInExp e)
    | .noop _ | .breakOrContinue _ _ _ => []

mutual

/-- Every spec closure in an expression, as the `lambda` node itself so
    that its span, binders, body and spec-function type travel together.
    Nested closures are collected too: the inner one needs a declaration
    of its own, and `closureArgs` is what refuses it. -/
private partial def closuresInExp : Exp → List Exp
  | e@(.mk _ _ x) =>
    (match x with
     | .lambda _ _ => [e]
     | _ => []) ++
    match x with
    | .unary _ i | .unaryOpr _ i | .loc i => closuresInExp i
    | .binary _ l r | .binaryOpr _ l r => closuresInExp l ++ closuresInExp r
    | .ite a b c => closuresInExp a ++ closuresInExp b ++ closuresInExp c
    | .call _ _ args | .callReqEns _ _ args =>
      args.attach.flatMap fun ⟨a, _⟩ => closuresInExp a
    | .callLambda f args =>
      closuresInExp f ++ (args.attach.flatMap fun ⟨a, _⟩ => closuresInExp a)
    | .ctor _ _ args => closuresInExpPairs args
    | .letBind bs b => closuresInExpPairs bs ++ closuresInExp b
    | .quant _ _ b _ _ | .lambda _ b => closuresInExp b
    | _ => []

/-- `closuresInExp` over a named-field payload (see `callsInExpPairs`). -/
private partial def closuresInExpPairs : List (String × Exp) → List Exp
  | [] => []
  | (_, e) :: rest => closuresInExp e ++ closuresInExpPairs rest

end

/-- Every spec closure in a statement. -/
private def closuresInStm : Stm → List Exp
  | .mk _ x =>
    match x with
    | .assert e | .assume e => closuresInExp e
    | .assign _ r => closuresInExp r
    | .ret r _ => (r.attach.map fun ⟨e, _⟩ => closuresInExp e).getD []
    | .call _ _ _ args _ =>
      args.attach.flatMap fun ⟨a, _⟩ => closuresInExp a
    | .block ss => ss.attach.flatMap fun ⟨s, _⟩ => closuresInStm s
    | .ite c t e =>
      closuresInExp c ++ closuresInStm t ++
        (e.attach.map fun ⟨s, _⟩ => closuresInStm s).getD []
    | .deadEnd b => closuresInStm b
    | .loop _ _ pre cnd b invs decs _ =>
      (pre.attach.flatMap fun ⟨s, _⟩ => closuresInStm s) ++
      (cnd.attach.map fun ⟨e, _⟩ => closuresInExp e).getD [] ++
      closuresInStm b ++
      (invs.attach.flatMap fun ⟨i, _⟩ => closuresInExp i.inv) ++
      (decs.attach.flatMap fun ⟨e, _⟩ => closuresInExp e)
    | .noop _ | .breakOrContinue _ _ _ => []

mutual

/-- Collection of all types used in any `HasType` test in the given expression.  -/
private partial def hasTypeTypesInExp : Exp → List Typ
  | .mk _ _ x =>
    (match x with
     | .unaryOpr (.hasType t) _ => [t]
     | _ => []) ++
    match x with
    | .unary _ i | .unaryOpr _ i | .loc i => hasTypeTypesInExp i
    | .binary _ l r | .binaryOpr _ l r => hasTypeTypesInExp l ++ hasTypeTypesInExp r
    | .ite a b c => hasTypeTypesInExp a ++ hasTypeTypesInExp b ++ hasTypeTypesInExp c
    | .call _ _ args | .callReqEns _ _ args =>
      args.attach.flatMap fun ⟨a, _⟩ => hasTypeTypesInExp a
    | .callLambda f args =>
      hasTypeTypesInExp f ++ (args.attach.flatMap fun ⟨a, _⟩ => hasTypeTypesInExp a)
    | .ctor _ _ args => hasTypeTypesInExpPairs args
    | .letBind bs b => hasTypeTypesInExpPairs bs ++ hasTypeTypesInExp b
    | .quant _ _ b ts _ =>
      hasTypeTypesInExp b ++ ts.attach.flatMap fun ⟨t, _⟩ => hasTypeTypesInExp t
    | .lambda _ b => hasTypeTypesInExp b
    | _ => []

/-- `hasTypeTypesInExp` over a named-field payload (see `callsInExpPairs`). -/
private partial def hasTypeTypesInExpPairs : List (String × Exp) → List Typ
  | [] => []
  | (_, e) :: rest => hasTypeTypesInExp e ++ hasTypeTypesInExpPairs rest

end

/-- Which extensional-equality depths a statement uses. -/
private def extEqsInStm : Stm → List (Bool × Typ)
  | .mk _ x =>
    match x with
    | .assert e | .assume e => extEqsInExp e
    | .assign _ r => extEqsInExp r
    | .ret r _ => (r.map extEqsInExp).getD []
    | .call _ _ _ args _ => args.flatMap extEqsInExp
    | .block ss => ss.attach.flatMap fun ⟨s, _⟩ => extEqsInStm s
    | .ite c t e =>
      extEqsInExp c ++ extEqsInStm t ++
        (e.attach.map fun ⟨s, _⟩ => extEqsInStm s).getD []
    | .deadEnd b => extEqsInStm b
    | .loop _ _ pre cnd b invs decs _ =>
      pre.flatMap extEqsInStm ++ (cnd.map extEqsInExp).getD [] ++
      extEqsInStm b ++ invs.flatMap (fun i => extEqsInExp i.inv) ++
      decs.flatMap extEqsInExp
    | .noop _ | .breakOrContinue _ _ _ => []

/-- Every expression a function states or runs (contracts, spec body,
    broadcast conclusion). -/
private def exprsOf (f : Function) : List Exp :=
  f.decl.reqs ++ f.decl.enss ++ f.decl.defaultEnss ++ (f.specBody.map ([·])).getD [] ++
  (f.broadcastAxiom.map (fun (_, b, ts) => b :: ts.flatten)).getD [] ++
  (f.check.map (fun c => c.reqs ++ c.postCondition.ensExps)).getD []

/-- The expressions a statement evaluates, outermost only (`specCallsInStm`
    walks the same positions). -/
private def stmExps : Stm → List Exp
  | .mk _ x =>
    match x with
    | .assert e | .assume e | .assign _ e => [e]
    | .ret r _ => r.toList
    | .call _ _ _ args _ => args
    | .block ss => ss.attach.flatMap fun ⟨s, _⟩ => stmExps s
    | .ite c t e =>
      c :: stmExps t ++ (e.attach.map fun ⟨s, _⟩ => stmExps s).getD []
    | .deadEnd b => stmExps b
    | .loop _ _ pre cnd b invs decs _ =>
      (pre.attach.flatMap fun ⟨s, _⟩ => stmExps s) ++ cnd.toList ++
        stmExps b ++ invs.map (·.inv) ++ decs
    | .noop _ | .breakOrContinue _ _ _ => []

/-- `hasTypeTypesInExp` over a statement. -/
private def hasTypeTypesInStm (s : Stm) : List Typ :=
  (stmExps s).flatMap hasTypeTypesInExp

/-- The functions an expression names as values (`ExecFnByName`), as in
    `call_fn(require_positive)`: not a call, but the callee's contract is
    what `call_requires`/`call_ensures` state about it. -/
private def fnItemsInExp : Exp → List String
  | .mk _ _ x =>
    match x with
    | .execFnByName p => [p]
    | .call _ _ args | .callReqEns _ _ args =>
      args.attach.flatMap fun ⟨a, _⟩ => fnItemsInExp a
    | .callLambda f args =>
      fnItemsInExp f ++ args.attach.flatMap fun ⟨a, _⟩ => fnItemsInExp a
    | .ctor _ _ args => fnItemsInExpPairs args
    | .unary _ e | .unaryOpr _ e | .loc e | .lambda _ e => fnItemsInExp e
    | .binary _ l r | .binaryOpr _ l r => fnItemsInExp l ++ fnItemsInExp r
    | .ite a b c => fnItemsInExp a ++ fnItemsInExp b ++ fnItemsInExp c
    | .letBind bs b => fnItemsInExpPairs bs ++ fnItemsInExp b
    | .quant _ _ b ts _ =>
      fnItemsInExp b ++ ts.attach.flatMap fun ⟨t, _⟩ => fnItemsInExp t
    | .const _ | .var _ | .varLoc _ | .varAtPre _ | .traitBound _ _
    | .constTypBound _ _ | .typEqualityBound _ | .constGeneric _ => []
where
  fnItemsInExpPairs : List (String × Exp) → List String
    | [] => []
    | (_, e) :: rest => fnItemsInExp e ++ fnItemsInExpPairs rest

/-- Every function a function references: the spec functions its
    contracts and definition apply, and the exec/proof procedures its body
    calls. Used for reachability pruning under `--only`. -/
def refsOf (f : Function) : List String :=
  ((exprsOf f).flatMap callsInExp |>.map (·.1)) ++
  ((exprsOf f).flatMap fnItemsInExp) ++
  ((f.check.map fun c => (stmExps c.body).flatMap fnItemsInExp).getD []) ++
  (f.check.map (fun c =>
    (specCallsInStm c.body |>.map (·.1)) ++ (callsInStm c.body |>.map (·.1))
  )).getD []
    |>.eraseDups

/-- Every spec-function application the crate makes. -/
private def allSpecCalls (k : KrateIx) : List (String × List Typ × List Typ × Typ) :=
  k.functions.flatMap fun f =>
    (exprsOf f).flatMap callsInExp ++
      (f.check.map (fun c => specCallsInStm c.body)).getD []

/-- Every exec/proof call the crate makes. -/
private def allProcCalls (k : KrateIx) :
    List (String × List Typ × List Typ × Option Typ) :=
  k.functions.flatMap fun f =>
    (f.check.map (fun c => callsInStm c.body)).getD []

/-! ## Declarations -/

/-! ### Supertraits

A trait declaration lists its supertraits as its own `typ_bounds`, over
`Self%` and its parameters:. For example `FnMut` has a bound `FnOnce Self% Args`.
So a bound `T: SubTrait` is also a witness for every supertrait above it,
so we have coercions from the sub-traits to the super-traits. -/

/-- The function coercing a `Tr` witness to the witness of one of `Tr`'s
    supertraits. -/
private def traitSuperName (trait : String) (super : TraitId) : Ident :=
  .superProj trait (traitRef super)

/-- The data-carrying bounds a trait puts on its associated types, with
    their positions in `assocTypBounds`, which name their coercions. -/
private def assocBoundEdges (tr : Trait) : List (Nat × GenericBound) :=
  (tr.assocTypBounds.zipIdx.filter (traitHasSpec ·.1.trait)).map fun (b, i) =>
    (i, b)

/-- The function coercing a `Tr` witness to the witness of a bound `Tr`
    puts on an associated type: `type X: Foo` gives one from `Tr` to `Foo`
    at `<Self as Tr>::X`. Numbered, since one trait can bound the same
    trait at two of its associated types. -/
private def traitAssocBoundName (trait : String) (i : Nat) (super : TraitId) :
    Ident :=
  .assocBoundProj trait i (traitRef super)

/-- The bounds reachable from `b` by supertrait steps, each paired with the
    expression coercing `b`'s witness `w` to its own. Transitive, so a
    bound on `Fn` also reaches `FnOnce` via `FnMut`. Each bound appears
    once, by the first path that reaches it depth-first, as rustc's
    elaboration visits each supertrait once: a diamond `D: B + C` with
    `B: A` and `C: A` gives `A` only through `B`, so a chain of diamonds
    stays linear rather than doubling at each level. `seen` holds the
    bounds already listed (by the caller too), and is returned extended. -/
private partial def superClosure (traits : List Trait) :
    Nat → GenericBound → Core.Expression.Expr → List (TraitId × List Typ) →
    List (GenericBound × Core.Expression.Expr) × List (TraitId × List Typ)
  | 0, _, _, seen => ([], seen)
  | fuel + 1, b, w, seen =>
    match b.trait with
    | .path pth =>
      match traits.find? (·.name == pth) with
      | none => ([], seen)
      | some tr =>
        -- A trait's own bounds are stated over `Self%` and its parameters,
        -- which is what `b.args` instantiates.
        let θ := ("Self%" :: tr.typParams).zip b.args
        -- Supertraits, and the bounds on associated types: both hold of
        -- every impl, so a witness for `Tr` gives one for each.
        let edges : List (GenericBound × Core.Expression.Expr) :=
          (witnessBounds tr.typBounds).map (fun sb =>
            (sb, callFn (traitSuperName pth sb.trait) [w])) ++
          (assocBoundEdges tr).map fun (i, sb) =>
            (sb, callFn (traitAssocBoundName pth i sb.trait) [w])
        edges.foldl (fun (out, seen) (sb, w') =>
          let sb' : GenericBound :=
            { trait := sb.trait, args := sb.args.map (substTyp θ) }
          let key := (sb'.trait, sb'.args)
          if seen.contains key then (out, seen) else
          let (below, seen) := superClosure traits fuel sb' w' (key :: seen)
          (out ++ (sb', w') :: below, seen)) ([], seen)
    | _ => ([], seen)

/-- Extend an impl match to the impl parameters the trait arguments do
    not mention. Rust allows one only when an associated-type binding
    constrains it.

    For example: `T` in `impl<I: Iterator<Item = T>, T> Tr for I`.
    The `T` does not appear in the trait arguments (here just `I`),
    but _is_ constrainted as being equal to `<I as Iterator>::Item>`.
    Hence, Rust allows this.

    You can also have `T` _inside_ a larger type, like in
    `impl<I: Iterator<Item = Vec<T>>, T> Tr for I`
   -/
private def completeSubst (params : List String) (eqs : List TypEqBound)
    (σ : List (String × Typ)) : Option (List (String × Typ)) :=
  let ready := fun (σ : List (String × Typ)) (b : TypEqBound) =>
    (b.args.flatMap typVarsOf).all fun v =>
      !params.contains v || (σ.lookup v).isSome
  -- One binding per round; as many rounds as there are parameters.
  let σ := (List.range params.length).foldl (fun σ _ =>
    let next := params.findSome? fun n =>
      if (σ.lookup n).isSome then none else
      (eqs.find? fun b => b.typ == .typParam n && ready σ b).map
        fun b => (n, .projection b.traitPath b.name (b.args.map (substTyp σ)))
    match next with
    | some p => σ ++ [p]
    | none => σ) σ
  if params.all (fun n => (σ.lookup n).isSome) then some σ else none

/-- `completeSubst` for an impl. -/
private def completeImplSubst (ti : TraitImpl) (σ : List (String × Typ)) :
    Option (List (String × Typ)) :=
  completeSubst ti.typParams ti.typEqBounds σ

/-- Does the type mention a projection? -/
private partial def hasProjection : Typ → Bool
  | .projection _ _ _ | .pointeeMetadata _ => true
  | .datatype _ args | .fnDef _ args _ => args.any hasProjection
  | .decorate d inner =>
    ((decorationAllocator d).map hasProjection).getD false || hasProjection inner
  | .slice e | .mutRef e | .ptr e => hasProjection e
  | .array e l => hasProjection e || hasProjection l
  | .specFn args ret => args.any hasProjection || hasProjection ret
  | .bool | .int _ | .typParam _ | .constInt _ => false

/-- Does the type mention neither a type parameter nor a projection? Two
    such types are equal exactly when they are the same term. -/
private def typConcrete (t : Typ) : Bool :=
  (typVarsOf t).isEmpty && !hasProjection t

/-! ### Witness lookup

What a trait bound at some types is witnessed by: the caller's own bound
(a witness parameter), a supertrait of one, or an impl, whose own bounds
are witnessed in turn. `docs/TraitSolving.md` relates this to rustc's
solver; the choices below follow rustc's, so the terms agree with the
contracts Verus derived through rustc.

A goal `Tr<args>`, with `args` normalized, is witnessed by, in order:

1. a *non-global* bound in scope (one mentioning a type parameter) that is
   exactly the goal: such a bound shadows every impl, as in rustc;
2. otherwise, the first impl that applies, trying an impl with no
   parameters first, then one whose pattern has structure, then a blanket
   over a bare parameter. An impl applies when its pattern matches, its
   remaining parameters are determined by its type-equality bounds, those
   bounds are not refuted, its `Sized` bounds are not refuted
   (`sizedHolds`), and its own bounds are witnessed. Coherence
   leaves at most one;
3. otherwise, a *global* bound in scope: rustc prefers an impl to one, and
   so does the lookup, since the impl's witness carries its definitions.

Types are compared after *normalization*, which replaces a projection
`<X as Tr>::N` by its value when that is known:

1. from a type-equality bound in scope (`T: Tr<N = u8>`), assumed on entry
   (`boundPres`);
2. otherwise, if a non-global bound in scope proves `X: Tr`, the
   projection stays as it is: rustc does not normalize through an impl the
   bound shadows, and neither do the types in the SST;
3. otherwise, from the `assoc_type_impl` of the impl that witnesses
   `X: Tr` (step 2 above), whose equation `assocTypeAxioms` states under
   the same bounds.

The two recurse into each other, since an impl applies only where its own
bounds are witnessed. A goal already being solved is a cycle, which on
these inductive goals is a failure (for normalization: the projection
stays). Each result is memoized for the rest of the query unless a cycle
or the depth limit cut it short, since a result computed under a cut can
differ from one computed without. Without the memo the lookup is
exponential in the impl chains it explores. -/

/-- What a lookup has in scope, computed once per scope rather than once
    per query: the declaration's own bounds and the bounds their
    supertraits and associated-type bounds give (`superClosure`), and its
    type-equality bounds -- all with their arguments already normalized. -/
private structure LookupCtx where
  k : KrateIx
  /-- Each bound in scope at normalized arguments, with its witness and
      whether it is global (mentions no type parameter). -/
  bounds : List (TraitId × List Typ × Core.Expression.Expr × Bool)
  /-- Each type-equality bound in scope, at normalized arguments. -/
  eqs : List (TypEqBound × List Typ)
  /-- How deep goals may nest: past any acyclic chain of impls,
      associated-type impls and supertrait steps. Cuts off a chain whose
      types grow without repeating. -/
  maxDepth : Nat
  /-- Whether an impl's type-equality bounds must be decided equal for it
      to apply (`EqOutcome`), rather than only not refuted: for the lookups
      that decide whether an axiom is emitted, where no solution is
      guaranteed. -/
  strict : Bool := false

/-- A goal of the lookup: a trait bound, or a projection to normalize. -/
private inductive LookupGoal where
  | trait (tr : TraitId) (args : List Typ)
  | norm (t : Typ)
  deriving BEq

/-- The state of one lookup query. -/
private structure LookupState where
  /-- The goals being solved, innermost first. -/
  stack : List LookupGoal := []
  /-- Whether a cycle or the depth limit cut a goal short since the
      innermost goal started. -/
  cut : Bool := false
  witnesses : List ((TraitId × List Typ) × Option Core.Expression.Expr) := []
  norms : List (Typ × Typ) := []

private abbrev LookupM := StateM LookupState

/-- Run `act` as the goal `g`. A goal already on the stack, or one past the
    depth limit, is cut: it gives `onCut`. Returns whether anything inside
    was cut. -/
private def withGoal {α : Type} (c : LookupCtx) (g : LookupGoal) (onCut : α)
    (act : LookupM α) : LookupM (α × Bool) := do
  let s ← get
  if s.stack.contains g || s.stack.length ≥ c.maxDepth then
    set { s with cut := true }
    return (onCut, true)
  let outerCut := s.cut
  set { s with stack := g :: s.stack, cut := false }
  let r ← act
  let s ← get
  set { s with stack := s.stack.drop 1, cut := outerCut || s.cut }
  return (r, s.cut)

/-- `t` with `f` applied to each type immediately inside it. -/
private def mapTypChildrenM (f : Typ → LookupM Typ) : Typ → LookupM Typ
  | .datatype dt args => return .datatype dt (← args.mapM f)
  | .decorate (.box (some a)) inner =>
    return .decorate (.box (some (← f a))) (← f inner)
  | .decorate (.rc (some a)) inner =>
    return .decorate (.rc (some (← f a))) (← f inner)
  | .decorate (.arc (some a)) inner =>
    return .decorate (.arc (some (← f a))) (← f inner)
  | .decorate d inner => return .decorate d (← f inner)
  | .slice elem => return .slice (← f elem)
  | .mutRef inner => return .mutRef (← f inner)
  | .fnDef p args r => return .fnDef p (← args.mapM f) r
  | .projection tr n args => return .projection tr n (← args.mapM f)
  | .array e l => return .array (← f e) (← f l)
  | .ptr t => return .ptr (← f t)
  | .pointeeMetadata t => return .pointeeMetadata (← f t)
  | .specFn args ret => return .specFn (← args.mapM f) (← f ret)
  | t@.bool | t@(.int _) | t@(.typParam _) | t@(.constInt _) => return t

/-- Does a non-global bound in scope prove `tr` at `args` exactly? -/
private def LookupCtx.shadows (c : LookupCtx) (tr : TraitId)
    (args : List Typ) : Bool :=
  c.bounds.any fun (t, bargs, _, global) => !global && t == tr && bargs == args

/-- How an impl's pattern ranks: no parameters, a structured pattern, a
    blanket over a bare parameter. Lower is tried first. -/
private def implRank (ti : TraitImpl) : Nat :=
  if ti.typParams.isEmpty then 0
  else if ti.traitTypArgs.any (fun t => !isTypParam t) then 1 else 2

/-- What `eqsHold` can say about an impl's type-equality bounds: that every
    one normalizes to the same concrete type on both sides, that one
    normalizes to two different concrete types, or neither (a side still
    mentions a type parameter or an unnormalized projection).

    Where a solution exists -- at every call site, since the program
    type-checked -- `maybeEqual` is enough for an impl to apply. rustc's
    coherence check never uses an associated-type equality to keep two
    impls apart (`impl<I: Iterator<Item = u8>> Tr for I` beside the same
    impl at `Item = u16` is rejected as overlapping; rust-lang/rust#20400),
    so an equality is never what separates the impl that applies from
    another whose header and trait bounds match.

    The lookups that decide whether an axiom is emitted -- coherence
    edges, inherited defaults, `call_ensures` instances -- have
    no solution guaranteed, and an impl that does not apply would get an
    axiom stated for it. They build a strict context (`LookupCtx.strict`),
    which needs `equal`, so such an axiom is left out instead. -/
private inductive EqOutcome where
  | equal
  | maybeEqual
  | notEqual
  deriving BEq, Inhabited

mutual

/-- `t` with every projection whose value is known replaced by it. -/
private partial def normTyp (c : LookupCtx) (t : Typ) : LookupM Typ := do
  match ← mapTypChildrenM (normTyp c) t with
  | .projection tr n args => normProjection c tr n args
  | t'@.bool | t'@(.int _) | t'@(.typParam _) | t'@(.decorate _ _)
  | t'@(.datatype _ _) | t'@(.slice _) | t'@(.mutRef _)
  | t'@(.fnDef _ _ _) | t'@(.constInt _) | t'@(.array _ _)
  | t'@(.ptr _) | t'@(.specFn _ _) | t'@(.pointeeMetadata _) => return t'

/-- `<args as tr>::n`, normalized; `args` are already. -/
private partial def normProjection (c : LookupCtx) (tr n : String)
    (args : List Typ) : LookupM Typ := do
  let t := Typ.projection tr n args
  if let some v := (← get).norms.lookup t then return v
  let (v, cut) ← withGoal c (.norm t) t do
    match c.eqs.find? (fun (b, bargs) =>
        b.traitPath == tr && b.name == n && bargs == args) with
    | some (b, _) => normTyp c b.typ
    | none =>
      if c.shadows (.path tr) args then return t
      match ← selectImpl c (.path tr) args with
      | none => return t
      | some (ti, σ, _) =>
        -- The impl's associated type, at the impl's instantiation. It is
        -- declared with the impl's own parameters.
        match (c.k.assocImplsOfTrait.getD tr []).find? fun a =>
            a.implPath == ti.implPath && a.name == n with
        | some a =>
          if a.typParams == ti.typParams then normTyp c (substTyp σ a.typ)
          else return t
        | none => return t
  unless cut do modify fun s => { s with norms := (t, v) :: s.norms }
  return v

/-- Whether `t` (normalized) is not known to be unsized. Coherence may rest
    on a type not being `Sized` -- `impl<T> Tr for Box<T>` (with its
    implicit `T: Sized`) and `impl<U> Tr for Box<[U]>` -- so this is what
    tells such impls apart. Following rustc's builtin rule: a slice is
    unsized; a type parameter is sized exactly when a `Sized` bound on it
    is in scope; a struct is sized when its `sized_constraint` (its last
    field) is; everything else here is sized. A projection without a
    `Sized` bound in scope is not refuted, since the trait may declare
    one on it. -/
private partial def sizedHolds (c : LookupCtx) (fuel : Nat) (t : Typ) :
    LookupM Bool := do
  if c.bounds.any fun (tr, args, _, _) => tr == .sized && args == [t] then
    return true
  match t with
  | .slice _ => return false
  -- `datatypeStub`'s stand-in for a constraint that did not read.
  | .typParam n => return n == "%unknown"
  | .projection _ _ _ => return true
  | .datatype path args =>
    match (c.k.datatypes.find? (·.name == path)).bind (·.sizedConstraint) with
    | none => return true
    | some tail =>
      match fuel with
      | 0 => return true
      | fuel + 1 =>
        let dt := (c.k.datatypes.find? (·.name == path)).map (·.typParams)
        let tail ← normTyp c (substTyp ((dt.getD []).zip args) tail)
        sizedHolds c fuel tail
  | .bool | .int _ | .decorate _ _ | .mutRef _ | .fnDef _ _ _
  | .constInt _ | .array _ _ | .ptr _ | .specFn _ _
  | .pointeeMetadata _ => return true

/-- What the type-equality bounds `eqs` say at `σ` (`EqOutcome`): `notEqual`
    if one normalizes to two different concrete types, `equal` if every one
    normalizes to the same concrete type on both sides, and `maybeEqual`
    otherwise. -/
private partial def eqsHold (c : LookupCtx) (eqs : List TypEqBound)
    (σ : List (String × Typ)) : LookupM EqOutcome := do
  let outcomes ← eqs.mapM fun b => do
    let lhs ← normTyp c
      (.projection b.traitPath b.name (b.args.map (substTyp σ)))
    let rhs ← normTyp c (substTyp σ b.typ)
    return if typConcrete lhs && typConcrete rhs then
        (if lhs == rhs then EqOutcome.equal else .notEqual)
      else .maybeEqual
  return if outcomes.contains .notEqual then .notEqual
    else if outcomes.all (· == .equal) then .equal
    else .maybeEqual

/-- `completeSubst`, also solving a binding inside a larger type: in
    `impl<I: It<Item = Vec<T>>, T>`, once `I` is known `<I as It>::Item`
    can be normalized, and matching `Vec<T>` against what it normalizes to
    determines `T`. The pattern is matched with what is already bound
    substituted into it, so `(T, U)` with `T` known determines `U`. A
    projection that does not normalize to a matching shape determines
    nothing, and the impl does not apply. -/
private partial def completeSubstN (c : LookupCtx) (params : List String)
    (implEqs : List TypEqBound) (σ : List (String × Typ)) :
    LookupM (Option (List (String × Typ))) := do
  let unbound := fun (σ : List (String × Typ)) =>
    params.filter fun n => (σ.lookup n).isNone
  let ready := fun (σ : List (String × Typ)) (b : TypEqBound) =>
    (b.args.flatMap typVarsOf).all fun v =>
      !params.contains v || (σ.lookup v).isSome
  -- One binding per round; as many rounds as there are parameters.
  let mut σ := σ
  for _ in params do
    let mut next : Option (List (String × Typ)) := none
    for b in implEqs do
      let open_ := (typVarsOf b.typ).filter fun v => (unbound σ).contains v
      if open_.isEmpty || !ready σ b then continue
      let lhs ← normTyp c
        (.projection b.traitPath b.name (b.args.map (substTyp σ)))
      next := match b.typ with
        | .typParam v => some (σ ++ [(v, lhs)])
        | pat@.bool | pat@(.int _) | pat@(.decorate _ _)
        | pat@(.datatype _ _) | pat@(.slice _) | pat@(.mutRef _)
        | pat@(.fnDef _ _ _) | pat@(.projection _ _ _) | pat@(.constInt _)
        | pat@(.array _ _) | pat@(.ptr _) | pat@(.specFn _ _)
        | pat@(.pointeeMetadata _) =>
          -- Only a normalized value has a shape to match against.
          match lhs with
          | .projection _ _ _ => none
          | .bool | .int _ | .typParam _ | .decorate _ _ | .datatype _ _
          | .slice _ | .mutRef _ | .fnDef _ _ _ | .constInt _ | .array _ _
          | .ptr _ | .specFn _ _ | .pointeeMetadata _ =>
            (matchImplArg (unbound σ) (substTyp σ pat) lhs).bind (mergeSubst σ)
      if next.isSome then break
    match next with
    | some σ' => σ := σ'
    | none => break
  return if (unbound σ).isEmpty then some σ else none

/-- The impl that witnesses `tr` at `args` (normalized), its instantiation,
    and its witness term. -/
private partial def selectImpl (c : LookupCtx) (tr : TraitId)
    (args : List Typ) :
    LookupM (Option (TraitImpl × List (String × Typ) × Core.Expression.Expr)) := do
  let cands := (c.k.implsOf tr).filterMap fun ti =>
    (implMatches ti tr args).map (ti, ·)
  let ordered := [0, 1, 2].flatMap fun r =>
    cands.filter fun (ti, _) => implRank ti == r
  for (ti, σ) in ordered do
    let some σ ← completeSubstN c ti.typParams ti.typEqBounds σ | continue
    match ← eqsHold c ti.typEqBounds σ with
    | .equal => pure ()
    | .maybeEqual => if c.strict then continue
    | .notEqual => continue
    -- `Sized` carries no witness, so `witnessBounds` skips it; it is
    -- checked here. (`MetaSized` holds of every ingested type.)
    let sized ← (ti.typBounds.filter (·.trait == .sized)).allM fun b =>
      match b.args with
      | [t] => do sizedHolds c 16 (← normTyp c (substTyp σ t))
      | _ => return true
    unless sized do continue
    let ws ← (witnessBounds ti.typBounds).mapM fun b =>
      witnessOf c b.trait (b.args.map (substTyp σ))
    let some ws := ws.mapM id | continue
    let tys := ti.typParams.map fun n =>
      typeExpr ((σ.lookup n).getD (.typParam n))
    return some (ti, σ, callFn (implWitnessName ti.implPath) (tys ++ ws))
  return none

/-- The witness of `tr` at `args`, if one can be found. -/
private partial def witnessOf (c : LookupCtx) (tr : TraitId)
    (args : List Typ) : LookupM (Option Core.Expression.Expr) := do
  let args ← args.mapM (normTyp c)
  if let some w := (← get).witnesses.lookup (tr, args) then return w
  let (w, cut) ← withGoal c (.trait tr args) none do
    let inScope := c.bounds.filter fun (t, bargs, _, _) =>
      t == tr && bargs == args
    match inScope.find? (!·.2.2.2) with
    | some (_, _, w, _) => return some w
    | none =>
      match ← selectImpl c tr args with
      | some (_, _, w) => return some w
      | none => return inScope.head?.map (·.2.2.1)
  unless cut do modify fun s => { s with witnesses := ((tr, args), w) :: s.witnesses }
  return w

end

/-- The depth limit for one lookup (`LookupCtx.maxDepth`). -/
private def lookupDepth (k : KrateIx) : Nat :=
  2 * (k.traitImpls.length + k.assocTypeImpls.length + k.traits.length) + 4

/-- The lookup context for a declaration with bounds `own` and
    type-equality bounds `eqs` in scope. The bounds' arguments are
    normalized under the context with them as written, which is all a
    normalization needs: it looks bounds up only to check an impl's own
    bounds, and to see whether one shadows the impls. -/
private def lookupCtx (k : KrateIx) (own : List GenericBound)
    (eqs : List TypEqBound) (strict : Bool := false) : LookupCtx :=
  -- The bounds themselves first, then what their supertraits give: an
  -- exact witness parameter is preferred to a coercion of another.
  let witnessOf := fun (ob : GenericBound) =>
    (.fvar verusLoc (witnessId ob) none : Core.Expression.Expr)
  let closure := own.map (fun ob => (ob, witnessOf ob)) ++
    (own.foldl (fun (out, seen) ob =>
      let (more, seen) := superClosure k.traits (k.traits.length + 1) ob (witnessOf ob) seen
      (out ++ more, seen)) ([], own.map fun ob => (ob.trait, ob.args))).1
  let isGlobal := fun (args : List Typ) => (args.flatMap typVarsOf).isEmpty
  let raw : LookupCtx :=
    { k, maxDepth := lookupDepth k, strict,
      bounds := closure.map (fun (b, w) => (b.trait, b.args, w, isGlobal b.args)),
      eqs := eqs.map fun b => (b, b.args) }
  let norm := fun (args : List Typ) => (args.mapM (normTyp raw)).run' {}
  { raw with
    bounds := closure.map (fun (b, w) =>
      let args := norm b.args
      (b.trait, args, w, isGlobal args)),
    eqs := eqs.map fun b => (b, norm b.args) }

/-- A witness lookup in the scope `c` (`witnessOf`). A caller making many
    queries in one scope builds `c` once (`lookupCtx`) and passes it here,
    so its bounds are closed and normalized once. -/
private def witnessIn (c : LookupCtx) (tr : TraitId) (args : List Typ) :
    Option Core.Expression.Expr :=
  (witnessOf c tr args).run' {}

/-- The type environment of a function: parameters, return, locals. -/
private def envOf (sigs : String → Option Function)
    (dts : String → Option Datatype) (k : KrateIx) (f : Function) : TEnv :=
  let entries :=
    f.pars.map (fun p => (p.name, p.typ)) ++ [(f.ret.name, f.ret.typ)] ++
    (f.check.map (fun c => c.localDecls.map (fun d => (d.ident, d.typ)))).getD []
  let lc := lookupCtx k f.typBounds f.typEqBounds
  { var := fun v => entries.lookup v, sig := sigs, dts := dts,
    witness := witnessIn lc }

/-- A const-generic bound `const N: usize` as a proposition: `N`'s value
    is in `usize`'s range. The `ConstTypBound` expression says the same
    (`expr`). -/
private def constBoundProp (b : ConstBound) : Core.Expression.Expr :=
  (intGuard b.typ
    (callId constIntN [typeExpr b.param])).getD
      (.true verusLoc)

/-- The bounds a declaration carries, as free preconditions: each trait
    bound (`bound!Tr(T)`), each associated-type equality
    (`assoc!Tr!X(T) == ty!U(8)`) and each const-generic bound (`N` in range). The body may rely on them, and has to be able
    to, because a lemma guards its conclusion on exactly these: a vstd
    lemma on `Sized` elements (`axiom_slice_decreases_to_seq`), or a
    broadcast lemma over `T: Tr<X = u8>`, whose axiom is guarded on both
    `bound!Tr(T)` and the equality. At a *ground* type the instances settle
    them (`sizedAxioms`, an impl's bound axiom, `assocTypeAxioms`); a bare
    type parameter is not ground, and this is where its own bounds come in.

    Free, like a parameter's `has_type`: the caller's typing is what makes
    them true, so there is nothing for a caller to prove. -/
private def boundPres (f : Function) :
    List (Core.CoreLabel × Core.Procedure.Check) :=
  (f.typBounds.zipIdx.map fun (b, i) =>
    ((Label.bound f.name i).name,
      ({ expr := traitBound b.trait b.args, attr := .Free } :
        Core.Procedure.Check))) ++
  (f.typEqBounds.zipIdx.map fun (b, i) =>
    ((Label.typEq f.name i).name,
      ({ expr := typEqProp b, attr := .Free } : Core.Procedure.Check))) ++
  f.constBounds.zipIdx.map fun (b, i) =>
    ((Label.const f.name i).name,
      ({ expr := constBoundProp b, attr := .Free } : Core.Procedure.Check))

/-- Each parameter's typing fact (`typeGuard`), as a free precondition, so
    that the body may rely on Rust's typing. For a `&mut` that covers both
    projections: the current value trivially, and the prophecy because it
    *is* the final value of a well-typed place. -/
private def typingPres (dts : String → Option Datatype) (f : Function) :
    List (Core.CoreLabel × Core.Procedure.Check) :=
  f.pars.flatMap fun p =>
    let x : Core.Expression.Expr := .fvar verusLoc (vid p.name) none
    -- *Free*: assumed by the body, never asserted at a call site. Rust's
    -- typing is what makes it true, so a caller has nothing to prove.
    (typeGuard dts p.typ x).toList.map fun g =>
      ((Label.hasType f.name p.name).name,
        ({ expr := g, attr := .Free } : Core.Procedure.Check))

/-- The return's typing fact, as a free postcondition: Rust's typing,
    which is what Verus assumes of a call's result. -/
private def typingPosts (dts : String → Option Datatype) (f : Function) :
    List (Core.CoreLabel × Core.Procedure.Check) :=
  if isUnitRet f.ret.typ then [] else
  (typeGuard dts f.ret.typ (.fvar verusLoc (vid f.ret.name) none)).toList.map
    fun g => ((Label.retHasType f.name).name,
      ({ expr := g, attr := .Free } : Core.Procedure.Check))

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
            (.det (.fvar verusLoc (vid d.ident) none)) ∅]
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


/-- Get the `requires` clause inherited from the trait.
    Trait impl methods cannot declare their own `requires`; they are always
    inherited from the trait: `method` is the trait's declaration and
    `implPath` the impl. `none` when they cannot be had -- the declaration
    or the impl is not in the log, a witness does not resolve, or they
    name what the impl does not bind. -/
private def implInheritedReqs (ab : Nat) (sigs : String → Option Function)
    (dts : String → Option Datatype) (k : KrateIx) (traitPath method implPath : String)
    (f : Function) : Except Err (Option (List Core.Expression.Expr)) := do
  let some g := (k.fn? method).filter (·.kind == .traitMethodDecl traitPath)
    | return none
  if g.decl.reqs.isEmpty then return some []
  let some ti := (k.implsOf (.path traitPath)).find? (·.implPath == implPath)
    | return none
  let ownCount := g.typParams.length - ti.traitTypArgs.length
  let θ := g.typParams.zip (ti.traitTypArgs ++
    (f.typParams.drop (f.typParams.length - ownCount)).map .typParam)
  let witnessApp := callFn (implWitnessName ti.implPath)
    (ti.typParams.map (fun n => typeExpr (.typParam n)) ++
      (witnessBounds ti.typBounds).map fun b => .fvar verusLoc (witnessId b) none)
  let fWitness := witnessIn (lookupCtx k f.typBounds f.typEqBounds)
  let some wσ := (witnessBounds g.typBounds).mapM (fun b =>
      let args := b.args.map (substTyp θ)
      if b.trait == .path traitPath && args == ti.traitTypArgs then
        some (witnessId b, witnessApp)
      else (fWitness b.trait args).map fun w => (witnessId b, w))
    | return none
  let vσ := (g.pars.zip f.pars).map fun (gp, fp) =>
    (vid gp.name, if isTypParam gp.typ
      then boxIfNeeded fp.typ (.fvar verusLoc (vid fp.name) none)
      else .fvar verusLoc (vid fp.name) none)
  let σ := wσ ++ vσ ++ θ.map fun (n, t) => (tyId n, typeExpr t)
  let inst := mapFVars fun y => (σ.find? (·.1 == y)).map (·.2)
  let env := envOf sigs dts k g
  let reqs ← g.decl.reqs.mapM fun e => do
    return inst (← expr ab env vid e)
  let inputs := (tyParams f.typParams ++ witnessParams f.typBounds).map (·.1) ++
    f.pars.map (vid ·.name)
  if reqs.any (fun e => (freeIdents e).any (!inputs.contains ·)) then return none
  return some reqs

/-- Translate an exec/proof function to a Core procedure.

    Parameters map one-to-one onto inputs.
    A parameter SST declares `mutable` gets a
    body-local copy (`runId`) because Core inputs are immutable; the
    contract keeps naming the input, which is the pre-state value.

    The procedure is named `header`, `f`'s own name unless a trait
    method's default body is being checked apart from it
    (`defaultBodyName`). Labels keep `f`'s name either way, so a failure
    reads as the method's. -/
def procedureOf (ab : Nat) (dts : String → Option Datatype)
    (isProc : String → Bool) (sigs : String → Option Function)
    (k : KrateIx) (f : Function)
    (header : Ident := .item f.name) :
    Except Err Core.Procedure := do
  let inputs ← f.pars.mapM fun p => do return (vid p.name, ← typ p.typ)
  -- Every type parameter arrives as a value: the leading `VerusType`
  -- inputs. `typeArgs` binds only the Core type variables that *survive*
  -- erasure, so a procedure generic in a bare position has none.
  let inputs := tyParams f.typParams ++ witnessParams f.typBounds ++ inputs
  let outputs : List (Core.CoreIdent × LMonoTy) ←
    if isUnitRet f.ret.typ then pure []
    else pure [(vid f.ret.name, ← typ f.ret.typ)]
  -- Contracts are stated over the pre-state parameters, i.e. the inputs,
  -- so they render every variable as itself.
  let env := envOf sigs dts k f
  -- The preconditions, from the same place as the postconditions below
  -- and for the same reason: `decl.reqs` holds only what the function
  -- itself declares, while `check.reqs` is what its body may assume,
  -- which for a trait-method `impl` includes the `requires` inherited
  -- from the trait. Verus obliges every caller of the impl to establish
  -- those, so they are this procedure's preconditions too; without them
  -- an impl's `ensures` that needs them could not be proved.
  let reqSrc := match f.check with
    | some chk => chk.reqs
    | none => f.decl.reqs
  let preExprs ← reqSrc.mapM (expr ab env vid)
  -- Without a check node an impl method's declaration lacks the `requires`
  -- it inherits; they come from the trait (`implInheritedReqs`). Unless
  -- the declaration carries them already, which `--only` does for an
  -- impl method it keeps without a body: Verus forbids an impl to declare
  -- `requires` of its own, so any there are the inherited ones.
  --
  -- When they cannot be had, the precondition is `false`: sound, since
  -- what the impl requires is unknown. Its label says why a call to it
  -- fails, as in
  --   requires [m.impl&%0.m_inherited_requires_unknown]: false;
  let inheritedPre : Option (List Core.Expression.Expr) ←
    match f.kind, f.check, f.decl.reqs with
    | .traitMethodImpl traitPath method implPath, none, [] =>
      implInheritedReqs ab sigs dts k traitPath method implPath f
    | _, _, _ => pure (some [])
  -- The postconditions to state. SST keeps two lists and they are *not*
  -- the same: `decl.enss` is caller-facing and holds only what the
  -- function itself declares, while `check.post_condition.ens_exps` is the
  -- obligation set the body has to discharge. For a trait-method `impl`
  -- those differ by exactly the `ensures` inherited from the trait --
  -- which the impl must satisfy and a caller may rely on -- so taking
  -- `decl.enss` here would silently drop it and let an impl that violates
  -- its trait's contract verify.
  --
  -- A function with no body has no `check` to take them from, and nothing
  -- to check against either: its postconditions are free.
  let postSrc := match f.check with
    | some chk => chk.postCondition.ensExps
    | none => f.decl.enss
  -- Both lists name the result, `decl.enss` as the return parameter and
  -- `ens_exps` as `post_condition.dest`. They are the same parameter, so a
  -- disagreement means the log shape moved under us and the postconditions
  -- would be stated over a variable the procedure does not bind.
  if let some chk := f.check then
    if let some d := chk.postCondition.dest then
      unless d == f.ret.name do
        .error (.internal s!"the post-condition of {f.name} names its \
          result {d}, but its return parameter is {f.ret.name}")
  let postExprs ← postSrc.mapM (expr ab env vid)
  let ensAttr : Core.Procedure.CheckAttr :=
    if f.check.isNone then .Free else .Default
  let nm := f.name
  let preconditions := typingPres dts f ++ boundPres f ++
    ((preExprs.zip reqSrc).mapIdx fun i q =>
      ((Label.requires nm i).name, ({ expr := q.1, md := mdOf q.2.span } :
        Core.Procedure.Check))) ++
    match inheritedPre with
    | some es => es.mapIdx fun i e =>
      ((Label.inheritedRequires nm i).name, ({ expr := e } : Core.Procedure.Check))
    | none =>
      [((Label.inheritedRequiresUnknown nm).name,
        ({ expr := .false verusLoc } : Core.Procedure.Check))]
  -- A trait method's *declaration* is the procedure an *unresolved* call
  -- goes through: `t.foo()` on a generic `t: &T` cannot be settled on an
  -- impl, so the call names the trait's own symbol. What a caller may
  -- assume there is the trait's declared `ensures` -- `postSrc`, above --
  -- *and* whatever the impl adds, which is the trait's `ensures`
  -- projection. Which impl is not known, so the projection is applied at
  -- the witness *parameter* and says nothing until a caller supplies a
  -- concrete one; `traitImplDecls` is what pins it per impl.
  --
  -- A caller needs no extension on the `requires` side: Verus obliges an
  -- impl's `requires` to be no stronger than the trait's, so the trait's
  -- is all a generic caller has to establish.
  let extension : List (String × Core.Procedure.Check) :=
    match f.kind with
    | .traitMethodDecl traitPath =>
      if !f.typBounds.any (·.trait == .path traitPath) then [] else
          -- The projection takes this procedure's own inputs: its type
          -- parameters, the witness parameters `projBounds` names (the
          -- impl's, unknown until a caller supplies it, and any of the
          -- method's own) and its values, at the sorts the trait
          -- declares, which these already are.
          let ws : List Core.Expression.Expr :=
            (projBounds traitPath f).map fun b => .fvar verusLoc (witnessId b) none
          let args : List Core.Expression.Expr :=
            f.pars.map fun par => .fvar verusLoc (vid par.name) none
          let retE : Core.Expression.Expr :=
            if isUnitRet f.ret.typ then
              -- A unit-returning method binds no output, so the result
              -- slot takes the unit value itself.
              match f.ret.typ.core with
              | .datatype path _ => callFn (ctorOf path path) []
              | .bool | .int _ | .typParam _ | .decorate _ _ | .slice _
              | .mutRef _ | .fnDef _ _ _ | .projection _ _ _
              | .constInt _ | .array _ _ | .ptr _ | .specFn _ _
              | .pointeeMetadata _ => .fvar verusLoc (vid f.ret.name) none
            else .fvar verusLoc (vid f.ret.name) none
          -- Free: this procedure has no body (`declOf` checks a default
          -- body apart from it), and the projection is what the impl
          -- supplies, so it is the impl's to establish.
          [((Label.ensuresImpl nm).name,
            ({ expr := callFn
                  (traitMemberName traitPath (lastSegment f.name) false)
                  (f.typParams.map (fun n => typeExpr (.typParam n)) ++
                    ws ++ args ++ [retE]),
               attr := .Free, md := ∅ } : Core.Procedure.Check))]
    | _ => []
  let postconditions := typingPosts dts f ++
    (postExprs.zip postSrc).mapIdx (fun i q =>
      ((Label.ensures nm i).name,
        ({ expr := q.1, attr := ensAttr, md := mdOf q.2.span } :
          Core.Procedure.Check))) ++ extension
  -- No body in SST is no body in Core, so a call to it goes by its contract.
  let body : Core.Procedure.Body ← match f.check with
    | none => pure .abstract
    | some chk =>
      let muts := mutParams f
      let cur : VarPos := fun v => if muts.contains v then runId v else vid v
      let ensAsserts ← chk.postCondition.ensExps.mapM fun e => do
        return (← expr ab env cur e, e.span)
      let ctx : Ctx :=
        { ab, env, dts, cur, isProc, ensAsserts,
          ret := if isUnitRet f.ret.typ then none else some (vid f.ret.name) }
      pure (.structured ((← localDecls f chk) ++ (← stm ctx chk.body)) false)
  return { header := { name := cid header,
                       -- Nothing is polymorphic at the Core level any more: every type
                       -- argument is `Poly`, so no type variable survives.
                       typeArgs := [],
                       inputs := inputs, outputs := outputs },
           spec := { preconditions, postconditions },
           body }

/-- Translate a spec function to a Core (pure) function: uninterpreted
    when it has no definition (`uninterp spec fn`), definitional
    otherwise. Spec functions are the ones applied inside contracts, so
    they must be Core function symbols rather than procedures. -/
private def funcOf (ab : Nat) (sigs : String → Option Function)
    (dts : String → Option Datatype) (k : KrateIx) (f : Function) :
    Except Err Core.Function := do
  let inputs ← f.pars.mapM fun p => do return (vid p.name, ← typ p.typ)
  let inputs := tyParams f.typParams ++ witnessParams f.typBounds ++ inputs
  let output ← typ f.ret.typ
  let body ← match f.specBody with
    | none => pure none
    | some b =>
      pure (some (← expr ab (envOf sigs dts k f) vid b))
  return { name := cid (.item f.name), typeArgs := [],
           isConstr := false, inputs, output, body }

/-- What a spec function's result is: a value of its declared type,
    whenever its arguments are values of theirs -- Verus's own typing axiom
    for a function.

    ```
    axiom result_typing!member!t.t$Tr!get: forall tp!Self$, wit!…, self?x ::
      { member!t.t$Tr!get(tp!Self$, wit!…, self?x) }
      has_type(tp!Self$, self?x) ==>
        has_type(assoc!t.t$Tr!X(tp!Self$), member!t.t$Tr!get(tp!Self$, wit!…, self?x))
    ```

    True because a spec function is total and returns its type, an impl
    of a trait's spec member returns the member's, and every type has a
    value -- at every instantiation, which is what the axiom claims, since
    nothing guards the type arguments. `has_type` is defined so that this
    holds of every `VerusType`, including those no Rust type denotes (an
    array whose length is `ConstInt(-1)`). Without it nothing
    says even that an uninterpreted `fn h(x: int) -> u8` is at most 255,
    and a lemma guarded on its argument's `has_type` cannot fire on a
    trait method's result. `callee` is the Core function applied, which
    takes the type parameters, the witnesses of `bounds` and the values,
    in that order. A result whose type says nothing (`int`, `bool`) gets
    no axiom. -/
private def resultTypingAxiom (dts : String → Option Datatype) (f : Function)
    (callee : Ident) (bounds : List GenericBound) :
    Except Err (Option Core.Decl) :=
  let vals := f.pars.map fun p => (vid p.name, sortOf p.typ)
  let binders := tyParams f.typParams ++ witnessParams bounds ++ vals
  let app := callFn callee
    (f.typParams.map (fun n => typeExpr (.typParam n)) ++
      (witnessBounds bounds).map (fun b => .fvar verusLoc (witnessId b) none) ++
      f.pars.map fun p => .fvar verusLoc (vid p.name) none)
  (typeGuard dts f.ret.typ app).mapM fun concl => do
    let guards := f.pars.filterMap fun p =>
      typeGuard dts p.typ (.fvar verusLoc (vid p.name) none)
    let body := guards.foldr (fun g acc => bin (.bool .Implies) g acc) concl
    return Core.Decl.ax
      { name := (Ident.resultTyping callee).name,
        e := ← mkQuantI1 .all binders app body } ∅

/-- `f` with its contract dropped, for when it does not translate: no
    body, definition or postcondition. Its preconditions are not dropped
    but replaced by `false` -- dropping them would stop obliging every
    caller to establish them, and so pass a call that should fail. A
    function that had none keeps none. -/
private def contractless (f : Function) : Function :=
  let hadReqs := !f.decl.reqs.isEmpty ||
    (f.check.map (!·.reqs.isEmpty)).getD false
  let no : Exp := .mk f.span .bool (.const (.bool false))
  { f with specBody := none, check := none, broadcastAxiom := none,
           decl := { reqs := if hadReqs then [no] else [] } }

/-- The procedure checking a trait method's default body, apart from the
    method's own procedure. -/
private def defaultBodyName (method : String) : Ident := .defaultBody method

/-- A spec function becomes a Core `func`; an exec/proof function becomes
    a procedure.

    An exec trait method with a default body becomes *two* procedures.
    The method's own is what every call through the trait goes to, and
    has no body: its postconditions are free, and are the trait's
    `ensures` plus the impl's projection -- not the `default_ensures`,
    which holds only of impls that inherit the body, and reaches a caller
    through those impls' projection axioms (`inheritedDefaultAxioms`).
    The other checks the body, against everything the body promises:
    `check.post_condition.ens_exps`, which is the `ensures` and the
    `default_ensures` together. -/
private def declOf (ab : Nat) (dts : String → Option Datatype)
    (isProc : String → Bool) (sigs : String → Option Function)
    (k : KrateIx) (f : Function) :
    Except Err (List Core.Decl) := do
  if f.mode == .spec then
    return [Core.Decl.func (← funcOf ab sigs dts k f) (mdOf f.span)]
  match f.kind, f.check with
  | .traitMethodDecl _, some _ =>
    let iface ← procedureOf ab dts isProc sigs k
      { f with check := none }
    let body ← procedureOf ab dts isProc sigs k
      { f with kind := .static } (defaultBodyName f.name)
    return [Core.Decl.proc iface (mdOf f.span), Core.Decl.proc body (mdOf f.span)]
  | _, _ =>
    return [Core.Decl.proc (← procedureOf ab dts isProc sigs k f)
      (mdOf f.span)]

/-! ## Undeclared callees

-- TODO: This section should be unnecessary; an SST log should contain
-- a declaration for every call.

An SST log covers the module Verus was verifying, so calls into other
modules and into `vstd` have no declaration in it. Every SST expression
carries its type, so the signature is recoverable from the call site: a
spec application becomes an *uninterpreted* Core function, whose result is
unconstrained, and an exec/proof call a Core procedure with no
postcondition and the precondition `false`. What the callee requires is
unknown, and leaving it out would pass a call that violates it; with
`false`, every such call is reported unproved instead. -/

/-- One declaration per distinct stub (`stubName`) of the calls `calls`
    to callees `declared` does not cover, built by `mk` from the stub's
    name, its inputs (a `VerusType` per type argument, then one per value
    argument) and its result type. A signature that does not translate is
    a note, not an error. -/
private def stubDecls {τ : Type} (calls : List (String × List Typ × List Typ × Option τ))
    (resTyp : τ → Typ) (declared : String → Bool)
    (mk : Ident → List (Core.CoreIdent × LMonoTy) → Option LMonoTy →
      Except Err Core.Decl) :
    Except Err (List Core.Decl × List String) := do
  let mut out : List Core.Decl := []
  let mut seen : Std.HashSet Ident := {}
  let mut notes : List String := []
  for (fn, tys, argTys, resTy) in calls do
    let name := stubName fn tys.length argTys (resTy.map resTyp)
    if declared fn || seen.contains name then continue
    seen := seen.insert name
    match (do
      let inputs ← argTys.zipIdx.mapM fun ((t, i) : Typ × Nat) => do
        return (gid .a i, ← typ t)
      let output ← resTy.mapM fun t => typ (resTyp t)
      mk name (tyParamsPositional tys.length ++ inputs) output) with
    | .ok d => out := out ++ [d]
    | .error e => notes := notes ++ [s!"{fn}: {e}"]
  return (out, notes)

/-- Uninterpreted Core functions for the spec applications the crate
    makes but does not declare, one per observed signature (`stubName`). -/
private def stubFuncs (k : KrateIx) (declared : String → Bool) :
    Except Err (List Core.Decl × List String) :=
  stubDecls ((allSpecCalls k).map fun (fn, tys, as, r) => (fn, tys, as, some r)) id
    declared fun name inputs output =>
      -- A spec application always has a result.
      return Core.Decl.func
        { name := name.cid, typeArgs := [], isConstr := false, inputs,
          output := output.getD (sortOf .bool), body := none } ∅

/-- Contract-free Core procedures for the exec/proof calls the crate
    makes but does not declare, one per observed signature (`stubName`).
    Whatever the callee requires is unknown here -- it is a node the reader
    skipped, or one the log does not carry -- so no call to it can be shown
    to meet it: `requires false`. A stub with no precondition would pass a
    call that should fail. -/
private def stubProcs (k : KrateIx) (declared : String → Bool) :
    Except Err (List Core.Decl × List String) :=
  stubDecls (allProcCalls k) id declared fun name inputs output =>
    -- The call site binds its destination as an `outArg`, so the stub
    -- declares the matching output.
    return Core.Decl.proc
      { header := { name := name.cid, typeArgs := [], inputs,
                    outputs := (output.map fun t => [(gid .res, t)]).getD [] },
        spec := { preconditions :=
                    [((Label.stubUnknownRequires name).name,
                      ({ expr := .false verusLoc } : Core.Procedure.Check))],
                  postconditions := [] },
        body := .abstract } ∅

/-! ## Ordering and axioms -/

-- TODO: the order here is per module; Verus's is crate-wide. See *Known
-- limitations* in `docs/VerusFrontend.md`.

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

/-- The global axiom for a `broadcast proof fn`, whose conclusion Verus
    assumes everywhere. Verus pre-builds the conclusion with the lemma's
    `requires` as a hypothesis, so the body is the whole statement. -/
private def axiomsOf (ab : Nat) (sigs : String → Option Function)
    (dts : String → Option Datatype) (k : KrateIx) (f : Function) :
    Except Err (List Core.Decl) := do
  let some (bps, body, trigs) := f.broadcastAxiom | return []
  -- The lemma's own bounds are in scope: its procedure binds a witness
  -- parameter per bound, and the axiom quantifies over the same names.
  let lc := lookupCtx k f.typBounds f.typEqBounds
  let env : TEnv :=
    { var := fun v => (bps.map (fun p => (p.name, p.typ))).lookup v,
      sig := sigs, dts := dts,
      witness := witnessIn lc }
  let bodyE ← expr ab env vid body
  -- One axiom, like a spec function's definition (`defAxiomsOf`): the
  -- lemma's type parameters, its bounds' witnesses and its value
  -- parameters are all quantified, and the parameters erased to `Poly`
  -- carry the `has_type` their binder would otherwise have said by
  -- sitting at a concrete sort.
  --
  -- Specializing to the instantiations the module happens to mention was
  -- hopeless here for a reason particular to broadcast lemmas: a vstd
  -- lemma's conclusion is the *only* place its types appear, so there was
  -- usually nothing to specialize to and the lemma became no axiom at
  -- all. `axiom_slice_decreases_to_seq` is one such.
  let binders ← bps.mapM fun p => do return (vid p.name, ← typ p.typ)
  let guarded := bps.foldr (fun p acc =>
      match typeGuard dts p.typ (.fvar verusLoc (vid p.name) none) with
      | some g => bin (.bool .Implies) g acc
      | none => acc)
    bodyE
  -- The pattern is the trigger Verus chose for the lemma. Nothing here
  -- could infer one as well: the conclusion is typically an implication
  -- or a conjunction, so its head is no use, and its binders sit under
  -- `box` applications, which is exactly the shape that makes a solver's
  -- own choice match over every tuple of boxed values.
  let pats ← trigs.mapM fun g => g.mapM (expr ab env vid)
  let allBinders :=
    tyParams f.typParams ++ witnessParams f.typBounds ++ binders
  return [ Core.Decl.ax
    { name := (Ident.fnAxiom f.name).name,
      e := ← mkQuantIT .all allBinders pats guarded } ∅ ]

/-- The definitional axiom of a *polymorphic* spec function with a body.
    SMT has no polymorphic `define-fun`, so the function is declared
    uninterpreted and its body comes back as **one** universally
    quantified axiom:

    ```
    axiom def!t.pair_eq: forall tp!T : verus!VerusType, x?x : verus!Poly, y?x : verus!Poly ::
      has_type(tp!T, x?x) ==> has_type(tp!T, y?x) ==>
        t.pair_eq(tp!T, x?x, y?x) == (x?x == y?x)
    ```

    One axiom for every instantiation. Each parameter is bound at its
    declared sort, which is `Poly` for one erased to it, and carries the
    bound its type carries (`typeGuard`): on an erased parameter that
    `has_type` is what restricts the binder to genuine erasures of the
    type; on a concrete one it is the type's invariant.

    Being general, the axiom also covers declarations no call site
    instantiates at a ground type: every const generic (`width::<N>()` is
    called at the caller's `N`) and every bounded function, whose equation
    needs the instance's witness -- the type parameters and witnesses are
    quantified like anything else. -/
private def defAxiomsOf (ab : Nat) (sigs : String → Option Function)
    (dts : String → Option Datatype) (k : KrateIx) (f : Function) :
    Except Err (List Core.Decl) := do
  let some b := f.specBody | return []
  let env := envOf sigs dts k f
  let bodyE ← expr ab env vid b
  let binders ← f.pars.mapM fun p => do return (vid p.name, ← typ p.typ)
  let wBinders := witnessParams f.typBounds
  let appF := callFn (.item f.name)
    (f.typParams.map (fun n => .fvar verusLoc (tyId n) none) ++
      wBinders.map (fun (w, _) => .fvar verusLoc w none) ++
      f.pars.map (fun p => .fvar verusLoc (vid p.name) none))
  let guarded := f.pars.foldr (fun p acc =>
      match typeGuard dts p.typ (.fvar verusLoc (vid p.name) none) with
      | some g => bin (.bool .Implies) g acc
      | none => acc)
    (.eq verusLoc appF bodyE)
  -- The application this axiom defines, which is Verus's choice too: a
  -- single term covering every binder. Without it the solver matches on
  -- the boxed arguments instead, and an axiom whose binders all sit under
  -- a `box!…` then fires over every *pair* of boxed values.
  return [ Core.Decl.ax
    { name := (Ident.defOf (.item f.name)).name,
      e := ← mkQuantI1 .all (tyParams f.typParams ++ wBinders ++ binders)
            appF guarded } ∅ ]

/-- The Core constant one spec closure lifts to, and the axioms that say
    what it is (*Spec closures*).

    `e` is the `lambda` node; `hasPair n` says whether the `box`/`unbox`
    pair for an `n`-argument spec function was declared, which the
    `has_type` claim needs. -/
private def closureDecls (ab : Nat) (env : TEnv) (hasPair : Nat → Bool)
    (witnessSorts : Core.CoreIdent → Option LMonoTy) (e : Exp) :
    Except Err (List Core.Decl × List Core.Decl × Option String) := do
  let .mk sp ety (.lambda bs body) := e | return ([], [], none)
  let .specFn _ retTy := ety.core
    | .error (.internal s!"a spec closure at the non-function type \
        {repr ety.core}")
  let (tyIds, wids, caps) ← closureArgs env bs body
  let n := bs.length
  let name := closureName sp
  -- The body, with the closure's own binders in scope.
  let env' : TEnv := { env with var := (fun v =>
    match bs.lookup v with | some t => some t | none => env.var v) }
  let bodyE ← expr ab env' vid body
  -- `apply` takes its arguments erased, so each binder is replaced by the
  -- corresponding `Poly` argument read back at the binder's type.
  let argNames := (List.range n).map fun i => gid .a i
  let σ : List (Core.CoreIdent × Core.Expression.Expr) :=
    (bs.zip argNames).map fun ((v, t), a) =>
      (vid v, unboxIfNeeded t (.fvar verusLoc a none))
  let bodyE := mapFVars (fun y => (σ.find? (·.1 == y)).map (·.2)) bodyE
  let tyBinders : List (Core.CoreIdent × LMonoTy) :=
    tyIds.map fun n => (n, verusTypeTy)
  -- A witness parameter's sort comes from the bound it belongs to, which
  -- `witnessSorts` recovers from its identifier. An identifier with no
  -- sort is one no bound in the module explains, so the closure cannot be
  -- given a signature at all and is left opaque below.
  let wBinders : List (Core.CoreIdent × LMonoTy) ← wids.mapM fun w =>
    match witnessSorts w with
    | some ty => .ok (w, ty)
    | none => .error (.internal s!"a spec closure resolves a witness to \
        {w.name}, which no bound in this module declares")
  let capBinders ← caps.mapM fun (v, t) => do return (vid v, ← typ t)
  let selfArgs :=
    tyIds.map (fun t => (.fvar verusLoc t none : Core.Expression.Expr)) ++
      wBinders.map (fun (w, _) => (.fvar verusLoc w none : Core.Expression.Expr)) ++
      caps.map fun (v, _) => (.fvar verusLoc (vid v) none : Core.Expression.Expr)
  let self := callFn name selfArgs
  let applied := callFn (.specFnApply n)
    (self :: argNames.map fun a => .fvar verusLoc a none)
  -- The closure's type, as a `VerusType` value. Its own type parameters
  -- are in scope as the constant's leading arguments, so this is fine
  -- even when the closure is not ground.
  let tyE := typeExpr ety.core
  let boxedSelf := callFn (.box (.specFn n))
    ((bs.map (fun (_, t) => typeExpr t) ++ [typeExpr retTy]) ++ [self])
  -- The closure is a value of its type only given values of the captures'
  -- types. A capture sits at its erased Core sort -- `int` for a `u8` --
  -- so unguarded this would claim `|x: int| k`, with `k: u8`, returns a
  -- `u8` for every `int` `k`, and through the application-typing axiom
  -- that `0 <= k < 256` for every `int`.
  let capGuards := caps.filterMap fun (v, t) =>
    typeGuard env.dts t (.fvar verusLoc (vid v) none)
  let hasType : List Core.Decl ←
    if !hasPair n then pure [] else do
    pure [ Core.Decl.ax
        { name := (Ident.closureHasType sp.span).name,
          e := ← mkQuantI1 .all (tyBinders ++ wBinders ++ capBinders) boxedSelf
                (capGuards.foldr (fun g acc => bin (.bool .Implies) g acc)
                  (polyHasType tyE boxedSelf)) } ∅ ]
  -- Split, because the two ends need different company: the constant has
  -- to be declared before the function bodies that mention it, and its
  -- axioms have to come after whatever the closure's body calls.
  let decl : Core.Decl :=
    Core.Decl.func
      { name := cid name, typeArgs := [], isConstr := false,
        inputs := tyBinders ++ wBinders ++ capBinders,
        output := specFnTy n,
        body := none } (mdOf sp)
  -- `apply` takes its arguments erased, so each stands for a value of the
  -- binder's type and carries that type's bound -- the same guard a
  -- quantifier's binder gets (`typeGuard`), and the same one Verus puts
  -- on its own `fun%n.apply_definition`.
  let argGuards := (bs.zip argNames).filterMap fun ((_, t), a) =>
    hasTypeGuardPoly env.dts t (.fvar verusLoc a none)
  let defAx :=
    Core.Decl.ax
      { name := (Ident.defOf name).name,
        e := ← mkQuantI1 .all
              (tyBinders ++ wBinders ++ capBinders ++
                argNames.map (fun a => (a, polyTy)))
              applied
              (argGuards.foldr (fun g acc => bin (.bool .Implies) g acc)
                (.eq verusLoc applied (boxIfNeeded retTy bodyE))) } ∅
  -- Anything still free in the equation is a reference the lifted
  -- constant cannot carry. The known case is a witness: the parameters
  -- above are the bounds the body's *calls* name, but resolving one can
  -- rewrite it into a term over quite different witnesses -- through a
  -- blanket impl whose own bound is the enclosing declaration's, or
  -- through a supertrait coercion, both of which name an own-bound
  -- witness. Rather than emit a dangling axiom (which Core rejects
  -- outright, taking the whole module with it) the closure is left
  -- opaque: the constant still exists, so every use of it still resolves,
  -- and only what applying it does goes unsaid.
  let dangling := (match defAx with
    | .ax a _ => freeIdents a.e
    | _ => []).eraseDups
  if !dangling.isEmpty then
    return ([decl], [], some name.name)
  return ([decl], defAx :: hasType, none)

/-- A type together with every type nested in it. A value gets boxed at a
    datatype field's type, a sequence's element type or a reference's
    referent type, not only at a call's type arguments, so the sorts that
    need a `box`/`unbox` pair are the *subterms* of the types the module
    mentions. -/
private partial def typSubterms (t : Typ) : List Typ :=
  t :: match t with
    | .decorate _ inner | .slice inner | .mutRef inner =>
      typSubterms inner
    | .datatype _ args | .fnDef _ args _ | .projection _ _ args =>
      args.flatMap typSubterms
    | .array e l => typSubterms e ++ typSubterms l
    | .ptr t | .pointeeMetadata t => typSubterms t
    | .specFn args ret => (args ++ [ret]).flatMap typSubterms
    | .bool | .int _ | .typParam _ | .constInt _ => []

/-- `typSubterms`, with every `FnDef`'s resolved slot cleared. The slot is
    not part of the type's identity (`typeKey`, `typeExpr` and
    `matchImplArg` all ignore it), so leaving it in would put two spellings
    of one type in the list and declare its `box`/`unbox` pair twice. -/
private partial def typSubtermsNorm (t : Typ) : List Typ :=
  (typSubterms t).map fun t =>
    match t with
    | .fnDef p args _ => .fnDef p args none
    | t@.bool | t@(.int _) | t@(.typParam _) | t@(.decorate _ _)
    | t@(.datatype _ _) | t@(.slice _) | t@(.mutRef _)
    | t@(.projection _ _ _) | t@(.constInt _) | t@(.array _ _)
    | t@(.ptr _) | t@(.specFn _ _) | t@(.pointeeMetadata _) => t

/-- The types whose *values* the module moves around: signatures, locals,
    datatype fields, and the type arguments of its calls. These are the
    ones that need a `box`/`unbox` pair.

    An impl's `trait_typ_args` are deliberately not here -- they say which
    types an impl *covers*, not which values exist. `&mut F` from one of
    std's blanket `FnOnce` impls is nothing this module ever boxes, and
    declaring a pair for it would drag in the `MutRef` datatype that a
    crate using no `&mut` does not declare. -/
private def boxedTypesIn (k : KrateIx) : List Typ :=
  let fromFns := k.functions.flatMap fun f =>
    f.pars.map (·.typ) ++ [f.ret.typ] ++
    (f.check.map (fun c => c.localDecls.map (·.typ))).getD []
  let fromDts := k.datatypes.flatMap fun d =>
    d.variants.flatMap fun v => v.fields.map (·.2)
  let fromCalls := ((allSpecCalls k).map (·.2.1) ++
    (allProcCalls k).map (·.2.1)).flatten
  -- An impl's `trait_typ_args` are types too, and for the `FnOnce`
  -- instances Verus derives they are the only place a function item's type
  -- is mentioned.
  -- `call_ensures`'s type arguments: its `[F, Args]` appears nowhere else,
  -- since the derived instance is stated generically over `Self%`
  -- (`keepTraitImpl`).
  let fromCallEns := (k.functions.flatMap fun f =>
    (exprsOf f).flatMap callEnsuresInExp ++
      (f.check.map (fun c => callEnsuresInStm c.body)).getD []).flatten
  -- A function item's own `FnOnce` instance boxes the item and its
  -- argument tuple (`fnOnceAxioms`), and under `--only` the code that would
  -- otherwise mention them may be pruned. Only an instance at a function
  -- item: the forwarding ones (`&F`, `&mut F`, `Box<F>`) get no axiom.
  let fromFnOnce := k.traitImpls.flatMap fun ti =>
    if ti.traitPath != fnOnceTrait then [] else
    match ti.traitTypArgs with
    | [f, args] => if let .fnDef .. := f.core then [f, args] else []
    | _ => []
  let fromQuants := k.functions.flatMap fun f =>
    (exprsOf f).flatMap quantTypesInExp ++
      (f.check.map (fun c => quantTypesInStm c.body)).getD []
  -- A spec closure's own type. It need not appear in any signature -- a
  -- closure handed straight to `Seq::new` is typed by the *callee*, which
  -- may be a cross-module stub this module never declares -- yet the
  -- closure lifts to a constant of that spec-function sort, so the sort
  -- and its `box`/`unbox` pair have to exist.
  let fromClosures := k.functions.flatMap fun f =>
    ((exprsOf f).flatMap closuresInExp ++
      (f.check.map (fun c => closuresInStm c.body)).getD []).map (·.typ)
  -- A height comparison's operands, which it boxes at their own types --
  -- and the type of `s@` is a call's *result*, so it reaches this list
  -- nowhere else.
  let fromHeights := k.functions.flatMap fun f =>
    (exprsOf f).flatMap heightTypesInExp ++
      (f.check.map (fun c => heightTypesInStm c.body)).getD []
  -- The right side of a `T: Tr<X = u8>` bound. A value of `T::X` is a
  -- `u8` under the bound, and Verus unboxes it at `u8` where it is used as
  -- one, though `u8` itself may appear in no signature.
  let fromTypEqs := (k.functions.flatMap (·.typEqBounds) ++
    k.traits.flatMap (·.typEqBounds) ++ k.traitImpls.flatMap (·.typEqBounds) ++
    k.assocTypeImpls.flatMap (·.typEqBounds)).map (·.typ)
  -- And `int`, always: its pair is the one every integer type shares, and
  -- `CastToInteger` reads an erased integer with its `unbox` even in a
  -- module that boxes no integer itself.
  (.int .int :: fromFns ++ fromDts ++ fromCalls ++ fromCallEns ++ fromFnOnce ++
    fromQuants ++ fromClosures ++ fromHeights ++ fromTypEqs).flatMap
    typSubtermsNorm

/-- Every type the module mentions, `boxedTypesIn` plus the types its
    impls cover. Used where only a `VerusType` *value* is needed (the
    sizedness axioms, the `FnDef` sorts), never to decide what to box. -/
private def allTypesIn (k : KrateIx) : List Typ :=
  let tys := boxedTypesIn k ++
    (k.traitImpls.flatMap (·.traitTypArgs)).flatMap typSubtermsNorm
  -- A smart pointer's allocator is a type value and nothing is boxed at
  -- it, so it is here and not in `boxedTypesIn`: an impl over `Box<F, A>`
  -- guards on `A: Sized`, which `sizedAxioms` has to settle at `Global`.
  tys ++ (tys.filterMap fun t => match t with
    | .decorate d _ => decorationAllocator d
    | .bool | .int _ | .typParam _ | .datatype _ _ | .slice _
    | .mutRef _ | .fnDef _ _ _ | .projection _ _ _ | .constInt _
    | .array _ _ | .ptr _ | .specFn _ _ | .pointeeMetadata _ =>
      none).flatMap typSubtermsNorm

/-- The function items whose type the module mentions, with the arity of
    that type's argument list, deduplicated by path. One opaque sort and
    one constant are declared per path (`fnDefName`, `fnDefConst`) and one
    `VerusType` variant (`fnDefVariant`). -/
private def fnDefsIn (k : KrateIx) : List (String × Nat) :=
  ((allTypesIn k).filterMap fun t =>
    match t with
    | .fnDef path args _ => some (path, args.length)
    | .bool | .int _ | .typParam _ | .decorate _ _ | .datatype _ _
    | .slice _ | .mutRef _ | .projection _ _ _ | .constInt _
    | .array _ _ | .ptr _ | .specFn _ _ | .pointeeMetadata _ =>
      none).foldl (fun acc p =>
      if acc.any (·.1 == p.1) then acc else acc ++ [p]) []

/-- The spec-function arities the module mentions, each once. One opaque
    sort, one `apply`, one extensionality axiom and one `VerusType`
    variant are declared per arity. -/
private def specFnAritiesIn (k : KrateIx) : List Nat :=
  ((allTypesIn k).filterMap fun t =>
    match t with
    | .specFn args _ => some args.length
    | .bool | .int _ | .typParam _ | .decorate _ _ | .datatype _ _
    | .slice _ | .mutRef _ | .fnDef _ _ _ | .projection _ _ _
    | .constInt _ | .array _ _ | .ptr _ | .pointeeMetadata _ => none).eraseDups

/-- The opaque sort of an `n`-argument spec function and its `apply`. -/
private def specFnDecls (n : Nat) : List Core.Decl :=
  let argNames := (List.range n).map fun i => gid .a i
  [ Core.Decl.type (.con { name := (Ident.specFnSort n).name, params := [] }) ∅,
    Core.Decl.func
      { name := cid (.specFnApply n), typeArgs := [], isConstr := false,
        inputs := (gid .f, specFnTy n) ::
          argNames.map (fun a => (a, polyTy)),
        output := polyTy, body := none } ∅ ]

/-- The two axioms tying the opaque sort back to a function
    (`Spec-function values`) for one *ground* spec-function type.

    This includes an axiom that the result of an application is well-typed:

    ```
      forall f : SpecFn_1 :: forall a0 : Poly ::
        verus!has_type(T, box(f)) && verus!has_type(ty!Int, a0)
        ==> verus!has_type(ty!Int, apply!1(f, a0));
    ```

    And an extensionality axioms:

    ```
      forall f : SpecFn_1 :: forall g : SpecFn_1 ::
        verus!has_type(T, box(f)) && verus!has_type(T, box(g)) &&
        (forall a0 : Poly ::
           verus!has_type(ty!Int, a0) ==>
              apply!1(f, a0) == apply!1(g, a0))
         ==> f == g;
    ```
  -/
private def specFnAxiomsAt (args : List Typ) (ret : Typ) (i : Nat) :
    Except Err (Core.Decl × Core.Decl) := do
  let n := args.length
  let sort := specFnTy n
  let argNames := (List.range n).map fun i => gid .a i
  let v := fun (x : Core.CoreIdent) => (.fvar verusLoc x none : Core.Expression.Expr)
  let tyArgs := (args ++ [ret]).map typeExpr
  let fnTy := tyCon (.specFn n) tyArgs
  let typed := fun (f : Core.CoreIdent) =>
    polyHasType fnTy (callFn (.box (.specFn n)) (tyArgs ++ [v f]))
  let apply := fun (f : Core.CoreIdent) =>
    callFn (.specFnApply n) (v f :: argNames.map v)
  let conj := fun (es : List Core.Expression.Expr) =>
    match es with
    | [] => (.true verusLoc : Core.Expression.Expr)
    | e :: rest => rest.foldl (fun acc x => bin (.bool .And) acc x) e
  -- `has_type(arg_i, a_i)` for every argument.
  let argsTyped :=
    conj ((args.zip argNames).map fun (t, a) =>
      polyHasType (typeExpr t) (v a))
  let argBinders := argNames.map fun a => (a, polyTy)
  -- Application respects the type: a well-typed spec function at a
  -- well-typed argument gives a result of its result type. Without this the
  -- result is a `Poly` nothing is known about, and in particular `unbox` of
  -- it cannot be undone -- which is what a caller comparing two
  -- applications at a concrete type needs.
  let applyTyped :=
    Core.Decl.ax
      { name := (Ident.specFnApplyHasType i).name,
        -- Verus's own multi-pattern: the application together with the
        -- function's erasure. Patterning on the *conclusion* instead would
        -- be circular -- this axiom is what produces that `has_type` term.
        e := ← mkQuantIT .all ((gid .f, sort) :: argBinders)
          [[apply (gid .f), typed (gid .f)]]
          (bin (.bool .Implies)
            (conj [typed (gid .f), argsTyped])
            (polyHasType (typeExpr ret) (apply (gid .f)))) } ∅
  -- Extensionality: two spec functions agreeing on every argument of
  -- their domain are equal, so `apply` is all there is to one.
  let ext :=
    Core.Decl.ax
      { name := (Ident.specFnExt i).name,
        -- No pattern. Verus's is `ext_eq` at the function type, which
        -- exists only where the source wrote `=~=`; the obvious
        -- substitutes do not work -- patterning on the two erasures stops
        -- the axiom firing where only `has_type` is known, and an equality
        -- is no pattern at all. This axiom is gated on the module actually
        -- comparing two spec functions, so it is rare enough to leave.
        e := ← mkQuantI .all [(gid .f, sort), (gid .g, sort)]
          (bin (.bool .Implies)
            (conj [typed (gid .f), typed (gid .g),
              -- No pattern on the inner one: it sits in the *hypothesis*
              -- of an implication, so it is skolemized rather than
              -- instantiated, and a pattern there only stops the caller's
              -- own pointwise fact from matching.
              ← mkQuantI .all argBinders
                (bin (.bool .Implies) argsTyped
                  (.eq verusLoc (apply (gid .f)) (apply (gid .g))))])
            (.eq verusLoc (v (gid .f)) (v (gid .g)))) } ∅
  return (applyTyped, ext)

/-! ## Trait impls

Each impl supplies a *witness* -- a `spec!Tr` value -- plus one defining
axiom per method:

* for a spec member: `member!Tr!f(Self, …, impl, …, self, …) == <impl's body>`
* for an exec member:
  `ensures!Tr!g(Self, …, impl, …, self, …, r) <==> <impl's ensures>`

The impl's methods are ordinary SST functions tagged `TraitMethodImpl`, so
their contracts and bodies are reused from `declOf`; the axiom restates
them as projections. -/

/-- The impl's own trait-method functions, as they appear in the SST. -/
private def implMethods (k : KrateIx) (ti : TraitImpl) : List Function :=
  -- The stubs Verus synthesizes for inherited default bodies name the
  -- impl too, but are not its methods (`inheritedDefaultAxioms`).
  (k.methodsOfImpl.getD ti.implPath []).filter (·.inheritBodyFrom.isNone)

/-! ## Traits

A trait lowers to two things (see `ImplementingTraitsPlan.md`):

* `bound!Tr(Self, Arg_1, …, Arg_n) : bool` — the *existence* of the bound.
  Axioms and lemmas that need the bound are guarded by it.
* an opaque `spec!Tr` sort carrying the specification a trait `impl`
  supplies, with one *projection function* per member: a spec function's
  meaning, and an exec function's `ensures` (which an impl may strengthen).

The plan writes the witness as a datatype whose fields are functions. That
cannot be lowered: Core's SMT encoder refuses a function-typed datatype
field ("Function types cannot be represented in SMT-LIB datatypes"), which
is a property of SMT-LIB rather than of Strata. The same information is
carried by an *uninterpreted sort* plus one function per member taking the
witness, after the method's type arguments -- defunctionalization. Nothing
needs to construct or destructure a witness, only pass it along and apply
its members, so the two are interchangeable here.

`Sized`/`MetaSized` get only a bound: they carry no data, and they are on
nearly every type parameter. -/

/-- A trait's Core declarations: the bound predicate, and -- unless the
    trait carries no data -- the witness sort and one projection per member
    the module declares for it. -/
private def traitDecls (k : KrateIx) (tr : Trait) :
    Except Err (List Core.Decl × List Core.Decl) := do
  let selfAndArgs := tr.typParams.length + 1
  let bound := Core.Decl.func
    { name := cid (traitBoundName (.path tr.name)), typeArgs := [],
      isConstr := false,
      inputs := (List.range selfAndArgs).map fun i =>
        (gid .ty i, verusTypeTy),
      output := .bool, body := none } ∅
  -- The members are the functions SST emits as this trait's declarations.
  let members := k.declsOfTrait.getD tr.name []
  let projections ← members.mapM fun f => do
    -- The projection takes the trait method's type arguments, `Self`
    -- leading, then the witnesses `projBounds` names, then its values.
    -- The types are what a quantifier over a type parameter needs in its
    -- pattern; the witnesses do not carry them. Verus's own encoding is
    -- `Tr.m.?(Self, …, args)`.
    let tys := tyParamsPositional f.typParams.length
    let witnesses := witnessParams (projBounds tr.name f)
    let valueIns ← f.pars.mapM fun par => do return (vid par.name, ← typ par.typ)
    let isSpec := f.mode == .spec
    -- A spec member *is* a function, so its projection returns what it
    -- returns. An exec member's specification is its `ensures`, a predicate
    -- over the parameters *and* the result.
    let (ins, out) ←
      if isSpec then pure (valueIns, ← typ f.ret.typ)
      else pure (valueIns ++ [(vid f.ret.name, ← typ f.ret.typ)], .bool)
    return Core.Decl.func
      { name := cid (traitMemberName tr.name (lastSegment f.name) isSpec),
        typeArgs := [], isConstr := false,
        inputs := tys ++ witnesses ++ ins, output := out, body := none } ∅
  let specSort := Core.Decl.type
    (.con { name := (traitSpecSort tr.name).name, params := [] }) ∅
  -- One coercion per supertrait edge (`superClosure`). Unary: the witness
  -- value already determines the instance, so there is nothing for a type
  -- argument to disambiguate.
  let supers := witnessBounds tr.typBounds
  -- Two edges to the same supertrait would share a name and conflate two
  -- different instances, so say so rather than pick one.
  let superNames := supers.map fun b => traitSuperName tr.name b.trait
  unless superNames.eraseDups.length == superNames.length do
    .error (.unsupported s!"trait {tr.name} is bounded by the same trait \
      more than once, which this translation cannot tell apart")
  let coercions := supers.map fun b =>
    Core.Decl.func
      { name := cid (traitSuperName tr.name b.trait), typeArgs := [],
        isConstr := false,
        inputs := [(gid .impl,
          .tcons (traitSpecSort tr.name).name [])],
        output := witnessTy b, body := none } ∅
  let assocCoercions := (assocBoundEdges tr).map fun (i, b) =>
    Core.Decl.func
      { name := cid (traitAssocBoundName tr.name i b.trait), typeArgs := [],
        isConstr := false,
        inputs := [(gid .impl,
          .tcons (traitSpecSort tr.name).name [])],
        output := witnessTy b, body := none } ∅
  -- Split so that `krate` can emit every trait's sort before any
  -- member: a coercion names the *supertrait's* sort, and Core resolves a
  -- type reference only against what precedes it.
  return ([bound, specSort], projections ++ coercions ++ assocCoercions)

/-- What a trait's own bound implies: each bound the trait declares --
    supertraits, and the bounds on its associated types -- holds wherever
    the trait does, since every impl has to satisfy them. For
    `trait Tr2 { type X: Foo; }` in a crate `example`:

    ```
    axiom [implied!example.t$Tr2!1]: forall tp!Self$ : verus!VerusType ::
      { bound!example.t$Tr2(tp!Self$) }
      bound!example.t$Tr2(tp!Self$) ==> bound!example.t$Foo(assoc!example.t$Tr2!X(tp!Self$));
    ```

    Without it, a declaration bounded `T: Tr2` could not discharge a guard
    on `<T as Tr2>::X: Foo` or on a supertrait of `Tr2`: it assumes only the
    bounds it lists itself (`boundPres`). -/
private def traitImpliedAxioms (tr : Trait) : Except Err (List Core.Decl) :=
  let params := "Self%" :: tr.typParams
  let binders := params.map fun n => (tyId n, verusTypeTy)
  let self := traitBound (.path tr.name) (params.map .typParam)
  (tr.typBounds ++ tr.assocTypBounds).zipIdx.filterMapM fun (b, i) => do
    -- The trait's bound on itself, which some logs list, says nothing new.
    if b.trait == .path tr.name && b.args == params.map .typParam then return none
    return some <| Core.Decl.ax
      { name := (Ident.traitImplied tr.name i).name,
        e := ← mkQuantI1 .all binders self
              (bin (.bool .Implies) self (traitBound b.trait b.args)) } ∅

/-- An impl's witness constant. An impl holds *given* its own bounds, so
    its witness carries one witness per bound after its type arguments --
    the same shape a bounded function's signature has, and what
    `witnessIn` supplies. -/
private def implWitnessDecl (ti : TraitImpl) : Core.Decl :=
  Core.Decl.func
    { name := cid (implWitnessName ti.implPath), typeArgs := [],
      isConstr := false,
      inputs := ((List.range ti.typParams.length).map
          fun i => (gid .ty i, verusTypeTy)) ++
        witnessParams ti.typBounds,
      output := witnessTy { trait := .path ti.traitPath, args := [] },
      body := none } ∅

/-- What building one axiom gave: the axiom, nothing, or -- when a
    witness it needs does not resolve -- a note saying which, reported
    with the demotions (`Translation.unresolved`). Dropping the axiom is
    sound; the note is so a change that drops many shows up as such. -/
private inductive AxOut where
  | ax (d : Core.Decl)
  | nothing
  | unresolved (note : String)

private def AxOut.split (xs : List AxOut) : List Core.Decl × List String :=
  (xs.filterMap fun x => match x with | .ax d => some d | .nothing | .unresolved _ => none,
   xs.filterMap fun x => match x with | .unresolved n => some n | .ax _ | .nothing => none)

/-- The note for an axiom of `impl` that was not emitted because no
    witness of `tr` at `args` resolved, as in
      `m::impl&%0: coherence edge 0 not emitted: no witness of m::Base at [u8]` -/
private def unresolvedNote (impl what : String) (tr : TraitId) (args : List Typ) : String :=
  let tn := match tr with | .path p => p | .sized => "Sized" | .metaSized => "MetaSized"
  s!"{impl}: {what} not emitted: no witness of {tn} at {args.map typeTag}"

/-- Each of `bs`'s witnesses, or the first `b` whose witness does not resolve. -/
private def resolveAll {α : Type} (bs : List α) (w : α → Option Core.Expression.Expr) :
    Except α (List Core.Expression.Expr) :=
  bs.mapM fun b => match w b with | some e => .ok e | none => .error b

/-- What an impl says about its trait's coercions: the supertrait witness
    a coercion derives from this impl's witness *is* the witness of the
    impl Rust uses for the supertrait at these types, and likewise for a
    bound the trait puts on an associated type.

    ```
    axiom coherence!t.impl?a$1!0:
      as!t.t$Sub!trait!t.t$Base(witness!t.impl?a$1) == witness!t.impl?a$0;
    ```

    A coercion is otherwise uninterpreted, so inside a generic `T: Sub`
    the `Base` witness is `Sub_as_Base(w)`, and at `T := S` nothing tied
    `Sub_as_Base(impl_Sub_S)` to `impl_Base_S`: what `S`'s `Base` impl
    defines could not be used there.

    True because Rust coherence makes that impl unique, and found by the
    same lookup every use goes through. Each coercion application gets its
    equation from the one impl whose witness it is applied to, so
    equations from different impls constrain different terms. An edge whose
    witness cannot be found, or would name something the impl does not
    bind, gets none. -/
private def coherenceAxioms (k : KrateIx) (ti : TraitImpl) :
    Except Err (List Core.Decl × List String) := do
  match k.traits.find? (·.name == ti.traitPath) with
  | none => return ([], [])
  | some tr =>
    let θ := ("Self%" :: tr.typParams).zip ti.traitTypArgs
    let witnessApp := callFn (implWitnessName ti.implPath)
      (ti.typParams.map (fun n => typeExpr (.typParam n)) ++
        (witnessBounds ti.typBounds).map fun b => .fvar verusLoc (witnessId b) none)
    let edges : List (Ident × GenericBound) :=
      (witnessBounds tr.typBounds).map (fun b => (traitSuperName tr.name b.trait, b)) ++
      (assocBoundEdges tr).map fun (i, b) => (traitAssocBoundName tr.name i b.trait, b)
    let binders := tyParams ti.typParams ++ witnessParams ti.typBounds
    let bound := binders.map (·.1)
    let lc := lookupCtx k ti.typBounds ti.typEqBounds (strict := true)
    AxOut.split <$> edges.zipIdx.mapM fun ((coercion, b), i) => do
      let args := b.args.map (substTyp θ)
      match witnessIn lc b.trait args with
      | none => return .unresolved (unresolvedNote ti.implPath s!"coherence edge {i}" b.trait args)
      | some rhs =>
        let lhs := callFn coercion [witnessApp]
        if !(freeIdents rhs).all bound.contains then return .nothing
        return .ax <| Core.Decl.ax
          { name := (Ident.coherence ti.implPath i).name,
            e := ← mkQuantI1 .all binders lhs (.eq verusLoc lhs rhs) } ∅

/-- What an impl that *inherits* a default body says about the member's
    spec content in the witness.

    For or an exec or proof member, this means that the
    `ensures` spec fn is exactly the trait's `default_ensures`; for a
    spec member, the spec fn's body is exactly the default body for
    that spec fn.
  -/
private def inheritedDefaultAxioms (ab : Nat) (sigs : String → Option Function)
    (dts : String → Option Datatype) (k : KrateIx) (ti : TraitImpl)
    (witnessApp : Core.Expression.Expr) :
    Except Err (List Core.Decl × List String) := do
  let stubs := (k.methodsOfImpl.getD ti.implPath []).filter (·.inheritBodyFrom.isSome)
  let lc := lookupCtx k ti.typBounds ti.typEqBounds (strict := true)
  AxOut.split <$> stubs.mapM fun stub => do
    let some from_ := stub.inheritBodyFrom | return .nothing
    let some g := (k.fn? from_).filter (·.kind == .traitMethodDecl ti.traitPath)
      | return .nothing
    let isSpec := g.mode == .spec
    let some own := g.typBounds.find? (·.trait == .path ti.traitPath)
      | return .nothing
    let θ := g.typParams.zip ti.traitTypArgs
    let env := envOf sigs dts k g
    let retE : Core.Expression.Expr :=
      if isUnitRet g.ret.typ then
        match g.ret.typ.core with
        | .datatype path _ => callFn (ctorOf path path) []
        | .bool | .int _ | .typParam _ | .decorate _ _ | .slice _
        | .mutRef _ | .fnDef _ _ _ | .projection _ _ _ | .constInt _
        | .array _ _ | .ptr _ | .specFn _ _ | .pointeeMetadata _ =>
          .fvar verusLoc (vid g.ret.name) none
      else .fvar verusLoc (vid g.ret.name) none
    let projApp := callFn
      (traitMemberName ti.traitPath (lastSegment g.name) isSpec)
      (g.typParams.map (fun n => typeExpr (.typParam n)) ++
        (projBounds ti.traitPath g).map (fun b => .fvar verusLoc (witnessId b) none) ++
        g.pars.map (fun p => .fvar verusLoc (vid p.name) none) ++
        (if isSpec then [] else [retE]))
    -- A spec member's default *is* its definition at such an impl; an
    -- exec or proof member's contributes its `default_ensures`.
    let some eqn ←
        if isSpec then do
          match g.specBody with
          | some b => pure (some (.eq verusLoc projApp (← expr ab env vid b)))
          | none => pure none
        else do
          let enss ← g.decl.defaultEnss.mapM (expr ab env vid)
          let conj := enss.foldl (fun acc e => bin (.bool .And) acc e)
            (.true verusLoc)
          pure (some (bin (.bool .Equiv) projApp conj))
      | return .nothing
    let vals : List Par :=
      g.pars ++ (if isSpec || isUnitRet g.ret.typ then [] else [g.ret])
    -- Stated in the trait method's own terms, like everything above;
    -- `inst` below is what moves it to the impl.
    let guards := vals.filterMap fun p =>
      let x : Core.Expression.Expr := .fvar verusLoc (vid p.name) none
      typeGuard dts p.typ x
    let body := guards.foldr (fun g acc => bin (.bool .Implies) g acc) eqn
    -- The method's own type parameters, past the trait's, and its own
    -- bounds (the rest of `projBounds`) stay quantified, as arguments of
    -- the projection. They are renamed apart from the impl's parameters
    -- and witnesses, which may well share their names (`fn m<A>` in a
    -- trait, `impl<A>` of it).
    let rest := g.typParams.drop θ.length
    let otherBounds := (projBounds ti.traitPath g).drop 1
    -- A bound only on `Self` and the trait's parameters is fixed by the
    -- impl: resolved at the impl's types, with the impl's own bounds in
    -- scope. Quantifying it instead would claim the default for every
    -- witness of it, which the projection could not tell apart.
    let fixedBounds := (witnessBounds g.typBounds).filter fun b =>
      !(projBounds ti.traitPath g).any fun pb =>
        pb.trait == b.trait && pb.args == b.args
    let fixedWs ← match resolveAll fixedBounds fun b =>
        witnessIn lc b.trait (b.args.map (substTyp θ)) with
      | .ok ws => pure (fixedBounds.map witnessId |>.zip ws)
      | .error b => return .unresolved (unresolvedNote ti.implPath
          s!"inherited default {lastSegment g.name}" b.trait (b.args.map (substTyp θ)))
    let ownTy := fun (n : String) =>
      (Local.ownTy n).cid
    let ownW := fun (b : GenericBound) =>
      (Local.ownWitness (boundTag b)).cid
    -- Instantiate, simultaneously: the trait's type parameters (`Self`
    -- first) become the impl's trait arguments, and the method's bound on
    -- its trait the impl's witness. A replacement is written over the
    -- impl's own names, which are never replaced themselves -- a
    -- sequential substitution would rewrite an impl parameter named like
    -- a trait parameter a second time.
    let σ : List (Core.CoreIdent × Core.Expression.Expr) :=
      (witnessId own, witnessApp) ::
        θ.map (fun (n, t) => (tyId n, typeExpr t)) ++
        rest.map (fun n => (tyId n, .fvar verusLoc (ownTy n) none)) ++
        otherBounds.map (fun b => (witnessId b, .fvar verusLoc (ownW b) none)) ++
        fixedWs
    let inst := mapFVars fun y => (σ.find? (·.1 == y)).map (·.2)
    let projApp := inst projApp
    let body := inst body
    let valBinders ← vals.mapM fun p => do return (vid p.name, ← typ p.typ)
    let binders : List (Core.CoreIdent × LMonoTy) :=
      tyParams ti.typParams ++ witnessParams ti.typBounds ++
        rest.map (fun n => (ownTy n, verusTypeTy)) ++
        otherBounds.map (fun b => (ownW b, witnessTy b)) ++ valBinders
    -- As for an overriding impl's axiom: a reference the binders do not
    -- carry leaves the projection unsaid here instead.
    let bound := binders.map (·.1)
    if (freeIdents body).any (fun x => !bound.contains x) then return .nothing
    return .ax <| Core.Decl.ax
      { name := (Ident.inheritedDefault ti.implPath (lastSegment g.name)).name,
        e := ← mkQuantI1 .all binders projApp body } (mdOf stub.span)

/-- One impl's declarations: a witness constant, and one defining axiom per
    trait member the impl supplies.

    The axiom restates the impl method's own definition as a projection
    through the witness. A spec member reuses the method's body as an
    equation; an exec member turns its `ensures` into an equivalence with
    `ensures!Tr!g`. -/
private def traitImplDecls (ab : Nat) (sigs : String → Option Function)
    (dts : String → Option Datatype) (k : KrateIx) (ti : TraitImpl) :
    Except Err (List Core.Decl × List String) := do
  let witnessApp :=
    callFn (implWitnessName ti.implPath)
      (ti.typParams.map (fun n => typeExpr (.typParam n)) ++
        (witnessBounds ti.typBounds).map fun b => .fvar verusLoc (witnessId b) none)
  let witness := implWitnessDecl ti
  -- The trait's declaration of an impl method, which the log names
  -- (`traitMethodImpl`), so the projection's parameter types are known:
  -- those are what decide which impl values get boxed.
  let traitDeclFor (f : Function) : Option Function :=
    f.traitMethod?.bind fun m =>
      (k.fn? m).filter (·.kind == .traitMethodDecl ti.traitPath)
  let methods := (implMethods k ti).filter fun f => (traitDeclFor f).isSome
  let (axioms, notes) ← AxOut.split <$> methods.mapM fun f => do
    -- Each method is translated in the impl's own environment, so its
    -- bounds and the impl's bounds are both in scope.
    let env := envOf sigs dts k f
    let traitDecl := traitDeclFor f
    -- The member is named by the trait method the impl method implements,
    -- not by the impl method's own name: the default body Verus gives an
    -- impl lacking an extension method is `m::default%extension_impl%impl&%1%%%f`
    -- (`synthesize_extension_impls`, `vir/src/traits.rs`).
    let m := lastSegment (f.traitMethod?.getD f.name)
    let isSpec := f.mode == .spec
    -- The impl's methods have concrete parameter types; the trait's
    -- projection takes `Poly` for parameters at the trait's own type
    -- parameters. Simplest shape: bind the axiom at the *impl's* concrete
    -- types, and box each argument going *into* the projection.
    -- The method's value parameters (and, for an exec member, its result)
    -- at their declared sorts, with the bound each type carries -- the same
    -- `typeGuard` every other binder gets.
    let vals : List (String × Typ) :=
      f.pars.map (fun par => (par.name, par.typ)) ++
        (if isSpec then [] else [(f.ret.name, f.ret.typ)])
    let binders : List (Core.CoreIdent × LMonoTy) ← vals.mapM fun (n, t) =>
      do return (vid n, ← typ t)
    -- The impl's own type parameters and bounds, which the method carries
    -- too (Verus copies them onto each method). Taken from both, deduped,
    -- so a method with bounds of its own is still closed.
    let tyBinders : List (Core.CoreIdent × LMonoTy) :=
      tyParams (ti.typParams ++ f.typParams).eraseDups
    let wBinders : List (Core.CoreIdent × LMonoTy) :=
      (witnessParams (ti.typBounds ++ f.typBounds)).foldl (fun acc b =>
        if acc.any (·.1 == b.1) then acc else acc ++ [b]) []
    -- Projection applied at the impl's witness and the method's values,
    -- with each value boxed if the trait declares that parameter at a
    -- type parameter. Without the trait's method signature on hand, box
    -- every value: boxing a `Poly` is a no-op (`isTypParam` short-circuits).
    -- Box each argument the trait *declares* at a type parameter. If the
    -- trait decl is not on hand (shouldn't happen since we gated on it),
    -- fall back to the impl's own types.
    let traitPars : List Typ := (traitDecl.map (·.pars.map (·.typ))).getD
      (f.pars.map (·.typ))
    let projArgs : List Core.Expression.Expr :=
      (traitPars.zip f.pars).map fun (declaredTy, par) =>
        (if isTypParam declaredTy then boxIfNeeded par.typ
         else id) (.fvar verusLoc (vid par.name) none)
    let traitRet : Typ := (traitDecl.map (·.ret.typ)).getD f.ret.typ
    let retBoxArg : Core.Expression.Expr :=
      (if isTypParam traitRet then boxIfNeeded f.ret.typ
       else id) (.fvar verusLoc (vid f.ret.name) none)
    -- The projection's type arguments: the trait's, at this impl (`Self`
    -- first), then the method's own, which the impl's method lists after
    -- the impl's parameters.
    let ownCount := match traitDecl with
      | some g => g.typParams.length - ti.traitTypArgs.length
      | none => 0
    let projTyArgs : List Typ :=
      ti.traitTypArgs ++
        (f.typParams.drop (f.typParams.length - ownCount)).map .typParam
    let projTys := projTyArgs.map typeExpr
    -- The witnesses `projBounds` names, at this impl: the bound on the
    -- trait is this impl's own witness, and a bound of the method's own is
    -- the impl method's witness parameter for it, which the axiom
    -- quantifies. One that does not resolve leaves the member's
    -- projection unsaid here.
    let some g := traitDecl | return .nothing
    let θg := g.typParams.zip projTyArgs
    let projWs ← match resolveAll (projBounds ti.traitPath g) fun b =>
        let args := b.args.map (substTyp θg)
        if b.trait == .path ti.traitPath && args == ti.traitTypArgs then
          some witnessApp
        else env.witness b.trait args with
      | .ok ws => pure ws
      | .error b => return .unresolved (unresolvedNote ti.implPath
          s!"member axiom for {m}" b.trait (b.args.map (substTyp θg)))
    let projApp :=
      if isSpec then
        callFn (traitMemberName ti.traitPath m isSpec)
          (projTys ++ projWs ++ projArgs)
      else
        callFn (traitMemberName ti.traitPath m isSpec)
          (projTys ++ projWs ++ projArgs ++ [retBoxArg])
    let body ←
      if isSpec then
        match f.specBody with
        | some b =>
          let bodyE ← expr ab env vid b
          -- Box the body only if the projection returns `Poly` (= trait
          -- declares the return at a type parameter).
          let rhs :=
            if isTypParam traitRet then boxIfNeeded f.ret.typ bodyE else bodyE
          pure (some (.eq verusLoc projApp rhs))
        -- An `uninterp` member (`will_return_none`) has nothing to say.
        | none => pure none
      else do
        let enss ← f.decl.enss.mapM (expr ab env vid)
        let conj := enss.foldl (fun acc e => bin (.bool .And) acc e)
          (.true verusLoc)
        pure (some (bin (.bool .Equiv) projApp conj))
    let some body := body | return .nothing
    let guarded := vals.foldr (fun (n, t) acc =>
        match typeGuard dts t (.fvar verusLoc (vid n) none) with
        | some g => bin (.bool .Implies) g acc
        | none => acc)
      body
    let allBinders := tyBinders ++ wBinders ++ binders
    -- A body can still reach a witness the binders do not carry -- one
    -- resolved through an impl whose own bound is neither the impl's nor
    -- the method's. Emitting that would be a dangling axiom, which Core
    -- rejects with the whole module; the projection is left uninterpreted
    -- at this member instead, which is sound.
    let bound := allBinders.map (·.1)
    if (freeIdents guarded).any (fun x => !bound.contains x) then
      return .nothing
    -- On the projection application. Without it this family diverges:
    -- `member!…StepSpec!spec_is_lt(…, w, box!int(a), box!int(b))` has both binders
    -- under a box, so an unpatterned version gets matched over every
    -- *pair* of boxed integers.
    return .ax <| Core.Decl.ax
      { name := (Ident.implMemberDef ti.implPath m).name,
        e := ← mkQuantI1 .all allBinders projApp guarded } ∅
  let (inherited, inheritedNotes) ← inheritedDefaultAxioms ab sigs dts k ti witnessApp
  return (witness :: axioms ++ inherited, notes ++ inheritedNotes)

/-! ## `call_requires` / `call_ensures`

Every exec function `f` gives rise to a type `FnDef(f)`
which implements the `FnOnce` trait. The `call_ensures` and `call_requires`
functions are conceptually spec members of `FnOnce`.
For each such `f`, we emit axioms for these 2 spec functions
based on the declared signature on `f`.

This is easy for normal functions. What about trait functions?

For trait functions, the generic trait methods give us a generic `FnDef` type;
this can be instantiated with specific parameters to give us a particular
impl method; however, the impl methods do not produce their own `FnDef`.
The "key" for any FnDef type is always the path name of the generic
trait method.

So we want to declare one axiom for each of `call_requires`/`call_ensures`
for the generic trait impl. Recall that the `ensures` clause of a trait
method is extensible per-impl, and the `ensures` function can be found
on the witness. Thus we can specify these axioms generically by quantifying
over the witness.

Verus derives an `FnOnce` instance for every exec function, and
`call_requires(f, args)` / `call_ensures(f, args, out)` read the contract
off that instance. Both are ordinary *bounded* functions here -- the bound
`F: FnOnce<Args>` supplies the witness -- so all that is left is to say,
per instance, what the contract is.
-/

/-- The declaration of `call_requires`/`call_ensures`: the two type
    arguments, the `FnOnce` witness, then the callable, its argument tuple
    and -- for `ensures` -- its result, each erased to `Poly`. -/
private def callReqEnsDecl (ens : Bool) : Core.Decl :=
  Core.Decl.func
    { name := cid (callReqEnsName ens), typeArgs := [], isConstr := false,
      inputs :=
        [ (tyId "F", verusTypeTy), (tyId "Args", verusTypeTy),
          (gid .impl, .tcons (traitSpecSort fnOnceTrait).name []),
          (gid .f, polyTy), (gid .args, polyTy) ] ++
        (if ens then [(gid .out, polyTy)] else []),
      output := .bool, body := none } ∅

/-- The defining axiom for `call_ensures` at one derived `FnOnce`
    instance, or `[]` if this is not an instance it gives a meaning. -/
private def fnOnceAxioms (ab : Nat) (sigs : String → Option Function)
    (dts : String → Option Datatype) (k : KrateIx) (ti : TraitImpl) :
    Except Err (List Core.Decl × List String) := do
  if ti.traitPath != fnOnceTrait then return ([], [])
  let [fTy, argsTy] := ti.traitTypArgs | return ([], [])
  -- Only a *function item* gets a meaning. The `&F` / `&mut F` / `Box<F>`
  -- instances forward to another one, which is not modelled; their
  -- witnesses stay unconstrained and say nothing.
  let .fnDef fpath ftys _ := fTy.core | return ([], [])
  -- The same witness application `traitImplDecls` declares and
  -- `witnessIn` builds at a call site, so the two agree.
  let fnOnceW := callFn (implWitnessName ti.implPath)
    (ti.typParams.map (fun n => typeExpr (.typParam n)) ++
      (witnessBounds ti.typBounds).map fun b => .fvar verusLoc (witnessId b) none)
  let some f := sigs fpath | return ([], [])
  -- The tuple of arguments, and the datatype declaration to project it
  -- with.
  let .datatype tuplePath _ := argsTy.core | return ([], [])
  let some tupleDt := dts tuplePath | return ([], [])
  let some tupleVar := tupleDt.variants.head? | return ([], [])
  unless tupleVar.fields.length == f.pars.length do
    .error (.internal s!"the FnOnce instance of {fpath} takes \
      {tupleVar.fields.length} argument(s) in a tuple, but {fpath} \
      declares {f.pars.length}")
  let θ := f.typParams.zip ftys
  let argsId : Core.Expression.Expr := .fvar verusLoc (gid .args) none
  let outId : Core.Expression.Expr := .fvar verusLoc (gid .out) none
  -- One term per parameter, at the sort the *trait* declares it at.
  let parTerms ← (f.pars.zip tupleVar.fields).mapM fun (par, fld) => do
    let (_, actual) ← fieldTys dts argsTy.core tuplePath tupleVar.name fld.1
    let sel := callId (selectorRef tuplePath tupleVar.name fld.1) [argsId]
    return (par.name, if isTypParam par.typ then sel else polyUnbox actual sel)
  let retActual := substTyp θ f.ret.typ
  -- Boxed only when this instance's result is concrete: at a generic
  -- instance (`Clone::clone` at `Self%`) it is already a `Poly`, and a box
  -- at a bare type parameter names no pair.
  let retTerm :=
    if isTypParam f.ret.typ then boxIfNeeded retActual outId else outId
  let σ : List (Core.CoreIdent × Core.Expression.Expr) :=
    (parTerms.map fun (n, e) => (vid n, e)) ++ [(vid f.ret.name, retTerm)]
  let subst := mapFVars fun y => (σ.find? (·.1 == y)).map (·.2)
  -- The trait's own `ensures`, with this instance's types resolving the
  -- bounds it mentions.
  let entries := f.pars.map (fun p => (p.name, p.typ)) ++
    [(f.ret.name, f.ret.typ)]
  -- The instance's own bounds are in scope as binders, which is what lets
  -- `Tr Self%` resolve for an arbitrary `Self%`.
  let lc := lookupCtx k ti.typBounds ti.typEqBounds (strict := true)
  let env : TEnv :=
    { var := fun v => entries.lookup v, sig := sigs, dts := dts,
      witness := fun tr as => witnessIn lc tr (as.map (substTyp θ)) }
  let declaredEns ← f.decl.enss.mapM fun e => do
    return subst (← expr ab env vid e)
  let declaredReq ← f.decl.reqs.mapM fun e => do
    return subst (← expr ab env vid e)
  -- If this is a trait method impl, we need to add the ensures extension function.
  -- The ensures extension function is a mechanism that allows individual trait impls
  -- to extend the ensures clause. Here, we add the generic form of the extension function
  -- to the call_ensures for the trait method impl.
  -- The extension, or why there is none: `some` a note when a witness it
  -- needs does not resolve, `none` when there is nothing to report.
  let extension? : Except (Option String) (List Core.Expression.Expr) :=
    match f.kind with
    | .traitMethodDecl traitPath =>
      -- The projection's witnesses (`projBounds`), each at this
      -- instance's types. The method's bound on its trait takes only
      -- `Self` and the trait's parameters, not `ftys` itself, which also
      -- has the method's own type parameters (`fn m<B>`).
      match resolveAll (projBounds traitPath f) fun b =>
          witnessIn lc b.trait (b.args.map (substTyp θ)) with
      | .ok ws =>
        .ok [callFn (traitMemberName traitPath (lastSegment fpath) false)
          (ftys.map typeExpr ++ ws ++ parTerms.map (·.2) ++ [retTerm])]
      | .error b => .error (some (unresolvedNote ti.implPath
          s!"call_ensures axiom for {fpath}" b.trait (b.args.map (substTyp θ))))
    | .static => .ok []
    -- A method impl shouldn't have any associated FnDef; FnDef always uses
    -- the name of the generic trait method.
    | .traitMethodImpl .. => .error none
  -- With no witness the instance gets no axiom at all. Stating it without
  -- the projection would claim the trait's `ensures` is all the call
  -- ensures, which is false of an impl that adds to it.
  let extension ← match extension? with
    | .ok e => pure e
    | .error note => return ([], note.toList)
  let conj := fun (es : List Core.Expression.Expr) =>
    es.foldl (fun acc e => bin (.bool .And) acc e) (.true verusLoc)
  -- The arguments both share, up to the result.
  let shared : List Core.Expression.Expr :=
    [ typeExpr (.fnDef fpath ftys none), typeExpr argsTy, fnOnceW,
      boxIfNeeded fTy (callFn (.fnDefVal fpath) []),
      boxIfNeeded argsTy argsId ]
  let tyAndWitnessBinders : List (Core.CoreIdent × LMonoTy) :=
    ti.typParams.map (fun n => (tyId n, verusTypeTy)) ++
    (witnessBounds ti.typBounds).map fun b => (witnessId b, witnessTy b)
  let argsBinder := (gid .args, ← typ argsTy)
  let ax := fun (ens : Bool) (binders : List (Core.CoreIdent × LMonoTy))
      (app rhs : Core.Expression.Expr) => do
    return Core.Decl.ax
      { name := (Ident.implCallReqEnsDef ti.implPath ens).name,
        e := ← mkQuantI1 .all (tyAndWitnessBinders ++ argsBinder :: binders)
              app (bin (.bool .Equiv) app rhs) } ∅
  let outBinder := (gid .out, ← typ retActual)
  let reqAx ← ax false [] (callFn (callReqEnsName false) shared)
    (conj declaredReq)
  let ensAx ← ax true [outBinder]
    (callFn (callReqEnsName true) (shared ++ [boxIfNeeded retActual outId]))
    (conj (declaredEns ++ extension))
  return ([reqAx, ensAx], [])

/-- Every associated type that needs a function: those the module's own
    traits declare, and those its *projections* mention. The second source
    matters because a projection can name a trait the log never declares
    -- `Iterator::Item`, say -- and the function is still needed. Keyed on
    the trait and the name, with the arity of the type-argument list. -/
private def assocTypesIn (k : KrateIx) : List (String × String × Nat) :=
  let fromTraits := k.traits.flatMap fun tr =>
    tr.assocTyps.map fun n => (tr.name, n, tr.typParams.length + 1)
  let fromProjections := (allTypesIn k).filterMap fun t =>
    match t with
    | .projection tr n args => some (tr, n, args.length)
    | .bool | .int _ | .typParam _ | .decorate _ _ | .datatype _ _
    | .slice _ | .mutRef _ | .fnDef _ _ _ | .constInt _ | .array _ _
    | .ptr _ | .specFn _ _ | .pointeeMetadata _ => none
  -- A type-equality bound names its associated type whether or not any
  -- projection does. Verus restates a function's bounds in its contract and
  -- a broadcast lemma's in its conclusion, so the bound lists cover the
  -- expression form too.
  let fromTypEqs :=
    (k.functions.flatMap (·.typEqBounds) ++ k.traits.flatMap (·.typEqBounds) ++
      k.traitImpls.flatMap (·.typEqBounds) ++
      k.assocTypeImpls.flatMap (·.typEqBounds)).map fun b =>
        (b.traitPath, b.name, b.args.length)
  (fromTraits ++ fromProjections ++ fromTypEqs).foldl (fun acc e =>
    if acc.any (fun a => a.1 == e.1 && a.2.1 == e.2.1) then acc
    else acc ++ [e]) []

/-- Every trait path the module mentions anywhere: its own declarations,
    the traits its impls implement, and the traits named by any bound on a
    function, trait, impl or associated-type impl.

    A log need not *declare* every trait it mentions -- `core::marker::
    Destruct` turns up only as a bound -- and an undeclared one still
    needs its witness sort and bound predicate, because a witness
    parameter is typed by it. (TODO: this is another case where Verus should
    probably be handling the unknown trait impl before it reaches SST.)
  -/
private def mentionedTraits (k : KrateIx) : List String :=
  let fromBounds := fun (bs : List GenericBound) =>
    bs.filterMap fun b => match b.trait with
      | .path p => some p
      | _ => none
  (k.traits.map (·.name) ++
    k.traits.flatMap (fun t => fromBounds t.typBounds) ++
    k.traits.flatMap (fun t => fromBounds t.assocTypBounds) ++
    k.traitImpls.map (·.traitPath) ++
    k.traitImpls.flatMap (fun ti => fromBounds ti.typBounds) ++
    k.functions.flatMap (fun f => fromBounds f.typBounds) ++
    k.assocTypeImpls.map (·.traitPath) ++
    k.assocTypeImpls.flatMap (fun a => fromBounds a.typBounds)).eraseDups

/-- How many arguments a bound on `p` carries, taken from the bounds that
    mention it. One per trait parameter, `Self` first; `1` if none is
    found, which is the arity every trait has at least. -/
private def boundArity (k : KrateIx) (p : String) : Nat :=
  let froms := (k.traits.flatMap (·.typBounds) ++
    k.traits.flatMap (·.assocTypBounds) ++
    k.traitImpls.flatMap (·.typBounds) ++
    k.functions.flatMap (·.typBounds) ++
    k.assocTypeImpls.flatMap (·.typBounds)).filterMap fun b =>
      match b.trait with
      | .path q => if q == p then some b.args.length else none
      | _ => none
  -- An impl names the trait at all its arguments, `Self` first, and may be
  -- the only mention of it.
  let fromImpls := (k.traitImpls.filter (·.traitPath == p)).map
    (·.traitTypArgs.length)
  (froms ++ fromImpls).max?.getD 1

/-- The bound predicate and witness sort of a trait the log mentions but
    does not declare. The declared ones get theirs from `traitDecls`. -/
private def undeclaredTraitDecls (k : KrateIx) : List Core.Decl :=
  ((mentionedTraits k).filter fun p =>
      !k.traits.any (·.name == p)).flatMap fun p =>
    [ Core.Decl.func
        { name := cid (traitBoundName (.path p)), typeArgs := [],
          isConstr := false,
          -- Arity comes from the bounds that mention it: a bound carries
          -- one argument per trait parameter, `Self` first.
          inputs := (List.range (boundArity k p)).map fun i =>
            (gid .ty i, verusTypeTy),
          output := .bool, body := none } ∅,
      Core.Decl.type
        (.con { name := (traitSpecSort p).name, params := [] }) ∅ ]

/-- One `VerusType` function per associated type. -/
private def assocTypeDecls (k : KrateIx) : List Core.Decl :=
  (assocTypesIn k).map fun (tr, n, arity) =>
    Core.Decl.func
      { name := cid (assocTypeName tr n), typeArgs := [], isConstr := false,
        inputs := (List.range arity).map fun i =>
          (gid .ty i, verusTypeTy),
        output := verusTypeTy, body := none } ∅

/-- The conjunction of a declaration's bounds, as a guard: trait bounds,
    type-equality bounds and const bounds alike, since an axiom guarded
    on fewer of them claims more than the declaration does. -/
private def boundGuard (tbs : List GenericBound)
    (eqs : List TypEqBound) (cbs : List ConstBound) : Core.Expression.Expr :=
  let and := fun acc e => bin (.bool .And) acc e
  let g := tbs.foldl (fun acc b => and acc (traitBound b.trait b.args))
    (.true verusLoc)
  let g := eqs.foldl (fun acc b => and acc (typEqProp b)) g
  cbs.foldl (fun acc b => and acc (constBoundProp b)) g

/-- Axiom for an associated type impl; equality between
the associated type (treated as a function) applied to its generics and bounds,
and the type provied in the assoc type impl. -/
private def assocTypeAxioms (a : AssocTypeImpl) : Except Err Core.Decl := do
  let binders : List (Core.CoreIdent × LMonoTy) :=
    a.typParams.map fun n => (tyId n, verusTypeTy)
  -- Guarded by the impl's own bounds. A *blanket* impl --
  -- `impl<I: Iterator> IntoIterator for I { type IntoIter = I; }` -- is
  -- stated over a bare type parameter, so without the guard it claims its
  -- definition for *every* type and collides with every specific impl:
  -- `IntoIter(&[T]) == &[T]` from the blanket and `== Iter<T>` from the
  -- slice impl, equating two distinct `VerusType` constructors. Since
  -- `VerusType` is freely generated that is `False`, and one inconsistent
  -- axiom discharges every obligation in the program.
  -- Its type-equality and const bounds are part of the guard too: an
  -- impl bounded `I: Iterator<Item = u8>` says nothing about an `I` whose
  -- `Item` is something else, and asserting its equation there is the
  -- same collision.
  let guard := boundGuard a.typBounds a.typEqBounds a.constBounds
  let eq := .eq verusLoc (callFn (assocTypeName a.traitPath a.name)
                     (a.traitTypArgs.map typeExpr))
                   (typeExpr a.typ)
  return Core.Decl.ax
    { name := (Ident.assocTypeDef a.implPath a.name).name,
      e := ← mkQuantI1 .all binders
            (callFn (assocTypeName a.traitPath a.name)
              (a.traitTypArgs.map typeExpr))
            (bin (.bool .Implies) guard eq) }
    (mdOf a.span)

/-- Axioms for proving a trait's bound predicate: `bound!Tr(T)`,
    which indicates that `T: Tr` is satisfiable.
    This takes the form of `bounds ==> bound!Tr(T)` where "bounds"
    indicates the bound obligations on the impl.

    Examples:

    ```rust
    impl Tr for S { … }
    ```

    ```
    axiom [impl_bound!example.impl?a$0]: true ==> bound!example.t$Tr(ty!Dt!example.t$S);
    ```

    ```rust
    // `B: Sized` bound is implicit
    impl<A: Tr, B> Tr for Pair<A, B> { … }
    ```
    ```
    axiom [impl_bound!example.impl?a$1]: forall tp!A : verus!VerusType ::
      forall tp!B : verus!VerusType :: { bound!example.t$Tr(ty!Dt!example.t$Pair(tp!A, tp!B)) }
      true && verus!sized_bound(tp!A) && verus!sized_bound(tp!B) && bound!example.t$Tr(tp!A)
        ==> bound!example.t$Tr(ty!Dt!example.t$Pair(tp!A, tp!B));
    ```

    ```rust
    // `B: Sized` bound is implicit
    impl<I: Iterator<Item = u8>> Conv for I { … }
    ```
    ```
    axiom [impl_bound!example.impl?a$2]: forall tp!I : verus!VerusType ::
      { bound!example.t$Conv(tp!I) }
      true && bound!core.t$iter.t$traits.t$iterator.t$Iterator(tp!I) && verus!sized_bound(tp!I) &&
      assoc!core.t$iter.t$traits.t$iterator.t$Iterator!Item(tp!I) == ty!U(8)
        ==> bound!example.t$Conv(tp!I);
    ```

    One tricky case is when the impl's trait arguments do not mention
    one of the type parameters, and thus it would not be bound
    by any trigger. e.g.,

    ```rust
    impl<I: Iterator<Item = T>, T> Wrap for I { … }
    ```

    In this case, `T` is replaced by what the binding says, `<I as Iterator>::Item`
    (`completeImplSubst`), and only `I` is quantified:

    ```
    axiom [impl_bound!example.impl?a$3]: forall tp!I : verus!VerusType ::
      { bound!example.t$Wrap(tp!I) }
      true && verus!sized_bound(assoc!core.t$iter.t$traits.t$iterator.t$Iterator!Item(tp!I)) &&
      bound!core.t$iter.t$traits.t$iterator.t$Iterator(tp!I) && …
        ==> bound!example.t$Wrap(tp!I);
    ```
  -/
private def implBoundAxiom (ti : TraitImpl) : Except Err (List Core.Decl) := do
  let concl := traitBound (.path ti.traitPath) ti.traitTypArgs
  let covered := freeIdents concl
  -- A parameter the trait arguments leave out is what its associated-type
  -- binding says (`completeImplSubst`), so it is replaced by that rather
  -- than quantified.
  let σ := (completeImplSubst ti (ti.typParams.filterMap fun n =>
      if covered.contains (tyId n) then some (n, .typParam n) else none)).getD []
  let determined := ti.typParams.filter fun n =>
    !covered.contains (tyId n) && (σ.lookup n).isSome
  let binders : List (Core.CoreIdent × LMonoTy) :=
    (ti.typParams.filter (covered.contains ∘ tyId)).map fun n =>
      (tyId n, verusTypeTy)
  if ti.typParams.any (fun n => !covered.contains (tyId n) &&
      !determined.contains n) then return []
  let inst := mapFVars fun y =>
    (determined.find? (tyId · == y)).bind fun n => (σ.lookup n).map typeExpr
  let guard := inst (boundGuard ti.typBounds ti.typEqBounds ti.constBounds)
  return [Core.Decl.ax
    { name := (Ident.implBound ti.implPath).name,
      e := ← mkQuantI1 .all binders concl (bin (.bool .Implies) guard concl) }
    ∅]

/-! ## `HasType` / `HasResolved`, by cases on the type

Both are predicates on a `VerusType` *value* and a `Poly`, so each can be
defined by casing on the type -- which is what lets a composite type's
invariant be stated once, for every instantiation, rather than per ground
type.

The leaf cases stay per ground type (`polyAxiomsAt`): what `has_type`
means for `u8` is a range condition whose bound depends on the width, and
Core has no exponentiation to state that generically.

The composite cases below are stated on the *constructor* form, which is
what `typeExpr` produces at a use site, so they match there directly. -/

/-- A `VerusType` constructor applied to bound variables `ty0 …`. -/
private def tyConVars (variant : TyCtor) (arity : Nat) :
    Core.Expression.Expr :=
  tyCon variant ((List.range arity).map fun i => .fvar verusLoc (gid .ty i) none)

/-- The decorations, which `has_type` sees through: a decorated value *is*
    its undecorated value (`sortOf`). Each with its `VerusType` arity (the
    decorated type, then a smart pointer's allocator) and whether
    `has_resolved` sees through it too (`resolvesThrough`). -/
private def decorationVariants : List (TyCtor × Nat × Bool) :=
  [(.ref, 1, resolvesThrough .ref), (.box, 2, resolvesThrough (.box none)),
   (.rc, 2, resolvesThrough (.rc none)),
   (.arc, 2, resolvesThrough (.arc none)),
   (.ghost, 1, resolvesThrough .ghost),
   (.tracked, 1, resolvesThrough .tracked),
   (.never, 1, resolvesThrough .never),
   (.constPtr, 1, resolvesThrough .constPtr)]

/-- The predicates of the sequence, array and spec-function heads `tys`
    mentions: each one's name, inputs, and what it is -- `has_type` of
    every element, that and the length, and every application at
    well-typed arguments being well-typed. Uninterpreted, with the
    definition an axiom (`typePredAxioms`), so that a guard on one is an
    atom rather than a quantifier. The last component says whether the
    definition is an equivalence (a sequence's, an array's) or only an
    implication (a spec function's; see `specFnDecls` below). -/
private def structuralPreds (tys : List Typ) :
    Except Err
      (List (Ident × List (Core.CoreIdent × LMonoTy) × Core.Expression.Expr × Bool)) := do
  let x : Core.Expression.Expr := .fvar verusLoc (gid .x) none
  let v := fun (n : Core.CoreIdent) => (.fvar verusLoc n none : Core.Expression.Expr)
  let fn := fun (name : Ident) (ins : List (Core.CoreIdent × LMonoTy))
      (body : Core.Expression.Expr) => (name, ins, body, true)
  -- `has_type(ty0, x[i])` for every index, on the element read.
  let i := v (gid .i)
  let elems ← mkQuantI1 .all [(gid .i, .int)] (seqSelect x i)
    (bin (.bool .Implies)
      (bin (.bool .And) (numBin .Le (.intConst verusLoc 0) i)
        (numBin .Lt i (seqLength x)))
      (polyHasType (v (gid .ty 0)) (seqSelect x i)))
  let seqDecl :=
    if !tys.any (isSliceOrSeq ·.core) then [] else
    [fn seqHasTypeName [(gid .ty 0, verusTypeTy), (gid .x, seqTy polyTy)]
      elems]
  -- The length, when the type's is one; see `hasTypeAxioms`.
  let arrayDecl :=
    if !tys.any (isArrayTyp ·.core) then [] else
    let n := callId constIntN [v (gid .ty 1)]
    let lenEq := bin (.bool .Implies) (numBin .Le (.intConst verusLoc 0) n)
      (.eq verusLoc (seqLength x) n)
    [fn arrayHasTypeName
      [(gid .ty 0, verusTypeTy), (gid .ty 1, verusTypeTy),
        (gid .x, seqTy polyTy)]
      (bin (.bool .And) lenEq elems)]
  -- Every application at well-typed arguments is well-typed, on the
  -- application. Only that way round: a spec function's type is the one
  -- it was made at, as in Verus, where `|x: int| x >= 0` is a
  -- `spec_fn(int) -> bool` and nothing else. As an equivalence it would
  -- also be a `spec_fn(nat) -> bool`, being well-typed on every `nat`, and
  -- extensionality at `nat` would then equate it with `|x: int| true`,
  -- which differs from it at -1 (Verus's
  -- `spec_fn_lambda_parameter_type_quantifier_soundness`).
  let arities := (tys.filterMap (specFnArity? ·.core)).eraseDups
  let specFnDecls ← arities.mapM fun k => do
    let argNames := (List.range k).map fun j => gid .a j
    let app := callFn (.specFnApply k) (x :: argNames.map v)
    let typed := (List.range k).map fun j =>
      polyHasType (v (gid .ty j)) (v (gid .a j))
    let concl := polyHasType (v (gid .ty k)) app
    let body ← match typed with
      | [] => pure concl
      | g :: gs =>
        mkQuantI1 .all (argNames.map fun a => (a, polyTy)) app
          (bin (.bool .Implies)
            (gs.foldl (fun acc y => bin (.bool .And) acc y) g) concl)
    return (specFnHasTypeName k,
      (List.range (k + 1)).map (fun j => (gid .ty j, verusTypeTy)) ++
        [(gid .x, specFnTy k)],
      body, false)
  return seqDecl ++ arrayDecl ++ specFnDecls

/-- The type predicates' declarations: a defined one per integer type
    with a range, an uninterpreted one per datatype with an invariant
    (`typePredAxioms` says what it is), and a defined one for each of the
    sequence, array and spec-function heads `tys` mentions. -/
private def typePredDecls (ab : Nat) (ints : List IntRange)
    (dtList : List Datatype) (tys : List Typ) : Except Err (List Core.Decl) := do
  let dts : String → Option Datatype := fun n => dtList.find? (·.name == n)
  let x : Core.Expression.Expr := .fvar verusLoc (gid .x) none
  let intDecls := (ints.eraseDups.filter (· != .int)).filterMap fun r =>
    (rangeCond ab r x).map fun body =>
      Core.Decl.func
        { name := cid (intHasTypeName r), typeArgs := [], isConstr := false,
          inputs := [(gid .x, .int)], output := .bool,
          body := some body } ∅
  let dtDecls := (dtList.filter (hasTypePred dts ·.name)).map fun d =>
    Core.Decl.func
      { name := cid (dtHasTypeName d.name), typeArgs := [], isConstr := false,
        inputs := d.typParams.map (fun n => (tyId n, verusTypeTy)) ++
          [(gid .x, sortOf (dtSelfTy d))],
        output := .bool, body := none } ∅
  let structDecls := (← structuralPreds tys).map fun (name, ins, _, _) =>
    Core.Decl.func
      { name := cid name, typeArgs := [], isConstr := false, inputs := ins,
        output := .bool, body := none } ∅
  return intDecls ++ dtDecls ++ structDecls

/-- Type invariant predicate for a datatype

    ```
    axiom [def!has_type!dt!D]: forall tys, x :: { has_type!dt!D(tys, x) }
      has_type!dt!D(tys, x) <==> fields(x)
    axiom [has_type_bridge!dt!D]: forall tys, p :: { verus!has_type(ty!Dt!D(tys), p) }
      verus!has_type(ty!Dt!D(tys), p) ==> has_type!dt!D(tys, unbox!dt!D(tys, p))
    ```
  -/
private def typePredAxioms (keys : List Head) (dtList : List Datatype)
    (tys : List Typ) : Except Err (List Core.Decl) := do
  let dts : String → Option Datatype := fun n => dtList.find? (·.name == n)
  let x : Core.Expression.Expr := .fvar verusLoc (gid .x) none
  let p : Core.Expression.Expr := .fvar verusLoc (gid .p) none
  let conj := fun (a b : Core.Expression.Expr) =>
    match a, b with
    | .const _ _, y => y
    | y, .const _ _ => y
    | a, b => bin (.bool .And) a b
  return (← (dtList.filter (hasTypePred dts ·.name)).flatMapM fun d => do
    let selfTy := dtSelfTy d
    let tyVars := d.typParams.map fun n => (tyId n, verusTypeTy)
    let tyArgs := d.typParams.map fun n => typeExpr (.typParam n)
    let pred := fun (v : Core.Expression.Expr) =>
      callFn (dtHasTypeName d.name) (tyArgs ++ [v])
    let body := d.variants.foldl (fun acc v =>
      let flds := v.fields.foldl (fun facc (fn, ft) =>
        match typeGuard dts ft (callId (selectorRef d.name v.name fn) [x]) with
        | some g => conj facc g
        | none => facc) (.true verusLoc)
      match flds with
      | .const _ _ => acc
      -- A single-variant datatype needs no guard; otherwise a selector is
      -- only meaningful on its own variant.
      | _ =>
        if d.variants.length == 1 then conj acc flds
        else conj acc
          (.ite verusLoc (callId (testerRef d.name v.name) [x]) flds (.true verusLoc)))
      (.true verusLoc)
    let defAx := Core.Decl.ax
      { name := (Ident.defOf (dtHasTypeName d.name)).name,
        e := ← mkQuantI1 .all (tyVars ++ [(gid .x, sortOf selfTy)]) (pred x)
              (bin (.bool .Equiv) (pred x) body) } ∅
    let bridge ← if !keys.contains (boxKey selfTy).1 then pure [] else do
      let l := polyHasType (typeExpr selfTy) p
      pure [ Core.Decl.ax
          { name := (Ident.bridgeAx .hasType (dtOf d.name).case).name,
            e := ← mkQuantI1 .all (tyVars ++ [(gid .p, polyTy)]) l
                  (bin (.bool .Implies) l (pred (polyUnbox selfTy p))) } ∅ ]
    return defAx :: bridge) ++
  (← (← structuralPreds tys).mapM fun (name, ins, body, iff) => do
    let app := callFn name (ins.map fun (n, _) => .fvar verusLoc n none)
    return Core.Decl.ax
      { name := (Ident.defOf name).name,
        e := ← mkQuantI1 .all ins app
          (bin (if iff then .bool .Equiv else .bool .Implies) app body) } ∅) ++
  (← structuralBridges keys dts tys)
where
  /-- The bridges of the heads whose predicate is defined rather than
      axiomatized -- a sequence, an array, a spec function -- and of a
      pointer, whose predicate is its `PtrData`'s. Each quantified over the
      head's type arguments, and only where its `box`/`unbox` pair is
      declared. -/
  structuralBridges (keys : List Head) (dts : String → Option Datatype)
      (tys : List Typ) : Except Err (List Core.Decl) := do
    let p : Core.Expression.Expr := .fvar verusLoc (gid .p) none
    let bridge := fun (tag : Case) (head : Typ) => do
      let (g, ps) := headGeneric head
      if !keys.contains (boxKey g).1 then return [] else
      match typeGuard dts g (polyUnbox g p) with
      | none => return []
      | some concl =>
        let l := polyHasType (typeExpr g) p
        return [ Core.Decl.ax
            { name := (Ident.bridgeAx .hasType tag).name,
              e := ← mkQuantI1 .all
                    (ps.map (fun n => (tyId n, verusTypeTy)) ++
                      [(gid .p, polyTy)]) l
                    (bin (.bool .Implies) l concl) } ∅ ]
    let a : Typ := .typParam "A"
    let arities := (tys.filterMap (specFnArity? ·.core)).eraseDups
    -- A spec function's `has_type` has no structural case of its own, so
    -- its predicate is it, stated on a box as every structural case is
    -- (`hasTypeAxioms`): the guards of the spec-function axioms
    -- (`specFnAxiomsAt`) are `has_type` of a box, and a native value
    -- carries the predicate.
    let specFnCase := fun (k : Nat) => do
      let (g, ps) := headGeneric (.specFn (List.replicate k a) a)
      if !keys.contains (boxKey g).1 then return [] else
      let x : Core.Expression.Expr := .fvar verusLoc (gid .x) none
      match typeGuard dts g x with
      | none => return []
      | some r =>
        let l := polyHasType (typeExpr g) (polyBox g x)
        return [ Core.Decl.ax
            { name := (Ident.caseAx .hasType (.specFn k)).name,
              -- On either side: the predicate is what a native value
              -- carries, and the box form is what those axioms' guards,
              -- extensionality's unpatterned one included, need to see.
              e := ← mkQuantIT .all
                    (ps.map (fun n => (tyId n, verusTypeTy)) ++
                      [(gid .x, sortOf g)]) [[l], [r]]
                    (bin (.bool .Equiv) l r) } ∅ ]
    return (← bridge .slice (.slice a)) ++ (← bridge .seq (.datatype seqPath [a])) ++
      (← bridge .array (.array a a)) ++ (← bridge .ptr (.ptr a)) ++
      (← arities.flatMapM fun k => do
        return (← specFnCase k) ++
          (← bridge (.specFn k) (.specFn (List.replicate k a) a)))

/-- The resolution predicates' declarations, all uninterpreted: one per
    datatype whose resolution says anything (the `&mut` pair's always), and
    one for the sequences and arrays `tys` mentions. -/
private def resolvePredDecls (dtList : List Datatype) (tys : List Typ) :
    List Core.Decl :=
  let dts : String → Option Datatype := fun n => dtList.find? (·.name == n)
  let pred := fun (name : Ident) (ins : List (Core.CoreIdent × LMonoTy)) =>
    Core.Decl.func
      { name := cid name, typeArgs := [], isConstr := false, inputs := ins,
        output := .bool, body := none } ∅
  ((dtList.filter (hasResolvedPred dts ·.name)).map fun d =>
    pred (dtHasResolvedName d.name)
      (d.typParams.map (fun n => (tyId n, verusTypeTy)) ++
        [(gid .x, sortOf (dtSelfTy d))])) ++
  (if !tys.any (fun t => isSliceOrSeq t.core || isArrayTyp t.core) then []
   else
    [pred seqHasResolvedName [(gid .ty 0, verusTypeTy), (gid .x, seqTy polyTy)]])

/-- What each resolution predicate is, and its bridge from `has_resolved`,
    in the shape of `typePredAxioms`:

    ```
    forall tys, x :: { has_resolved!H(tys, x) }  has_resolved!H(tys, x) <==> R(x)
    forall tys, p :: { verus!has_resolved(ty!H(tys), p) }
      verus!has_resolved(ty!H(tys), p) ==> has_resolved!H(tys, unbox!H(tys, p))
    ```

    `R` is a datatype's fields' resolution, a sequence's elements', or --
    for the `&mut` pair -- the prophecy being fulfilled (`fut == cur`) and
    the referent's own resolution, since a `&mut &mut T` resolves both. -/
private def resolvePredAxioms (keys : List Head) (dtList : List Datatype)
    (tys : List Typ) : Except Err (List Core.Decl) := do
  let dts : String → Option Datatype := fun n => dtList.find? (·.name == n)
  let x : Core.Expression.Expr := .fvar verusLoc (gid .x) none
  let p : Core.Expression.Expr := .fvar verusLoc (gid .p) none
  let conj := fun (a b : Core.Expression.Expr) =>
    match a, b with
    | .const _ _, y => y
    | y, .const _ _ => y
    | a, b => bin (.bool .And) a b
  let defAx := fun (name : Ident) (ins : List (Core.CoreIdent × LMonoTy))
      (body : Core.Expression.Expr) => do
    let app := callFn name (ins.map fun (n, _) => .fvar verusLoc n none)
    return Core.Decl.ax
      { name := (Ident.defOf name).name,
        e := ← mkQuantI1 .all ins app (bin (.bool .Equiv) app body) } ∅
  let bridge := fun (tag : Case) (head : Typ) => do
    let (g, ps) := headGeneric head
    if !keys.contains (boxKey g).1 then return [] else
    match resolveGuard dts g (polyUnbox g p) with
    | none => return []
    | some concl =>
      let l := polyHasResolved (typeExpr g) p
      return [ Core.Decl.ax
          { name := (Ident.bridgeAx .hasResolved tag).name,
            e := ← mkQuantI1 .all
                  (ps.map (fun n => (tyId n, verusTypeTy)) ++
                    [(gid .p, polyTy)]) l
                  (bin (.bool .Implies) l concl) } ∅ ]
  let dtAxs ← (dtList.filter (hasResolvedPred dts ·.name)).flatMapM fun d => do
    let ins := d.typParams.map (fun n => (tyId n, verusTypeTy)) ++
      [(gid .x, sortOf (dtSelfTy d))]
    let body :=
      if d.name == mutRefName then
        let a := typeExpr (.typParam (d.typParams.headD "T"))
        bin (.bool .And) (.eq verusLoc (mutRefFutRaw x) (mutRefCurRaw x))
          (polyHasResolved a (mutRefCurRaw x))
      else d.variants.foldl (fun acc v =>
        let flds := v.fields.foldl (fun facc (fn, ft) =>
          match resolveGuard dts ft
              (callId (selectorRef d.name v.name fn) [x]) with
          | some g => conj facc g
          | none => facc) (.true verusLoc)
        match flds with
        | .const _ _ => acc
        | _ =>
          if d.variants.length == 1 then conj acc flds
          else conj acc
            (.ite verusLoc (callId (testerRef d.name v.name) [x]) flds (.true verusLoc)))
        (.true verusLoc)
    return (← defAx (dtHasResolvedName d.name) ins body) ::
      (← bridge (dtOf d.name).case (dtSelfTy d))
  let i : Core.Expression.Expr := .fvar verusLoc (gid .i) none
  let seqAxs ←
    if !tys.any (fun t => isSliceOrSeq t.core || isArrayTyp t.core) then pure []
    else do
    let ty0 : Core.Expression.Expr := .fvar verusLoc (gid .ty 0) none
    let a : Typ := .typParam "A"
    pure ((← defAx seqHasResolvedName [(gid .ty 0, verusTypeTy), (gid .x, seqTy polyTy)]
      (← mkQuantI1 .all [(gid .i, .int)] (seqSelect x i)
        (bin (.bool .Implies)
          (bin (.bool .And) (numBin .Le (.intConst verusLoc 0) i)
            (numBin .Lt i (seqLength x)))
          (polyHasResolved ty0 (seqSelect x i))))) ::
      (← bridge .slice (.slice a)) ++ (← bridge .seq (.datatype seqPath [a])) ++
      (← bridge .array (.array a a)))
  return dtAxs ++ seqAxs ++ (← bridge .ptr (.ptr (.typParam "A")))

/-- The structural `has_type`/`has_resolved` axioms: the composite cases. -/
private def hasTypeAxioms (keys : List Head)
    (dts : List Datatype) : Except Err (List Core.Decl) := do
  let p : Core.Expression.Expr := .fvar verusLoc (gid .p) none
  let ty0 : Core.Expression.Expr := .fvar verusLoc (gid .ty 0) none
  let polyBinder := (gid .p, polyTy)
  let tyBinder := fun i => (gid .ty i, verusTypeTy)
  -- Every case here is `<predicate application> <==> <unfolding>`, so the
  -- application is the pattern -- including the decoration cases, where it
  -- is the *decorated* form, so each instantiation strips one decoration
  -- rather than being able to re-apply.
  let ax := fun (nm : Ident) (binders : List (Core.CoreIdent × LMonoTy))
      (l r : Core.Expression.Expr) => do
    return Core.Decl.ax
      { name := nm.name,
        e := ← mkQuantI1 .all binders l (bin (.bool .Equiv) l r) } ∅
  -- A composite `has_type` case is stated on a *box* of a native value, never
  -- on an arbitrary `Poly`:
  --
  --   forall tys, x :: verus!has_type(ty!H(tys), box!H(tys, x)) <==> F(x)
  --
  -- (This initially looks like it might have a trigger problem because it won't match
  -- `has_type(H(tys), x)`. However, `has_type(H(tys), x)` will end up triggering
  -- `x = unbox(box(x))`, and then by substitution, it will get triggered.
  -- And anyway, this is the form that Verus emits.)
  let xBinder := fun (h : Typ) => ((gid .x, sortOf h) : Core.CoreIdent × LMonoTy)
  let x : Core.Expression.Expr := .fvar verusLoc (gid .x) none
  let boxedAx := fun (nm : Ident) (tyBinders : List (Core.CoreIdent × LMonoTy))
      (h : Typ) (tyArgs : List Core.Expression.Expr) (hE : Core.Expression.Expr)
      (r : Core.Expression.Expr) => do
    let l := polyHasType hE (callFn (boxAt h) (tyArgs ++ [x]))
    return Core.Decl.ax
      { name := nm.name,
        e := ← mkQuantI1 .all (tyBinders ++ [xBinder h]) l
              (bin (.bool .Equiv) l r) } ∅
  -- Decorations are transparent to `has_type`: a decorated type has the
  -- values of the type it decorates. To `has_resolved` only `Box` and
  -- `Tracked` are, as in Verus (`resolve_axioms.rs`): resolving one
  -- resolves what it owns. Resolving a `&`, `Rc`, `Arc`, `Ghost`, `Never`
  -- or `ConstPtr` says nothing about what is behind it -- a `&&mut T`
  -- going out of scope does not end the `&mut` -- so there `has_resolved`
  -- is left unconstrained.
  let decs :=
    (← decorationVariants.zipIdx.mapM fun ((v, n, _), i) =>
      ax (.caseAx .hasType (.decoration i))
        ((List.range n).map tyBinder ++ [polyBinder])
        (polyHasType (tyConVars v n) p) (polyHasType ty0 p)) ++
    (← decorationVariants.zipIdx.filterMapM fun ((v, n, resolves), i) =>
      if !resolves then pure none else
      some <$> ax (.caseAx .hasResolved (.decoration i))
        ((List.range n).map tyBinder ++ [polyBinder])
        (polyHasResolved (tyConVars v n) p) (polyHasResolved ty0 p))
  -- A case may only project with a `box`/`unbox` pair the module actually
  -- declared (`polyPairs`), so each is gated on its head's key.
  -- `&mut T`: the prophecy pair. `has_type` of both projections, and
  -- `has_resolved` is the prophecy being fulfilled -- plus the referent's
  -- own resolution, since a `&mut &mut T` resolves both.
  let mutRefAx ←
    if !keys.contains (boxKey (.mutRef (.typParam "A"))).1 then pure [] else do
    let u := callFn (unboxAt (.mutRef (.typParam "A"))) [ty0, p]
    let cur := mutRefCurRaw u
    let fut := mutRefFutRaw u
    pure [ ← boxedAx (.caseAx .hasType .mutRef) [tyBinder 0] (.mutRef (.typParam "A"))
        [ty0] (tyConVars .mutRef 1)
        (bin (.bool .And) (polyHasType ty0 (mutRefCurRaw x))
          (polyHasType ty0 (mutRefFutRaw x))),
      ← ax (.caseAx .hasResolved .mutRef) [tyBinder 0, polyBinder]
        (polyHasResolved (tyConVars .mutRef 1) p)
        (bin (.bool .And) (.eq verusLoc fut cur) (polyHasResolved ty0 cur)) ]
  -- A sequence -- a slice or vstd's `Seq`, which share the sort -- is
  -- elementwise over its own length.
  let seqLike := fun (tag : Case) (variant : TyCtor) (seqTyp : Typ) => do
    if !keys.contains (boxKey seqTyp).1 then return [] else
    let i : Core.Expression.Expr := .fvar verusLoc (gid .i) none
    let elem := fun (sq : Core.Expression.Expr)
        (app : Core.Expression.Expr → Core.Expression.Expr →
        Core.Expression.Expr) =>
      -- On the element read: the inner `forall` is about elements, so it
      -- fires where one is mentioned.
      mkQuantI1 .all [(gid .i, .int)] (seqSelect sq i)
        (bin (.bool .Implies)
          (bin (.bool .And) (numBin .Le (.intConst verusLoc 0) i)
            (numBin .Lt i (seqLength sq)))
          (app ty0 (seqSelect sq i)))
    return [ ← boxedAx (.caseAx .hasType tag) [tyBinder 0] seqTyp [ty0]
        (tyConVars variant 1) (← elem x polyHasType),
      ← ax (.caseAx .hasResolved tag) [tyBinder 0, polyBinder]
        (polyHasResolved (tyConVars variant 1) p)
        (← elem (callFn (unboxAt seqTyp) [ty0, p]) polyHasResolved) ]
  let sliceAx :=
    (← seqLike .slice .slice (.slice (.typParam "A"))) ++
    (← seqLike .seq (dtOf seqPath).tyCtor (.datatype seqPath [.typParam "A"]))
  -- An array is a sequence whose *length is part of its type*, so that is
  -- the one thing its invariant adds over a slice's. The length is read
  -- back off the `ConstInt` the array's second type argument carries.
  let arrTy : Typ := .array (.typParam "A") (.typParam "N")
  let arrayAx ← if !keys.contains (boxKey arrTy).1 then pure [] else do
    let ty1 : Core.Expression.Expr := .fvar verusLoc (gid .ty 1) none
    let i : Core.Expression.Expr := .fvar verusLoc (gid .i) none
    let elem := fun (sq : Core.Expression.Expr)
        (app : Core.Expression.Expr → Core.Expression.Expr →
        Core.Expression.Expr) =>
      -- On the element read: the inner `forall` is about elements, so it
      -- fires where one is mentioned.
      mkQuantI1 .all [(gid .i, .int)] (seqSelect sq i)
        (bin (.bool .Implies)
          (bin (.bool .And) (numBin .Le (.intConst verusLoc 0) i)
            (numBin .Lt i (seqLength sq)))
          (app ty0 (seqSelect sq i)))
    -- The length, when the type's is one: a `VerusType` length that is no
    -- natural number (`ConstInt(-1)`, which no Rust type has, but which is
    -- still a `VerusType` value) constrains nothing, so that every type
    -- has a value. A result-typing axiom (`resultTypingAxiom`) claims one
    -- at every instantiation, and an empty type would make it false.
    let n := callId constIntN [ty1]
    let lenEq := bin (.bool .Implies) (numBin .Le (.intConst verusLoc 0) n)
      (.eq verusLoc (seqLength x) n)
    pure [ ← boxedAx (.caseAx .hasType .array) [tyBinder 0, tyBinder 1] arrTy [ty0, ty1]
        (tyConVars .array 2) (bin (.bool .And) lenEq (← elem x polyHasType)),
      ← ax (.caseAx .hasResolved .array) [tyBinder 0, tyBinder 1, polyBinder]
        (polyHasResolved (tyConVars .array 2) p)
        (← elem (callFn (unboxAt arrTy) [ty0, ty1, p]) polyHasResolved) ]
  -- A datatype: fieldwise. The quantifier binds one `VerusType` per type
  -- parameter under the *parameter's own* name, so `typeExpr` of a field's
  -- declared type is already the right expression.
  let dtAx ← (dts.filter fun d =>
      d.name != seqPath &&
        keys.contains (boxKey (.datatype d.name [])).1).flatMapM fun d =>
    let selfTy : Typ := .datatype d.name (d.typParams.map (.typParam ·))
    let tyVars := d.typParams.map fun n => (tyId n, verusTypeTy)
    let unboxedP := callFn (unboxAt selfTy) (boxTyArgs selfTy ++ [p])
    let conj := fun (a b : Core.Expression.Expr) =>
      match a, b with
      | .const _ _, x => x
      | x, .const _ _ => x
      | a, b => bin (.bool .And) a b
    [(Pred.hasType, polyHasType), (Pred.hasResolved, polyHasResolved)].mapM
      fun (nm, app) =>
        -- `has_type` unfolds on a box of a native value (see `boxedAx`);
        -- `has_resolved` on an arbitrary `p`, through `unbox`.
        let self := if nm == .hasType then x else unboxedP
        let body := d.variants.foldl (fun acc v =>
          let flds := v.fields.foldl (fun facc (fn, ft) =>
            conj facc (app (typeExpr ft)
              (boxIfNeeded ft (callId (selectorRef d.name v.name fn) [self]))))
            (.true verusLoc)
          match flds with
          | .const _ _ => acc
          -- A single-variant datatype needs no guard; otherwise a selector
          -- is only meaningful on its own variant.
          | _ =>
            if d.variants.length == 1 then conj acc flds
            else conj acc
              (.ite verusLoc (callId (testerRef d.name v.name) [self]) flds
                (.true verusLoc))) (.true verusLoc)
        -- Emitted even when the body is `true`: an axiom guarded on
        -- `has_type` at the datatype -- a generic definition at it --
        -- has to be able to discharge the guard.
        if nm == .hasType then
            boxedAx (.caseAx nm (dtOf d.name).case) tyVars selfTy
              (boxTyArgs selfTy) (typeExpr selfTy) body
          else
            ax (.caseAx nm (dtOf d.name).case)
              (tyVars ++ [polyBinder]) (app (typeExpr selfTy) p) body
  -- A pointer *is* its `PtrData`, so both predicates agree with the
  -- datatype case -- which already reads `addr`'s range, the provenance's
  -- own invariant, and the metadata against `pointee_metadata`, since
  -- that is what `PtrData`'s third field is declared at.
  let ptrAx ←
    if !dts.any (·.name == ptrDataPath) then pure [] else
    [(Pred.hasType, polyHasType), (Pred.hasResolved, polyHasResolved)].mapM
      fun (nm, app) =>
        ax (.caseAx nm .ptr) [tyBinder 0, polyBinder]
          (app (tyConVars .ptr 1) p)
          (app (tyCon (dtOf ptrDataPath).tyCtor [ty0]) p)
  return decs ++ mutRefAx ++ sliceAx ++ arrayAx ++ ptrAx ++ dtAx

/-- `pointee_metadata`'s declaration and what it returns.

    Two cases are statable generically, which is all this fragment needs:
    a slice's metadata is its length, and a sized type's is unit. The
    third -- a dynamically-sized datatype, whose metadata is its last
    field's -- is left uninterpreted. (TODO: emit an equivalence axiom.) -/
private def pointeeMetadataDecl : Core.Decl :=
  Core.Decl.func
    { name := cid pointeeMetadataName, typeArgs := [], isConstr := false,
      inputs := [(gid .ty 0, verusTypeTy)], output := verusTypeTy,
      body := none } ∅

/-- What `pointee_metadata` returns. Separate from its declaration because
    the sized case names `verus!sized_bound`, which is declared later, while
    the declaration itself has to precede the `has_type` cases that mention
    a `PtrData` field. -/
private def pointeeMetadataAxioms (unitPath : Option String) :
    Except Err (List Core.Decl) := do
  let ty0 : Core.Expression.Expr := .fvar verusLoc (gid .ty 0) none
  let slice := Core.Decl.ax
    { name := (Ident.prelude .pointeeMetadataSlice).name,
      e := ← mkQuantI1 .all [(gid .ty 0, verusTypeTy)]
            (callFn pointeeMetadataName [tyCon .slice [ty0]])
            (.eq verusLoc (callFn pointeeMetadataName [tyCon .slice [ty0]])
              (tyCon .usize [])) } ∅
  -- Sizedness is a predicate on the type here, so "a sized type's
  -- metadata is unit" says itself.
  let sized ← unitPath.mapM fun u => do
    return Core.Decl.ax
      { name := (Ident.prelude .pointeeMetadataSized).name,
        e := ← mkQuantI1 .all [(gid .ty 0, verusTypeTy)]
              (callFn pointeeMetadataName [ty0])
              (bin (.bool .Implies) (callFn (traitBoundName .sized) [ty0])
                (.eq verusLoc (callFn pointeeMetadataName [ty0])
                  (tyCon (dtOf u).tyCtor []))) } ∅
  return slice :: sized.toList

/-- Library code: what the user's run does not verify, and whose
    declarations are demoted rather than reported when they do not
    translate (`translateKrate`). -/
def isLibraryPath (n : String) : Bool :=
  ["vstd::", "core::", "alloc::", "std::", "builtin::"].any (·.isPrefixOf n)

/-- The outcome of translating a module.

    Translation degrades per declaration rather than failing the module: a
    declaration that does not translate loses what does not (a body, a
    definition, an axiom) and keeps what does (its contract, else its
    signature), so that everything else still type-checks against it. Each
    such loss is recorded, in one of two lists:

    * `demoted`: out-of-scope declarations (`demotable`), whose loss is a
      note -- they are not what the run verifies;
    * `skipped`: in-scope ones, with the reason. Their obligations went
      unverified, or their meaning went unstated, so each is a *tool
      error*, never a pass.

    Every loss weakens what is assumed or drops a declaration's own
    obligations, which the report then counts against it; neither can turn
    a failing obligation elsewhere into a passing one. In particular a
    precondition that does not translate becomes `false` rather than
    nothing (`contractless`), so that its callers are still obliged. -/
structure Translation where
  prog : Core.Program
  demoted : List String := []
  skipped : List (String × Err) := []
  /-- The axioms not emitted because a witness they need did not resolve
      (`AxOut`), one note each. -/
  unresolved : List String := []

/-- Translate an ingested SST module to a Core program (`Translation`).

    `ab` is the architecture word width for `usize`/`isize`, one of
    `k.archWordBits.widths`: the caller translates and verifies once per
    width.
    `demotable n` marks a name as out of scope. -/
def translateKrate (k : Krate) (ab : Nat)
    (demotable : String → Bool := fun _ => false) :
    Except Err Translation := do
  unless k.archWordBits.widths.contains ab do
    throw (.internal s!"word width {ab} is not one of the module's \
      arch_word_bits {repr k.archWordBits}")
  -- Where a declaration's loss is recorded (`Translation`).
  let lose := fun (n : String) (e : Err) =>
    if demotable n then (some n, none) else (none, some (n, e))
  -- Drop the per-impl copies of a trait method's derived callable
  -- instances before anything looks at the impl list, so that the witness
  -- a call site resolves to and the one the axiom is stated at cannot
  -- diverge (`keepTraitImpl`).
  let k := { k with traitImpls := k.traitImpls.filter keepTraitImpl }.index
  -- An interpreted sequence primitive counts as declared: no application of
  -- it survives into Core (`seqPrim`), so it needs neither a declaration
  -- of its own nor a stub.
  let declared : String → Bool := fun n => isSeqPrim n || k.fnNames.contains n
  -- The declared signature of every function in the module, for deciding
  -- where a `box`/`unbox` goes at a call.
  let sigs : String → Option Function := k.fn?
  let isProc : String → Bool := fun n =>
    match k.fn? n with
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
  -- The `&mut` pair is declared under a name of its own (`dtOf`), which no
  -- Verus path is; a log declaring it anyway is not one Verus wrote.
  if k.datatypes.any (·.name == mutRefName) then
    .error (.internal s!"the log declares a datatype {mutRefName}, the \
      name of the translation's own `&mut` pair")
  -- One declaration per datatype name.
  let allDts := ((if anyMut then [mutRefDatatype] else []) ++
      k.datatypes).foldl (fun (acc : List Datatype) d =>
    if acc.any (·.name == d.name) then acc else acc ++ [d]) []
  let dtByName : Std.HashMap String Datatype :=
    allDts.foldl (fun m d => m.insert d.name d) {}
  let dts : String → Option Datatype := dtByName.get?
  -- The datatypes a type predicate can be about (`typeGuard`): exactly
  -- those `dts` finds, the `&mut` pair included.
  let predDts := allDts
  -- `VerusType` has a variant per datatype, so it is declared *after* them
  -- in the source list but must still resolve: it mentions their names only
  -- as variant labels, not as types.
  -- `Poly` first: every other datatype's fields can mention it, and Core
  -- resolves type references in declaration order.
  -- Function items: one opaque sort and one constant each, plus a
  -- `VerusType` variant, for the types the module mentions.
  let fnDefs := fnDefsIn k
  let specFns := specFnAritiesIn k
  -- `vstd::seq::Seq` is Core's built-in `Sequence` (`sortOf`), so it gets no
  -- declaration. It stays in the list `VerusType` is built from so that it
  -- keeps a variant for it: a `Seq<T>` can still appear as a type
  -- *argument*, where it is a type value like any other.
  let dtDecls ← (allDts.filter (·.name != seqPath)).mapM fun d => do
    return Core.Decl.type (← datatypeDef d) (mdOf d.span)
  let tyDecls := Core.Decl.type polyDecl ∅ :: dtDecls ++
    [Core.Decl.type (verusTypeDecl allDts fnDefs specFns) ∅]
  -- A function item's type is opaque, with the function itself as its one
  -- inhabitant. Declared after the datatypes because that is where the
  -- sorts live, and before anything that can mention one.
  -- Spec-function sorts, next to the function-item sorts and for the same
  -- reason: a datatype field can be one, so they come before the
  -- datatypes' users and after the datatypes themselves.
  let specFnAll : List Core.Decl := specFns.flatMap specFnDecls
  let fnDefDecls : List Core.Decl := fnDefs.flatMap fun (path, _) =>
    [ Core.Decl.type
        (.con { name := (Ident.fnDefSort path).name, params := [] }) ∅,
      Core.Decl.func
        { name := cid (.fnDefVal path), typeArgs := [], isConstr := false,
          inputs := [], output := fnDefTy path, body := none } ∅ ]
  -- `Poly` and its box/unbox interface: a pair and its round trips per
  -- type head, and the per-type axioms at each ground type the module
  -- uses.
  let allTys : List Typ := (boxedTypesIn k).eraseDups
  -- The axioms characterizing a pair are stated per *type*: `VerusType`
  -- distinguishes `&u64` from `u64`, each needs its own `has_type` and
  -- sizedness statement, and the leaf `has_type` needs a concrete type.
  let polyTypes : List Typ := allTys.filter typGround
  -- The *declarations* go per *head* (`boxKey`), over every type the
  -- module mentions and not only the ground ones: the head's type
  -- arguments are parameters of the pair, so one pair serves every
  -- instantiation -- including those naming a type parameter, which is the
  -- whole point and which no ground type would bring in. A bare type
  -- parameter is already a `Poly` and never boxed, so it needs no pair.
  let polyHeads : List Typ :=
    (allTys.filter (!isTypParam ·)).foldl (fun acc t =>
      if acc.any (fun u => (boxKey u).1 == (boxKey t).1) then acc
      else acc ++ [t]) []
  let polyPairs : List Core.Decl := polyHeads.flatMap polyDeclsAt
  let polyKeys : List Head := polyHeads.map fun t => (boxKey t).1
  let polyAxioms : List Core.Decl ←
    polyTypes.zipIdx.flatMapM fun (t, i) => do
      polyAxiomsAt t (← typ t) i
  let polyRoundTrips : List Core.Decl ← polyHeads.flatMapM polyRoundTripAt
  -- The integer types with a type predicate: every one the module
  -- mentions, including as a const generic's type or as the type a
  -- `HasType` test (an overflow check) is at.
  let hasTypeTys := k.functions.flatMap fun f =>
    (exprsOf f).flatMap hasTypeTypesInExp ++
      (f.check.map (fun c => hasTypeTypesInStm c.body)).getD []
  let predInts : List IntRange :=
    ((allTypesIn k ++ hasTypeTys ++ (k.functions.flatMap (·.constBounds) ++
        k.traits.flatMap (·.constBounds) ++
        k.traitImpls.flatMap (·.constBounds) ++
        k.assocTypeImpls.flatMap (·.constBounds)).map (·.typ)).filterMap
      (intRange? ·.core))
  let polyAll := hasTypeDecls ++ (← typePredDecls ab predInts predDts (allTypesIn k)) ++
    resolvePredDecls predDts (allTypesIn k) ++
    polyPairs ++ polyRoundTrips ++ polyAxioms
  -- The total functional update, declared only when the module has a
  -- sequence to update.
  let anySeq := (allTypesIn k).any fun t =>
    match t.core with
    | .slice _ | .array _ _ => true
    | .datatype p _ => p == seqPath
    | .bool | .int _ | .typParam _ | .decorate _ _ | .mutRef _
    | .fnDef _ _ _ | .projection _ _ _ | .constInt _ | .ptr _
    | .specFn _ _ | .pointeeMetadata _ => false
  let seqAll : List Core.Decl ← if anySeq then seqUpdateDecls else pure []
  -- `HasType`/`HasResolved` by cases on the type. After the box/unbox
  -- pairs, which the composite cases apply, and after the datatypes whose
  -- selectors they project with.
  -- `pointee_metadata`'s declaration, which the `has_type` cases below
  -- mention through `PtrData`'s metadata field; its axioms come later,
  -- after the sizedness predicates one of them names.
  let anyPtr := (allTypesIn k).any fun t =>
    match t.core with
    | .ptr _ | .pointeeMetadata _ => true
    | .bool | .int _ | .typParam _ | .decorate _ _ | .datatype _ _
    | .slice _ | .mutRef _ | .fnDef _ _ _ | .projection _ _ _
    | .constInt _ | .array _ _ | .specFn _ _ => false
  let ptrDecl : List Core.Decl := if anyPtr then [pointeeMetadataDecl] else []
  -- The associated-type functions, before the `has_type` cases and the
  -- trait members that mention them.
  let assocDecls : List Core.Decl := assocTypeDecls k
  let hasAx : List Core.Decl := (← hasTypeAxioms polyKeys k.datatypes) ++
    (← typePredAxioms polyKeys predDts (allTypesIn k)) ++
    (← resolvePredAxioms polyKeys predDts (allTypesIn k))
  -- Extensional equality: one polymorphic function per depth actually used
  -- (see `extEqName`), with the type it is used at recorded so it can be
  -- characterized below.
  let extEqUses := (k.functions.flatMap fun f =>
      (exprsOf f).flatMap extEqsInExp ++
        (f.check.map (fun c => extEqsInStm c.body)).getD []).eraseDups
  -- The axioms relating a spec function to a function, at each ground
  -- spec-function type whose `box`/`unbox` pair was declared above --
  -- their guards need it. A type reachable only through an impl's
  -- `trait_typ_args` has a sort and an `apply` but no values, so it loses
  -- nothing.
  --
  -- Extensionality is gated further, on the arities the module compares
  -- two spec functions at. It is the one axiom here with a nested
  -- quantifier, and left on it costs every query in a module that merely
  -- *has* a spec function. Verus gates its own the same way, by triggering
  -- it on `ext_eq` at the function type: Verus lowers an equality between
  -- spec functions to `=~=` (`BinOpr.extEq`), so the gate is exactly "this
  -- module compares two of them".
  let extEqArities : List Nat := extEqUses.filterMap fun (_, t) =>
    match t.core with
    | .specFn args _ => some args.length
    | .bool | .int _ | .typParam _ | .decorate _ _ | .datatype _ _
    | .slice _ | .mutRef _ | .fnDef _ _ _ | .projection _ _ _
    | .constInt _ | .array _ _ | .ptr _ | .pointeeMetadata _ => none
  -- Spec closures, each lifted to a constant of its spec-function sort.
  -- Deduplicated by the span the constant is named after: one occurrence
  -- reached through two paths (a definitional axiom and a procedure body,
  -- say) is still one closure.
  --
  -- The two halves are emitted in different places. The constant has to
  -- be declared after every sort its signature mentions -- a captured
  -- datatype, a trait's witness sort -- and before the function bodies
  -- that apply it. Its axioms have to come after whatever its body calls,
  -- so they go after the function declarations.
  let closureTry := k.functions.map fun f =>
    let env := envOf sigs dts k f
    let cls := (exprsOf f).flatMap closuresInExp ++
      (f.check.map (fun c => closuresInStm c.body)).getD []
    (f.name, cls.mapM fun e =>
      closureDecls ab env (fun n => polyKeys.contains (.specFn n))
        (witnessSortsIn k) e)
  -- A function one of whose closures cannot be lifted keeps only its
  -- signature: everything that could mention the closure goes -- its
  -- body, contract, definition and broadcast conclusion -- here, before
  -- anything translates them.
  let closureLost := closureTry.filterMap fun (n, r) =>
    match r with | .error e => some (lose n e) | .ok _ => none
  let closureFailed := closureTry.filterMap fun (n, r) =>
    match r with | .error _ => some n | .ok _ => none
  -- Whether a clip function is used, read before the contracts are dropped:
  -- `fnOnceAxioms` still translates the contract `sigs` holds.
  let anyClip := k.functions.any fun f =>
    (exprsOf f).any usesClipExp ||
      (f.check.map (fun c => usesClipStm c.body)).getD false
  let k := { k.toKrate with functions := k.functions.map fun (f : Function) =>
    if closureFailed.contains f.name then contractless f else f }.index
  let closureRaw : List (List Core.Decl × List Core.Decl × Option String) :=
    (closureTry.filterMap fun (_, r) =>
      match r with | .ok v => some v | .error _ => none).flatten
  let dedup : List Core.Decl → List Core.Decl := fun ds => ds.foldl
    (fun acc d => if acc.any (fun x => x.name == d.name) then acc
                  else acc ++ [d]) []
  let closureDecl : List Core.Decl := dedup (closureRaw.flatMap (·.1))
  let closureAx : List Core.Decl := dedup (closureRaw.flatMap (·.2.1))
  let closureNotes : List String :=
    (closureRaw.filterMap (·.2.2)).eraseDups
  let specFnExt : List Core.Decl ←
    (polyTypes.filterMap fun t =>
      match t.core with
      | .specFn args ret => some (args, ret)
      | .bool | .int _ | .typParam _ | .decorate _ _ | .datatype _ _
      | .slice _ | .mutRef _ | .fnDef _ _ _ | .projection _ _ _
      | .constInt _ | .array _ _ | .ptr _ | .pointeeMetadata _ =>
        none).zipIdx.flatMapM fun ((args, ret), i) => do
        if !polyKeys.contains (.specFn args.length) then return [] else
        let (typed, ext) ← specFnAxiomsAt args ret i
        return typed :: (if extEqArities.contains args.length then [ext] else [])
  -- Traits: a bound predicate each, plus the witness sort and its member
  -- projections for the traits that carry data.
  let undeclTraits : List Core.Decl := undeclaredTraitDecls k
  let traitParts ← k.traits.mapM (traitDecls k)
  let traitAll := (traitParts.map (·.1)).flatten ++
    (traitParts.map (·.2)).flatten
  let assocAll : List Core.Decl := (← k.assocTypeImpls.mapM assocTypeAxioms) ++
    (← k.traitImpls.flatMapM implBoundAxiom) ++
    (← k.traits.flatMapM traitImpliedAxioms)
  -- An impl whose axioms do not translate keeps its witness, which
  -- bounded signatures name, and says nothing about its members.
  let implTry := k.traitImpls.map fun ti => (ti, traitImplDecls ab sigs dts k ti)
  let implAll := implTry.flatMap fun (ti, r) =>
    match r with | .ok (ds, _) => ds | .error _ => [implWitnessDecl ti]
  let implNotes := implTry.flatMap fun (_, r) =>
    match r with | .ok (_, ns) => ns | .error _ => []
  let implLost := implTry.filterMap fun (ti, r) =>
    match r with | .error e => some (lose ti.implPath e) | .ok _ => none
  -- `call_requires`/`call_ensures`, declared only when used, with one
  -- defining axiom per derived `FnOnce` instance that has a meaning.
  let usesCallEns := k.functions.any fun f =>
    !((exprsOf f).flatMap callEnsuresInExp).isEmpty ||
      !((f.check.map (fun c => callEnsuresInStm c.body)).getD []).isEmpty
  let reqEnsDecls : List Core.Decl :=
    if usesCallEns then [callReqEnsDecl false, callReqEnsDecl true] else []
  -- A derived instance whose axiom does not translate leaves
  -- `call_requires`/`call_ensures` unconstrained there.
  let fnOnceTry := if !usesCallEns then [] else
    k.traitImpls.map fun ti => (ti, fnOnceAxioms ab sigs dts k ti)
  let fnOnceAx := fnOnceTry.flatMap fun (_, r) =>
    match r with | .ok (ds, _) => ds | .error _ => []
  let fnOnceNotes := fnOnceTry.flatMap fun (_, r) =>
    match r with | .ok (_, ns) => ns | .error _ => []
  let fnOnceLost := fnOnceTry.filterMap fun (ti, r) =>
    match r with | .error e => some (lose ti.implPath e) | .ok _ => none
  -- Witnesses are referenced by bounded signatures, so they come before
  -- those; defining axioms reference the impl's own methods, so they come
  -- after those -- but still *before* the procedures, which need them: a
  -- trait-method impl inherits the trait's `ensures`, and discharging it
  -- means knowing what the impl's own spec members mean. An axiom
  -- restates a function or a projection and never calls a procedure, so
  -- nothing here needs the other order.
  let (implWitnesses, implAxioms) := implAll.partition fun d =>
    match d with | .func _ _ => true | _ => false
  let coherence ← k.traitImpls.mapM (coherenceAxioms k)
  let implAxioms := coherence.flatMap (·.1) ++ implAxioms
  let unresolved := coherence.flatMap (·.2) ++ implNotes ++ fnOnceNotes
  -- The built-in `Sizedness` bounds have no declaration of their own, so
  -- their predicates are declared here, and only when something mentions
  -- them. Arity is one: they constrain a single type.
  let sizedUsed : List TraitId :=
    ((k.functions.flatMap (·.typBounds) ++ k.traits.flatMap (·.typBounds) ++
        k.traits.flatMap (·.assocTypBounds))
      |>.map (·.trait) |>.filter (!traitHasSpec ·)).eraseDups
  let sizedDecls : List Core.Decl := sizedUsed.map fun t =>
    Core.Decl.func
      { name := cid (traitBoundName t), typeArgs := [], isConstr := false,
        inputs := [(gid .ty 0, verusTypeTy)], output := .bool,
        body := none } ∅
  -- ...and left at that the predicate would be uninterpreted, so *no*
  -- bounded lemma could ever fire: vstd states nearly all of its sequence
  -- lemmas with a `Sized` bound on the element type, and the guard would
  -- never discharge. Sizedness is decidable from the type alone
  -- (`satisfiesSizedness`), so it is asserted at each ground type the
  -- module uses. A type it does *not* hold of -- a slice, for `Sized` --
  -- simply gets no axiom, which leaves its guard unprovable rather than
  -- false.
  -- Over every ground type the module *mentions*, not only those it boxes:
  -- a sizedness axiom needs a `VerusType` value and no `box` pair, and the
  -- bound a lemma is guarded by may well be one an impl covers.
  let groundTys := ((allTypesIn k).eraseDups).filter typGround
  let sizedAxioms : List Core.Decl :=
    (sizedUsed.flatMap fun t =>
      groundTys.filterMap fun ty =>
        if satisfiesSizedness dts t ty then some (t, ty) else none)
    |>.zipIdx.map fun ((t, ty), i) =>
      Core.Decl.ax { name := (Ident.boundAx (traitRef t) i).name,
                     e := traitBound t [ty] } ∅
  -- `Height` and its order, declared only when the module compares two.
  let anyHeight := k.functions.any fun f =>
    !((exprsOf f).flatMap heightTypesInExp).isEmpty ||
      !((f.check.map (fun c => heightTypesInStm c.body)).getD []).isEmpty
  let heightAll : List Core.Decl :=
    ← if anyHeight then heightDecls (polyKeys.contains .int) else pure []
  -- `pow2` and the integer type bounds, declared only when used: `pow2`
  -- carries a `decreases`, and Core turns that into a termination
  -- obligation, which has no business in the report of a program that
  -- never mentions a bound.
  let anyIntBound := k.functions.any fun f =>
    (exprsOf f).any usesIntBoundExp ||
      (f.check.map (fun c => usesIntBoundStm c.body)).getD false
  let intBounds : List Core.Decl :=
    if anyIntBound then intBoundDecls else []
  -- The clip functions, declared only when used.
  let clips : List Core.Decl := if anyClip then clipDecls else []
  -- Ambient bitwise operators (uninterpreted), declared only when used.
  let anyBits := k.functions.any fun f =>
    (exprsOf f).any usesBitsExp ||
      (f.check.map (fun c => usesBitsStm c.body)).getD false
  let bitOpDecls : List Core.Decl :=
    if !anyBits then [] else
    [Prelude.bitAnd, .bitOr, .bitXor, .bitShl, .bitShlSigned, .bitShr].map fun n =>
      Core.Decl.func { name := cid (.prelude n), typeArgs := [],
                       isConstr := false,
                       inputs := [(gid .w, .int), (gid .x, .int),
                                  (gid .y, .int)],
                       output := .int, body := none } ∅
  let extEqDecls : List Core.Decl :=
    (extEqUses.map (·.1)).eraseDups.map fun deep =>
      Core.Decl.func { name := cid (extEqName deep), typeArgs := ["a"],
                       isConstr := false,
                       inputs := [(gid .x, .ftvar "a"), (gid .y, .ftvar "a")],
                       output := .bool, body := none } ∅
  -- `=~=` is *semantically* `==` -- the two differ only in the triggering
  -- they induce (see `BinOpr.extEq`). Left uninterpreted the function says
  -- nothing at all, so an `assert(a == b)` that Verus lowers to `=~=` (which
  -- it does for a datatype with `ext_equal`) could not be proved. One
  -- equivalence per type it is used at supplies the meaning; a Core axiom
  -- has no type binders, so it cannot be stated once for all types.
  let extEqAxioms : List Core.Decl ←
    (extEqUses.filter (fun (_, t) => typGround t)).zipIdx.mapM
      fun ((deep, t), i) => do
        let ty := sortOf t
        let x : Core.Expression.Expr := .fvar verusLoc (gid .x) none
        let y : Core.Expression.Expr := .fvar verusLoc (gid .y) none
        return Core.Decl.ax
          { name := (Ident.extEqAx deep i).name,
            e := ← mkQuant1 .all [(.x, ty), (.y, ty)] (extEq deep x y)
                  (bin (.bool .Equiv) (extEq deep x y) (.eq verusLoc x y)) } ∅
  -- `pointee_metadata`, declared only when the module mentions a pointer
  -- or the metadata itself. After the sizedness predicates, since the
  -- "a sized type's metadata is unit" case names one; the unit datatype is
  -- whatever the log called `tuple%0`.
  let unitPath : Option String :=
    if sizedUsed.contains .sized then
      (k.datatypes.find? (fun d => isUnitRet (.datatype d.name []))).map (·.name)
    else none
  let ptrAx : List Core.Decl ←
    if !anyPtr then pure [] else pointeeMetadataAxioms unitPath
  -- A `broadcast proof fn`'s conclusion becomes a global axiom. It is
  -- *also* declared as an ordinary procedure, so that it can be called
  -- directly; the reader admits only body-less broadcast lemmas, so its
  -- ensures are free, which costs nothing.
  let bcast := k.functions.filter (fun f => f.broadcastAxiom.isSome)
  let plain := k.functions
  -- A broadcast conclusion that does not translate is not assumed.
  let axTry := bcast.map fun f => (f.name, axiomsOf ab sigs dts k f)
  let axioms := axTry.flatMap fun (_, r) =>
    match r with | .ok ds => ds | .error _ => []
  let axLost := axTry.filterMap fun (n, r) =>
    match r with | .error e => some (lose n e) | .ok _ => none
  -- Definitional axioms for polymorphic spec functions with bodies.
  -- Not a trait's spec member: it is not declared (below), and its
  -- default body defines the projection only at impls that inherit it
  -- (`inheritedDefaultAxioms`), not for every `Self`.
  let polySpec := plain.filter fun f =>
    f.mode == .spec && !f.typParams.isEmpty && f.specBody.isSome &&
      match f.kind with
      | .traitMethodDecl _ => false
      | _ => true
  -- A definition that does not translate leaves the function
  -- uninterpreted.
  let defTry := polySpec.map fun f => (f.name, defAxiomsOf ab sigs dts k f)
  let defAxioms := defTry.flatMap fun (_, r) =>
    match r with | .ok ds => ds | .error _ => []
  let defLost := defTry.filterMap fun (n, r) =>
    match r with | .error e => some (lose n e) | .ok _ => none
  -- A *spec* trait member is not declared: its specification is the
  -- projection emitted alongside the trait's bound predicate, and the
  -- expression path rewrites every application of it to that projection.
  -- An *exec* member is declared, as a procedure: that is what an
  -- unresolved call goes through, and its contract is the trait's plus
  -- the projection (`procedureOf`).
  -- An interpreted sequence primitive is likewise not declared: `seqPrim`
  -- replaces every application of it with a Core sequence operation.
  -- The stub Verus synthesizes for an impl that inherits a default body
  -- (`m::default%impl&%3%%%qux`) is not declared either: a call settled on one
  -- goes through the trait's method (the reader drops the resolution),
  -- and what the stub would say is the impl's projection axiom.
  let plain := plain.filter fun f =>
    f.inheritBodyFrom.isNone &&
    match f.kind with
    | .traitMethodDecl _ => f.mode != .spec && !isSeqPrim f.name
    | _ => !isSeqPrim f.name
  let declsAndNotes ← (topoOrder plain).mapM fun f =>
    -- A polymorphic spec function with a body is emitted uninterpreted;
    -- its definition is the one quantified axiom `defAxiomsOf` gives.
    let f := if f.mode == .spec && !f.typParams.isEmpty && f.specBody.isSome
      then { f with specBody := none } else f
    match declOf ab dts isProc sigs k f with
    | .ok d => .ok (d, none)
    | .error e =>
      -- Keep the contract surface, drop the body (a spec function's
      -- definition, an exec/proof function's statements) so that callers
      -- still type-check against the declaration.
      match declOf ab dts isProc sigs k
          { f with specBody := none, check := none } with
      | .ok d => .ok (d, some (lose f.name e))
      | .error _ =>
        -- Then without its postconditions, keeping what callers must
        -- establish.
        match declOf ab dts isProc sigs k
            { f with specBody := none, check := none,
                     decl := { f.decl with enss := [], defaultEnss := [] } } with
        | .ok d => .ok (d, some (lose f.name e))
        | .error _ =>
          -- Still no: it is the *contract* that will not translate, so keep
          -- the signature alone (`contractless`): a caller learns nothing
          -- from the call, and a precondition it would have had to
          -- establish becomes one it cannot.
          match declOf ab dts isProc sigs k (contractless f) with
          | .ok d => .ok (d, some (lose f.name e))
          | .error e' => .error (e'.withContext f.name)
  let decls := declsAndNotes.flatMap (·.1)
  let declLost := declsAndNotes.filterMap (·.2)
  -- Result typing, for every spec function declared above and every
  -- trait spec member's projection.
  -- Only for a function Core leaves uninterpreted: one with a Core body
  -- is defined, which says what its result is, and is emitted to SMT as a
  -- macro, which no pattern can name.
  let defined : List String := decls.filterMap fun d =>
    match d with
    | .func fn _ => if fn.body.isSome then some fn.name.name else none
    | _ => none
  let resultTyping : List Core.Decl :=
    (← (plain.filter fun f => f.mode == .spec &&
        !defined.contains (Ident.item f.name).name).filterMapM (fun f =>
      resultTypingAxiom dts f (.item f.name) f.typBounds)) ++
    (← k.traits.flatMapM fun tr =>
      ((k.declsOfTrait.getD tr.name []).filter (·.mode == .spec)).filterMapM
        fun f => resultTypingAxiom dts f
          (traitMemberName tr.name (lastSegment f.name) true)
          (projBounds tr.name f))
  let (stubF, stubFNotes) ← stubFuncs k declared
  let (stubP, stubPNotes) ← stubProcs k declared
  -- Declaration order matters twice: references resolve in order (funcs
  -- before their users), and axioms enter the assumption context in
  -- order, so they must precede the procedures they serve.

  -- TODO: every axiom precedes every procedure, so each proof assumes
  -- all of them; Verus orders them by the crate-wide call graph, which a
  -- module's log lacks. See *Known limitations* in `docs/VerusFrontend.md`.
  let (funcDecls, procDecls) := decls.partition fun d =>
    match d with
    | .func _ _ => true
    | _ => false
  let lost := closureLost ++ implLost ++ fnOnceLost ++ axLost ++ defLost ++
    declLost
  return { prog := { decls := tyDecls ++ fnDefDecls ++ specFnAll ++ polyAll ++ seqAll ++ ptrDecl ++ assocDecls ++ hasAx ++ specFnExt ++ sizedDecls ++ sizedAxioms ++ ptrAx ++ undeclTraits ++ traitAll ++ assocAll ++ implWitnesses ++ reqEnsDecls ++ heightAll ++ intBounds ++ clips ++ closureDecl ++ bitOpDecls ++ extEqDecls ++ extEqAxioms ++ stubF ++ funcDecls ++ resultTyping ++ closureAx ++ defAxioms ++ axioms ++ implAxioms ++ fnOnceAx ++ stubP ++
              procDecls },
           demoted := lost.filterMap (·.1) ++ closureNotes ++ stubFNotes ++
             stubPNotes,
           skipped := lost.filterMap (·.2),
           unresolved }

/-- `translateKrate`, failing on the first in-scope declaration that does
    not translate instead of skipping it, and returning the program with
    the demoted names. For callers that require a module to translate
    completely. -/
def krate (k : Krate) (ab : Nat)
    (demotable : String → Bool := fun _ => false) :
    Except Err (Core.Program × List String) := do
  let t ← translateKrate k ab demotable
  match t.skipped with
  | (n, e) :: _ => .error (e.withContext n)
  | [] => return (t.prog, t.demoted)

end ToCore

end Strata.Verus.Sst
