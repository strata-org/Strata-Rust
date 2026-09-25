/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/
module



/-!
# VIR-SST: Verus's statement-oriented IR (fragment)

A Lean model of the fragment of Verus's **SST** (`source/vir/src/sst.rs`)
that the Strata front-end ingests.

In SST:

- **statements and expressions are separated** (`sst.rs`: "SST expressions
  cannot contain statements"), so the front-end needs no call-hoisting
  prepass, no `if`-guard hoisting, and no block-in-expression handling;
- **many proof obligations are already materialized**: an overflow check
  arrives as a literal `Assert (HasType (Int (U 32)) e)` rather than being
  an implicit precondition of an arithmetic node. (Arithmetic functions are
  all unbounded.)
  However, `Call` nodes must still be elaborated into their contracts.
- **every local is declared** with its type and kind (`local_decls`), so
  declarations need not be recovered from the shape of a body. There is no
  scoping of local variables.
- **the return variable is named** (`post_condition.dest`) and
  postconditions arrive both caller-facing (`decl.enss`) and
  callee-facing (`post_condition.ens_exps`, checked at each `Return`).

We aim to keep the definitions here close to the ones used in Verus itself
(most from `vir/src/sst.rs`, and a few from `vir/src/ast.rs`).
This keeps the SstReader process simple and foolproof.
-/

public section

namespace Strata.Verus

/-! ## The `vir::ast` leaf vocabulary

Spans, modes, integer ranges, types, constants, quantifiers and datatype
declarations are `vir::ast`'s, not SST's: SST is a different statement and
expression language over the *same* types. -/

/-- Verus source span, kept as the rendered string Verus logs. -/
structure VirSpan where
  span : String := ""
  deriving Repr, Inhabited, BEq

/-- `vir::ast::Mode`.
Functions with mode `spec` will lower to pure functions in Core;
functions with mode `proof` or `exec` will lower to procedures in Core.
-/
inductive Mode where
  | spec | proof | exec
  deriving Repr, Inhabited, BEq, DecidableEq

/-- `vir::ast::IntRange`. -/
inductive IntRange where
  /-- Mathematical integers. -/
  | int
  /-- Natural numbers. (>= 0) -/
  | nat
  /-- `u<n>`. -/
  | u (bits : Nat)
  /-- `i<n>`. -/
  | i (bits : Nat)
  /-- Pointer-sized unsigned/signed (width depends on the target `arch`). -/
  | usize
  | isize
  /-- Unicode scalar values. -/
  | char
  deriving Repr, Inhabited, BEq, DecidableEq

mutual

/-- `vir::ast::TypDecoration`: the representation wrappers VIR keeps
    around a type. All of them erase in this fragment, because in VIR a
    decorated type *is* its core type at runtime -- with one exception
    noted below. -/
inductive Decoration where
  /-- `&T` -/
  | ref
  /-- `Box<T, A>`. The allocator `A` rides along here because Verus keeps
      it beside the decoration (`TypDecorationArg`) rather than in the
      decorated type. It stays `Option` because Verus's own AST makes it
      one and its code tolerates its absence (`ast_util::typ_to_diagnostic_str`
      prints `Box<T>` for `None`), so requiring it would reject input Verus
      considers well-formed. -/
  | box (allocator : Option Typ)
  /-- `Rc<T, A>`; see `box` for the allocator. -/
  | rc (allocator : Option Typ)
  /-- `Arc<T, A>`; see `box` for the allocator. -/
  | arc (allocator : Option Typ)
  /-- `Ghost<T>` -/
  | ghost
  /-- `Tracked<T>` -/
  | tracked
  /-- `!`, which Verus represents as `Never<()>`.
      (Verus considers all types to be inhabited when used in _spec mode_,
      including `!`. Thus, `!` is isomorophic to `()` in spec code.)
  -/
  | never
  /-- Applied to `*mut T` to make it `*const T`. -/
  | constPtr
  deriving Repr, Inhabited, BEq

/-- `vir::ast::TypX` (fragment). -/
inductive Typ where
  | bool
  | int (range : IntRange)
  /-- A type parameter by name. -/
  | typParam (name : String)
  /-- `TypX::Decorate`: a decoration around an underlying type. The
      fragment's semantics identify a decorated type with its undecorated
      core, so nothing downstream reads the decoration; it is kept because
      dropping a node the log carries is how a reader stops being able to
      report what it saw. -/
  | decorate (decoration : Decoration) (inner : Typ)
  /-- `TypX::Boxed` (poly boxing). (currently unused; we ingest the SST pre-poly) -/
  | boxed (inner : Typ)
  /-- A datatype reference by path, with type arguments. Tuples arrive
      here too, under Verus's own `tuple%N` name and with a declaration of
      their own, so they need no special handling. `opaque%<path>` is the
      one reserved name the reader still invents, for an `impl Trait` type
      Verus prints no declaration for. -/
  | datatype (path : String) (args : List Typ)
  /-- `TypX::Primitive(Slice, [T])`: a `[T]` slice, which is a mathematical
      sequence of `T`. -/
  | slice (elem : Typ)
  /-- `TypX::MutRef`: a mutable reference, modeled as a prophecy pair
      (current value, final value when the borrow ends). -/
  | mutRef (inner : Typ)
  deriving Repr, Inhabited, BEq

end

/-- Strip decorations and boxing down to the core type. -/
def Typ.core : Typ → Typ
  | .decorate _ t => t.core
  | .boxed t => t.core
  | t => t

/-- `vir::ast::Constant` (fragment). -/
inductive Constant where
  | bool (b : Bool)
  | int (i : Int)
  deriving Repr, Inhabited, BEq

/-- `vir::ast::Quant`. -/
inductive QuantKind where
  | forall' | exists'
  deriving Repr, Inhabited, BEq

/-- A datatype variant: its name and its fields in *declaration* order
    (the order field values take in a constructed value). -/
structure DatatypeVariant where
  name : String
  fields : List (String × Typ)
  deriving Repr, Inhabited

/-- `vir::ast::DatatypeX` (fragment): name, type parameters, variants. -/
structure Datatype where
  span : VirSpan := {}
  name : String
  typParams : List String
  variants : List DatatypeVariant
  deriving Repr, Inhabited

end Strata.Verus

namespace Strata.Verus.Sst

open Strata.Verus

/-- `sst::CallFun`: the callee of a spec-level `ExpX::Call`. -/
inductive CallFun where
  /-- `CallFun::Fun(f, resolved?)` — a static or trait-method call. The
      resolved implementation (for a dynamically resolved trait method)
      is kept when present: it is the one with a declaration. -/
  | fn (path : String)
  /-- `CallFun::Recursive` — the recursive copy of a function's own
      symbol, used inside its own definition.
      TODO: I think we won't use this.
  -/
  | recursive (path : String)
  /-- `CallFun::InternalFun` — closure req/ens, decrease-height checks,
      invariant masks. Named so errors can identify them. -/
  | internal (name : String)
  deriving Repr, Inhabited, BEq

/-- The path a `CallFun` names, for error messages and reachability. -/
def CallFun.path : CallFun → String
  | .fn p | .recursive p => p
  | .internal n => n

/-- `ast::UnaryOp` (fragment). -/
inductive UnOp where
  | not
  /-- `Clip { range, truncate }`. In SST a *non*-truncating clip has
      already had its obligation materialized as a separate `Assert`
      statement, so every surviving clip is a value computation. -/
  | clip (range : IntRange) (truncate : Bool)
  /-- `BitNot(width?)`: flip every bit, then clip to `width` if given. -/
  | bitNot (width : Option Nat)
  /-- `MutRefCurrent`: the value a mutable reference holds now. -/
  | mutRefCurrent
  /-- `MutRefFuture`: the prophesied value when the borrow ends
      (`*final(r)` in specifications). -/
  | mutRefFuture
  /-- `Length(ArrayKind)`: the length of an array or slice. Both kinds are
      the same operation on the sequence a slice lowers to; only the slice
      *type* is in the fragment, so an array is rejected by its type. -/
  | length
  deriving Repr, Inhabited, BEq

/-- `ast::UnaryOpr` (fragment). `Box`/`Unbox` are erased by the reader
    (they are poly-encoding coercions with no semantic content here). -/
inductive UnOpr where
  /-- `HasType(t)`: the type invariant of `t` holds of the argument. For a
      bounded integer type this *is* Verus's overflow obligation. -/
  | hasType (t : Typ)
  /-- `IsVariant { datatype, variant }`. -/
  | isVariant (dt variant : String)
  /-- `Field(FieldOpr)`. -/
  | field (dt variant fld : String)
  /-- `HasResolved(t)`: every mutable reference reachable in the argument
      has resolved (for `&mut T`, prophecy = current). -/
  | hasResolved (t : Typ)
  deriving Repr, Inhabited, BEq

/-- `vir::ast::IntegerTypeBitwidth`: the width a shift operates within.
    `archWordSize` is `usize`/`isize`, whose width an SST log does not
    record -- it comes from `--arch`, so resolving this is the translation's
    job (`BitWidth.bits`). -/
inductive BitWidth where
  | width (bits : Nat)
  | archWordSize
  deriving Repr, Inhabited, BEq

/-- The width in bits, given the architecture word width. -/
def BitWidth.bits (archWordBits : Nat) : BitWidth → Nat
  | .width w => w
  | .archWordSize => archWordBits

/-- `sst::BinaryOp` (fragment), with `ast::ArithOp`/`ast::BitwiseOp`/
    `ast::InequalityOp` flattened in. All arithmetic is the mathematical
    (unclipped) operation; SST wraps it in a `Clip` where Rust truncates
    and in an `Assert (HasType …)` where Rust would panic. -/
inductive BinOp where
  | and | or | xor | implies
  | eq | ne
  | le | lt | ge | gt
  | add | sub | mul | euclideanDiv | euclideanMod
  -- Note: all bit operators (bitAnd, bitOr, bitXor, shl, and shr) are
  -- formally defined in SST semantics as functions int × int → int
  | bitAnd | bitOr | bitXor
  /-- `Shl(width, signExtend)`: shift left *within* `width` bits, dropping
      everything above it, then read the result back as an unbounded
      integer by sign-extending (`signExtend`) or zero-extending.
  -/
  | shl (width : BitWidth) (signExtend : Bool)
  | shr
  | index
  deriving Repr, Inhabited, BEq

/-- `ast::BinaryOpr`, the binary operators that carry a type. Kept separate
    from `BinOp` because `sst::ExpX` keeps them separate, the same way
    `UnOpr` is separate from `UnOp`. -/
inductive BinOpr where
  /-- `ExtEq(deep, t)`: extensional equality at type `t` — Verus's `=~=`,
      or `=~~=` when `deep`. This is semantically identical to `==`, but
      the presence of a `=~=` or `=~~=` may have different triggering behavior. -/
  | extEq (deep : Bool) (t : Typ)
  deriving Repr, Inhabited, BEq

mutual

/-- `sst::Exp` = `SpannedTyped<ExpX>`: every expression carries the span
    and type Verus annotated it with. -/
inductive Exp where
  | mk (span : VirSpan) (typ : Typ) (x : ExpX)
  deriving Repr

/-- `sst::ExpX` (fragment). -/
inductive ExpX where
  | const (c : Constant)
  /-- `Var` — a local, parameter, or binder occurrence. -/
  | var (name : String)
  /-- `VarLoc` — the same variable in l-value position. -/
  | varLoc (name : String)
  /-- `VarAt(x, Pre)` — `x`'s value in the pre-state (`old(x)`). -/
  | varAtPre (name : String)
  /-- `StaticVar` — a `static`/`const` item. -/
  | staticVar (path : String)
  /-- `Loc` — an l-value derived from an expression. The fragment's
      l-values are `VarLoc x` and `MutRefCurrent (VarLoc x)`. -/
  | loc (e : Exp)
  | call (fn : CallFun) (typArgs : List Typ) (args : List Exp)
  /-- `Ctor` — a datatype constructor with named field arguments. -/
  | ctor (dt variant : String) (args : List (String × Exp))
  | unary (op : UnOp) (e : Exp)
  | unaryOpr (op : UnOpr) (e : Exp)
  | binary (op : BinOp) (l r : Exp)
  | binaryOpr (op : BinOpr) (l r : Exp)
  | ite (c t e : Exp)
  /-- `Bind(Let(binders), body)`. -/
  | letBind (binds : List (String × Exp)) (body : Exp)
  /-- `Bind(Quant(q, binders, trigs, _), body)`. Triggers are dropped:
      they are SMT search hints, and Core/Lambda re-derives its own. -/
  | quant (kind : QuantKind) (binders : List (String × Typ)) (body : Exp)
  deriving Repr

end

instance : Inhabited ExpX := ⟨.const (.bool true)⟩
instance : Inhabited Exp := ⟨.mk {} .bool default⟩

/-- The span of an expression. -/
def Exp.span : Exp → VirSpan
  | .mk sp _ _ => sp

/-- The (Verus-annotated) type of an expression. -/
def Exp.typ : Exp → Typ
  | .mk _ t _ => t

/-- `sst::LocalDeclKind`, collapsed to the distinction the translation
    needs: a parameter (already a Core input), the return variable
    (already a Core output), or a body-local that needs a declaration.
    The original kind's name is kept for diagnostics. -/
inductive LocalKind where
  | param (mutable : Bool)
  | ret
  | other (kind : String)
  deriving Repr, Inhabited, BEq

/-- `sst::LocalDeclX`. -/
structure LocalDecl where
  ident : String
  typ : Typ
  kind : LocalKind
  deriving Repr, Inhabited

/-- An assignable location: the `Exp` inside an `sst::Dest`.

    `sst.rs` states exactly which nodes may appear inside a `Loc` — a
    `VarLoc` at the root, with `Field` (a `UnaryOpr`), `DerefMut`
    (rendered `MutRefCurrent` by the current printer) and `Index` (a
    `BinaryOp`) above it in arbitrarily long sequence.
    Verus doesn't have a separate enum; it just re-uses `Exp`, but
    we have a separate inductive type for it in Lean: `Place`.

    An assignment to a `Place` gets lowered to an assignment to the root variable.
-/
inductive Place where
  /-- `x` — the root of every l-value (`VarLoc x`; also a bare `VarLoc x`
      as a call's destination, which SST does not wrap in a `Loc`). -/
  | local (name : String)
  /-- `*p` (`MutRefCurrent`, `sst.rs`'s `DerefMut`). -/
  | deref (base : Place)
  /-- `p.fld`, from a `UnaryOpr::Field`. The datatype and variant travel
      with it, because rebuilding the value after a write needs to know
      which constructor to apply. -/
  | field (dt variant fld : String) (base : Place)
  /-- `p[idx]`, from a `BinaryOp::Index` (see `BinOp.index`). -/
  | index (base : Place) (idx : Exp)
  deriving Repr, Inhabited

/-- The variable an l-value ultimately writes: a write anywhere along a
    path is a write to its root. -/
def Place.root : Place → String
  | .local v => v
  | .deref b | .field _ _ _ b | .index b _ => b.root

/-- `sst::Dest`. `typ` is the type Verus annotated the destination
    expression with — the *referent* type for a `deref` place — which is
    what recovers a call's result type at the call site. -/
structure Dest where
  place : Place
  typ : Typ := .bool
  isInit : Bool := false
  deriving Repr, Inhabited

/-- `sst::LoopInv`. `at_entry`/`at_exit` distinguish `invariant`
    (both true), `invariant_except_break`, and a loop `ensures`. -/
structure LoopInv where
  atEntry : Bool
  atExit : Bool
  inv : Exp
  deriving Repr, Inhabited

mutual

/-- `sst::Stm` = `Spanned<StmX>`. -/
inductive Stm where
  | mk (span : VirSpan) (x : StmX)
  deriving Repr

/-- `sst::StmX` (fragment). -/
inductive StmX where
  /-- `Call` — an exec/proof call: it may have side effects, so unlike
      `ExpX::Call` it is a statement. `dest` binds the result. -/
  | call (fn : String) (typArgs : List Typ) (args : List Exp)
      (dest : Option Dest)
  /-- `Assert(_, msg?, e)`. -/
  | assert (e : Exp)
  /-- `Assume(e)`. -/
  | assume (e : Exp)
  /-- `Assign { lhs, rhs }`. -/
  | assign (lhs : Dest) (rhs : Exp)
  /-- `DeadEnd(s)` — `s` is checked, but its effects do not escape. -/
  | deadEnd (body : Stm)
  /-- `Return { ret_exp?, inside_body }` — assign the return value, check
      the postcondition, and (when `inside_body`) cut the path. -/
  | ret (retExp : Option Exp) (insideBody : Bool)
  /-- `If(cond, thn, els?)`. -/
  | ite (cond : Exp) (thn : Stm) (els : Option Stm)
  /-- `Loop { pre_stms, cond, body, invs, decrease, typ_inv_vars, … }`.
      `cond = none` is a "complex" loop (`break` reachable), which the
      fragment excludes. -/
  | loop (preStms : List Stm) (cond : Option Exp) (body : Stm)
      (invs : List LoopInv) (decrease : List Exp)
      (typInvVars : List (String × Typ))
  /-- `Block(stms)`. -/
  | block (stms : List Stm)
  /-- `Fuel` / `RevealString` / `RevealByteString`: solver-configuration
      statements with no state effect in this encoding. Kept (rather than
      dropped in the reader) so the translation stays a total function of
      the ingested tree. -/
  | noop (what : String)
  deriving Repr

end

instance : Inhabited StmX := ⟨.block []⟩
instance : Inhabited Stm := ⟨.mk {} default⟩

/-- `sst::ParX`. -/
structure Par where
  name : String
  typ : Typ
  mode : Mode
  deriving Repr, Inhabited

/-- `sst::PostConditionSst` (fragment): the return variable and the
    postconditions checked at each `Return`. -/
structure PostCondition where
  dest : Option String := none
  ensExps : List Exp := []
  deriving Repr, Inhabited

/-- `sst::FuncCheckSst` (fragment): the callee-facing verification
    problem — assume `reqs`, run `body`, and check `postCondition` at
    every `Return`. -/
structure FuncCheck where
  reqs : List Exp := []
  postCondition : PostCondition := {}
  body : Stm := .mk {} (.block [])
  localDecls : List LocalDecl := []
  deriving Repr, Inhabited

/-- `sst::FuncDeclSst` (fragment): the caller-facing contract, stated
    over `pars` and the return parameter. -/
structure FuncDecl where
  reqs : List Exp := []
  /-- The *regular* half of `enss : (Exps, Exps)`; the second half is the
      trait-default ensures, which the fragment excludes. -/
  enss : List Exp := []
  deriving Repr, Inhabited

/-- `sst::FunctionSstX` (fragment). -/
structure Function where
  span : VirSpan := {}
  /-- The function's path, joined with `::`. -/
  name : String
  mode : Mode
  typParams : List String := []
  pars : List Par := []
  ret : Par
  decl : FuncDecl := {}
  /-- `axioms.spec_axioms.body_exp`: a spec function's definition. -/
  specBody : Option Exp := none
  /-- `axioms.proof_exec_axioms`: a `broadcast proof fn`'s globally
      assumed conclusion, as `(binders, body)`. -/
  broadcastAxiom : Option (List Par × Exp) := none
  /-- `exec_proof_check`: the body to verify. Absent for
      `external_body` / bodyless functions, whose contract is trusted. -/
  check : Option FuncCheck := none
  deriving Repr, Inhabited

/-- The ingested fragment of an SST module: its datatypes and functions.
    Unlike a VIR crate log there is no `arch_word_bits` node — SST logs
    carry no architecture marker, so the word width comes from `--arch`
    (defaulting to the sound 64-bit envelope). -/
structure Krate where
  datatypes : List Datatype := []
  functions : List Function := []
  deriving Repr, Inhabited

end Strata.Verus.Sst
