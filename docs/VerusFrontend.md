# The Verus Front-End: Verifying Rust/Verus Code Through Strata

Strata verifies Rust/Verus code by ingesting Verus's verification IR and
translating it to Strata Core, from where Core's own pipeline generates
verification conditions and discharges them via SMT. Verus emits the IR as
a log, so Strata consumes an artifact Verus itself produces — the same
emit-then-ingest architecture as Strata's GOTO ingestion.

The stage ingested is **SST** (`--log vir-sst`), Verus's statement-oriented
IR. The `StrataVerusIngest` executable drives the whole path.

## Architecture

Verus is an unbounded, modular deductive verifier.
It lowers every function to its own SMT query using a wp computatation,
using contracts for all callees.

The pipeline for lowering to SMT is roughly:

```
Rust HIR ──▶ VIR-AST
         ──▶ VIR-AST with resolution-inference 
         ──▶ VIR-AST post simplify
         ──▶ VIR-SST                      (Strata ingests here)
         ──▶ VIR-SST+poly
         ──▶ AIR
         ──▶ SMT
```

Lowering from Rust HIR to VIR-SST eliminates a number of complex features that
we don't have to handle, including:
 * All of rustc's path resolution, type inference, and trait resolution is complete
 * pattern matching has been elaborated into tests and field accesses
 * mode checking (`spec`/`proof`/`exec`) is complete
 * mutable references have been elaborated into `assign` and `assume` statements
 * arithmetic operations have their preconditions (e.g., lack-of-overflow, no-div-by-zero) into `assert` statements

For everything below VIR-SST, Strata replaces Verus's AIR lowering and SMT encoding
entirely with its own: Core's VC generation, Lambda, and the SMT backend.

(Note that translating AIR instead of SST would be even easier;
in fact, this is probably a good backup in case the SST path doesn't work out
for whatever reason. However, AIR arguably loses _too much_ information,
e.g., loops are flattened out in AIR.)

## SST Overview

SST is an imperative language with effectal statements (`Stms`) and pure
expressions (`Exps`). This distinction maps cleanly to Strata Core's distinction between Lambda and Imperative.

The body of a proof/exec function is an imperative `Stm`; the body of a spec function is an `Exp`.

***Imperative language.*** Every function has a collection of (possibly mutable) local variables. These variables are all scoped to the function. 

The statement language:
 * Has basic control flow: standard if-else and loops with `break` and `continue`.
 * Can assign to variables. The LHS of an `assign` statement can assign
   to a field (e.g., `a.x = 5`) to an element of a sequence (`a[0] = 5`), to the referee of a mutable reference (`*a = 5`) or a combination thereof (`a.x.y[0] = 5`).
 * Can call other non-spec functions
 * Can `assert`, `assume`

**The pure language.** Expression kinds:

 * Literals
 * Variables
 * Call spec functions
 * Basic arithmetic, boolean operators, and other pure built-in arithmetic
 * Can bind additional variables via `let` expressions or quantifiers (`forall`, `choose`) or closures (lambda expressions).

Note that there is **no heap**. By this point, all references, smart pointers, raw pointers, cells, etc. are all lowered into heapless constructs. That is, in a given SST function, all mutable state is local.

## Working with polymorphism and traits

See `PolymorphismAndTraits.md`.

## Extracting SST from Verus

Verus can log four stages with `--log {stage}` (`vir`, `vir-simple`, `vir-poly`,
`vir-sst`). We need to log `vir-sst`.

```
verus --log vir-sst --build-sst --no-verify src/lib.rs
```

This runs Verus's pipeline up through the SST stage, then stops before
verification (since we intend to verify with Core instead).

- `--no-verify` Stops Verus from running the SMT solver on its own
- `--build-sst` Makes sure SST gets built (this would otherwise be skipped
  due to the use of `--no-verify`)
- `--log vir-sst` Logs the SST.

The output goes to the log directory (`--log-dir <dir>`, default
`.verus-log/`) as **one file per verified module**, named
`<module>-sst.vir`; the crate root's module is `root`, so a
single-module crate yields `root-sst.vir`.

`StrataVerusIngest` takes **one** of those files. A callee from another
module is declared in it -- its signature and contract, without its body
-- so a call to it is checked against its contract (see below).

Note: Do **not** pass `--log vir-option=...`: the reader parses the default
(verbose) rendering, which carries source spans (`(@ "…" x)`) and a type
annotation on every expression (`(@@ "…" x typ)`).

Two caveats:

1. **The log directory is deleted and recreated on every verus
   invocation.** Each crate of a multi-crate build therefore needs its own
   `--log-dir`, or later crates clobber earlier logs.
2. **Cross-module and cross-crate callees appear as declarations.** 
   The log for a given module only has bodies for exec/proof functions in that module.
   For all _callee_ functions that lie outside the module (e.g., in vstd, or in another
   module of the same crate), we just get a declaration with a contract but no body,
   but we don't need a body due to the modular, contract-based methodology.
   (If the declaration is missing, something has gone wrong.)
   For spec functions, bodies of external functions _are_ included, since we need them.

## Ingesting into Strata

The front-end is seven files in `StrataRustFrontEnd/`:

- `SExpr.lean` — the S-expression parser;
- `SstAst.lean` — the ingested fragment of `sst.rs`, together with the
  `vir::ast` leaf vocabulary (`Mode`, `IntRange`, `Typ`, `Constant`,
  `Datatype`) that every VIR stage shares;
- `SstReader.lean` — `Sst.Reader.krateLenient : String → Except String
  (Krate × List (String × String))` parses a `<module>-sst.vir` file,
  collecting per-node skips of out-of-fragment constructs rather than
  aborting on the first one (a node whose shape does not match the Verus
  log format, e.g. an unknown top-level node, a renamed struct, or a
  missing `arch_word_bits` node, is an error instead);
- `SstToCore.lean` — `Sst.ToCore.krate : Krate → Nat → … → Except String
  (Core.Program × List String)` translates it to Core;
- `Names.lean` — every name the translation gives Core, and its encoding
  (see *Names* below); `NamesProps.lean` proves the encoding injective;
- `Cli.lean` — `verusIngestCommand`, the `Strata.Cli.Framework` `Command`
  that drives the path. `StrataVerusIngest.lean` is a three-line executable
  that hands it to `runCommand`, so a unified `strata` binary can dispatch
  the same command.

The command:

```
lake exe StrataVerusIngest [--parse-only] [--print-sst] [--only PREFIX] \
  [--solver NAME] path/to/root-sst.vir
```

It ingests the one log, prints the module's datatypes and function
interfaces, and (without `--parse-only`) verifies every function through the
pipeline, reporting each proof obligation. `--emit-core PATH` writes the
translated Core surface text instead of verifying: to `PATH` for a module of
one width, and to `PATH.32` and `PATH.64` for one verified at both, removing
any existing `PATH` (see `usize`/`isize` under *The supported fragment*).
`--emit-boole PATH` writes the same files as a program of the
[Boole](https://github.com/strata-org/Strata-Boole) dialect, whose grammar
includes Core's: the declarations are Core's, under the header
`program Boole;`. `--vc-dir DIR` stores the verification conditions in `DIR`, or, for a module
verified at both widths, in `DIR/32` and `DIR/64`.

`StrataRustFrontEndTest/SstToCoreTest.lean` checks that checked-in real
emissions translate to Core that type-checks, and
`StrataRustFrontEndTestExtra/SstFixtureVerifyTest.lean` checks each one's
annotated verdict end to end. See *Keeping the fixtures in sync*.

## The supported fragment (currently)

- `exec`/`proof` functions with `requires`/`ensures`/`decreases`
- `spec` functions
- Generic functions, types and impls, with type parameters as `VerusType`
values and erased value positions as `Poly` — see *Basic polymorphism* in
`PolymorphismAndTraits.md`
- Traits, trait bounds, supertraits and impls (including generic ones) — see
*Traits* in `PolymorphismAndTraits.md`. Verus merges an
`external_trait_extension` trait into the trait it extends before SST (see
*Extension blanket impls* in `TraitSolving.md`)
- `broadcast proof fn` lemmas without a body in the log (e.g. from `vstd`),
whose conclusions are assumed as axioms; a broadcast lemma with a body is
rejected
- If expressions
- Loops, including `break` and `continue` (labelled or not), and `for`
loops over vstd's iterators. A loop has the obligations Verus gives it for
its `loop_isolation` setting: the invariants at entry, at the end of each
iteration and at each `continue`, and, for an isolated loop (Verus's
default `loop_isolation(true)`), its `ensures` and plain `invariant`s at
each `break`. Every loop is encoded as Verus encodes a
`#[verifier::loop_isolation(false)]` loop, though: each obligation may
assume the facts from before the loop about what the loop does not write,
and the code after the loop the state its exit was taken in, which Verus
hides from an isolated loop's obligations. This does not affect the
semantics of the program, only the strength of the prover.
- Assignments (including assignments to fields)
- Assert/Assume
- Mutable references, as Verus's prophecy pair of current and final value
- Match expressions (these are translated out before SST)
- Arithmetic, bitwise operators, boolean operators, integer truncation
- Slices, and `vstd::seq::Seq`
- Arrays `[T; N]` and const int generics
- Raw pointers `*const T`/`*mut T`
- `call_requires` and `call_ensures`, with function-item (`FnDef`) types
and supertrait witness coercion
- Associated types (`trait Tr { type X; }`) — see *Associated types* in
`PolymorphismAndTraits.md`
- Spec-function values, `spec_fn(A) -> B`: their type, their application
and the closures that build them
- Integer type bounds — `unsigned_max`, `signed_min`, `signed_max`,
`arch_word_bits`
- `decreases_to!` height comparison
- `x as int` at a generic integer type (`I: Integer`)
- `usize`/`isize` at the width the log's `arch_word_bits` node gives
(`ArchWordBits.widths`). A crate with `global size_of usize == 4` (or
`== 8`) is `Exactly(32)` (`Exactly(64)`) and is verified at that width
only. Without one it is `Either32Or64`, which Verus encodes as an unknown
width constrained to 32 or 64; an obligation holds at that unknown width
exactly when it holds at both, so the module is verified once at 32 and
once at 64 bits, and the output repeats each obligation under an
`=== arch: <n>-bit ===` header. A log without the node, from a Verus
without verus-lang/verus#3538, is refused.

Not supported: `async fn`, exec closures, `dyn Trait`, spec closures
nested inside another spec closure, and `open_atomic_invariant`.
(This list is not exhaustive.)
Logs that use any such features will be refused with an ingestion error.

## Known limitations

`StrataRustFrontEnd` does not properly check for well-founded recursion.
The main issue is that it does not order dependencies properly.

**Declaration order is per module, not per crate.** Verus orders a crate's
functions by the strongly connected components of its call graph
(`func_call_graph` in `vir/src/context.rs`), and a function's proof sees the
axioms only of what comes before it: spec-function definitions, broadcast
lemmas and impl axioms. That is what keeps a proof from assuming a fact
whose justification depends on the proof itself. This front end has one
module's log, which lacks the crate-wide graph, so `translateKrate` emits
every axiom before every procedure, and each procedure assumes all of
them. A proof in this module can therefore use a fact Verus would hold
back from it, for instance a definition or lemma that, through another
module, depends on the function being proved. A verdict this matters for
is one reached here alone: Verus, checking the same crate in its own order,
does not assume the fact.

## Trust model and trade-offs

What Strata's verdicts rely on, beyond Strata's own pipeline:

1. **Verus's front half — which at an SST cut is most of Verus.**
   Everything above the ingestion point: rustc, borrow checking (also
   re-run on ghost code), mode checking, resolution inference,
   `ast_simplify`, and `ast_to_sst`. This includes statement-hoisting, pattern-lowering, the `&mut`
   prophecy encoding, and proof obligations from built-in operators.

   This trust is, of course, shared with Verus itself, which has a large number of tests.
2. **Reader fidelity.** The `.vir` log format is Verus's debug rendering
   (`vir/src/printer.rs`), not a stable interface, and the reader is
   written against a pinned revision.
   
   Out-of-fragment constructs must fail loudly, never silently.
   Avoid wildcard patterns.

3. **Translation fidelity.** `SstToCore` is unverified.

Strata's verdicts are with respect to the non-isolated loop encoding
(*Loops* in *The supported fragment*, above): a loop whose proof needs facts
from before it is proved here where Verus, by default, rejects it.

What is *not* trusted: Verus's own SMT encoding — its poly boxing, trigger
selection, fuel mechanism, AIR lowering and prelude axioms are all below
the cut and replaced by Strata's pipeline.

## Keeping the fixtures in sync

Each `StrataRustFrontEndTest/fixtures/<name>.rs` is a minimal Rust file
exercising one feature.
For each test file, the Verus-generated SST logs 
(`<name>.vir`), are checked is as part of an archive, `fixtures/logs.tar.xz`.
`StrataRustFrontEndTest/fixtures/regenerate-fixtures.sh` refreshes the
emissions from the sources (all of them, or the ones named as arguments)
with the `verus` on `PATH`, which must be the build the archive is
generated by (Verus commit 1b51b47a2; see the package README), and
repacks the archive. That build writes paths with namespace markers (`t%` before each
type-namespace segment, as in `vstd::t%seq::t%Seq::len`), which the
translation's built-in names follow.

The archive's `legacy/` holds a log from Verus 0.2026.10.07, whose format
differs from the current one (a single `:ret` where newer releases have
`:outer_ret`/`:inner_ret`), and which has no `arch_word_bits` node. The
reader accepts both return formats, and `SstReaderTest.lean` keeps that
tested, appending the node the legacy log lacks; legacy logs are not
regenerated.

Every source declares the verdict `StrataVerusIngest` must reach on it,
and the number of obligations the run reports, in a header line:

```rust
// expect: proved (3 obligations)        (exit code 0)
// expect: unproved (1 obligations)      (exit code 2)
// expect: tool-error (0 obligations)    (exit code 3)
// expect: unsupported (0 obligations)   (exit code 4)
```

A fixture may also list text the run must print (to stdout or stderr), one
`// expect-output: <text>` line each. A run at both widths prints each
width's results in an `=== arch: <n>-bit ===` section, and an
`expect-output:` line must then match at every width (in each section, or
in the text printed once for both), so a failure a negative fixture expects
is caught if it regresses to one width; text one width's section alone must
print is an `// expect-output (<n>-bit): <text>` line. Give the flags to run with
in a `// run-args: <args>` line, and name the module whose log it is in a
`// log-module: <m>` line (Verus writes one log per module; the default is
the crate root's), and give `regenerate-fixtures.sh` extra flags for Verus
in a `// verus-args: <args>` line (`--crate-name <c>` for a fixture about
the crate's name; `--no-erasure-check` for one whose `global size_of usize`
is not the host's, `arch_32` on a 64-bit host, which rustc's check of that
size rejects). A fixture with a node the reader skips on purpose says
`// ingest: partial`, which exempts it from `SstToCoreTest`'s check that
every fixture ingests completely. A `tool-error` fixture needs it: the
tool error decides the exit code, so only the output shows that the rest
of the module was still verified.

Two tests read the fixtures:

- `StrataRustFrontEndTest/SstToCoreTest.lean` checks that every fixture
  ingests completely and type-checks as Core. It needs no solver, so it
  runs in `lake build`.
- `StrataRustFrontEndTestExtra/SstFixtureVerifyTest.lean` runs the built
  `StrataVerusIngest` on every fixture and checks its exit code against the
  annotation. The `unproved` fixtures are what catch an obligation set that
  quietly got smaller or easier.

To add a case, write `<name>.rs` with its `expect:` line and run
`regenerate-fixtures.sh <name>`; both tests pick it up.
