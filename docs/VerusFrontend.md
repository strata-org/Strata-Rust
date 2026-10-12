# The Verus Front-End: Verifying Rust/Verus Code Through Strata

Strata verifies Rust/Verus code by ingesting Verus's verification IR and
translating it to Strata Core, from where Core's own pipeline generates
verification conditions and discharges them via SMT. Verus emits the IR as
a log, so Strata consumes an artifact Verus itself produces — the same
emit-then-ingest architecture as Strata's GOTO ingestion.

The stage ingested is **SST** (`--log vir-sst`), Verus's statement-oriented
IR. The `StrataVerusIngest` executable drives the whole path.

## Architecture

Verus is an unbounded, modular deductive verifier: it verifies one SMT
query per function against callee *contracts* (not by inlining), loops need
invariants, recursion needs `decreases`, and ghost code (specs, proofs) is
erased before compilation. Its lowering pipeline is

```
Rust HIR ──▶ VIR-AST
         ──▶ VIR-AST with resolution-inference 
         ──▶ VIR-AST post simplify
         ──▶ VIR-SST                      (Strata ingests here)
         ──▶ VIR-SST+poly
         ──▶ AIR
         ──▶ SMT
```

(It may make sense to switch to SST+poly depending
on how we ultimately handle polymorphic encodings.)

Everything above the cut is gone before we see it:
 * All of rustc's path resolution, type inference, and trait resolution is complete
 * pattern matching has been elaborated into tests and field accesses
 * mode checking (`spec`/`proof`/`exec`) is complete
 * mutable references have been elaborated into `assign` and `assume` statements
 * arithmetic operations have their preconditions (e.g., lack-of-overflow, no-div-by-zero) into `assert` statements

Below the cut, Strata replaces Verus's AIR lowering and SMT encoding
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

`StrataVerusIngest` takes **one** of those files. A callee declared in a
different module is therefore not in scope, and falls back to a
contract-free stub (see below).

Note: Do **not** pass `--log vir-option=...`: the reader parses the default
(verbose) rendering, which carries source spans (`(@ "…" x)`) and a type
annotation on every expression (`(@@ "…" x typ)`).

Two caveats:

1. **The log directory is deleted and recreated on every verus
   invocation.** Each crate of a multi-crate build therefore needs its own
   `--log-dir`, or later crates clobber earlier logs.
2. **Cross-module and cross-crate references appear as paths, not inlined
   definitions.** A call into `vstd`, a sibling crate, or merely a sibling
   *module* references the callee by path, and the callee's own SST lives in
   that other log. Since only one log is ingested, every such callee gets a
   contract-free stub. That is sound — the stub promises nothing — but a
   caller whose proof depends on the callee's contract will not verify. In
   practice this bounds the tool to functions whose obligations are settled
   within their own module.

## Ingesting into Strata

The front-end is five files in `StrataRustFrontEnd/`:

- `SExpr.lean` — the S-expression parser;
- `SstAst.lean` — the ingested fragment of `sst.rs`, together with the
  `vir::ast` leaf vocabulary (`Mode`, `IntRange`, `Typ`, `Constant`,
  `Datatype`) that every VIR stage shares;
- `SstReader.lean` — `Sst.Reader.krateLenient : String → Except String
  (Krate × List (String × String))` parses a `<module>-sst.vir` file,
  collecting per-node skips of out-of-fragment constructs rather than
  aborting on the first one (a node whose shape does not match the Verus
  log format, e.g. an unknown top-level node or a renamed struct, is an
  error instead);
- `SstToCore.lean` — `Sst.ToCore.krate : Krate → Nat → … → Except String
  (Core.Program × List String)` translates it to Core;
- `Cli.lean` — `verusIngestCommand`, the `Strata.Cli.Framework` `Command`
  that drives the path. `StrataVerusIngest.lean` is a three-line executable
  that hands it to `runCommand`, so a unified `strata` binary can dispatch
  the same command.

The command:

```
lake exe StrataVerusIngest [--parse-only] [--print-sst] [--only PREFIX] \
  [--arch 32|64|both] [--solver NAME] path/to/root-sst.vir
```

It ingests the one log, prints the module's datatypes and function
interfaces, and (without `--parse-only`) verifies every function through the
pipeline, reporting each proof obligation. `--emit-core PATH` writes the
translated Core surface text instead of verifying.

`StrataRustFrontEndTest/SstToCoreTest.lean` pins the translated Core
of checked-in real emissions, and
`StrataRustFrontEndTestExtra/SstFixtureVerifyTest.lean` checks each one's
annotated verdict end to end. See *Keeping the fixtures in sync*.

### Exit codes

These are the shared codes from `Strata.Cli.Framework`, so a caller can
tell "your code is wrong" from "this tool cannot do it yet":

| Code | Meaning | Here |
|---|---|---|
| 0 | success | every obligation proved, or `--parse-only` / `--emit-core` finished |
| 1 | user error | bad flag value, unreadable file, or a file that declares no SST |
| 2 | failures found | verification ran and some obligation was not proved |
| 3 | internal error | a broken invariant in the translation, an SMT encoding failure, or a solver crash |
| 4 | known limitation | a construct outside the ingested fragment |


## The supported fragment (currently)

- `exec`/`proof` functions with `requires`/`ensures`/`decreases`
- `spec` functions
- `broadcast proof fn` lemmas without a body in the log (e.g. from `vstd`),
whose conclusions are assumed as axioms; a broadcast lemma with a body is
rejected
- If expressions
- Loops (without `break` or `continue`)
- Assignments (including assignments to fields)
- Assert/Assume
- Mutable references (these are translated out before SST)
- Match expressions (these are translated out before SST)
- Arithmetic, bitwise operators, boolean operators, integer truncation
- Slices (but most of the slice axioms don't work yet, making them infeasible to use)
- Width-precise `usize`/`isize` verification is available: the range
machinery is parameterized on the architecture width (default 64, the
sound envelope), and `StrataVerusIngest --arch 32|64|both` verifies once
per requested width.
(TODO: The arch size should ideally be communicated through the log rather than a command line argument)

**TODO:**
The next big roadmap item is to determine how to handle polymorphism
and traits; this will unlock almost everything else.

## Trust model and trade-offs

What Strata's verdicts rely on, beyond Strata's own pipeline:

1. **Verus's front half — which at an SST cut is most of Verus.**
   Everything above the ingestion point: rustc, borrow checking (also
   re-run on ghost code), mode checking, resolution inference,
   `ast_simplify`, and `ast_to_sst`. This includes statement-hoisting, pattern-lowering, the `&mut`
   prophecy encoding, and proof obligations from built-in operators.

   This trust is, of course, shared with Verus itself, which has a large number of tests.
2. **Reader fidelity.** The `.vir` format is Verus's debug rendering
   (`vir/src/printer.rs`), not a stable interface, and the reader is
   written against a pinned revision.
   
   Out-of-fragment constructs must fail loudly, never silently.
   Avoid wildcard patterns.

3. **Translation fidelity.** `SstToCore` is unverified.

What is *not* trusted: Verus's own SMT encoding — its poly boxing, trigger
selection, fuel mechanism, AIR lowering and prelude axioms are all below
the cut and replaced by Strata's pipeline.

## Keeping the fixtures in sync

Each `StrataRustFrontEndTest/fixtures/<name>.rs` is a minimal Rust file
exercising one SST shape (its header comment names the shape), and
`<name>.vir` is an unmodified `verus --log vir-sst` emission for it;
`StrataRustFrontEndTest/fixtures/regenerate-fixtures.sh` refreshes the
emissions from the sources (all of them, or the ones named as arguments).

Every source declares the verdict `StrataVerusIngest` must reach on it in a
header line:

```rust
// expect: proved        (exit code 0)
// expect: unproved      (exit code 2)
// expect: unsupported   (exit code 4)
```

Two tests read the fixtures:

- `StrataRustFrontEndTest/SstToCoreTest.lean` checks that every fixture
  ingests completely and type-checks as Core, and pins the translated Core
  of selected fixtures (signatures, contracts, loop invariants, l-value
  write lowering). It needs no solver, so it runs in `lake build`.
- `StrataRustFrontEndTestExtra/SstFixtureVerifyTest.lean` runs the built
  `StrataVerusIngest` on every fixture and checks its exit code against the
  annotation. The `unproved` fixtures are what catch an obligation set that
  quietly got smaller or easier.

To add a case, write `<name>.rs` with its `expect:` line and run
`regenerate-fixtures.sh <name>`; both tests pick it up from the directory.