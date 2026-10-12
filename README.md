# StrataRustFrontEnd

Lowers Rust/[Verus](https://github.com/verus-lang/verus) into Strata Core
from which Core's pipeline generates verification conditions and discharges them via SMT
(or possibly perform other analyses).

## Verus dependency

In the long run, we should depend on the Verus brazil package
(ideally once this project has matured and doesn't need so many fixes into Verus mainline).
In the meantime, this package uses checked-in fixtures.

To regenerate the fixtures or test on your own Rust files, you will of course
need Verus installed. The 2026.10.04 release should work:

https://github.com/verus-lang/verus/releases/tag/release%2F0.2026.10.04.426d8b0

If you're using an old Verus, it may not have the `--build-sst` flag. 
You can work around this by removing `--build-sst --no-verify` from the command line.
(This will cause Verus to do its own SMT checking; you'll need to ignore the output.)

## Quick demo

Create a test file (`test.rs`):

```rust
use vstd::prelude::*;
verus!{
  fn main() {
    assert(0 == 0);
  }
}
```

Then:

```bash
verus --log vir-sst --no-verify --build-sst test.rs
lake build
lake exe StrataVerusIngest .verus-log/root-sst.vir
```

or in Brazil:

```bash
verus --log vir-sst --no-verify --build-sst test.rs
brazil-build
brazil-runtime-exec StrataVerusIngest .verus-log/root-sst.vir
```

Verus emits one log per module, and the tool ingests exactly one of them; a
callee from another module gets a contract-free stub. Exit codes follow
Strata's shared scheme:
* 0: proved,
* 1: bad input
* 2: obligations unproved
* 3: a bug in the translator
* 4: outside the supported fragment (see `docs/VerusFrontend.md`).

## More docs

`docs/VerusFrontend.md` is the reference: the architecture, why the cut lands
at SST, the supported fragment, the trust model, and how to emit SST from
single crates and Cargo workspaces. Read it before changing the reader or the
translation.

## Code layout

| Path | What |
|---|---|
| `StrataRustFrontEnd/SExpr.lean`     | S-expression parser for Verus's `sise` logs                                                   |
| `StrataRustFrontEnd/SstAst.lean`    | The ingested fragment of `sst.rs`, plus the `vir::ast` leaf vocabulary every VIR stage shares |
| `StrataRustFrontEnd/SstReader.lean` | Log → `Sst.Krate`                                                                             |
| `StrataRustFrontEnd/SstToCore.lean` | `Sst.Krate` → `Core.Program`                                                                  |
| `StrataRustFrontEnd/Cli.lean`       | The `verusIngest` command: SST → Core → SMT                                                   |
| `StrataVerusIngest.lean`             | Standalone executable wrapping that command                                                   |
| `StrataRustFrontEndTest/`           | Elaboration-time tests, and the checked-in fixtures                                           |
| `StrataRustFrontEndTestExtra/`      | Tests needing SMT solvers                                                                     |

