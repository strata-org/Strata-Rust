# StrataVerusFrontEnd

Verifies Rust/[Verus](https://github.com/verus-lang/verus) code by ingesting
Verus's **SST** intermediate representation and translating it to
[Strata](../Strata) Core, from where Core's pipeline generates verification
conditions and discharges them via SMT.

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

## More docs

`docs/VerusFrontend.md` is the reference: the architecture, why the cut lands
at SST, the supported fragment, the trust model, and how to emit SST from
single crates and Cargo workspaces. Read it before changing the reader or the
translation.

## Code layout

| Path | What |
|---|---|
| `StrataVerusFrontEnd/SExpr.lean`     | S-expression parser for Verus's `sise` logs                                                   |
| `StrataVerusFrontEnd/SstAst.lean`    | The ingested fragment of `sst.rs`, plus the `vir::ast` leaf vocabulary every VIR stage shares |
| `StrataVerusFrontEnd/SstReader.lean` | Log → `Sst.Krate`                                                                             |
| `StrataVerusFrontEnd/SstToCore.lean` | `Sst.Krate` → `Core.Program`                                                                  |
| `StrataVerusIngest.lean`             | The CLI: SST → Core → SMT                                                                     |
| `StrataVerusFrontEndTest/`           | Elaboration-time tests, and the checked-in fixture                                            |
| `StrataVerusFrontEndTestExtra/`      | Tests needing SMT solvers                                                                     |
