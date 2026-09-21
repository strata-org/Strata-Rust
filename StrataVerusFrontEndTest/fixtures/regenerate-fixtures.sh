#!/usr/bin/env bash
# Copyright Strata Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
#
# Regenerate the VIR-SST fixture for the Verus front-end tests from the
# checked-in Rust source, by running Verus itself:
#
#   verus --log vir-sst sst-fixtures.rs
#
# `--log vir-sst` dumps Verus's statement-oriented IR, one
# `<module>-sst.vir` per verified module. It is built *while verifying*, so
# there is no `--no-verify` here; Verus's own verdict is printed alongside
# and is independent of Strata's. sst-fixtures.rs is a single-module crate,
# so its module is `root`.
#
# The emission is checked in verbatim as sst-fixtures-sst.vir and read by
# ../SstToCoreTest.lean (which pins the translated Core interface, and runs
# as part of `lake build`) and by
# ../../StrataVerusFrontEndTestExtra/SstFixtureVerifyTest.lean
# (which discharges every obligation and pins the count).
#
# After regenerating, re-run `lake build` and `lake test` and update those
# two pinned expectations.
#
# Obtaining verus:
#   - locally: any Verus release on PATH (https://github.com/verus-lang/verus);
#   - in CI: the AWSMoogStrata version set carries VerusCargoBrazil-1.0 and
#     VerusRustBundleBinaries, so a build-time dependency on those packages
#     puts a runnable `verus` in the build environment.

set -euo pipefail
cd "$(dirname "$0")"

if ! command -v verus >/dev/null 2>&1; then
  echo "error: verus not found on PATH; see the header of this script" >&2
  exit 1
fi

outdir=.verus-log-sst
rm -rf "$outdir"
verus --log vir-sst --log-dir "$outdir" sst-fixtures.rs
if [ ! -f "$outdir/root-sst.vir" ]; then
  echo "error: verus emitted no SST log ($outdir/root-sst.vir missing)" >&2
  exit 1
fi
cp "$outdir/root-sst.vir" sst-fixtures-sst.vir
rm -rf "$outdir"
echo "SST fixture refreshed: sst-fixtures-sst.vir"
