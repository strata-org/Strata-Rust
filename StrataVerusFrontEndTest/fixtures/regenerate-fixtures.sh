#!/usr/bin/env bash
# Copyright Strata Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
#
# Regenerate the VIR-SST fixture for the Verus front-end tests from the
# checked-in Rust source, by running Verus itself.

set -euo pipefail
cd "$(dirname "$0")"

if ! command -v verus >/dev/null 2>&1; then
  echo "error: verus not found on PATH; see the header of this script" >&2
  exit 1
fi

outdir=.verus-log-sst
rm -rf "$outdir"
verus --log vir-sst --build-sst --no-verify --log-dir "$outdir" sst-fixtures.rs
if [ ! -f "$outdir/root-sst.vir" ]; then
  echo "error: verus emitted no SST log ($outdir/root-sst.vir missing)" >&2
  exit 1
fi
cp "$outdir/root-sst.vir" sst-fixtures-sst.vir
rm -rf "$outdir"
echo "SST fixture refreshed: sst-fixtures-sst.vir"
