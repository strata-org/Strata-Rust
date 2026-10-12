#!/usr/bin/env bash
# Copyright Strata Contributors
# SPDX-License-Identifier: Apache-2.0 OR MIT
#
# Regenerate the VIR-SST fixtures for the Verus front-end tests from the
# checked-in Rust sources, by running Verus itself: each `<name>.rs` here
# becomes `<name>.vir`. With arguments, only the named fixtures are
# regenerated (`./regenerate-fixtures.sh early_return shl`).

set -euo pipefail
cd "$(dirname "$0")"

if ! command -v verus >/dev/null 2>&1; then
  echo "error: verus not found on PATH; see the package README" >&2
  exit 1
fi

if [ $# -gt 0 ]; then
  names=("$@")
else
  names=()
  for src in *.rs; do names+=("${src%.rs}"); done
fi

outdir=.verus-log-sst
for name in "${names[@]}"; do
  if [ ! -f "$name.rs" ]; then
    echo "error: no fixture source $name.rs" >&2
    exit 1
  fi
  rm -rf "$outdir"
  verus --log vir-sst --build-sst --no-verify --crate-type=lib \
    --log-dir "$outdir" "$name.rs"
  if [ ! -f "$outdir/root-sst.vir" ]; then
    echo "error: verus emitted no SST log for $name.rs" >&2
    exit 1
  fi
  cp "$outdir/root-sst.vir" "$name.vir"
  echo "refreshed $name.vir"
done
rm -rf "$outdir"
