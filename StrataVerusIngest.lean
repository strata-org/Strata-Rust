/-
  Copyright Strata Contributors

  SPDX-License-Identifier: Apache-2.0 OR MIT
-/

-- The `verusIngest` command as a standalone executable. The command itself
-- lives in `StrataVerusFrontEnd.Cli` so that a unified `strata` binary can
-- dispatch it too.
import StrataVerusFrontEnd.Cli

def main (args : List String) : IO Unit :=
  runCommand Strata.Verus.Cli.verusIngestCommand args
