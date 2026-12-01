/-
Copyright (c) 2026 Luca Dall'Olio. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Lake
open Lake DSL

package «ImperativeOptimization» where
  -- the Lean sources are in `formalization/`; the package is at the root of the repository
  -- (Reservoir indexes repositories with a root `lake-manifest.json`)
  srcDir := "formalization"
  -- the files are not modules of the module system; mathlib is (no warning on its imports)
  allowNonModules := true

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «ImperativeOptimization» where

/-- The certificate checker (`lake exe crosscheck-check FILE.json`). -/
lean_exe «crosscheck-check» where
  root := `CheckerMain

/-- Test, not part of the checker: its JSON reader (`JsonCore`) against `Lean.Json.parse`
    (`python3 formalization/test/json_differential.py`). -/
lean_exe «json-differential» where
  root := `test.JsonDifferential
