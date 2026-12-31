import QGCT

/-!
Inventory exported theorem types in the imported project. A type match is a
candidate for comparison and replay. This diagnostic does not search for
combinations of lemmas, certify any theorem or decide either proposition.
-/

open Lean Cslib Cslib.Encoding Cslib.Complexity

private def unequal : Prop := P encBits ≠ NP encBits
private def equal : Prop := P encBits = NP encBits

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut seen : Nat := 0
  let mut matchesFound : Nat := 0
  let mut modules : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`QGCT).isPrefixOf m then
      modules := modules + 1
      for decl in data.constants do
        if decl.isTheorem then
          seen := seen + 1
          for name in [``unequal, ``equal] do
            match Kernel.isDefEq env {} decl.type (mkConst name) with
            | .ok true =>
              logInfo m!"Candidate {decl.name} in {m} has type {decl.type}"
              matchesFound := matchesFound + 1
            | .ok false => pure ()
            | .error _ => throwError "Kernel type comparison failed on {decl.name}"
  if seen = 0 then throwError "No project theorems found"
  logInfo m!"Checked {seen} theorem declarations in {modules} project modules. Found {matchesFound} direct matches for P ≠ NP or P = NP."
