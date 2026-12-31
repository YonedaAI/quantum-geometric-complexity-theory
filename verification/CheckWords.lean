import QGCT.Deletion.Records

/-! Compare Python's decoded leaves and proposed cuts to the pinned decoder.
This differential test is separate from the proof of an observed table. -/
open QGCT.Deletion

private def bits (s : String) : IO Word := do
  if !s.toList.all (fun c => c == '0' || c == '1') then
    throw (IO.userError "invalid word")
  return s.toList.map (· == '1')

private def agrees (line : String) : IO Bool := do
  match line.splitOn "|" with
  | ["0", w] =>
    let x ← bits w
    return hasEmpty x || (thin x && !leaf x)
  | ["1", w] =>
    let x ← bits w
    return thin x && leaf x
  | ["2", x, y, z] =>
    let u ← bits x
    return !hasEmpty u && splits u (← bits y) (← bits z)
  | _ => throw (IO.userError "invalid observation")

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a test file")
  let cases ← IO.FS.lines path
  if cases.isEmpty then throw (IO.userError "no test cases")
  for line in cases do
    unless ← agrees line do
      throw (IO.userError s!"proposal rejected by the CSLib decoder on {line}")
  IO.println s!"Lean agreed on {cases.size} leaf checks and proposed literal deletions."
