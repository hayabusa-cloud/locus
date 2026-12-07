import Audit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ledger ← IO.FS.readFile "../formal/claims.md"
  let mut next : Nat := 1
  let mut checked : Nat := 0
  for line in ledger.splitOn "\n" do
    let [_, label, entries, _] := line.splitOn "|" | continue
    let code :: _ := label.trimAscii.toString.splitOn " " | continue
    unless code.startsWith "P" do continue
    let some number := (code.drop 1).toString.toNat? | continue
    unless number == next do
      throwError "Unexpected claim {code} where P{next} was expected"
    next := next + 1
    for entry in entries.splitOn "," do
      let ["", decl, ""] := entry.trimAscii.toString.splitOn "`"
        | throwError "Invalid theorem name in {code}: {entry}"
      let name := `Locus ++ decl.toName
      unless (Audit.declaration? env name).any (·.isTheorem) do
        throwError "{code} cites {name}, which must be a theorem from a Locus module"
      checked := checked + 1
  unless next == 16 do
    throwError "Expected claims P01 through P15"
  logInfo m!"Checked {checked} theorem references in the 15 public claims"
