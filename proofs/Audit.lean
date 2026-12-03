import Locus
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let required : Array Name := #[
    `Locus.numeric_exact, `Locus.int64_distance_exact,
    `Locus.join_incremental, `Locus.membership_reconstructs,
    `Locus.change_prefix_complete, `Locus.Prefix.complete_prefix,
    `Locus.Prefix.Step.history_eq, `Locus.Prefix.Step.output_eq,
    `Locus.Prefix.Step.frontier, `Locus.Prefix.at_end,
    `Locus.terminal_exact, `Locus.cancellation_prefix]
  for name in required do
    unless (env.find? name).any (·.isTheorem) do
      throwError "Missing required theorem: {name}"
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if (env.getModuleIdxFor? name).any (fun idx =>
        (`Locus).isPrefixOf env.header.moduleNames[idx]!) then
      if let .axiomInfo _ := info then
        throwError "Local axiom: {name}"
      if info.isTheorem then
        let axioms ← collectAxioms name
        for axiomName in axioms do
          unless allowed.contains axiomName do
            throwError "Unapproved axiom {axiomName} in {name}"
        logInfo m!"{name}: {axioms}"
        checked := checked + 1
  if checked == 0 then
    throwError "No spatial theorems checked"
  logInfo m!"Checked {checked} spatial theorems"
