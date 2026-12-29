import MarkovEquilibrium

/-! Collect dependencies of every theorem in the project's modules, including
private theorems, generated helpers, and the bundled fixed-point proof.
Fail if any theorem uses an axiom beyond the three foundational axioms. This test
does not discharge explicit theorem arguments. See Results.lean for them. -/

open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut mods := 0
  for idx in [:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[idx]!
    if modName.toString.startsWith "MarkovEquilibrium." || modName == `MarkovEquilibrium then
      if modName != `MarkovEquilibrium then mods := mods + 1
      for ci in env.header.moduleData[idx]!.constants do
        match ci with
        | .thmInfo info => names := names.push info.name
        | _ => pure ()
  unless mods = 269 do throwError "Module count differs from the distributed project"
  unless names.size > 0 do throwError "No imported theorems found"
  let action : CollectAxioms.M Unit := do
    for n in names do CollectAxioms.collect n
  let (_, state) := (action.run env).run {}
  logInfo m!"AUDITED_MODULES {mods}"
  logInfo m!"AUDITED_THEOREMS {names.size}"
  logInfo m!"AXIOMS_UNION {state.axioms}"
  unless state.axioms.all (fun n =>
      n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in project theorem dependencies"
