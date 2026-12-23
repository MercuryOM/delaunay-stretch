import DelaunayGraph
import Lean.Replay
import Lean

-- Import neither extension. Replay both sets of new declarations.
open Lean
set_option maxHeartbeats 0

run_cmd do
  let base := (← getEnv).toKernelEnv
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  for file in ["Nonattainment.olean", "DiskChain.olean"] do
    let (data, _) ← readModuleData file
    for c in data.constants do
      if c.isUnsafe || c.isPartial then throwError "Unsafe or partial declaration {c.name}"
      if let .axiomInfo _ := c then throwError "New axiom {c.name}"
      if (base.find? c.name).isSome || fresh.contains c.name then
        throwError "Duplicate declaration {c.name}"
      fresh := fresh.insert c.name c
    logInfo m!"{file}: {data.constants.size} declarations"
  let env ← base.replay fresh
  for (n, _) in fresh do
    unless (env.find? n).isSome do throwError "Replay omitted {n}"
  logInfo m!"Replayed {fresh.size} fresh declarations over the base. No new axioms."
  let roots : Array Name := #[`DT.DiskChain.upper, `DT.DiskChain.above,
    `DT.DiskChain.minimum, `DT.DiskChain.sharpness, `DT.DiskChain.gate_geometry]
  let required := #[#[`DT.Nonattainment.measured_price_le, `DT.DiskChain.minimum],
    #[`DT.Lean18O.measured_chain_of_not_universal, `DT.Ladder.reduce_strict, `DT.DiskChain.of_strict],
    #[`DT.DiskChain.collapse, `DT.DiskChain.path_bound, `DT.Ladder.shortest],
    #[`DT.DiskChain.upper, `DT.DiskChain.above, `DT.Paper.main],
    #[`DT.Lean13A.circle_line_at_most_two, `DT.Lean13A.unique_circle_of_noncollinear]]
  for root in roots, deps in required do
    unless fresh.contains root do throwError "Missing root {root}"
    let mut todo := #[root]
    let mut seen : NameSet := {}
    let mut axioms := #[]
    while !todo.isEmpty do
      let n := todo.back!
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some c := env.find? n | throwError "Unresolved dependency {n}"
      if let .axiomInfo _ := c then axioms := axioms.push n.toString
      for d in c.getUsedConstantsAsSet do
        if !seen.contains d then todo := todo.push d
    axioms := axioms.qsort (· < ·)
    unless axioms == #["Classical.choice","Quot.sound","propext"] do
      throwError "Axiom inventory {axioms}"
    logInfo m!"{root}: {seen.size} reachable constants, axioms {axioms}"

    for n in deps do
      unless seen.contains n do throwError "{root} misses {n}"
    if root == roots[0]! || root == roots[2]! then
      for n in #[`DT.Universal, `DT.Paper.main, `DT.Mesh, `DT.Exact25.upper] do
        if seen.contains n then throwError "Circular dependence in {root} on {n}"
  logInfo "Disk-chain replay and dependency checks passed."
