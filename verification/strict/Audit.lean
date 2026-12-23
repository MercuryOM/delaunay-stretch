import DelaunayGraph
import Lean.Replay
import Lean

/- This file never imports Nonattainment.  It reads the freshly compiled object,
   checks the new declarations again in the base environment and traces
   references in types and values.  Run it in the build directory. -/
open Lean
set_option maxHeartbeats 0

run_cmd do
  let base := (← getEnv).toKernelEnv
  let (data, _) ← readModuleData "Nonattainment.olean"
  let mut fresh : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    if c.isUnsafe || c.isPartial then
      throwError "Unsafe or partial declaration {c.name}"
    if let .axiomInfo _ := c then throwError "New axiom {c.name}"
    if (base.find? c.name).isSome || fresh.contains c.name then
      throwError "Pre-existing or duplicate declaration {c.name}"
    fresh := fresh.insert c.name c
  let env ← base.replay fresh
  for c in data.constants do
    unless (env.find? c.name).isSome do throwError "Replay omitted {c.name}"
  logInfo m!"Replayed {fresh.size} fresh declarations over the v4 imports. No new axioms."
  let roots : Array Name := #[`DT.Nonattainment.measured_price_le,
    `DT.Nonattainment.crossed_discount, `DT.Nonattainment.strict_ratio,
    `DT.Nonattainment.supremum_not_attained]
  let price := #[`DT.Ladder.reduce_strict, `DT.Turn.strict_witness,
    `DT.Lean18P.balanced_saturated_upper_bound]
  let discount := #[`DT.Lean17K.full_ordered_tri_chain_of_crossed,
    `DT.Lean18O.startTriDisk, `DT.Lean18O.measured_of_crossChain,
    `DT.Nonattainment.short_chord, `DT.Nonattainment.finish_strict]
  let excluded := #[`DT.Paper.main, `DT.Exact25.upper, `DT.Fast24.upper,
    `DT.Turn.universal_of_local, `DT.Lean18O.measured_chain_of_not_universal]
  for n in price ++ discount ++ excluded do
    unless (env.find? n).isSome do throwError "Unresolved name in audit: {n}"
  for root in roots do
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
    if root != roots[1]! then
      for n in price do
        unless seen.contains n do throwError "{root} misses {n}"
    if root != roots[0]! then
      for n in discount do
        unless seen.contains n do throwError "{root} misses {n}"
    if root != roots[3]! then
      for n in excluded do
        if seen.contains n then throwError "Unexpected dependency of {root} on {n}"
    if root == roots[0]! then
      for n in #[`DT.Mesh, `DT.Route, `DT.Universal, `DT.Short, `DT.Paper.pathDist,
          `DT.Paper.ratios, `DT.Exact25.Shortest] do
        unless (env.find? n).isSome do throwError "Unknown excluded declaration {n}"
        if seen.contains n then throwError "Price proof refers to {n}"
      logInfo "No mesh, route, graph distance or universal stretch bound in the price proof."
    if root == roots[1]! then
      if seen.contains `DT.Article.ZeroMinimum || seen.contains roots[0]! then
        throwError "The geometric discount depends on the parameter or the price bound"
      logInfo "Geometric discount does not depend on the analytic condition or the price bound."
  logInfo "Price, strict discount, and graph dependency checks passed."

