import Lean

open Lean Meta Elab Tactic in
/-- Inline local definitions before kernel checking. The resulting term
    still has to pass the ordinary Lean kernel. -/
elab "inline_defs " "=>" ts:tacticSeq : tactic => withMainContext do
  let g ← getMainGoal
  let v ← mkFreshExprSyntheticOpaqueMVar (← g.getType)
  let goals ← Tactic.run v.mvarId! (evalTactic ts)
  unless goals.isEmpty do throwError "remaining goals"
  let t ← instantiateMVars v
  let result ← zetaReduce t (zetaDelta := false) (zetaHave := false) (beta := false)
  g.assign result
  replaceMainGoal []
