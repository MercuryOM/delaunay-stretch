import Cases
import Lean18Q
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

open DT.Lean18Q

inductive Lead : ℝ → Sites → List Step → Sites → ℝ → Prop
| nil {l r : ℝ} {p : Sites} (lt : l < r) : Lead l p [] p r
| cons {l r : ℝ} {p q z : Sites} {ss : List Step} (d : DiskData p q)
    (lt : l < d.x) (sp : SplitGate q) (inc : atX p < atX q)
    (rest : Lead d.x q ss z r) : Lead l p (d.cost::ss) z r

namespace Lead
variable {p q : Sites} {ss : List Step} {l r : ℝ}
theorem bound (h : Lead l p ss q r) : l < r := by
  induction h with
  | nil lt => exact lt
  | cons _ lt _ _ _ ih => exact lt.trans ih

theorem monotone {s z : Sites} (a : DiskData s p) (b : DiskData q z)
    (h : Lead a.x p ss q b.x) (sp : SplitGate p) : a.leftX < b.leftX := by
  suffices aux : ∀ {x p q ss r}, Lead x p ss q r → SplitGate p →
      ∀ {s z} (a : DiskData s p) (b : DiskData q z), a.x=x → b.x=r → a.leftX < b.leftX from aux h sp a b rfl rfl
  clear h a b sp
  intro x p q ss r h
  induction h with
  | nil lt =>
    intro hp s z a b ax bx
    exact disk_leftX_lt_of_splitGate a b hp (by rw [ax,bx];exact lt)
  | cons d lt sq _ _ ih =>
    intro hp s z a b ax bx
    exact (disk_leftX_lt_of_splitGate a d hp (by rw [ax];exact lt)).trans (ih sq d b rfl bx)

theorem realize (h : Lead l p ss q r) (sp : SplitGate p) (ne : ss ≠ []) :
    ∃ c : OpenChain p ss q, c.CentersStrictAsc l ∧ c.GateCrossStrictAsc ∧ c.lastX < r := by
  induction h with
  | nil => exact (ne rfl).elim
  | cons d lt sq inc rest ih =>
    obtain ⟨hr,ha,hb⟩ := strict_disk_nondeg_of_start d sp
    cases rest with
    | nil x => exact ⟨.single d hr ha hb,lt,inc,x⟩
    | cons =>
      obtain ⟨c,u,v,w⟩ := ih sq (by simp)
      exact ⟨.cons d hr ha hb sq c,⟨lt,u⟩,⟨inc,v⟩,w⟩

theorem choose (h : Lead l p ss q r) (sp : SplitGate p) :
    ∃ mc : Option (OpenChain p ss q),
      (∀ c, mc = some c → c.CentersStrictAsc l ∧ c.GateCrossStrictAsc ∧ c.lastX < r) ∧
      (mc = none → ss = [] ∧ p = q) ∧ (mc.isNone ↔ ss = []) := by
  by_cases e : ss = []
  · subst ss;cases h;exact ⟨none,by simp⟩
  obtain ⟨c,a,b,u⟩ := h.realize sp e
  exact ⟨some c,by simp [e,a,b,u]⟩

theorem gate (h : Lead l p ss q r) (a : Pair) (ga : Gate a (toll p)) :
    Gate (finish ss a) (toll q) := by
  induction h generalizing a with
  | nil => exact ga
  | cons d _ _ _ _ ih => exact ih _ (tight a d.cost dist_nonneg).1
end Lead

end
end DT.Turn

