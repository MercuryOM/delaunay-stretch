import Barrier21
import Gap21
open Real Set Filter Topology DT.Lean17J DT.Lean17J.Data DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Lean20E DT.Lean18J DT.Anchored19
namespace DT.Outer21
noncomputable section


variable {U X z : ℝ} {x : ℝ → ℝ}

theorem max_profile (b : Branch U X x) : profile U x 0.502 ≤ 3 := by
  have i : (0.502:ℝ) ∈ ZDom := by norm_num [ZDom]
  obtain ⟨c,s,t⟩ := final_band b (show (0.502:ℝ) ∈ Icc 0 0.502 from ⟨by norm_num,le_rfl⟩)
  obtain ⟨l,r⟩ := limits b
  have d := b.tr.den _ i
  have p : 0 < x 0.502 := by
    rcases (b.tr.range _ i).1.eq_or_lt with e|e
    · rw [odeDen,← e] at d
      linarith
    exact e
  have h : odeDen U 0.502 0.75 < 0 := by unfold odeDen;linarith
  have a := odeK0_mono_of_den_neg (by linarith : 0 < 2 + U*sin 0.502) p
    (valueR b) (by norm_num) d h
  refine a.trans ?_
  have c0 := (cos_le_cosHi8 0.502).trans
    (show cosHi8 0.502 ≤ 0.88 by norm_num [cosHi8,cosLo6])
  have u : U*cos 0.502 ≤ 1.408 := by nlinarith
  have e : (0.66:ℝ) ≤ √(1-(0.75:ℝ)^2) := by
    rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  have j := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.66) e 3
  unfold odeK0
  rw [div_le_iff₀ (by positivity)]
  linarith only [j,u,t]

theorem cap (b : Branch U X x) : CapZ U x := by
  intro z m
  have n : (0.502:ℝ) ∈ ZOutDom := by norm_num [ZOutDom]
  exact (profile_up b m n (by linarith [m.2])).trans (max_profile b)
#print axioms cap
#print axioms gap
end
end DT.Outer21
