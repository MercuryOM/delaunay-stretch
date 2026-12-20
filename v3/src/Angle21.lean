import Overlap21
open Real Set Filter Topology DT.Lean17J DT.Lean17J.Data DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Lean20E DT.Lean18J DT.Anchored19
namespace DT.Outer21
noncomputable section

variable {U X z : ℝ} {x : ℝ → ℝ}
lemma limits (b : Branch U X x) : 1.59 ≤ U ∧ U ≤ 1.6 := by
  have w := is_wide b.a.u
  unfold UWideLo UWideHi at w
  constructor <;> linarith [w.1,w.2]

lemma trig_band {s r c d : ℝ} (h : z ∈ Icc (-s) r)
    (s0 : 0 ≤ s) (r0 : 0 ≤ r) (s1 : s ≤ 1) (r1 : r ≤ 1)
    (ci : c ≤ cosLo10 (max s r)) (lo : sinLo9 s ≤ d) :
    c ≤ cos z ∧ -d ≤ sin z ∧ sin z ≤ sinLo9 r := by
  have a := pi_gt_three
  have l := sin_le_sin_of_le_of_le_pi_div_two (x:=-s) (y:=z)
    (by linarith) (by linarith [h.2]) h.1
  rw [sin_neg] at l
  have q : |z| ≤ max s r := abs_le.mpr
    ⟨(neg_le_neg (le_max_left s r)).trans h.1,h.2.trans (le_max_right _ _)⟩
  have cc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg z)
    (show max s r ≤ π from max_le (by linarith) (by linarith)) q
  rw [cos_abs] at cc
  refine ⟨ci.trans ((cosLo10_le_cos _).trans cc),by linarith [sin_le_sinLo9_of_nonneg s0],
    (sin_le_sin_of_le_of_le_pi_div_two (by linarith [h.1]) (by linarith) h.2).trans
      (sin_le_sinLo9_of_nonneg r0)⟩

lemma main_band (b : Branch U X x) (m : z ∈ ZOutDom) :
    1.14 ≤ U*cos z ∧ -1.11 ≤ U*sin z := by
  have h : z ∈ Icc (-0.762:ℝ) 0.502 := by norm_num [ZOutDom] at m ⊢;exact m
  obtain ⟨c,d,_⟩ := trig_band (c:=0.72) (d:=0.691) h (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [cosLo10,cosHi8,cosLo6,max_def])
    (by norm_num [sinLo9,sinHi7])
  obtain ⟨l,r⟩ := limits b
  constructor <;> nlinarith

lemma profile_up (b : Branch U X x) : MonotoneOn (profile U x) ZOutDom := by
  have i {z : ℝ} (m : z ∈ ZOutDom) : z ∈ interior ZDom := by
    rw [ZDom,interior_Icc]; exact ⟨by linarith [m.1],by linarith [m.2]⟩
  have d (z : ℝ) (m : z ∈ ZOutDom) := (b.tr.jet (i m)).1
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun z m => (d z m).continuousAt.continuousWithinAt
  · exact fun z m => (d z (interior_subset m)).differentiableAt.differentiableWithinAt
  intro z h
  have m : z ∈ ZOutDom := interior_subset h
  rw [(d z m).deriv]
  unfold D1 prop3OdeD0
  apply div_nonneg _ (by positivity)
  obtain ⟨a,c⟩ := b.tr.range _ (interior_subset (i m))
  obtain ⟨l,r⟩ := main_band b m
  have sr := mul_le_mul_of_nonneg_right r (mul_nonneg a (show 0 ≤ 1-(x z)^2 by nlinarith))
  have p := mul_nonneg (sq_nonneg (x z - 0.8)) (show 0 ≤ x z + 1.6 by linarith)
  linarith

lemma small_band (b : Branch U X x) (m : z ∈ Icc (-0.283:ℝ) 0) :
    1.4 ≤ U*cos z ∧ -0.5 ≤ U*sin z ∧ U*sin z ≤ 0 := by
  obtain ⟨c,d,e⟩ := trig_band (s:=0.283) (c:=0.95) (d:=0.3) m (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [cosLo10,cosHi8,cosLo6,max_def])
    (by norm_num [sinLo9,sinHi7])
  norm_num [sinLo9,sinHi7] at e
  obtain ⟨l,r⟩ := limits b
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩

lemma final_band (b : Branch U X x) (m : z ∈ Icc (0:ℝ) 0.502) :
    1.38 ≤ U*cos z ∧ 0 ≤ U*sin z ∧ U*sin z ≤ 0.8 := by
  have t : z ∈ Icc (-(0:ℝ)) 0.502 := by simpa using m
  obtain ⟨c,d,e⟩ := trig_band (c:=0.87) (d:=0) t (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num [cosLo10,cosHi8,cosLo6,max_def])
    (by norm_num [sinLo9,sinHi7])
  have h := e.trans (show sinLo9 0.502 ≤ 0.49 by norm_num [sinLo9,sinHi7])
  obtain ⟨l,r⟩ := limits b
  exact ⟨by nlinarith,by nlinarith,by nlinarith⟩
#print axioms profile_up
end
end DT.Outer21
