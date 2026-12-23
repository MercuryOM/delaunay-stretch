import Bridge22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Mixed22
noncomputable section
variable {U X z w a b t P Q : ℝ} {x : ℝ → ℝ}

open DT.Half22 DT.Int22 DT.Path22

open DT.Lean18J DT.Lean17J.Data
variable {h v q : ℝ}
lemma inside_abs (t : h ∈ Ioo (-(π/2)) (π/2)) : |h| ≤ 1.6 := by
  rw [abs_le];constructor <;>linarith [t.1,t.2,pi_lt_d20]

lemma nominal_error (t : h ∈ Ioo (-(π/2)) (π/2)) (s : v ∈ Icc (-1:ℝ) 1) :
    |P_prof 0 h v - nominal h v| ≤ 0.00000001 := by
  have al : 0 < π/2 := by positivity
  have a : |h/(π/2)| ≤ 1 :=
    abs_le.mpr ⟨(le_div_iff₀ al).mpr (by linarith [t.1]),(div_le_iff₀ al).mpr (by linarith [t.2])⟩
  have b : |h*scaleI| ≤ 1 := by
    rw [abs_mul,abs_of_pos (show 0 < scaleI by norm_num [scaleI,I,J])]
    have g : |h| ≤ π/2 := abs_le.mpr ⟨t.1.le,t.2.le⟩
    apply (mul_le_mul_of_nonneg_right g (by norm_num [scaleI,I,J] : 0 ≤ scaleI)).trans
    norm_num [scaleI,I,J];linarith [pi_lt_d20]
  have c := DT.Lean21O.abs_evalPow3_sub_le (ta:=1) (ta0:=1)
    (by norm_num) (by norm_num) a b (abs_le.mpr s)
  rw [P_prof_eq_evalPow3,zero_div,sub_zero,nominal]
  apply c.trans
  have d : (absDPdtgNum : ℕ) = 101246288226344139598 := by rfl
  have k := inv_pi_div_two_mem_Icc
  have l : |(1/(π/2))-scaleI| ≤ 0.0000000000000001 := by
    unfold invLLo invLHi at k
    norm_num [abs_le,scaleI,I,J]
    constructor <;> linarith [k.1,k.2]
  have w : |h / (π / 2) - h * scaleI| ≤ 1.6 * 0.0000000000000001 := by
    rw [show h/(π/2)-h*scaleI = h*(1/(π/2)-scaleI) by ring,abs_mul]
    exact mul_le_mul (inside_abs t) l (abs_nonneg _) (by norm_num)
  rw [d,sub_self,abs_zero,mul_zero,zero_add]
  norm_num [profDen];linarith

open DT.Lean20J.Iv
lemma h_errors (t : h ∈ Ioo (-(π/2)) (π/2)) :
    |sin h - DT.Lean20J.Iv.sinPS 5 h| ≤ 0.0000001 ∧
    |cos h - DT.Lean20J.Iv.cosPS 5 h| ≤ 0.000001 := by
  have a := abs_sin_sub_sinPS_le 5 h
  have b := abs_cos_sub_cosPS_le 5 h
  have g := inside_abs t
  constructor
  · refine a.trans ?_
    norm_num [Nat.factorial]
    linarith [pow_le_pow_left₀ (abs_nonneg _) g 13]
  · refine b.trans ?_
    norm_num [Nat.factorial]
    linarith [pow_le_pow_left₀ (abs_nonneg _) g 12]

lemma sq_err (t : q ∈ QDom) : |sin q-q| ≤ 0.0000124 := by
  have g : |q| ≤ 0.042 := by
    rw [abs_le];unfold QDom qMax at t; constructor <;>linarith [t.1,t.2]
  have a := abs_sin_sub_sinPS_le 0 q
  norm_num [Nat.factorial,DT.Lean20J.Iv.sinPS] at a
  linarith [pow_le_pow_left₀ (abs_nonneg _) g 3]

lemma c0_bound (t : h ∈ Ioo (-(π/2)) (π/2)) (s : q ∈ QDom) : q*c0 h ≤ 0.068 := by
  have a := (h_errors t).2
  have g : |q| ≤ 0.042 := by
    rw [abs_le];unfold QDom qMax at s;constructor <;>linarith [s.1,s.2]
  have v : |DT.Lean20J.Iv.cosPS 5 h| ≤ 1.000001 := by
    have y := abs_le.mp a
    rw [abs_le];constructor <;>linarith [y.1,y.2,neg_one_le_cos h,cos_le_one h]
  apply (le_abs_self _).trans
  rw [c0,abs_mul,abs_mul]
  have u : |u0| ≤ 1.6 := by norm_num [u0,nU,dU]
  have j := mul_le_mul u v (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1.6)
  exact (mul_le_mul g j (by positivity) (by norm_num)).trans (by norm_num)

set_option maxHeartbeats 1400000 in
lemma common_error (m : UIv.mem U) (t : h ∈ Ioo (-(π/2)) (π/2)) (s : q ∈ QDom) :
    U*(sin h + cos h*sin q) ≤ s0 h + q*c0 h + 0.0000205 := by
  have f : |U-u0| ≤ 0.00000001 := by
    norm_num [UIv,Iv.mem,ULoZ,UHiZ,SR,S] at m
    norm_num [u0,nU,dU,abs_le]
    constructor <;>linarith [m.1,m.2]
  have u : |u0| ≤ 1.6 := by norm_num [u0,nU,dU]
  have w : |sin h+cos h*sin q| ≤ 2 := by
    have b := abs_add_le (sin h) (cos h*sin q)
    rw [abs_mul] at b
    linarith [abs_sin_le_one h,mul_le_mul (abs_cos_le_one h) (abs_sin_le_one q)
      (abs_nonneg (sin q)) (by norm_num : (0:ℝ)≤1)]
  have y : |q| ≤ 0.042 := by
    rw [abs_le];unfold QDom qMax at s; constructor <;>linarith [s.1,s.2]
  obtain ⟨e,g⟩ := h_errors t
  have z1 := mul_le_mul f w (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 0.00000001)
  have z2 := mul_le_mul u e (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1.6)
  have z3 := mul_le_mul y (mul_le_mul u g (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
  have z4 := mul_le_mul (sq_err s)
    (mul_le_mul u (abs_cos_le_one h) (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num)
  rw [← abs_mul] at z1 z2
  rw [← abs_mul,← abs_mul] at z3 z4
  unfold s0 c0
  linarith only [(abs_le.mp z1).2,(abs_le.mp z2).2,(abs_le.mp z3).2,(abs_le.mp z4).2]
#print axioms common_error
end
end DT.Mixed22
