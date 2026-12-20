import Bounds23
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper
open DT.Int22
namespace DT.Safe23
noncomputable section

open DT.Lean20J.Iv
variable {x : ℝ}

lemma s_lips (a b : ℝ) : |sin a-sin b| ≤ |a-b| := by
  rw [sin_sub_sin]
  have v := mul_le_mul (abs_cos_le_one ((a+b)/2))
    (abs_sin_le_abs (x:=(a-b)/2)) (abs_nonneg _) (by norm_num)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at v
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith
lemma c_lips (a b : ℝ) : |cos a-cos b| ≤ |a+b| * |a-b|/2 := by
  rw [cos_sub_cos]
  have v := mul_le_mul (abs_sin_le_abs (x:=(a+b)/2))
    (abs_sin_le_abs (x:=(a-b)/2)) (abs_nonneg _) (abs_nonneg _)
  simp only [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at v
  simp only [abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith

lemma mid_accuracy : 0 < midL ∧ midL < 1.6 ∧ |midL-halfPi| ≤ 0.000000000000000001 := by
  norm_num [midL,halfPi,abs_le]
  constructor <;>linarith [pi_gt_d20,pi_lt_d20]
lemma near_bounds (m : x ∈ Domain) :
    |sz x-sin (halfPi*x)| ≤ 0.000000000001*x ∧
      |cz x-cos (halfPi*x)| ≤ 0.000000000001*x^2 := by
  have hx := m.1
  obtain ⟨l,h,k⟩ := mid_accuracy
  have t : |midL*x| ≤ 1.6*x := by rw [abs_of_nonneg (mul_nonneg l.le hx)];gcongr
  have p : |midL*x-halfPi*x| ≤ 0.000000000000000001*x := by
    rw [← sub_mul,abs_mul,abs_of_nonneg hx]
    exact mul_le_mul_of_nonneg_right k hx
  have q : |midL*x+halfPi*x| ≤ 3.2*x := by
    rw [← add_mul,abs_mul,abs_of_nonneg hx]
    apply mul_le_mul_of_nonneg_right _ hx
    have f := half_bounds
    rw [abs_le];constructor <;>linarith [f.1,f.2]
  have c := (c_lips (midL*x) (halfPi*x)).trans
    (div_le_div_of_nonneg_right (mul_le_mul q p (abs_nonneg _) (by positivity)) (by norm_num))
  have s := (s_lips (midL*x) (halfPi*x)).trans p
  have v1 : |midL*x|^21 ≤ 1.6^21*x := by
    refine (pow_le_pow_left₀ (abs_nonneg _) t 21).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hx m.2 (by decide)) (by norm_num)
  have v2 : |midL*x|^20 ≤ 1.6^20*x^2 := by
    refine (pow_le_pow_left₀ (abs_nonneg _) t 20).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx m.2 (by decide)) (by norm_num)
  have y := abs_sin_sub_sinPS_le 9 (midL*x)
  have z := abs_cos_sub_cosPS_le 9 (midL*x)
  norm_num [Nat.factorial] at y z
  rw [abs_mul] at v1 v2
  constructor
  · rw [abs_le]
    obtain ⟨a,b⟩ := abs_le.mp (si_ok m)
    constructor <;>linarith [a,b,(abs_le.mp s).1,(abs_le.mp s).2,(abs_le.mp y).1,(abs_le.mp y).2]
  · rw [abs_le]
    obtain ⟨a,b⟩ := abs_le.mp (co_ok m)
    constructor <;>linarith [a,b,(abs_le.mp c).1,(abs_le.mp c).2,(abs_le.mp z).1,(abs_le.mp z).2,sq_nonneg x]

lemma s_small (m : x ∈ Domain) : |sin (halfPi*x)| ≤ 1.6*x := by
  have h : |halfPi| ≤ 1.6 := by rw [abs_le];constructor <;>linarith [half_bounds.1,half_bounds.2]
  apply abs_sin_le_abs.trans
  rw [abs_mul,abs_of_nonneg m.1]
  exact mul_le_mul_of_nonneg_right h m.1
lemma c_small (m : x ∈ Domain) : |1-cos (halfPi*x)| ≤ 1.28*x^2 := by
  have e := c_lips 0 (halfPi*x)
  rw [zero_add,zero_sub,abs_neg,cos_zero,← pow_two,sq_abs,mul_pow] at e
  have l := half_bounds
  have h : halfPi^2 ≤ 2.56 := by nlinarith [l.1,l.2]
  linarith only [e,mul_le_mul_of_nonneg_right h (sq_nonneg x)]
set_option maxHeartbeats 1300000 in
lemma fitted (m : x ∈ Domain) : fit x := by
  have l := m.1
  obtain ⟨s,c⟩ := near_bounds m
  have k := s_small m
  have d := c_small m
  have w := mul_le_mul s d (abs_nonneg _) (by positivity)
  have q : |sz x| ≤ 1.61*x := by
    linarith only [abs_sub_abs_le_abs_sub (sz x) (sin (halfPi*x)),s,k,l]
  have f := mul_le_mul q c (abs_nonneg _) (by positivity)
  have z := mul_le_mul s ((abs_add_le (sz x) (sin (halfPi*x))).trans (add_le_add q k))
    (abs_nonneg _) (by positivity)
  rw [← abs_mul] at w f z
  unfold fit tol
  refine ⟨by linarith,by linarith [sq_nonneg x],?_,?_⟩
  · have e := abs_le.mp (w_ok m)
    rw [abs_le]
    constructor <;>linarith only [e.1,e.2,(abs_le.mp w).1,(abs_le.mp w).2,
      (abs_le.mp f).1,(abs_le.mp f).2,pow_nonneg l 3]
  · have e := abs_le.mp (z_ok m)
    rw [abs_le]
    constructor <;>linarith only [e.1,e.2,(abs_le.mp z).1,(abs_le.mp z).2,sq_nonneg x]
#print axioms fitted
end
end DT.Safe23
