import Fused24
import TrigFit23
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

open DT.Lean20J.Iv
noncomputable section

lemma L0_bounds : 1 < L0 ∧ L0 < 16/10 := by
  unfold L0
  constructor <;> linarith [Real.pi_gt_three,Real.pi_lt_d2]
lemma L0_pos : 0 < L0 := lt_trans (by norm_num) L0_bounds.1
lemma ah_bounds : 1 < ah ∧ ah < 16/10 := by norm_num [ah,PI,R]
lemma ai_bounds : 0 < ai ∧ ai < 1 := by norm_num [ai,INV,R]

set_option maxHeartbeats 4000000
lemma cos_ah : |cos ah| ≤ 1/10^29 := by
  have a := abs_cos_sub_cosPS_le 17 ah
  have v : |cosPS 17 ah| ≤ 1/10^30 := by
    norm_num [cosPS,ah,PI,R,Nat.factorial]
  have m : |ah| ≤ 16/10 := by rw [abs_le];constructor <;>linarith [ah_bounds.1,ah_bounds.2]
  have j : |cos ah - cosPS 17 ah| ≤ 1/10^30 := by
    refine a.trans ?_
    refine (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) m _) (by positivity)).trans ?_
    norm_num [Nat.factorial]
  linarith [abs_add_le (cos ah-cosPS 17 ah) (cosPS 17 ah),
      show |cos ah| ≤ |cos ah - cosPS 17 ah| + |cosPS 17 ah| by
        simpa using abs_add_le (cos ah-cosPS 17 ah) (cosPS 17 ah)]

lemma ah_near : |ah - L0| ≤ 1/10^28 := by
  have small : |ah - L0| ≤ 1 := by
    rw [abs_le];constructor <;> linarith [ah_bounds.1,ah_bounds.2,L0_bounds.1,L0_bounds.2]
  have v : sin |ah-L0| ≤ 1/10^29 := by
    have c : |sin (ah-L0)| ≤ 1/10^29 := by
      rw [L0,sin_sub,cos_pi_div_two,sin_pi_div_two,mul_zero,mul_one,zero_sub,abs_neg];exact cos_ah
    rcases le_total 0 (ah-L0) with h|h
    · rw [abs_of_nonneg h];exact (abs_le.mp c).2
    · rw [abs_of_nonpos h,sin_neg];linarith [(abs_le.mp c).1]
  have l := Lean24C.sub_cube_div_six_le_sin (abs_nonneg (ah-L0))
  linarith [pow_le_of_le_one (abs_nonneg _) small (by decide : (3:ℕ) ≠ 0)]

lemma ai_near : |ai - 1/L0| ≤ 1/10^28 := by
  have f : |ai*ah-1| ≤ 1/10^29 := by norm_num [ah,ai,PI,INV,R]
  have c : |ai*(ah-L0)| ≤ (7/10)*(1/10^28) := by
    rw [abs_mul]; exact mul_le_mul (by norm_num [ai,INV,R]) ah_near (abs_nonneg _) (by norm_num)
  have l := L0_pos
  rw [show ai - 1/L0 = (ai*L0-1)/L0 by field_simp]
  rw [abs_div,abs_of_pos l,div_le_iff₀ l,abs_le]
  constructor <;> linarith [(abs_le.mp f).1,(abs_le.mp f).2,(abs_le.mp c).1,(abs_le.mp c).2,L0_bounds.1]

variable {x : ℝ}
lemma mid_bound (m : |x| ≤ 3/2) :
    |ah*x| ≤ 24/10 ∧ |L0*x| ≤ 24/10 ∧ |L0*x-ah*x| ≤ 2/10^28 := by
  have n : 0 ≤ ah := le_trans (by norm_num) ah_bounds.1.le
  rw [← sub_mul,abs_mul,abs_mul,abs_mul,abs_sub_comm L0 ah,abs_of_nonneg n,abs_of_pos L0_pos]
  exact ⟨(mul_le_mul ah_bounds.2.le m (abs_nonneg _) (by norm_num)).trans (by norm_num),
    (mul_le_mul L0_bounds.2.le m (abs_nonneg _) (by norm_num)).trans (by norm_num),
    (mul_le_mul ah_near m (abs_nonneg _) (by norm_num)).trans (by norm_num)⟩
lemma sa_taylor (m : |x| ≤ 3/2) :
    |sin (L0*x)-sinPS 18 (ah*x)| ≤ 1/10^26 := by
  obtain ⟨a,_,b⟩ := mid_bound m
  refine (abs_sub_le _ (sin (ah*x)) _).trans ?_
  refine (add_le_add ((Safe23.s_lips _ _).trans b) (abs_sin_sub_sinPS_le 18 _)).trans ?_
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) a _) (by positivity))).trans ?_
  norm_num [Nat.factorial]
lemma ca_taylor (m : |x| ≤ 3/2) :
    |cos (L0*x)-cosPS 18 (ah*x)| ≤ 1/10^26 := by
  obtain ⟨a,c,b⟩ := mid_bound m
  have k := (Safe23.c_lips (L0*x) (ah*x)).trans
      (div_le_div_of_nonneg_right (mul_le_mul ((abs_add_le _ _).trans (add_le_add c a)) b
         (abs_nonneg _) (by norm_num)) (by norm_num))
  refine (abs_sub_le _ (cos (ah*x)) _).trans ?_
  refine (add_le_add k (abs_cos_sub_cosPS_le 18 _)).trans ?_
  refine (add_le_add le_rfl (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) a _) (by positivity))).trans ?_
  norm_num [Nat.factorial]
#print axioms sa_taylor
#print axioms ca_taylor
end

end DT.Fast24

