import Wind25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

set_option maxHeartbeats 1800000
set_option linter.constructorNameAsVariable false

def GapCone (q d : P) (σ ρ : ℝ) :=
  0 ≤ ‖q‖^2 - 1 + 2*ρ*(σ-⟪q,d⟫) + ρ^2*(1-σ^2)
def LockCone (q b d : P) (ρ : ℝ) :=
  ∀ z ∈ Icc (0:ℝ) (2.18*ρ),
    (1+1.18*ρ^2) * (cr b d)^2 <
      (2*cr q d*⟪q,b⟫ + cr b q*z)*cr b d

variable {d b q x y o v : P} {K : Set P} {ρ u r t σ s : ℝ}

lemma GapCone.grow (h : GapCone q d σ ρ) (m : ‖q‖ ≤ 1) (a : σ^2 ≤ 1)
    (n : 0 < ρ) (l : ρ ≤ r) : GapCone q d σ r := by
  have w := sub_nonneg.mpr l
  have z := mul_nonneg w (show 0 ≤ 1-‖q‖^2 by nlinarith only [m,norm_nonneg q])
  have t := mul_nonneg (mul_nonneg (mul_nonneg n.le (n.le.trans l)) w) (sub_nonneg.mpr a)
  unfold GapCone at *
  apply nonneg_of_mul_nonneg_right _ n
  linarith only [z,t,mul_nonneg (n.le.trans l) h]
lemma GapCone.metric (h : GapCone q d σ ρ) (m : ‖q‖ ≤ 1) (a : σ^2 ≤ 1)
    (n : 0 < ρ) (hu : 0 < u) (l : ρ*u ≤ t) (k : ‖d‖=1) :
    |u-t*σ| ≤ dist (o+u • q) (o+t • d) := by
  have g := h.grow m a n ((le_div_iff₀ hu).mpr l)
  have ht : 0 < t := (mul_pos n hu).trans_le l
  have z := mul_nonneg (sq_nonneg u) (show 0 ≤ _ from g)
  field_simp at z
  rw [dist_add_left,dist_eq_norm]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs,norm_sub_sq_real,norm_smul,norm_smul,k,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hu,abs_of_pos ht,real_inner_smul_left,real_inner_smul_right]
  linarith only [z]

lemma cross_resolve (w q b d : P) :
    cr b d * ⟪w,q⟫ = cr q d * ⟪w,b⟫ + cr b q * ⟪w,d⟫ := by
  simp only [cr,dot2];ring

lemma orbit (o d v : P) (s t : ℝ) :
    val s v (o+t • d) - val s v o = s*t^2*‖d‖^2 - 2*t*⟪beam o v s,d⟫ := by
  simp only [val,beam,norm_add_sq_real,inner_add_right,inner_sub_left,real_inner_smul_right,
    real_inner_smul_left,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

lemma trap (k : Support K x (o+t • d) s v) (j : o ∈ K)
    (z : o+(1.18*t) • d ∈ K) (w : ‖d‖=1) (ht : 0 < t) :
    s*t ≤ 2*⟪beam o v s,d⟫ ∧ 2*⟪beam o v s,d⟫ ≤ 2.18*s*t := by
  have a := k.2.2.2 _ j
  have c := k.2.2.2 _ z
  rw [k.2.2.1] at a c
  have h := orbit o d v s t
  have i := orbit o d v s (1.18*t)
  rw [w] at h i
  constructor
  · apply le_of_mul_le_mul_left _ ht
    linarith only [h,a]
  · apply le_of_mul_le_mul_left _ ht
    linarith only [h,i,c]

lemma fixed_T {K : Set P} (k : Support K (o+u • q) y s v)
    (g : Wind K (o+u • q) b 0) (f : Wind K (o+u • q) (-b) 0) :
    ⟪beam o v s,b⟫ = s*u*⟪q,b⟫ := by
  have z := g k
  have w := f k
  simp only [beam,inner_neg_right,inner_sub_left,inner_add_left,real_inner_smul_left] at z w ⊢
  linarith only [z,w]

lemma LockCone.ratio (h : LockCone q b d ρ)
    (n : 0 < ρ) (hu : 0 < u) (ht : 0 < t) (m : ‖q‖ ≤ 1) (w : ‖d‖=1)
    (g : Wind K (o+u • q) b 0) (f : Wind K (o+u • q) (-b) 0)
    (j : o ∈ K) (z : o+(1.18*t) • d ∈ K)
    (k : Support K (o+u • q) (o+t • d) s v) : ρ*u ≤ t := by
  by_contra! l
  obtain ⟨c,e⟩ := trap k j z w ht
  have a := fixed_T k g f
  have ds : cr b d ≠ 0 := by
    intro r
    have y := h 0 ⟨le_rfl,by positivity⟩
    rw [r] at y;norm_num at y
  have hs : 0 < s := by
    rcases k.1.eq_or_lt with m|m
    · subst s
      simp only [beam,zero_smul,sub_zero,zero_mul,mul_zero] at a c e
      have r : ⟪v,d⟫ = 0 := by linarith
      have eq := cross_resolve v v b d
      have j : ‖v‖ = 1 := by simpa using k.2.1
      rw [r,a,real_inner_self_eq_norm_sq,j] at eq
      exact (ds (by linarith only [eq])).elim
    exact m
  have dn := mul_pos hs hu
  have u1 : 2*⟪beam o v s,d⟫/(s*u) ∈ Icc (0:ℝ) (2.18*ρ) := by
    refine ⟨div_nonneg ((mul_pos hs ht).le.trans c) dn.le,(div_le_iff₀ dn).mpr ?_⟩
    linarith only [e,mul_lt_mul_of_pos_left l hs]
  have y := h _ u1
  have v₀ : 2 * ⟪beam o v s,q⟫ ≤ s*u*(1+1.18*ρ^2) := by
    have r := orbit o q v s u
    have r' := orbit o d v s t
    rw [k.2.2.1] at r
    rw [w] at r'
    have a' : ‖q‖^2 ≤ 1 := by nlinarith only [m,norm_nonneg q]
    have l' : t^2 < (ρ*u)^2 := by nlinarith only [ht,l]
    apply le_of_mul_le_mul_left _ hu
    linarith only [r,r',mul_le_mul_of_nonneg_left a' (mul_nonneg hs.le (sq_nonneg u)),
      mul_le_mul_of_nonneg_left e ht.le,mul_lt_mul_of_pos_left l' hs]
  have xi := cross_resolve (beam o v s) q b d
  rw [a] at xi
  have j1 := mul_lt_mul_of_pos_left y dn
  have j2 := mul_le_mul_of_nonneg_right v₀ (sq_nonneg (cr b d))
  have eq : s*u*((2*cr q d*⟪q,b⟫ + cr b q*(2*⟪beam o v s,d⟫/(s*u)))*cr b d) =
      2*⟪beam o v s,q⟫*(cr b d)^2 := by
    have div0 := mul_div_cancel₀ (2*⟪beam o v s,d⟫) dn.ne'
    linear_combination -2 * cr b d * xi + cr b d * cr b q * div0
  linarith only [eq,j1,j2]
#print axioms LockCone.ratio
#print axioms GapCone.metric

end DT.Tiles25

