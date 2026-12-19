import Limit
open Filter Topology Metric
open scoped RealInnerProductSpace
namespace DT
noncomputable section
inductive Mix (K : Set P) : P → ℝ → Prop
| site {p} : p ∈ K → Mix K p (‖p‖^2)
| join {x y a b t} : Mix K x a → Mix K y b → 0 ≤ t → t ≤ 1 →
    Mix K (along x y t) ((1-t)*a+t*b)

variable {K : Set P} {p q z : P} {s w : ℝ} {v : P}
theorem mix_support (h : Support K p q s v) (m : Mix K z w) :
    val s v p ≤ s*w - 2*⟪v,z⟫ := by
  induction m with
  | site hp => exact h.2.2.2 _ hp
  | @join a b u r t _ _ lo hi ih jh =>
    simp only [along,inner_add_right,real_inner_smul_right]
    linarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hi),mul_le_mul_of_nonneg_left jh lo]

-- A strict saving at any chord parameter rules out every finite support disk.
def Saving (K : Set P) (p q : P) : Prop :=
  ∃ t w : ℝ, 0 < t ∧ t < 1 ∧ Mix K (along p q t) w ∧
    w < (1-t)*‖p‖^2+t*‖q‖^2

def Filled (K : Set P) (p q : P) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∃ r : ℝ, 0 < r ∧
    ∀ z ∈ ball (along p q t) r, ∃ w, Mix K z w

theorem no_circle (h : Support K p q s v) (hs : 0 < s) (save : Saving K p q) :
    False := by
  obtain ⟨t,w,_,_,m,lt⟩ := save
  have H := mix_support h m
  have E := h.2.2.1
  simp only [along,inner_add_right,real_inner_smul_right,val] at H E
  linarith [congrArg (fun x : ℝ => t*x) E,mul_lt_mul_of_pos_left lt hs]

theorem no_line (h : Support K p q 0 v) (inside : Filled K p q) : False := by
  obtain ⟨t,_,_,r,pos,fill⟩ := inside
  let m := along p q t
  have norm : ‖v‖ = 1 := by simpa using h.2.1
  have hit : m + (r/2) • v ∈ ball m r := by
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos (half_pos pos),norm]
    linarith
  obtain ⟨w,hw⟩ := fill _ hit
  have H := mix_support h hw
  have E := h.2.2.1
  simp only [m,along,inner_add_right,real_inner_smul_right,val,real_inner_self_eq_norm_sq,norm] at H E
  linarith [congrArg (fun x : ℝ => t*x) E]

theorem blocked (h : Support K p q s v) (save : Saving K p q) (inside : Filled K p q) :
    False := by
  rcases h.1.eq_or_lt with eq|pos
  · subst s; exact no_line h inside
  · exact no_circle h pos save

theorem middle_saving (a : P) (ha : a ∈ K) (mid : Inside p a q) (ne : p ≠ q) :
    Saving K p q := by
  obtain ⟨t,lo,hi,rfl⟩ := param mid
  refine ⟨t,_,lo,hi,Mix.site ha,?_⟩
  have h := variance p q 0 t
  simp only [dist_zero_left] at h
  linarith [mul_pos (mul_pos lo (sub_pos.mpr hi)) (pow_pos (dist_pos.mpr ne) 2)]
#print axioms blocked
#print axioms middle_saving
end
end DT
