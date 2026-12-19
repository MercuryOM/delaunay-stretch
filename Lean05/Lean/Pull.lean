import Depth
open scoped RealInnerProductSpace
namespace DT
noncomputable section
structure Similar where
  c : P
  k : ℝ
  a : ℝ
  b : ℝ
  pos : 0 < k
  ax : a^2=1
  byy : b^2=1

namespace Similar
def f (g : Similar) (x : P) := g.c + g.k • flip g.a g.b x

theorem scale (g : Similar) (p q : P) : dist (g.f p) (g.f q) = g.k*dist p q := by
  have diff : flip g.a g.b p - flip g.a g.b q = flip g.a g.b (p-q) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [flip,mul_sub]
  rw [dist_eq_norm,dist_eq_norm,f,f,add_sub_add_left_eq_sub,← smul_sub,diff,
    norm_smul,Real.norm_eq_abs,abs_of_pos g.pos,flip_norm g.ax g.byy]

def pulled (g : Similar) (s : ℝ) (v : P) := flip g.a g.b (v-s • g.c)
theorem change (g : Similar) (s : ℝ) (v p : P) :
    val s v (g.f p) - val s v g.c =
      g.k * val (s*g.k) (g.pulled s v) p := by
  rw [shifted,f,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos g.pos,flip_norm g.ax g.byy,real_inner_smul_right,flip_inner]
  unfold val pulled
  ring
end Similar

variable {K A : Set P} {p q v : P} {s : ℝ}

theorem normalize_contact {a : ℝ} {u : P} (ha : 0 ≤ a) (nn : 0 < a+‖u‖)
    (tie : val a u p = val a u q) (h : ∀ z ∈ A, val a u p ≤ val a u z) :
    ∃ b w, Support A p q b w := by
  let t := (a+‖u‖)⁻¹
  have pos : 0 < t := inv_pos.mpr nn
  have same (x : P) : val (t*a) (t • u) x = t*val a u x := by
    rw [val,val,real_inner_smul_left];ring
  refine ⟨t*a,t • u,mul_nonneg pos.le ha,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos,← mul_add]
    exact inv_mul_cancel₀ nn.ne'
  · rw [same,same,tie]
  · intro z hz;rw [same,same];exact mul_le_mul_of_nonneg_left (h z hz) pos.le

theorem pull (g : Similar) (sub : ∀ x ∈ A, g.f x ∈ K)
    (h : Support K (g.f p) (g.f q) s v) : ∃ b w, Support A p q b w := by
  have nn : 0 < s*g.k+‖g.pulled s v‖ := by
    rcases h.1.eq_or_lt with z|pos
    · subst s
      have eq := h.2.1
      unfold Similar.pulled
      rw [flip_norm g.ax g.byy,zero_smul,sub_zero]
      linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos pos g.pos) (norm_nonneg _)
  apply normalize_contact (mul_nonneg h.1 g.pos.le) nn
  · apply mul_left_cancel₀ g.pos.ne'
    rw [← g.change,← g.change,h.2.2.1]
  · intro x hx
    apply le_of_mul_le_mul_left _ g.pos
    rw [← g.change,← g.change]
    linarith [h.2.2.2 _ (sub x hx)]
#print axioms pull
end
end DT
