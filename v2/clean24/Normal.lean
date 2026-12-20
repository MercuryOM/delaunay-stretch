import Combined
import Mirror
open scoped RealInnerProductSpace
namespace DT
noncomputable section
variable {K : Set P} {p q n v : P} {s : ℝ}

def NormalAt (K : Set P) (p n : P) :=
  n ≠ 0 ∧ ∃ t, Tangent K p t ∧ t 0 = -n 1 ∧ t 1 = n 0

theorem normal_form (h : Support K p q s v) (reg : NormalAt K p n) :
    ∃ b : ℝ, (s ≠ 0 ∨ b ≠ 0) ∧
      ∀ z : P, val s v z - val s v p = s * ‖z-p‖^2 - b * ⟪n,z-p⟫ := by
  obtain ⟨nz,t,tan,x,y⟩ := reg
  have a := support_tangent h tan
  rw [dot2,dot2,x,y] at a
  have aux : ∃ b : ℝ, 2*(v 0-s*p 0)=b*n 0 ∧ 2*(v 1-s*p 1)=b*n 1 := by
    by_cases e : n 0 = 0
    · have f : n 1 ≠ 0 := by
        intro z;apply nz;apply PiLp.ext;intro i;fin_cases i <;> simp [e,z]
      refine ⟨2*(v 1-s*p 1)/n 1,?_,(div_mul_cancel₀ _ f).symm⟩
      rw [e,mul_zero]
      rw [e] at a
      exact (mul_eq_zero.mp (show 2*(v 0-s*p 0)*n 1=0 by linarith)).resolve_right f
    · refine ⟨2*(v 0-s*p 0)/n 0,(div_mul_cancel₀ _ e).symm,?_⟩
      rw [div_mul_eq_mul_div,eq_div_iff e];linarith
  obtain ⟨b,l,r⟩ := aux
  refine ⟨b,?_,?_⟩
  · by_contra! bad
    obtain ⟨rfl,rfl⟩ := bad
    have z : v = 0 := by
      apply PiLp.ext;intro i;fin_cases i <;> simp <;> linarith
    have := h.2.1
    simp [z] at this
  · intro z
    simp only [val,dot2,norm2,PiLp.sub_apply]
    linarith only [congrArg (fun w => w*(z 0-p 0)) l,congrArg (fun w => w*(z 1-p 1)) r]

def Bracket (K : Set P) (p q : P) :=
  ∃ n, NormalAt K p n ∧
    (⟪n,q-p⟫ < 0 ∨ ∃ a ∈ K, ⟪n,q-p⟫ * ‖a-p‖^2 < ⟪n,a-p⟫ * ‖q-p‖^2) ∧
    (0 < ⟪n,q-p⟫ ∨ ∃ a ∈ K, ⟪n,a-p⟫ * ‖q-p‖^2 < ⟪n,q-p⟫ * ‖a-p‖^2)

theorem bracket_stop (h : Support K p q s v) (ne : p ≠ q) (test : Bracket K p q) : False := by
  obtain ⟨n,t,U,L⟩ := test
  obtain ⟨b,nz,eq⟩ := normal_form h t
  have tie := eq q
  rw [h.2.2.1,sub_self] at tie
  have d := pow_pos (norm_sub_pos_iff.mpr ne.symm) 2
  have main (a : P) (ha : a ∈ K) :
      b * (⟪n,q-p⟫ * ‖a-p‖^2 - ⟪n,a-p⟫ * ‖q-p‖^2) ≥ 0 := by
    have w := sub_nonneg.mpr (h.2.2.2 a ha)
    rw [eq] at w
    linarith only [mul_nonneg w d.le,congrArg (fun x => x * ‖a-p‖^2) tie]
  have nn := mul_nonneg h.1 d.le
  rcases lt_trichotomy b 0 with neg|zero|pos
  · rcases L with l|⟨a,ha,l⟩
    · linarith [mul_neg_of_neg_of_pos neg l]
    · exact (not_lt_of_ge (main a ha)) (mul_neg_of_neg_of_pos neg (sub_pos.mpr l))
  · have sn := nz.resolve_right (not_not.mpr zero)
    rw [zero,zero_mul,sub_zero] at tie
    exact (mul_pos (lt_of_le_of_ne h.1 sn.symm) d).ne tie
  · rcases U with l|⟨a,ha,l⟩
    · linarith [mul_neg_of_pos_of_neg pos l]
    · exact (not_lt_of_ge (main a ha)) (mul_neg_of_pos_of_neg pos (sub_neg.mpr l))
#print axioms bracket_stop
end
end DT
