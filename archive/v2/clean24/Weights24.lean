import Box24
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

def major : L → ℤ
  | [] => 0
  | c::l => |c| * 2^(l.length+1) + 5*major l
def fitPoly (l : L) := decide (major l ≤ 10^12*(Q:ℤ)*2^l.length)
def Formula.ok (q : Formula) :=
  fitPoly q.d₀ && fitPoly q.d₁ && fitPoly q.f₀ && fitPoly q.f₁ &&
  fitPoly q.n₀ && fitPoly q.n₁

variable {w : ℝ}
lemma major_bound (l : L) (m : |w| ≤ 5/2) :
    |e w l| * 2^l.length ≤ (major l:ℝ) := by
  induction l with
  | nil => simp [major,e,ev]
  | cons c l ih =>
    have e1 : e w (c::l) = c + w * e w l := rfl
    rw [e1,List.length_cons,pow_succ,major]
    push_cast
    rw [pow_succ (2:ℝ) l.length]
    have h := abs_add_le (c:ℝ) (w*e w l)
    rw [abs_mul] at h
    have h' := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right m (abs_nonneg _)))
    have h'' := mul_le_mul_of_nonneg_right h' (by positivity : (0:ℝ) ≤ 2^l.length)
    linarith only [h'',ih]
lemma poly_le {l : L} (f : fitPoly l = true) (m : |w| ≤ 5/2) : |phi l w| ≤ quota := by
  have k : (major l:ℝ) ≤ 10^12*(Q:ℝ)*2^l.length := by
    exact_mod_cast (of_decide_eq_true f : major l ≤ 10^12*(Q:ℤ)*2^l.length)
  have v := le_of_mul_le_mul_right ((major_bound l m).trans k) (by positivity)
  unfold phi quota
  rw [abs_div,abs_of_pos (by norm_num [Q] : (0:ℝ) < (Q:ℝ)),div_le_iff₀ (by norm_num [Q] : (0:ℝ) < (Q:ℝ))]
  exact v

theorem weight_bounds {q : Formula} (k : q.ok = true) (m : |w| ≤ 5/2) :
    |phi q.d₀ w| ≤ quota ∧ |phi q.d₁ w| ≤ quota ∧
    |phi q.f₀ w| ≤ quota ∧ |phi q.f₁ w| ≤ quota ∧
    |phi q.n₀ w| ≤ quota ∧ |phi q.n₁ w| ≤ quota := by
  simp only [Formula.ok,Bool.and_eq_true] at k
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := k
  exact ⟨poly_le a m,poly_le b m,poly_le c m,poly_le d m,poly_le e m,poly_le f m⟩
#print axioms weight_bounds

end DT.Fast24

