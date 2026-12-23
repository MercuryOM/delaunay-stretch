import Guards
namespace DT
noncomputable section
variable {K : Set P} {p q : P} {tag : P → P → Prop} {h : P → ℝ}
-- Geometry-only alternatives. No support tests inside the certificate.
def Rail (K : Set P) (p q : P) :=
  ∃ n, NormalAt K p n ∧ (∃ a ∈ K, Sweep p q n a) ∧ Outer K p q n

def Passed (K : Set P) (tag : P → P → Prop) (h : P → ℝ) (p q : P) :=
  |h q-h p| ≤ dist p q ∨ tag p q ∨ Four K p q ∨ Four K q p ∨
  Rail K p q ∨ Rail K q p ∨ Bracket K p q ∨ Bracket K q p

theorem passed_sound (test : Passed K tag h p q) {s : ℝ} {v : P}
    (supp : Support K p q s v) (gap : dist p q < |h q-h p|) : tag p q := by
  have ne : p ≠ q := by intro e;subst q;simp at gap
  have rev := support_swap supp
  rcases test with ok|done|a|b|⟨n,t,i,o⟩|⟨n,t,i,o⟩|a|b
  · exact (gap.not_ge ok).elim
  · exact done
  · exact (excludes_four supp a).elim
  · exact (excludes_four rev b).elim
  · exact (bracket_stop supp ne (strip_bracket t i o)).elim
  · exact (bracket_stop rev ne.symm (strip_bracket t i o)).elim
  · exact (bracket_stop supp ne a).elim
  · exact (bracket_stop rev ne.symm b).elim

def Tests (D : Set P) (tag : P → P → Prop) (h : P → ℝ)
    (level : ℕ → Set P) (i j : ℕ) (G : Set P) (rail : P → P → Prop) :=
  (∀ p ∈ level i, ∀ q ∈ level j, p ∈ G → q ∈ G → Passed D tag h p q) ∧
  (∀ p ∈ level i, ∀ q ∈ level j, rail p q → Passed D tag h p q) ∧
  (∀ p ∈ level i, ∀ q ∈ level j, (p ∉ G ∨ q ∉ G) → ¬rail p q →
    ∀ s v, Support D p q s v → dist p q < |h q-h p| → tag p q)

theorem tests_check {level : ℕ → Set P} {i j : ℕ} {G : Set P} {rail : P → P → Prop}
    (t : Tests K tag h level i j G rail) : Check K tag h level i j := by
  intro p hp q hq s v supp gap
  by_cases both : p ∈ G ∧ q ∈ G
  · exact passed_sound (t.1 p hp q hq both.1 both.2) supp gap
  by_cases a : rail p q
  · exact passed_sound (t.2.1 p hp q hq a) supp gap
  exact t.2.2 p hp q hq (not_and_or.mp both) a s v supp gap

theorem four_tests {T : ℕ → Mesh} {B : Set P} {e : P} {m k : ℝ}
    (W : Window K B e m k T h) (G : Set P) (rail : P → P → Prop)
    (c00 : Tests W.frontSet W.tag h W.level 0 0 G rail)
    (c01 : Tests W.frontSet W.tag h W.level 0 1 G rail)
    (c11 : Tests W.bodySet W.tag h W.level 1 1 G rail)
    (c12 : Tests W.bodySet W.tag h W.level 1 2 G rail) : W.Adjacent := by
  constructor
  · intro d hd;interval_cases d
    · exact tests_check c00
    · exact tests_check c01
  · intro d hd;interval_cases d
    · exact tests_check c11
    · exact tests_check c12
#print axioms four_tests
#print axioms passed_sound
end
end DT
