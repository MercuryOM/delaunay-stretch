import Shell
open scoped RealInnerProductSpace
namespace DT
noncomputable section

-- Two equivalent forms evaluated by the two ball checkers.
theorem translated_inc (q p a b : P) :
    inc q p a b = turn q p a * ‖b-q‖^2 - turn q p b * ‖a-q‖^2 +
        turn q a b * ‖p-q‖^2 := by
  simp only [inc,turn,norm2,PiLp.sub_apply]
  ring

theorem dot_inc (q p a b : P) :
    inc q p a b = turn q p a * ⟪b-q,b-p⟫ - turn q p b * ⟪a-q,a-p⟫ := by
  simp only [inc,turn,norm2,dot2,PiLp.sub_apply]
  ring

theorem proper_cut {p q a b : P}
    (x : turn p q a * turn p q b < 0) (y : turn a b p * turn a b q < 0) :
    Cuts p q a b ∨ Cuts p q b a := by
  have eq : turn p q a - turn p q b = turn a b q - turn a b p := by unfold turn;ring
  have neg (x y z : P) : turn y x z = -turn x y z := by unfold turn;ring
  rcases mul_neg_iff.mp x with ⟨u,v⟩|⟨u,v⟩ <;>
    rcases mul_neg_iff.mp y with ⟨w,z⟩|⟨w,z⟩
  · linarith
  · exact .inl ⟨u,v,w,z⟩
  · exact .inr ⟨v,u,by rw [neg];linarith,by rw [neg];linarith⟩
  · linarith

-- A layer-local certificate; the tag records a proper fan-spoke crossing.
def Pocket (D : Set P) (tag : P → P → Prop) (L : ℕ → Set P)
    (e : P) (m k : ℝ) (i : ℕ) :=
  ∀ p ∈ L i, ∀ q ∈ L (i+2), 0.45*(m*k^i) ≤ dist p e →
    dist p e < 8.02*(m*k^i) → dist q e < 0.0171*(m*k^i) →
    Four D q p ∨ tag p q

theorem pocket_check {K D : Set P} {m k : ℝ} {e : P} {L : ℕ → Set P}
    {tag : P → P → Prop} {h : P → ℝ} {i : ℕ}
    (t : Tail K e m k) (enc : Encloses D e (m*k^i))
    (low : ∀ p ∈ L i, 0.45*(m*k^i) ≤ dist p e)
    (high : ∀ q ∈ L (i+2), dist q e < 0.45*(m*k^(i+1)))
    (cert : Pocket D tag L e m k i) : Check D tag h L i (i+2) := by
  intro p hp q hq s v supp _
  have mpos := mul_pos t.mpos (pow_pos (show 0 < k by linarith [t.lo]) i)
  have bound := high q hq
  rw [pow_succ] at bound
  have near : dist q e < 0.0171*(m*k^i) := by
    linarith [mul_lt_mul_of_pos_left t.hi mpos]
  have len := shield supp mpos enc (by linarith)
  have mid : dist p e < 8.02*(m*k^i) := by linarith [dist_triangle p q e]
  exact (cert _ hp _ hq (low _ hp) mid near).resolve_left (excludes_four (support_swap supp))

namespace Window
variable {T : ℕ → Mesh} {K B : Set P} {m k : ℝ} {e : P} {h : P → ℝ}
variable (W : Window K B e m k T h)
def Adjacent :=
  (∀ d : ℕ, d ≤ 1 → Check W.frontSet W.tag h W.level 0 d) ∧
  (∀ d : ℕ, d ≤ 1 → Check W.bodySet W.tag h W.level 1 (1+d))
def LocalWalls :=
  (∀ i, ∀ p ∈ W.level (i+2), dist p e < 0.45*(m*k^(i+1))) ∧
  Encloses W.frontSet e (m*k^0) ∧ Encloses W.bodySet e (m*k^1) ∧
  Pocket W.frontSet W.tag W.level e m k 0 ∧ Pocket W.bodySet W.tag W.level e m k 1

theorem complete (near : W.Adjacent) (walls : W.LocalWalls) : W.Six := by
  obtain ⟨hi,a,b,c,d⟩ := walls
  constructor
  · intro j hj
    by_cases lt : j ≤ 1
    · exact near.1 _ lt
    have eq : j=2 := by omega
    subst j
    exact pocket_check W.tail a (fun x hx => (W.band 0 x hx).1) (hi 0) c
  · intro j hj
    by_cases lt : j ≤ 1
    · exact near.2 _ lt
    have eq : j=2 := by omega
    subst j
    exact pocket_check W.tail b (fun x hx => (W.band 1 x hx).1) (hi 1) d
end Window
#print axioms translated_inc
#print axioms dot_inc
#print axioms proper_cut
#print axioms Window.complete
end
end DT
