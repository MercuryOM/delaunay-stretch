import GateGeometry
import Extremum
namespace DT.Ladder
noncomputable section

theorem deletion_safe {xs ys : List Step} (er : Erase xs ys)
    (nn : ∀ s ∈ xs, 0 ≤ s.gate) : price xs ≤ price ys := by
  have h := dominated (erase_run er (exact_run xs (flat 0) nn))
  exact min_le_min (h true) (h false)

def chord (p q : P) (u v : ℝ) : Step :=
  ⟨fun i => if i then u else v,dist p q⟩

-- Coincident crossings force both intermediate rail costs to vanish.
theorem collapse_gate (F : CircleChart) {a b c d : ℝ} {z : P}
    (ab : a ≤ b) (bc : b < c) (cd : c ≤ d) (da : d < a+2*Real.pi)
    (left : Inside (F.atAngle a) z (F.atAngle d))
    (right : Inside (F.atAngle b) z (F.atAngle c))
    (pre suffix : List Step) (u v : ℝ)
    (nn : ∀ s ∈ pre ++ chord (F.atAngle a) (F.atAngle d) u v ::
       chord (F.atAngle b) (F.atAngle c) (F.r*(b-a)) (F.r*(d-c)) :: suffix, 0 ≤ s.gate) :
    price (pre ++ chord (F.atAngle a) (F.atAngle d) u v ::
      chord (F.atAngle b) (F.atAngle c) (F.r*(b-a)) (F.r*(d-c)) :: suffix)
    ≤ price (pre ++ chord (F.atAngle a) (F.atAngle d) u v :: suffix) := by
  obtain ⟨rfl,rfl⟩ := identical_gates F ab bc cd da left right
  have h := deletion_safe (Erase.one pre _ _ suffix) nn
  simpa [merge,chord] using h

-- A gate between equal disks may be removed, retaining both arc sums.
theorem collapse_center {a b c d : P} (up : 0 < a 1) (down : b 1 < 0)
    (tie : c 0 = d 0) (one : dist c a = dist c b) (two : dist d a = dist d b)
    (pre post : List Step) (s : Step) (u v : ℝ)
    (nn : ∀ t ∈ pre ++ chord a b u v :: s :: post, 0 ≤ t.gate) :
    c = d ∧ dist c a = dist d a ∧
    price (pre ++ chord a b u v :: s :: post) ≤
      price (pre ++ merge (chord a b u v) s :: post) := by
  have e := equal_centers up down tie one two
  exact ⟨e,by rw [e],deletion_safe (.one pre _ _ post) nn⟩

-- A coordinate is 0,1,2 for the left endpoint, interior or right endpoint.
abbrev Code := Bool → Fin 3
def strict (x : Code) := ∀ i, x i = 1
def horizontal (x : Code) := (x true = 0 ∧ x false = 2) ∨ (x true = 2 ∧ x false = 0)
def has (x : Code) (j : Fin 3) := ∃ i, x i = j
def ordered (x y : Code) := ∀ i, x i ≤ y i

theorem horizontal_run {x y : Code} (hx : horizontal x) (hy : horizontal y)
    (xy : ordered x y) : x = y := by
  have := xy true
  have := xy false
  funext i; cases i <;> rcases hx with h|h <;> rcases hy with k|k <;> omega

theorem at_start {x y : Code} (xy : ordered x y) (nx : ¬ strict x)
    (sy : strict y) : has x 0 := by
  unfold strict at nx
  push Not at nx
  obtain ⟨i,hi⟩ := nx
  exact ⟨i,by have := sy i;have := xy i;omega⟩

theorem at_end {x y : Code} (xy : ordered x y) (sx : strict x)
    (ny : ¬ strict y) : has y 2 := by
  unfold strict at ny
  push Not at ny
  obtain ⟨i,hi⟩ := ny
  exact ⟨i,by have := sx i;have := xy i;omega⟩

theorem same_left {x y : Code} (xy : ordered x y) (hy : has y 0) :
    ∃ i, x i=0 ∧ y i=0 := by
  obtain ⟨i,h⟩ := hy
  exact ⟨i,by have := xy i;omega,h⟩

theorem same_right {x y : Code} (xy : ordered x y) (hx : has x 2) :
    ∃ i, x i=2 ∧ y i=2 := by
  obtain ⟨i,h⟩ := hx
  exact ⟨i,h,by have := xy i;omega⟩
#print axioms collapse_gate
#print axioms collapse_center
#print axioms horizontal_run
#print axioms at_start
#print axioms at_end
#print axioms same_left
#print axioms same_right
end
end DT.Ladder
