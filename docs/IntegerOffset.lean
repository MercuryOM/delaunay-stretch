import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/- Auxiliary arithmetic for the optional finite example.
   This file is separate from the proof of the exact supremum. -/
namespace DelaunayExample
abbrev Point := ℤ × ℤ
def offset (m i : ℤ) (p : Point) : Point := (m * p.1 + i, m * p.2 + i^2)
def turn (a b c : Point) : ℤ :=
  (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
def square (a b : Point) : ℤ := (a.1-b.1)^2+(a.2-b.2)^2
def circle (a b c d : Point) : ℤ :=
  square a d * turn d b c + square b d * turn d c a + square c d * turn d a b

def M : ℤ := 10^40
def atIndex (i : ℤ) (p : Point) : Point := offset M i p
def arc (i : ℤ) : Point := (i,i^2)

variable {i j k l : ℤ} {a b c d : Point}

lemma zero_term (s t : ℤ) : M*s+t ≡ t [ZMOD M] := by
  rw [Int.modEq_iff_dvd]
  exact ⟨-s, by ring⟩

lemma turn_mod (a b c : Point) (i j k : ℤ) :
    turn (atIndex i a) (atIndex j b) (atIndex k c) ≡ turn (arc i) (arc j) (arc k) [ZMOD M] := by
  exact ((((zero_term b.1 j).sub (zero_term a.1 i)).mul
     ((zero_term c.2 (k^2)).sub (zero_term a.2 (i^2)))).sub
    (((zero_term b.2 (j^2)).sub (zero_term a.2 (i^2))).mul
     ((zero_term c.1 k).sub (zero_term a.1 i))))

lemma sq_mod (a b : Point) (i j : ℤ) :
    square (atIndex i a) (atIndex j b) ≡ square (arc i) (arc j) [ZMOD M] :=
  (((zero_term a.1 i).sub (zero_term b.1 j)).pow 2).add
    (((zero_term a.2 (i^2)).sub (zero_term b.2 (j^2))).pow 2)

lemma circle_mod (a b c d : Point) (i j k l : ℤ) :
    circle (atIndex i a) (atIndex j b) (atIndex k c) (atIndex l d) ≡
      circle (arc i) (arc j) (arc k) (arc l) [ZMOD M] :=
  ((((sq_mod a d i l).mul (turn_mod d b c l j k)).add
     ((sq_mod b d j l).mul (turn_mod d c a l k i))).add
     ((sq_mod c d k l).mul (turn_mod d a b l i j)))

lemma nonzero {x y : ℤ} (h : x ≡ y [ZMOD M]) (l : 0 < y) (r : y < M) : x ≠ 0 := by
  intro e
  rw [e,Int.modEq_iff_dvd,sub_zero] at h
  exact r.not_ge (Int.le_of_dvd l h)

theorem three (a b c : Point) (lo : 1 ≤ i) (ij : i < j) (jk : j < k) (hi : k ≤ 104949) :
    turn (atIndex i a) (atIndex j b) (atIndex k c) ≠ 0 := by
  have e : turn (arc i) (arc j) (arc k) = (j-i)*(k-i)*(k-j) := by
    simp only [turn,arc]
    ring
  have h := turn_mod a b c i j k
  rw [e] at h
  have u : 0 < j-i := by omega
  have v : 0 < k-i := by omega
  have w : 0 < k-j := by omega
  refine nonzero h (by positivity) ?_
  calc (j-i)*(k-i)*(k-j) ≤ (104949:ℤ)*104949*104949 := by gcongr <;> omega
       _ < M := by norm_num [M]

set_option maxHeartbeats 1200000 in
theorem four (a b c d : Point) (lo : 1 ≤ i) (ij : i < j) (jk : j < k)
    (kl : k < l) (hi : l ≤ 104949) :
    circle (atIndex i a) (atIndex j b) (atIndex k c) (atIndex l d) ≠ 0 := by
  have e : -circle (arc i) (arc j) (arc k) (arc l) =
      (j-i)*(k-i)*(l-i)*(k-j)*(l-j)*(l-k)*(i+j+k+l) := by
    simp only [circle,square,turn,arc]
    ring
  have h := (circle_mod a b c d i j k l).neg
  rw [e] at h
  have u : 0 < j-i := by omega
  have v : 0 < k-i := by omega
  have w : 0 < k-j := by omega
  have x : 0 < l-i := by omega
  have y : 0 < l-j := by omega
  have z : 0 < l-k := by omega
  have s : 0 < i+j+k+l := by omega
  apply neg_ne_zero.mp
  refine nonzero h (by positivity) ?_
  calc (j-i)*(k-i)*(l-i)*(k-j)*(l-j)*(l-k)*(i+j+k+l)
        ≤ (104949:ℤ)*104949*104949*104949*104949*104949*(4*104949) := by gcongr <;> omega
       _ < M := by norm_num [M]

#print axioms three
#print axioms four
end DelaunayExample
