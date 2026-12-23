import Fiber23
import PosCheck23
import NegCheck23
open Real Set DT.Lean19J
namespace DT.Lanes23
abbrev Co := Tensor3 24 20 11
def Green (c : Co) := ∀ u ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    0 ≤ evalB3 c u z y

lemma green_le {c d : Co} {r : ℝ} (_h : 0 ≤ r)
    (w : ∀ i j k, (c i j k:ℝ)*r ≤ d i j k) (u z y : ℝ)
    (m : u ∈ Icc (0:ℝ) 1) (n : z ∈ Icc (0:ℝ) 1) (b : y ∈ Icc (0:ℝ) 1) :
    evalB3 c u z y*r ≤ evalB3 d u z y := by
  unfold evalB3
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  have hw := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (w i j k)
      (bernB_nonneg (n:=24) (k:=i.val) m.1 m.2)) (bernB_nonneg (n:=20) (k:=j.val) n.1 n.2))
      (bernB_nonneg (n:=11) (k:=k.val) b.1 b.2)
  linarith only [hw]

theorem apply_check {x : ℕ} {t : Cut} (h : test x t = true) : Green (decode x) := by
  induction t generalizing x with
  | ok =>
    intro u m z n y b
    exact evalB3_nonneg_of_nonneg (sign_ok h) m n b
  | div a p q l r =>
    simp only [test,Bool.and_eq_true] at h
    have f := valid_fits h.1.1
    have sub (d : Bool) (g : Green (decode (half a x d))) : Green (subdivAxis a d (decode x)) := by
      intro u m z n y b
      have w (i j k) := Int.cast_le (R:=ℝ) |>.mpr (axis_sound f a d i j k)
      push_cast at w
      exact le_trans (mul_nonneg (g u m z n y b) (show (0:ℝ) ≤ 2^deg a by positivity))
        (green_le (by positivity) w u z y m n b)
    exact evalB3_nonneg_of_subdivAxis a _ (sub false (l h.1.2)) (sub true (r h.2))

theorem posGreen : Green (decode posIn) := by
  obtain ⟨t,ht⟩ := pos_cert
  exact apply_check ht
theorem negGreen : Green (decode negIn) := by
  obtain ⟨t,ht⟩ := neg_cert
  exact apply_check ht

#print axioms posGreen
#print axioms negGreen
end DT.Lanes23
