import Maximal
open Real DT.Ladder
namespace DT.Penalty
noncomputable section
def rotSq (x y c s : ℝ) :=
  (x + (1-x)*c + y*s)^2 + (y + (1-x)*s - y*c)^2

theorem rot_identity (x y c s : ℝ) (circle : s^2+c^2=1) :
    (1+y*s)^2 - rotSq x y c s =
      (1-c)*(2*x*(1-x)-y^2*(1-c)) := by
  unfold rotSq
  linear_combination -(1-x)^2 * circle

theorem rot_lt {x y c s d : ℝ}
    (circle : s^2+c^2=1) (hc : c < 1)
    (small : y^2*(1-c) < 2*x*(1-x)) (pos : 0 < 1+y*s)
    (hd : d^2 = rotSq x y c s) : d < 1+y*s := by
  have h := mul_pos (sub_pos.mpr hc) (sub_pos.mpr small)
  rw [← rot_identity x y c s circle, ← hd] at h
  nlinarith

theorem ordinary_impossible {x y c s dp dm q f g : ℝ}
    (circle : s^2+c^2=1) (hc : c < 1)
    (small : y^2*(1-c) < 2*x*(1-x)) (pos : |y*s| < 1)
    (hp : dp^2 = rotSq x y c s) (hm : dm^2 = rotSq x y c (-s))
    (hq : 0 < q) (aff : 2*q ≤ f+g)
    (mp : f ≤ q*dp) (mm : g ≤ q*dm) : False := by
  obtain ⟨l,r⟩ := abs_lt.mp pos
  have a := rot_lt circle hc small (by linarith) hp
  have b := rot_lt (by rw [neg_sq]; exact circle) hc small (by linarith) hm
  have u : dp+dm < 2 := by linarith
  linarith [mul_lt_mul_of_pos_left u hq]

theorem contact_impossible {x y c s d e p w a b : ℝ}
    (circle : s^2+c^2=1) (small : (y^2-x*(1-x))*(1-c) < y*s)
    (hd : d^2 = rotSq x y c (-s))
    (he : 0 ≤ e) (hq : 0 < p-e*a) (hw : p ≤ w)
    (hb : b ≤ a) (mx : w-e*b ≤ (p-e*a)*d) : False := by
  have id : d^2 = 1+2*((y^2-x*(1-x))*(1-c)-y*s) := by
    rw [hd]
    unfold rotSq
    linear_combination ((1-x)^2+y^2)*circle
  have lt : d < 1 := by nlinarith
  linarith [mul_lt_mul_of_pos_left lt hq,mul_le_mul_of_nonneg_left hb he]

#print axioms ordinary_impossible
#print axioms contact_impossible
end
end DT.Penalty
