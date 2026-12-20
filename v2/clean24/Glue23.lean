import Margin23
import Lean23A
import Lean23C
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper
open DT.Int22
namespace DT.Safe23
noncomputable section

open DT.Lean23A DT.Lean23C

lemma from_bounds {s : ℤ} (m : sign s) {u z t : ℝ} (a : u ∈ Domain) (b : z ∈ Domain)
    (c : t ∈ Domain)
    (box :
      let i := halfPi * u
      let g := (s : ℝ) * halfPi * (1 - z)
      let y := 1 - 2 * t
      |P_prof i g y| ≤ 2 ∧ |P_prof_a i g y| ≤ 4 ∧
        |P_prof_g i g y| ≤ 3 ∧ |P_prof_y i g y| ≤ 15) :
    0 ≤ actual s u z t := by
  obtain ⟨p,pa,pg,py⟩ := box
  have sg : |(s:ℝ)|=1 := by rcases m with rfl|rfl <;>norm_num
  have h : |halfPi| ≤ 1.6 := abs_le.mpr ⟨by linarith [half_bounds.1],half_bounds.2.le⟩
  have hp : |T (P s) u z t| ≤ 2 := by rw [p_val];exact p
  have ha : |T (du (P s)) u z t| ≤ 7 := by
    rw [T_du_eq,abs_mul]
    exact (mul_le_mul h pa (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hg : |T (dz (P s)) u z t| ≤ 5 := by
    rw [T_dz_eq,abs_mul,abs_mul,abs_neg,sg,one_mul]
    exact (mul_le_mul h pg (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hy : |-T (dt (P s)) u z t/2| ≤ 15 := by rw [T_dt_eq];exact py
  have d : nom s u z t - actual s u z t ≤ error u z t :=
    approx_sub_exactF_le s m u z t a b c _ _ _ _ hp ha hg hy
  linarith only [d,nominal s m a b c]
#print axioms from_bounds
end
end DT.Safe23
