import Main23
import InitPos23
import InitNeg23
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper
open DT.Int22
namespace DT.Safe23
noncomputable section

open DT.Lanes23
variable {u z t : ℝ}
lemma bump_e :
    eval u z t bump = (1-u)^22*(16*z-6*z^2)*(1-t)^9*(u-5*t)^2 := by
  have v : b22 = DT.Int22.pow [1,-1] 22 := by decide
  have w : b9 = DT.Int22.pow [1,-1] 9 := by decide
  simp only [bump,td,ex,ey,ez,plus_e,scale_e,unit_e,v,w,ev_pow]
  norm_num [e,ev,ofZ]; ring
lemma safe_e :
    eval u z t safety = u^3 + u*t + z*t^2 + u^2*z := by
  simp only [safety,ex,ey,ez,plus_e,unit_e]
  norm_num [e,ev,ofZ]; ring
lemma bump_nonneg (a : u ∈ Domain) (b : z ∈ Domain) (c : t ∈ Domain) : 0 ≤ corr u z t := by
  have h : 0 ≤ 1-u := sub_nonneg.mpr a.2
  have k : 0 ≤ 1-t := sub_nonneg.mpr c.2
  have m : 0 ≤ 16*z-6*z^2 := by nlinarith [b.1,b.2]
  unfold corr;positivity
lemma result_e (s : ℤ) :
    eval u z t (output s) = denom * (nom s u z t - corr u z t - error u z t) := by
  rw [output,sub_e,sub_e,main_e,scale_e,scale_e,bump_e,safe_e]
  have a : ((90*denom/10000:ℤ):ℝ) = (denom:ℝ)*(90/10000) := by norm_num [denom,E,R]
  have b : ((2*denom/10000000:ℤ):ℝ) = (denom:ℝ)*(2/10000000) := by norm_num [denom,E,R]
  rw [a,b,corr,error]
  rw [mul_sub (denom:ℝ),mul_sub (denom:ℝ)]
  simp only [mul_assoc]

theorem nominal (s : ℤ) (m : sign s) (a : u ∈ Domain) (b : z ∈ Domain) (c : t ∈ Domain) :
    error u z t ≤ nom s u z t := by
  have p : 0 ≤ eval u z t (output s) := by
    rcases m with rfl|rfl
    · exact nominal_nonneg corr_pos posGreen a b c
    exact nominal_nonneg corr_neg negGreen a b c
  rw [result_e] at p
  have w := nonneg_of_mul_nonneg_right p (by norm_num [denom,E,R])
  linarith [bump_nonneg a b c]

#print axioms nominal
#check nominal
end
end DT.Safe23
