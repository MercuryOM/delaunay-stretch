import Glue23
import Lean23B
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper
open DT.Int22
namespace DT.Safe23
noncomputable section

open DT.Layer20
theorem actual_nonneg (s : ℤ) (m : sign s) (u : ℝ) (a : u ∈ Domain)
    (z : ℝ) (b : z ∈ Domain) (t : ℝ) (c : t ∈ Domain) : 0 ≤ actual s u z t :=
  from_bounds m a b c (DT.Lean23B.P_prof_bounds_on_Domain s m u z t a b c)

theorem cj : CJ UOut := DT.Lean23A.cj_UOut_of_actual_nonneg actual_nonneg

theorem upper (base : BaseSwitch UOut fixed.X) : Universal fixed.U :=
  DT.Mixed22.upper cj base
theorem target {lag : ℕ} (h : 0 < lag) (lo : fixed.Compare lag)
    (base : BaseSwitch UOut fixed.X) : DT.Target := DT.Mixed22.target h lo cj base

#print axioms actual_nonneg
#print axioms cj
#print axioms upper
#print axioms target
#check cj
#check upper
#check target
end
end DT.Safe23
