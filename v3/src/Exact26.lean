import Build26
import Exact25
open Real Set Filter Topology Metric DT
open scoped RealInnerProductSpace Classical
namespace DT.GP26
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1800000

open DT.Lean13K DT.Layer20
variable {D : RealConfigJointData} {i j : Idx} {x y : P}

theorem family_plan (p : Plan) : ∃ T, Family p.U (mirrorX p.E) p.E T :=
  via_comparison p (lag:=1) (by decide) (Tiles25.all_pairs p)

theorem family : ∃ T, Family fixed.U (mirrorX fixed.E) fixed.E T := family_plan fixed

theorem upper : UniversalGP fixed.U := fun T _ => Exact25.upper T

theorem least {u : ℝ} (g : UniversalGP u) : fixed.U ≤ u := by
  obtain ⟨T,f⟩ := family
  exact f.least g

theorem sharp : IsLeast {u : ℝ | UniversalGP u} fixed.U :=
  ⟨upper,fun _ h => least h⟩

theorem equivalence (u : ℝ) : UniversalGP u ↔ Universal u :=
  ⟨fun h => (Exact25.iff_bound u).mpr (least h),fun h T _ => h T⟩

theorem best : IsLUB RatiosGP fixed.U := by
  obtain ⟨T,f⟩ := family
  exact f.best Exact25.upper

theorem approach {u : ℝ} (h : u < fixed.U) : ∃ r ∈ RatiosGP, u < r := by
  obtain ⟨T,f⟩ := family
  exact f.near Exact25.upper h

theorem supremum : sSup RatiosGP = fixed.U := by
  obtain ⟨r,k,_⟩ := approach (show fixed.U-1<fixed.U by linarith)
  exact best.csSup_eq ⟨r,k⟩

theorem equal : sSup RatiosGP = sSup Exact25.Ratios := supremum.trans Exact25.supremum.symm

theorem common_endpoints :
    ∃ (a b : P) (T : ℕ → Mesh) (w : ℕ → ℝ), a ≠ b ∧
      (∀ n, General (T n).sites ∧ a ∈ (T n).sites ∧ b ∈ (T n).sites ∧
             Exact25.Shortest (T n) a b (w n)) ∧
      Tendsto (fun n => w n / dist a b) atTop (𝓝 (sSup Exact25.Ratios)) := by
  obtain ⟨T,f⟩ := family
  obtain ⟨w,s,k⟩ := f.converges Exact25.upper
  rw [Exact25.supremum]
  exact ⟨_,_,T,w,f.ne,fun n => ⟨f.gp n,(f.terminals n).1,(f.terminals n).2,s n⟩,k⟩

theorem exact_ratio :
    Exact25.Equation (sSup RatiosGP) ∧
      1.59349860184618149760 < sSup RatiosGP ∧ sSup RatiosGP < 1.59349860184618149764 := by
  rw [equal];exact Exact25.exact_ratio

theorem exact_value :
    ∃! u : ℝ, Exact25.Equation u ∧ Sharp u ∧ IsLUB Exact25.Ratios u ∧ IsLUB RatiosGP u ∧
      1.59349860184618149760 < u ∧ u < 1.59349860184618149764 := by
  exact ⟨fixed.U,⟨Exact25.equation,Exact25.sharp,Exact25.best,best,fixed_bound.1,fixed_bound.2⟩,
    fun _ h => IsLeast.unique h.2.1 Exact25.sharp⟩

#print axioms family_plan
#print axioms family
#print axioms upper
#print axioms least
#print axioms sharp
#print axioms equivalence
#print axioms best
#print axioms approach
#print axioms supremum
#print axioms equal
#print axioms common_endpoints
#print axioms exact_ratio
#print axioms exact_value
#check common_endpoints
#check exact_value
#check exact_ratio

end
end DT.GP26

