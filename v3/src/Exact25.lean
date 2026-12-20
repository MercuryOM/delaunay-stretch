import Joined25
import Upper24
import Ratios25

open Real Set DT.Layer20 DT.Path19
namespace DT.Exact25

/-- An analytic description, independent of meshes and of the definition of shortest path. -/
def Equation (u : ℝ) : Prop :=
  ∃ (X G B : ℝ) (f : ℝ → ℝ), Selected u X f G B

theorem universal_plan (p : Plan) : Universal p.U :=
  Outer21.upper p Safe23.cj (Fast24.base p.ideal.sel.a.hx p.ideal.sel.a.eq)
    fun _ b => ⟨Half22.exterior b,Central22.central b,Mixed22.mix b⟩

theorem sharp_plan (p : Plan) : Sharp p.U :=
  ⟨universal_plan p, fun {_} h => Tiles25.least p _ h⟩

theorem upper : Universal fixed.U := Fast24.upper

theorem lower : Witnesses fixed.U := Tiles25.lower fixed

theorem sharp : Sharp fixed.U :=
  ⟨upper,fun {_} h => Tiles25.least fixed _ h⟩

theorem target : DT.Target :=
  ⟨fixed.U,fixed_bound.1,fixed_bound.2,sharp⟩

theorem equation : Equation fixed.U :=
  ⟨fixed.X,fixed.G,fixed.B,fixed.s.x,fixed.ideal.sel⟩

theorem equation_iff_sharp (u : ℝ) : Equation u ↔ Sharp u := by
  constructor
  · rintro ⟨X,G,B,f,h⟩
    obtain ⟨s,g⟩ := h.ideal
    exact sharp_plan ⟨u,X,G,B,s,g⟩
  intro h
  rw [show u = fixed.U from IsLeast.unique h sharp]
  exact equation

theorem unique : ∃! u, Equation u :=
  ⟨fixed.U,equation,fun _ h => IsLeast.unique ((equation_iff_sharp _).mp h) sharp⟩

theorem iff_bound (u : ℝ) : Universal u ↔ fixed.U ≤ u := by
  refine ⟨Tiles25.least fixed u,?_⟩
  intro h T x a y b ne
  obtain ⟨r,m,n⟩ := upper T x a y b ne
  exact ⟨r,m,n.trans (mul_le_mul_of_nonneg_right h dist_nonneg)⟩

theorem supremum : sSup Ratios = fixed.U := ratio_sup sharp
theorem best : IsLUB Ratios fixed.U := ratio_lub sharp
theorem approach {v : ℝ} (h : v < fixed.U) : ∃ r ∈ Ratios, v < r := near sharp h

theorem exact_value :
    ∃! u : ℝ, Equation u ∧ Sharp u ∧ IsLUB Ratios u ∧
      1.59349860184618149760 < u ∧ u < 1.59349860184618149764 := by
  exact ⟨fixed.U,⟨equation,sharp,best,fixed_bound.1,fixed_bound.2⟩,
    fun _ h => IsLeast.unique h.2.1 sharp⟩

theorem exact_ratio :
    Equation (sSup Ratios) ∧
      1.59349860184618149760 < sSup Ratios ∧ sSup Ratios < 1.59349860184618149764 := by
  rw [supremum];exact ⟨equation,fixed_bound⟩

#print axioms universal_plan
#print axioms sharp_plan
#print axioms upper
#print axioms lower
#print axioms sharp
#print axioms target
#print axioms equation
#print axioms equation_iff_sharp
#print axioms unique
#print axioms iff_bound
#print axioms supremum
#print axioms best
#print axioms approach
#print axioms exact_value
#print axioms exact_ratio
#check sharp
#check target
#check iff_bound
#check supremum
#check exact_value
#check exact_ratio
end DT.Exact25
