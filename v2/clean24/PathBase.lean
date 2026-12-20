import Outer18
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section

def phase (θ t : ℝ) := θ - sin t
def ht (θ Z t : ℝ) := (Z - cos t * sin (phase θ t)) / (sin t * cos (phase θ t))
def interiorPt (θ Z t : ℝ) := -(π/2) < phase θ t ∧ phase θ t < π/2 ∧ |ht θ Z t| < 1
def pathF (U : ℝ) (K : ℝ → ℝ → ℝ → ℝ) (θ Z t : ℝ) :=
  F_K U K t (phase θ t) (ht θ Z t)
def goodArc (θ Z a b : ℝ) :=
  0 ≤ a ∧ a < b ∧ b ≤ π ∧ ∀ t ∈ Ioo a b, interiorPt θ Z t
def Same (U : ℝ) (K : ℝ → ℝ → ℝ → ℝ) :=
  ∀ θ Z a b : ℝ, goodArc θ Z a b → pathF U K θ Z a ≤ pathF U K θ Z b
def Admissible (b g y : ℝ) := 0 < b ∧ b < π ∧ -(π/2) < g ∧ g < π/2 ∧ |y| < 1
structure Touching (b α g h y v : ℝ) : Prop where
  left : Admissible b g y
  right : Admissible α h v
  lt : α < b
  root : α + sin α = b - sin b
  angle : h = -g - (b - α)
  inv : Z_inv b g y + Z_inv α h v = 0
def Contact (U : ℝ) (K : ℝ → ℝ → ℝ → ℝ) :=
  ∀ b α g h y v, Touching b α g h y v → F_K U K α h v ≤ F_K U K b g y
def Seam (U : ℝ) (K0 : ℝ → ℝ) :=
  ∀ g ∈ GDom, ∀ y ∈ YDom, ∀ q ∈ QDom, B_prof U (π/2) g y ≤ D_q U K0 q g y
def Cts (K0 : ℝ → ℝ) := ∀ g ∈ GDom, ContinuousOn K0 (Icc (g-qMax) (g+qMax))

end
end DT.Path19

