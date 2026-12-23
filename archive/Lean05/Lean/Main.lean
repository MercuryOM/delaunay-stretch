import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max

namespace DT
abbrev P := EuclideanSpace ℝ (Fin 2)
def Between (x z y : P) : Prop := dist x y = dist x z + dist z y
def Inside (x z y : P) : Prop := z ≠ x ∧ z ≠ y ∧ Between x z y
def Clear (S : Finset P) (x y : P) : Prop := ∀ z ∈ S, ¬ Inside x z y
def Compatible (E : P → P → Prop) (x y : P) : Prop :=
  ∀ a b, E a b → ∀ z, Inside x z y → ¬ Inside a z b
def EmptyDisk (S : Finset P) (x y : P) : Prop :=
  ∃ c : P, dist c x = dist c y ∧ ∀ z ∈ S, dist c x ≤ dist c z

-- Maximal plane straight-line graph on S, with the empty open disk condition.
structure Mesh where
  sites : Finset P
  edge : P → P → Prop
  ends : ∀ {x y}, edge x y → x ∈ sites ∧ y ∈ sites ∧ x ≠ y
  symm : ∀ {x y}, edge x y → edge y x
  clear : ∀ {x y}, edge x y → Clear sites x y
  plane : ∀ {x y a b}, edge x y → edge a b → ∀ z, Inside x z y → Inside a z b →
    (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  maximal : ∀ {x y}, x ∈ sites → y ∈ sites → x ≠ y → Clear sites x y →
    Compatible edge x y → edge x y
  empty : ∀ {x y}, edge x y → EmptyDisk sites x y

inductive Route (T : Mesh) : P → P → ℝ → Prop
| nil (x : P) : Route T x x 0
| cons {x y z : P} {w : ℝ} : T.edge x y → Route T y z w → Route T x z (dist x y + w)

variable {T : Mesh} {x y z : P} {w v : ℝ}

theorem Route.append (p : Route T x y w) (q : Route T y z v) : Route T x z (w+v) := by
  induction p with
  | nil => simpa using q
  | cons e _ ih => rw [add_assoc]; exact .cons e (ih q)

theorem Route.direct (p : Route T x y w) : dist x y ≤ w := by
  induction p with
  | nil => simp
  | @cons a b c r _ _ ih => exact (dist_triangle a b c).trans (by gcongr)

def Short (T : Mesh) (U : ℝ) (x y : P) : Prop :=
  ∃ w, Route T x y w ∧ w ≤ U * dist x y

def Universal (U : ℝ) : Prop :=
  ∀ T : Mesh, ∀ x ∈ T.sites, ∀ y ∈ T.sites, x ≠ y → Short T U x y

def Sharp (U : ℝ) : Prop := IsLeast {u : ℝ | Universal u} U

def Target : Prop :=
  ∃ U : ℝ, 1.59349860184618149760 < U ∧ U < 1.59349860184618149764 ∧ Sharp U
def Crossed (T : Mesh) (x y : P) : Prop :=
  ∃ a b, T.edge a b ∧ ∃ z, Inside x z y ∧ Inside a z b

theorem counterexample {U : ℝ} (hu : 1 ≤ U) (bad : ¬ Universal U) :
    ∃ T : Mesh, ∃ x ∈ T.sites, ∃ y ∈ T.sites, x ≠ y ∧ Clear T.sites x y ∧
      ¬ T.edge x y ∧ Crossed T x y ∧ ¬ Short T U x y := by
  classical
  unfold Universal at bad
  push Not at bad
  obtain ⟨T,a,ha,b,hb,ne,fail⟩ := bad
  let F := (T.sites ×ˢ T.sites).filter fun p => p.1 ≠ p.2 ∧ ¬ Short T U p.1 p.2
  have hn : F.Nonempty := ⟨(a,b), Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨ha,hb⟩,ne,fail⟩⟩
  obtain ⟨⟨x,y⟩,hxy,hmin⟩ := Finset.exists_min_image F (fun p => dist p.1 p.2) hn
  obtain ⟨hmem,hne,hbad⟩ := Finset.mem_filter.mp hxy
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp hmem
  have smaller (p q : P) (hp : p ∈ T.sites) (hq : q ∈ T.sites) (diff : p ≠ q)
      (lt : dist p q < dist x y) : Short T U p q := by
    by_contra contra
    exact lt.not_ge (hmin (p,q) (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hp,hq⟩,diff,contra⟩))
  have clear : Clear T.sites x y := by
    rintro z hz ⟨zx,zy,eq⟩
    unfold Between at eq
    have p := dist_pos.mpr zx.symm
    have q := dist_pos.mpr zy
    obtain ⟨w,r,hw⟩ := smaller x z hx hz zx.symm (by linarith)
    obtain ⟨v,s,hv⟩ := smaller z y hz hy zy (by linarith)
    apply hbad
    refine ⟨_,r.append s,?_⟩
    change w+v ≤ U * dist x y
    rw [eq,mul_add]
    exact add_le_add hw hv
  have no : ¬ T.edge x y := by
    intro he
    apply hbad
    exact ⟨_,.cons he (.nil y),by simpa using mul_le_mul_of_nonneg_right hu (dist_nonneg (x:=x) (y:=y))⟩
  refine ⟨T,x,hx,y,hy,hne,clear,no,?_,hbad⟩
  by_contra none
  exact no (T.maximal hx hy hne clear (fun c d e z i j => none ⟨c,d,e,z,i,j⟩))

def Core (U : ℝ) : Prop :=
  ∀ T : Mesh, ∀ x ∈ T.sites, ∀ y ∈ T.sites, x ≠ y → Clear T.sites x y →
    ¬ T.edge x y → Crossed T x y → Short T U x y

theorem core_iff {U : ℝ} (hu : 1 ≤ U) : Core U ↔ Universal U := by
  constructor
  · intro h
    by_contra bad
    obtain ⟨T,a,ha,b,hb,ne,c,e,k,fail⟩ := counterexample hu bad
    exact fail (h T a ha b hb ne c e k)
  · exact fun h T a ha b hb ne _ _ _ => h T a ha b hb ne

#print axioms core_iff
end DT
