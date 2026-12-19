import Arc
open Real
namespace DT.Ladder
noncomputable section
abbrev Sites := Bool → P
def toll (p : Sites) := dist (p true) (p false)

-- A disk between consecutive (possibly virtual) gates. The angles are
-- retained even if endpoints coincide in a tangent limit.
structure DiskData (p q : Sites) where
  x : ℝ
  r : ℝ
  a : ℝ
  hr : 0 ≤ r
  ha : 0 ≤ a
  bound : a ≤ π
  u : Pair
  v : Pair
  lo : ∀ i, -radian a i ≤ u i
  order : ∀ i, u i ≤ v i
  hi : ∀ i, v i ≤ radian a i
  start : ∀ i, p i = xyArc x r a i (u i)
  stop : ∀ i, q i = xyArc x r a i (v i)

variable {p q : Sites}

def portOf (p : Sites) (l : Pair) (g : Gate l (toll p)) : Port where
  pt := p
  lab := l
  pay := by
    intro i j
    by_cases h : i=j
    · subst i;simp
    have e : i = !j := by cases i <;> cases j <;> simp_all
    subst i
    cases j
    · exact g false
    · simpa [toll,dist_comm] using g true

namespace DiskData
variable (d : DiskData p q)

def cost : Step := ⟨fun i => d.r*(d.v i-d.u i), toll q⟩

theorem width (i : Bool) : radian d.a i ≤ π := by
  cases i
  · simp [radian,d.ha]
  · exact d.bound

theorem total : ∃ (i : Bool) (t : ℝ), 0 ≤ t ∧ t ≤ π/2 ∧
    t = radian d.a i ∧ sin t = sin d.a := by
  rcases le_total d.a (π/2) with l|l
  · exact ⟨true,d.a,d.ha,l,rfl,rfl⟩
  · exact ⟨false,π-d.a,sub_nonneg.mpr d.bound,by linarith,rfl,sin_pi_sub _⟩

def build {l m : Pair} (g : Gate l (toll p)) (f : Across d.cost l m) :
    Cell (portOf p l g) (portOf q m f.1) where
  L := xy (d.x-d.r*sin d.a) 0
  R := xy (d.x+d.r*sin d.a) 0
  l0 := rfl
  r0 := rfl
  lr := by simp only [xy0];linarith [mul_nonneg d.hr (sin_nonneg_of_nonneg_of_le_pi d.ha d.bound)]
  a := fun i => d.r*(d.u i - -radian d.a i)
  b := d.cost.rail
  c := fun i => d.r*(radian d.a i-d.v i)
  ha := fun i => mul_nonneg d.hr (sub_nonneg.mpr (d.lo i))
  hb := fun i => mul_nonneg d.hr (sub_nonneg.mpr (d.order i))
  hc := fun i => mul_nonneg d.hr (sub_nonneg.mpr (d.hi i))
  lead := by
    intro i
    simp only [portOf,d.start]
    rw [← arc_start d.x d.r d.a i]
    exact chord_bound _ _ _ _ _ _ d.hr (d.lo i) (by linarith [d.order i,d.hi i,d.width i])
  arc := by
    intro i
    simp only [portOf,cost,d.start,d.stop]
    exact chord_bound _ _ _ _ _ _ d.hr (d.order i) (by linarith [d.lo i,d.hi i,d.width i])
  trail := by
    intro i
    simp only [portOf,d.stop]
    rw [dist_comm,← arc_finish d.x d.r d.a i]
    exact chord_bound _ _ _ _ _ _ d.hr (d.hi i) (by linarith [d.lo i,d.order i,d.width i])
  first := by
    intro i h
    change p i 1=0 at h
    rw [d.start] at h
    simp only [cost]
    rcases contact_end _ _ _ _ _ (d.lo i) ((d.order i).trans (d.hi i)) (d.width i) h with z|z|z
    · left;rw [z,zero_mul]
    · right;rw [z];ring
    · left;rw [z];ring
  last := by
    intro i h
    change q i 1=0 at h
    rw [d.stop] at h
    simp only [cost]
    rcases contact_end _ _ _ _ _ ((d.lo i).trans (d.order i)) (d.hi i) (d.width i) h with z|z|z
    · right;rw [z,zero_mul]
    · right;rw [z];ring
    · left;rw [z];ring
  forward := f.2
  short := by
    obtain ⟨i,t,lo,hi,e,s⟩ := d.total
    refine ⟨i,d.r,t,d.hr,lo,hi,?_,?_⟩
    · simp only [cost,e];ring
    · simp only [xy0,s];ring
end DiskData

inductive Geometry : List Step → Sites → Sites → Prop
| single {p q : Sites} (d : DiskData p q) : Geometry [d.cost] p q
| cons {p q r : Sites} {xs : List Step} (d : DiskData p q) :
    Geometry xs q r → Geometry (d.cost::xs) p r

theorem geometry_labels {xs : List Step} (g : Geometry xs p q) (l : Pair)
    (gl : Gate l (toll p)) :
    ∃ z : Gate (finish xs l) (toll q),
      Strand false xs (portOf p l gl) (portOf q (finish xs l) z) := by
  induction g generalizing l with
  | single d =>
    have ac := tight l d.cost (by exact dist_nonneg)
    exact ⟨ac.1,.single (d.build gl ac)⟩
  | cons d _ ih =>
    have ac := tight l d.cost (by exact dist_nonneg)
    obtain ⟨z,tail⟩ := ih _ ac.1
    exact ⟨z,.cons (d.build gl ac) (by simp) tail⟩
#print axioms geometry_labels
end
end DT.Ladder
