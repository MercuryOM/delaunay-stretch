import Alternative
open Real
namespace DT.Ladder
noncomputable section
variable {p q : Sites}

namespace DiskData
variable (d : DiskData p q)
def leftX := d.x-d.r*sin d.a
def rightX := d.x+d.r*sin d.a

def resetLeft : DiskData (pole d.leftX) q where
  x := d.x
  r := d.r
  a := d.a
  hr := d.hr
  ha := d.ha
  bound := d.bound
  u := fun i => -radian d.a i
  v := d.v
  lo := fun _ => le_rfl
  order := fun i => (d.lo i).trans (d.order i)
  hi := d.hi
  start := fun i => (arc_start _ _ _ i).symm
  stop := d.stop

def resetRight : DiskData p (pole d.rightX) where
  x := d.x
  r := d.r
  a := d.a
  hr := d.hr
  ha := d.ha
  bound := d.bound
  u := d.u
  v := radian d.a
  lo := d.lo
  order := fun i => (d.order i).trans (d.hi i)
  hi := fun _ => le_rfl
  start := d.start
  stop := fun i => (arc_finish _ _ _ i).symm

include d in
theorem stop_sign (openQ : ∀ i, q i 1 ≠ 0) :
    0 < q true 1 ∧ q false 1 < 0 := by
  have h (i : Bool) : 0 ≤ cos (d.v i)-cos (radian d.a i) := by
    rw [← cos_abs (d.v i)]
    exact sub_nonneg.mpr (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (d.width i)
      (abs_le.mpr ⟨(d.lo i).trans (d.order i),d.hi i⟩))
  constructor
  · apply lt_of_le_of_ne _ (openQ true).symm
    rw [d.stop]
    change 0 ≤ 1*d.r*(cos (d.v true)-cos (radian d.a true))
    exact mul_nonneg (by simpa using d.hr) (h true)
  · apply lt_of_le_of_ne _ (openQ false)
    rw [d.stop]
    change -1*d.r*(cos (d.v false)-cos (radian d.a false)) ≤ 0
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [d.hr]) (h false)
end DiskData

inductive Through : List Step → Sites → Sites → Prop
| single {p q : Sites} (d : DiskData p q) : Through [d.cost] p q
| cons {p q r : Sites} {ss : List Step} (d : DiskData p q) :
    (0 < q true 1 ∧ q false 1 < 0) → Through ss q r → Through (d.cost::ss) p r

variable {a b : Tile} {mid : List Tile} {u v : Port}

theorem startcost (a : Tile) :
    a.d.resetLeft.cost = ⟨fun i => a.cell.a i + a.bill.rail i,a.bill.gate⟩ := by
  unfold Tile.bill Tile.cell DiskData.build DiskData.cost DiskData.resetLeft
  simp only
  congr 1
  funext i
  ring

theorem endcost (b : Tile) :
    b.d.resetRight.cost = ⟨fun i => 0 + b.bill.rail i + b.cell.c i,0⟩ := by
  unfold Tile.bill Tile.cell DiskData.build DiskData.cost DiskData.resetRight
  simp only [toll,pole,dist_self]
  congr 1
  funext i
  ring

theorem tail_restored (t : Tape true (mid++[b]) u v) :
    Through (extend ((mid++[b]).map Tile.bill) (flat 0) b.cell.c) u.pt (pole b.d.rightX) := by
  induction mid generalizing u with
  | nil =>
    simp only [List.nil_append] at t
    cases t with
    | single =>
      have H := Through.single b.d.resetRight
      rw [endcost] at H
      exact H
    | cons _ _ rest => exact (rest.ne rfl).elim
  | cons d ds ih =>
    have aux {xs : List Tile} {z : Port} (t' : Tape true (d::xs) z v) (ne : xs ≠ []) :
        z = d.src ∧ OpenPort d.dst ∧ Tape true xs d.dst v := by
      cases t' with
      | single => exact (ne rfl).elim
      | cons d ok rest => exact ⟨rfl,ok rfl,rest⟩
    obtain ⟨rfl,op,rest⟩ := aux t (by simp)
    have join := Through.cons d.d (d.d.stop_sign op) (ih rest)
    cases ds <;> simpa [extend,flat,Tile.bill] using join

theorem restored (t : Tape true (a::(mid++[b])) a.src b.dst) :
    Through (restore a b mid) (pole a.d.leftX) (pole b.d.rightX) := by
  have aux {xs : List Tile} {z w : Port} (s : Tape true (a::xs) z w) (ne : xs ≠ []) :
      OpenPort a.dst ∧ Tape true xs a.dst w := by
    cases s with
    | single => exact (ne rfl).elim
    | cons d ok rest => exact ⟨ok rfl,rest⟩
  obtain ⟨op,tail⟩ := aux t (by simp)
  have join := Through.cons a.d.resetLeft (a.d.stop_sign op) (tail_restored tail)
  rw [startcost] at join
  cases mid <;> simpa [restore,extend] using join
#print axioms restored
end
end DT.Ladder
