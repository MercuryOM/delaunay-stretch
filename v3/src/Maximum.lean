import Balance
import Lean18P
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

open DT.Ladder.Lean15A

theorem endpoint_lt {L R : ℝ} {ss : List Step} (h : StrictRun L ss R) : L < R := by
  obtain ⟨bs,hs⟩ := strictRunSync_of_strictRun h
  exact (Lean16B.strictRunSync_in_box hs).1

theorem maximal_chain {N : ℕ} {U : ℝ} (mn : Minimal N U)
    (bad : ∃ xs, StrictRun 0 xs 1 ∧ xs.length = N ∧ U < price xs) :
    ∃ zs, StrictRun 0 zs 1 ∧ zs.length = N ∧ U < price zs ∧ price zs = total zs ∧
      ∀ us, StrictRun 0 us 1 → us.length = N → price us ≤ price zs := by
  obtain ⟨zs,h,l,hi,b,m⟩ := balanced_maximum mn.1 mn.2 bad
  refine ⟨zs,h,l,hi,b,?_⟩
  intro us g len
  by_contra! bigger
  have small : Minimal N (price zs) := by
    refine ⟨mn.1.trans hi.le, fun L R ys run ly =>
      (mn.2 _ _ _ run ly).trans (mul_le_mul_of_nonneg_right hi.le (sub_nonneg.mpr (endpoint_lt run).le))⟩
  obtain ⟨vs,v,lv,gt,bv,_⟩ := balanced_maximum small.1 small.2 ⟨us,g,len,bigger⟩
  exact (not_le_of_gt gt) (m vs v lv bv)

def tr (a : ℝ) (p : Sites) : Sites := fun i => p i + xy a 0
theorem tr_axis (a : ℝ) {p : Sites} (hp : SplitGate p) : atX (tr a p) = atX p + a := by
  have ne := (sub_pos.mpr (hp.2.trans hp.1)).ne'
  simp [atX,tr,PiLp.add_apply]
  field_simp
  ring

theorem sptr (a : ℝ) {p : Sites} (hp : SplitGate p) : SplitGate (tr a p) := by
  simpa [SplitGate,tr,PiLp.add_apply] using hp

variable {p q : Sites}
def moved (a : ℝ) (d : DiskData p q) : DiskData (tr a p) (tr a q) where
  x := d.x+a
  r := d.r
  a := d.a
  hr := d.hr
  ha := d.ha
  bound := d.bound
  u := d.u
  v := d.v
  lo := d.lo
  order := d.order
  hi := d.hi
  start := by
    intro i; apply PiLp.ext; intro j
    fin_cases j <;> simp [tr,d.start,PiLp.add_apply,xyArc] <;> ring
  stop := by
    intro i; apply PiLp.ext; intro j
    fin_cases j <;> simp [tr,d.stop,PiLp.add_apply,xyArc] <;> ring

theorem tr_cost (a : ℝ) (d : DiskData p q) : (moved a d).cost = d.cost := by
  simp [DiskData.cost,moved,toll,tr]
theorem tr_l (a : ℝ) (d : DiskData p q) :
    (moved a d).resetLeft.cost = d.resetLeft.cost := by
  simp [DiskData.cost,DiskData.resetLeft,moved,toll,tr]
theorem tr_r (a : ℝ) (d : DiskData p q) :
    (moved a d).resetRight.cost = d.resetRight.cost := by
  simp [DiskData.cost,DiskData.resetRight,moved,toll,pole]

theorem tr_tail (a : ℝ) {x v : ℝ} {ss : List Step} (hp : SplitGate p)
    (h : StrictTail x p ss v) : StrictTail (x+a) (tr a p) ss (v+a) := by
  induction h with
  | last d l h =>
    have e : (moved a d).rightX = d.rightX+a := by simp [DiskData.rightX,moved];ring
    rw [← tr_r a d,← e]
    exact .last _ (add_lt_add_left l a) (by rw [e,tr_axis a hp];linarith)
  | next d l sq g _ ih =>
    rw [← tr_cost a d]
    exact .next _ (add_lt_add_left l a) (sptr a sq) (by rw [tr_axis a hp,tr_axis a sq];linarith) (ih sq)

theorem translate (a : ℝ) {L R : ℝ} {ss : List Step} (h : StrictRun L ss R) :
    StrictRun (L+a) ss (R+a) := by
  cases h with
  | first d sq g tail =>
    have e : (moved a d).leftX = d.leftX+a := by simp [DiskData.leftX,moved];ring
    rw [← tr_l a d,← e]
    exact .first _ (sptr a sq) (by rw [e,tr_axis a sq];linarith) (tr_tail a sq tail)

theorem normalized {L R : ℝ} {ss : List Step} (h : StrictRun L ss R) :
    ∃ us, StrictRun 0 us 1 ∧ us.length = ss.length ∧ price ss = (R-L)*price us := by
  have hd := sub_pos.mpr (endpoint_lt h)
  have t : StrictRun 0 ss (R-L) := by simpa [sub_eq_add_neg] using translate (-L) h
  obtain ⟨_,us,hu,eq⟩ := Lean18A.fit_of_strict t hd
  refine ⟨us,hu,by rw [← eq,List.length_map],?_⟩
  have s := scaled_score us hd.le 0
  rw [eq] at s
  simpa [DT.Penalty.score] using s

#print axioms maximal_chain
#print axioms normalized

end
end DT.Turn

