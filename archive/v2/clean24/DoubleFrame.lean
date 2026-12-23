import MeshBalance
import Lean18R
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

open DT.Lean18R
structure AxisMove where
  u : ℝ → V
  v : ℝ → V
  l : u 0 = (0,0)
  r : v 0 = (1,0)
  cu : ContinuousAt u 0
  cv : ContinuousAt v 0

namespace AxisMove
variable (a : AxisMove)
def D (t : ℝ) := dist2 (a.u t) (a.v t)
@[simp] lemma zero : a.D 0 = 1 := by simp [D,a.l,a.r,dist2]
theorem dc : ContinuousAt a.D 0 := continuousAt_dist2 a.cu a.cv
def motion : Motion where
  θ t := -normAngle (a.u t) (a.v t)
  v t := normTrans (a.u t) (a.v t)
  a0 := by simp [a.l,a.r,normAngle_base]
  v0 := by rw [a.l,a.r,normTrans_base]
  ac := (continuousAt_normAngle (by change 0 < a.D 0; simp) a.cu a.cv).neg
  vc := continuousAt_normTrans (by change 0 < a.D 0; simp) a.cu a.cv

theorem normalize : ∀ᶠ t in 𝓝 (0:ℝ), a.motion.f t (a.u t) = (0,0) ∧ a.motion.f t (a.v t) = (a.D t,0) := by
  filter_upwards [a.dc.eventually (lt_mem_nhds (show 0 < a.D 0 by simp)),
    a.cu.fst.eventually_lt a.cv.fst (show (a.u 0).1 < (a.v 0).1 by rw [a.l,a.r];norm_num)] with t pd h
  have ex (p : V) : a.motion.f t p = normMap (a.u t) (a.v t) p :=
    (normMap_eq_rigidCS_angle (show 0 < dist2 (a.u t) (a.v t) from pd) (sub_nonneg.mpr h.le) _).symm
  rw [ex,ex]
  exact ⟨normMap_left _ _,normMap_right pd⟩
end AxisMove

def orbit (m : Motion) (b : V) (r : ℝ) : Motion where
  θ t := m.θ t + t/r
  v t := m.f t (b.1 - cos (t/r)*b.1 + sin (t/r)*b.2,b.2 - sin (t/r)*b.1 - cos (t/r)*b.2)
  a0 := by simp [m.a0]
  v0 := by simp
  ac := by have h := m.ac; fun_prop
  vc := by
    have a := m.ac
    have u := m.vc
    unfold Motion.f rigidCS
    fun_prop

theorem orbit_g (m : Motion) (b : V) (r t : ℝ) (p : Sites) :
    m.g t (spin b (t/r) p) = (orbit m b r).g t p := by
  funext i
  simp only [Motion.g,act,spin,ofP_toP,rotAround_eq_rigidCS,rigidCS_comp_angle]
  rfl

def frameTwo (b c : V) (r s : ℝ) : AxisMove where
  u t := leftEnd b (t/r)
  v t := rightEnd 1 c (t/s)
  l := by simp [leftEnd,rotAround,rot2]
  r := by simp [rightEnd,rotAround,rot2]
  cu := continuousAt_rotAround continuousAt_const (continuousAt_id.div_const _) continuousAt_const
  cv := continuousAt_rotAround continuousAt_const (continuousAt_id.div_const _) continuousAt_const

theorem orbit_ends (b c : V) (r s : ℝ) :
    let a := frameTwo b c r s
    ∀ᶠ t in 𝓝 (0:ℝ), (orbit a.motion b r).g t (pole 0) = pole 0 ∧
      (orbit a.motion c s).g t (pole 1) = pole (a.D t) := by
  intro a
  filter_upwards [a.normalize] with t h
  rw [← orbit_g,← orbit_g]
  constructor
  · funext i; exact congrArg toP h.1
  · funext i; exact congrArg toP h.2

theorem assemble_two {p q z : Sites} {xs ys : List Step} {D : ℝ}
    (a : DiskData p q) (b : DiskData q z) (pre : Part 0 a.x (pole 0) xs p)
    (lt : a.x < b.x) (post : Part b.x D z ys (pole D)) :
    ∃ cs, Measured (xs++a.cost::b.cost::ys) cs (pole 0) (pole D) ∧ cs.Pairwise (· ≤ ·) := by
  obtain ⟨cs,m,o,u⟩ := Part.post b post
  have low : ∀ y ∈ cs, a.x ≤ y := fun y hy => lt.le.trans (u y hy)
  obtain ⟨ds,v,w,_⟩ := pre.prepend (.next a m) (List.pairwise_cons.mpr ⟨low,o⟩) (by simpa using low)
  exact ⟨ds,v,w⟩

theorem slice_bound {l r : ℝ} {p q : Sites} {xs : List Step} (h : Slice l r p xs q) : l < r := by
  induction h with
  | nil lt => exact lt
  | cons _ _ lt _ _ ih => exact lt.trans ih

theorem guard {l r : ℝ} {p q : Sites} {xs : List Step} (h : Slice l r p xs q)
    (m : Motion) (sp : xs ≠ [] → SplitGate p) (sq : xs ≠ [] → SplitGate q) :
    ∀ᶠ t in 𝓝 (0:ℝ), Signed (m.g t p) ↔ Signed (m.g t q) := by
  by_cases ne : xs = []
  · subst xs;cases h; exact Eventually.of_forall fun _ => Iff.rfl
  filter_upwards [m.sign (sp ne),m.sign (sq ne)] with _ a b using iff_of_true a b


end
end DT.Turn

