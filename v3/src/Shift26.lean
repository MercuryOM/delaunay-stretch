import Disk26
import Template20
open Real Set Filter Topology Metric DT
open scoped RealInnerProductSpace Classical
namespace DT.GP26
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1800000

open DT.Lean13K DT.Layer20
abbrev Idx := RealConfigIdx
def tip (D : RealConfigJointData) (i : Idx) := (D.F i).atAngle (D.apex i)
def circle (D : RealConfigJointData) (i : Idx) := arcTarget (D.F i) (D.l i) (D.r i) (D.apex i)
def Outer (D : RealConfigJointData) (i : Idx) (x : P) := (D.F i).r < dist (D.F i).center x
def Rim (D : RealConfigJointData) (i : Idx) (x : P) := dist (D.F i).center x = (D.F i).r
structure Separated (D : RealConfigJointData) : Prop where
  incl : ∀ i, circle D i ⊆ D.K
  apart : ∀ {i j}, i ≠ j → Outer D i (tip D j)
  rt : ∀ i, D.E ≠ tip D i
  lt : ∀ i, mirrorX D.E ≠ tip D i

variable {D : RealConfigJointData} {i j : Idx} {x y : P}
lemma rim_tip (D : RealConfigJointData) (i : Idx) : Rim D i (tip D i) :=
  CircleChart.dist_center_atAngle _ _
lemma Separated.injective (m : Separated D) : Function.Injective (tip D) := by
  intro i j k
  by_contra n
  have u := m.apart n
  rw [← k] at u
  exact (rim_tip D i).not_gt u

def aim (D : RealConfigJointData) (x : P) : P :=
  if h : ∃ i, tip D i = x then (D.F h.choose).center else x
lemma aim_tip (m : Separated D) (i : Idx) : aim D (tip D i) = (D.F i).center := by
  have h : ∃ j, tip D j = tip D i := ⟨i,rfl⟩
  rw [aim,dif_pos h,m.injective h.choose_spec]
lemma aim_same (D : RealConfigJointData) {x : P} (e : ∀ i, x ≠ tip D i) :
    aim D x = x := dif_neg (fun ⟨i,h⟩ => e i h.symm)
def move (D : RealConfigJointData) := slide id (aim D)
lemma move_lim (D : RealConfigJointData) (x : P) :
    Tendsto (fun t => move D t x) (𝓝[>] 0) (𝓝 x) := slide_lim _ _ _
lemma move_fixed (D : RealConfigJointData) {x : P} (e : ∀ i, x ≠ tip D i) (t : ℝ) :
    move D t x = x := by simp [move,slide,aim_same D e]
lemma move_in (m : Separated D) (i : Idx) {t : ℝ} (k : t ∈ Ioo (0:ℝ) 1) :
    dist (D.F i).center (move D t (tip D i)) < (D.F i).r := by
  let a := tip D i
  let o := (D.F i).center
  have e : o-move D t (tip D i) = (1-t) • (o-a) := by
    simp only [move,slide,id_eq,aim_tip m];unfold o a;module
  rw [dist_eq_norm,e,norm_smul,← dist_eq_norm o a,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr k.2)]
  rw [show dist o a = (D.F i).r from rim_tip _ _]
  simpa using mul_lt_mul_of_pos_right (show 1-t < 1 by linarith [k.1]) (D.F i).pos

lemma rim_clear (m : Separated D) (i : Idx) (z : P) (h : Rim D i z) (k : z ≠ tip D i) :
    ∀ j, z ≠ tip D j := by
  intro j r
  have a : i ≠ j := fun u => k (u ▸ r)
  exact h.not_gt (by rw [r];exact m.apart a)

lemma keep_out (m : Separated D) {S : Finset P} (v : (S:Set P) ⊆ D.K) (i : Idx) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ S, z ≠ tip D i →
      (D.F i).r ≤ dist (D.F i).center (move D t z) := by
  rw [Finset.eventually_all]
  intro z hz
  rcases ((D.global_empty_all i).1 z (v hz)).eq_or_lt with e|e
  · exact Eventually.of_forall (fun t n => by rw [move_fixed D (rim_clear m i z e.symm n)];exact e.le)
  exact ((tendsto_const_nhds.dist (move_lim D z)).eventually (lt_mem_nhds e)).mono
    (fun t a _ => a.le)

lemma strict_at (m : Separated D) {S : Finset P} (v : (S:Set P) ⊆ D.K)
    (i : Idx) {z : P} (k : Rim D i z) (n : z ≠ tip D i) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Strict S (move D t) (tip D i) z := by
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ w ∈ S, w ≠ z → move D t w ≠ move D t z := by
    rw [Finset.eventually_all]
    intro w l
    by_cases g : w = z
    · exact Eventually.of_forall (fun _ q => (q g).elim)
    exact ((move_lim D w).dist (move_lim D z)).eventually (lt_mem_nhds (dist_pos.mpr g)) |>.mono
      fun _ r _ => dist_pos.mp r
  have f : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [e,keep_out m v i,self_mem_nhdsWithin,f] with t g h r s
  have a : dist (D.F i).center (move D t z) = (D.F i).r := by
    rw [move_fixed D (rim_clear m i z k n)];exact k
  have b := (move_in m i (t:=t) ⟨r,s⟩).trans_eq a.symm
  obtain ⟨c,l,q⟩ := disk_homothety b
  refine ⟨fun j => b.ne (congrArg _ j),c,l,fun w hw d u => q _ (g w hw u) ?_⟩
  exact a.le.trans (h w hw d)
#print axioms strict_at

end
end DT.GP26

