import Shift26
open Real Set Filter Topology Metric DT
open scoped RealInnerProductSpace Classical
namespace DT.GP26
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1800000

open DT.Lean13K DT.Layer20
variable {D : RealConfigJointData} {i j : Idx} {x y : P}

abbrev coreArc (D : RealConfigJointData) := insert zCorner (cArc D.X '' Icc 0 1)
abbrev unitArc (D : RealConfigJointData) := arcTarget D.F₀ D.l₀ D.r₀ D.apex₀

theorem formula (D : RealConfigJointData) (i : Idx) :
    circle D i = match i with
      | .center => coreArc D ∪ mirrorX '' coreArc D
      | .right n => simIter D.E D.k n '' unitArc D
      | .left n => mirrorX '' (simIter D.E D.k n '' unitArc D) :=
  realArcTarget_eq_global D.F_c D.F₀ D.E D.hk0 D.hc_center D.hc_r D.hX_pos i

lemma left_eq (D : RealConfigJointData) (n : ℕ) :
    circle D (.left n) = mirrorX '' circle D (.right n) := by rw [formula,formula]

lemma on_rim {F : CircleChart} {l r a : ℝ} (h : x ∈ arcTarget F l r a) :
    dist F.center x = F.r := by
  rcases h with rfl|⟨t,_,rfl⟩ <;> exact CircleChart.dist_center_atAngle _ _

lemma tip_mem (D : RealConfigJointData) (i : Idx) : tip D i ∈ circle D i := Or.inl rfl
lemma right_pool (b : BoundaryData D) (n : ℕ) :
    circle D (.right n) ⊆ rightPool D := by
  rw [formula]
  exact fun _ h => Or.inl (mem_iUnion.mpr ⟨n, image_mono b.hT0_B h⟩)
lemma subset_K (b : BoundaryData D) (i : Idx) : circle D i ⊆ D.K := by
  cases i with
  | center =>
    rw [formula]
    have h : coreArc D ⊆ rightArm D.Core D.T0 D.E D.k := fun _ k => Or.inl (Or.inl (b.hCore_B k))
    exact union_subset_union h (image_mono h)
  | right n => exact (right_pool b n).trans (rightPool_sub_K D)
  | left n =>
    rw [left_eq]
    exact (image_mono (right_pool b n)).trans (leftPool_sub_K D)

lemma central_norm (h : x ∈ circle D .center) : ‖x‖ = 1 := by
  have k : dist D.F_c.center x = D.F_c.r := on_rim h
  rwa [D.hc_center,D.hc_r,dist_zero_left] at k

lemma right_spec (b : BoundaryData D) {n : ℕ} (h : x ∈ circle D (.right n)) :
    1 < ‖x‖ ∧ 0 < x 0 ∧ D.E ≠ x := by
  have w := rightPool_strict_outside_central D (right_pool b n h)
  rw [dist_zero_left] at w
  refine ⟨w,?_⟩
  rw [formula] at h
  obtain ⟨z,k,rfl⟩ := h
  have m := b.hT0_B k
  have p : 0 < dist D.E (simIter D.E D.k n z) := by
    rw [simIter_dist_fix D.hk0.le]
    apply mul_pos (pow_pos D.hk0 n)
    linarith [D.hT0_min _ m,D.hm0]
  refine ⟨?_,dist_pos.mp p⟩
  have a : dist D.E (simIter D.E D.k n z) < 0.75 := by
    rw [simIter_dist_fix D.hk0.le]
    have k1 := pow_le_one₀ D.hk0.le D.hk1.le (n:=n)
    linarith [mul_le_mul_of_nonneg_right k1 (dist_nonneg (x:=D.E) (y:=z)),D.hT0_max _ m,D.hm_hi]
  let y := simIter D.E D.k n z
  have q : (D.E 0-y 0)^2 ≤ dist D.E y ^ 2 := by
    rw [dist_eq_norm,norm2];simp only [PiLp.sub_apply];linarith [sq_nonneg (D.E 1-y 1)]
  change 0 < y 0
  change dist D.E y < 0.75 at a
  change 0 < dist D.E y at p
  nlinarith [D.hEx]

lemma left_spec (b : BoundaryData D) {n : ℕ} (h : x ∈ circle D (.left n)) :
    1 < ‖x‖ ∧ x 0 < 0 ∧ mirrorX D.E ≠ x := by
  rw [left_eq] at h
  obtain ⟨z,k,rfl⟩ := h
  obtain ⟨a,u,w⟩ := right_spec b k
  rw [mirrorX_norm,mirrorX_apply_zero]
  refine ⟨a,neg_lt_zero.mpr u,fun e => w ?_⟩
  simpa only [mirrorX_involutive] using congrArg mirrorX e

lemma no_lag (b : BoundaryData D) (z : P) (k : z ∈ unitArc D)
    (n : ℕ) (r : 0 < n) : simIter D.E D.k n z ∉ unitArc D := by
  intro h
  have e : dist D.F₀.center (simIter D.E D.k n z) = D.F₀.r := on_rim h
  have m := b.hT0_B k
  rcases eq_or_ne n 1 with rfl|s
  · exact (D.h0_T1 _ m).ne e.symm
  have v : D.k^n ≤ (0.038:ℝ)^2 :=
    (pow_le_pow_of_le_one D.hk0.le D.hk1.le (show 2 ≤ n by omega)).trans
      (pow_le_pow_left₀ D.hk0.le D.hk_hi.le 2)
  have a : dist D.E (simIter D.E D.k n z) < 1.8*D.m := by
    rw [simIter_dist_fix D.hk0.le]
    linarith [mul_le_mul_of_nonneg_right v (dist_nonneg (x:=D.E) (y:=z)), D.hT0_max _ m,D.hm0]
  linarith [D.hdiff,dist_triangle D.E (simIter D.E D.k n z) D.F₀.center,
    dist_comm D.F₀.center (simIter D.E D.k n z)]

lemma right_unique (b : BoundaryData D) {m n : ℕ}
    (h : x ∈ circle D (.right m)) (k : x ∈ circle D (.right n)) : m = n := by
  wlog r : m ≤ n generalizing m n
  · exact (this k h (by omega)).symm
  by_contra a
  rw [formula] at h k
  obtain ⟨w,l,rfl⟩ := h
  obtain ⟨z,u,v⟩ := k
  rw [← Nat.add_sub_of_le r,simIter_add] at v
  have eq := simIter_injective D.E D.hk0 m v
  exact no_lag b z u (n-m) (by omega) (eq.symm ▸ l)
#print axioms right_unique

end
end DT.GP26

