import Flex26
open Real Set Filter Topology Metric DT
open scoped RealInnerProductSpace Classical
namespace DT.GP26
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1800000

open DT.Lean13K DT.Layer20
variable {D : RealConfigJointData} {i j : Idx} {x y : P}
variable {T : ℕ → Mesh} {p q : P} {j' : ℕ → ℕ} {u v : ℕ → P}

lemma order (D : RealConfigJointData) (i : Idx) :
    D.r i < D.apex i ∧ D.apex i < D.l i + 2*π :=
  (realArc_order D.g D.hX_pos D.hX_width D.hlr₀ D.hrd₀ D.hdl₀ i).2
lemma arc (f : ∀ n, Frame D n (T n)) (i : Idx) {a c : ℝ}
    (ha : a ∈ Icc (D.l i) (D.r i)) (hc : c ∈ Icc (D.l i) (D.r i))
    (ac : a < c) : Barrier T ((D.F i).atAngle a) ((D.F i).atAngle c) := by
  let b := (a+c)/2
  have u : a < b := by unfold b;linarith
  have v : b < c := by unfold b;linarith
  have k := flex f i (t:=b) ⟨ha.1.trans_lt u,v.trans_le hc.2⟩
  exact ⟨_,_,fan_cross _ u v (hc.2.trans_lt (order D i).1)
    (by linarith [(order D i).2,ha.1]),k⟩

lemma pair (f : ∀ n, Frame D n (T n)) (i : Idx) {a c : ℝ}
    (ha : a ∈ Icc (D.l i) (D.r i)) (hc : c ∈ Icc (D.l i) (D.r i))
    (ac : a ≠ c) : Barrier T ((D.F i).atAngle a) ((D.F i).atAngle c) := by
  rcases ac.lt_or_gt with u|v
  · exact arc f i ha hc u
  exact barrier_reverse (arc f i hc ha v)

lemma crossed (f : ∀ n, Frame D n (T n)) (i : Idx) {t : ℝ}
    (k : t ∈ Ioo (D.l i) (D.r i)) (s : Crosses p q (tip D i) ((D.F i).atAngle t)) :
    Barrier T p q := by
  obtain ⟨u,v,r,w,e⟩ := flex f i k
  rcases proper_cut s.1 s.2 with m|m
  · exact ⟨_,_,m,u,v,r,w,e⟩
  exact ⟨_,_,m,v,u,w,r,e.mono fun n a => (T n).symm a⟩

lemma tag_right (f : ∀ n, Frame D n (T n)) (h : rightTag D p q) : Barrier T p q := by
  rcases h with ⟨a, c, ha, hc, hne, rfl, rfl⟩ | ⟨⟨t, ht, hcr⟩, _⟩ |
      ⟨j, a, c, ha, hc, hne, rfl, rfl⟩ | ⟨j, t, ht, hcr⟩
  · exact pair f .center ha hc hne
  · exact crossed f .center ht hcr
  · exact pair f (.right j) ha hc hne
  · exact crossed f (.right j) ht hcr

lemma tag_left (f : ∀ n, Frame D n (T n)) (h : leftTag D p q) : Barrier T p q := by
  rcases h with ⟨a, c, ha, hc, hne, rfl, rfl⟩ | ⟨⟨t, ht, hcr⟩, _⟩ |
      ⟨j, a, c, ha, hc, hne, rfl, rfl⟩ | ⟨j, t, ht, hcr⟩
  · exact pair f .center ha hc hne
  · exact crossed f .center ht hcr
  · exact pair f (.left j) ha hc hne
  · exact crossed f (.left j) ht hcr

lemma spine (b : BoundaryData D) : Spine D.K := by
  have a : Axial D.K 1 := by
    refine ⟨D.F_c.atAngle (π/2),subset_K b .center ?_,?_,?_⟩
    · exact Or.inr ⟨π/2,⟨by change π/2-2*D.X ≤ π/2;linarith [D.hX_pos],
                         by change π/2 ≤ π/2+2*D.X;linarith [D.hX_pos]⟩,rfl⟩
    · rw [D.F_c.x, D.hc_center, D.hc_r, Real.cos_pi_div_two];simp
    rw [D.F_c.y,D.hc_center,D.hc_r,Real.sin_pi_div_two];simp
  have c : Axial D.K (-1) :=
    ⟨zCorner,Or.inl (Or.inl (Or.inl (b.hCore_B (Or.inl rfl)))),by simp [zCorner],by simp [zCorner]⟩
  exact spine_of_sites a c (axial_guards_of_core D b.hguards_core)

lemma central (pk : p ∈ D.K) (px : p 0 ≠ 0) (w : ‖p‖^2 = 1) :
    ∃ t ∈ Icc (D.l .center) (D.r .center), (D.F .center).atAngle t = p := by
  have e : dist D.F_c.center p = D.F_c.r := by
    rw [D.hc_center,D.hc_r,dist_zero_left];nlinarith [norm_nonneg p]
  rcases (D.global_empty_all .center).2 p pk e with m|m
  · have y : p = D.F_c.atAngle (3*π/2) := m
    rw [y,centralCircle_atAngle_apex_eq_zCorner D.F_c D.hc_center D.hc_r] at px
    simp [zCorner] at px
  exact m

lemma opp (b : BoundaryData D) (f : ∀ n, Frame D n (T n))
    (pk : p ∈ D.K) (qk : q ∈ D.K) (px : p 0 < 0) (qx : 0 < q 0)
    {s : ℝ} {v : P} (c : Support D.K p q s v) : Barrier T p q := by
  have w := wings_of_core_and_E1 D b.hE1_lo b.hE1_hi b.hCore_wing
  obtain ⟨a,l⟩ := wing_tie (spine b) (w p pk px.ne) (w q qk qx.ne') px qx c
  obtain ⟨m,r,rfl⟩ := central pk px.ne a
  obtain ⟨n,u,rfl⟩ := central qk qx.ne' l
  apply pair f .center r u
  rintro rfl;linarith
#print axioms opp
#print axioms tag_left
#print axioms tag_right

end
end DT.GP26

