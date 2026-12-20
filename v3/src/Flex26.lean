import Frame26
open Real Set Filter Topology Metric DT
open scoped RealInnerProductSpace Classical
namespace DT.GP26
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1800000

open DT.Lean13K DT.Layer20
variable {D : RealConfigJointData} {i j : Idx} {x y : P}
variable {T : ℕ → Mesh} {p q : P} {j' : ℕ → ℕ} {u v : ℕ → P}

lemma lim_close (h : ∀ᶠ n in atTop, dist (u n) p < 2*radius n) :
    Tendsto u atTop (𝓝 p) := by
  have l : Tendsto (fun n => 2*radius n) atTop (𝓝 0) := by simpa using radius_lim.const_mul 2
  exact tendsto_iff_dist_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
      (Eventually.of_forall (fun _ => dist_nonneg)) (h.mono (fun _ z => z.le)))

lemma sampled (f : ∀ n, Frame D n (T n)) : Sample T D.K := by
  intro z hz
  choose a m k using fun n => (f n).dense z hz
  exact ⟨a,m,lim_close (Eventually.of_forall k)⟩

lemma site_limit (b : BoundaryData D) (f : ∀ n, Frame D n (T n))
    (hj : StrictMono j') (h : ∀ n, u n ∈ (T (j' n)).sites) (m : Tendsto u atTop (𝓝 p)) :
    p ∈ D.K := by
  choose a k l using fun n => (f (j' n)).close _ (h n)
  have v : Tendsto a atTop (𝓝 p) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have r := (radius_lim.comp hj.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.mp m)
    rw [add_zero] at r
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r (fun _ => dist_nonneg) ?_
    intro n
    change dist (a n) p ≤ radius (j' n) + dist (u n) p
    linarith [l n,dist_triangle (a n) (u n) p,dist_comm (a n) (u n)]
  exact (compactK b).isClosed.mem_of_tendsto v (Eventually.of_forall k)

def Along (T : ℕ → Mesh) (x y : P) : Prop :=
  ∃ a w : ℕ → P, Tendsto a atTop (𝓝 x) ∧ Tendsto w atTop (𝓝 y) ∧
     ∀ᶠ n in atTop, (T n).edge (a n) (w n)

theorem flex (f : ∀ n, Frame D n (T n)) (i : Idx) {t : ℝ} (k : t ∈ Ioo (D.l i) (D.r i)) :
    Along T (tip D i) ((D.F i).atAngle t) := by
  let z := (D.F i).atAngle t
  have hz : z ∈ circle D i := Or.inr ⟨t,⟨k.1.le,k.2.le⟩,rfl⟩
  have n : z ≠ tip D i := by
    obtain ⟨_,r,d⟩ := realArc_order D.g D.hX_pos D.hX_width D.hlr₀ D.hrd₀ D.hdl₀ i
    change D.r i < D.apex i at r
    change D.apex i < D.l i + 2*π at d
    have g : 0 < turn ((D.F i).atAngle (D.l i)) z (tip D i) := order_turn _ k.1 (k.2.trans r) d
    intro e;rw [e] at g;unfold turn at g;linarith
  have v : ∀ᶠ m in atTop, ∃ x y, dist x (tip D i) < radius m ∧ dist y z < 2*radius m ∧ (T m).edge x y := by
    filter_upwards [activates i,radius_lim.eventually (gt_mem_nhds (dist_pos.mpr n))] with m a e
    exact (f m).guard i a z hz e.le
  let R (m : ℕ) (x y : P) := dist x (tip D i) < radius m ∧ dist y z < 2*radius m ∧ (T m).edge x y
  have a : ∀ m, ∃ x y, (∃ x y, R m x y) → R m x y := by
    intro m
    by_cases h : ∃ x y, R m x y
    · obtain ⟨x,y,w⟩ := h;exact ⟨x,y,fun _ => w⟩
    exact ⟨0,0,fun k => (h k).elim⟩
  choose u w hw using a
  have e : ∀ᶠ m in atTop, R m (u m) (w m) := v.mono hw
  refine ⟨u,w,lim_close ?_,lim_close (e.mono fun _ a => a.2.1),e.mono fun _ a => a.2.2⟩
  exact e.mono fun m a => by linarith [a.1,radius_pos m]
#print axioms sampled
#print axioms site_limit
#print axioms flex

end
end DT.GP26

