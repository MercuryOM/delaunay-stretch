import TwoSweep
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

open DT.Lean18R
variable {p q z : Sites} {xs ys : List Step} {a : DiskData p q} {b : DiskData q z} {U : ℝ}

def Loose (xs : List Step) (s : Step) :=
  |advance s (finish xs (flat 0)) true - advance s (finish xs (flat 0)) false| < s.gate

theorem two_no_drop (h : Adj xs ys a b) (pa : ∀ i, 0 < a.cost.rail i) (pb : ∀ i, 0 < b.cost.rail i)
    (w : Worst U (xs ++ a.cost::b.cost::ys)) (lo : Loose xs a.cost) :
    ∀ᶠ t in 𝓝 (0:ℝ), 1 ≤ twoDist (center a) (center b) 1 a.r b.r t := by
  obtain ⟨run,mn,gt,bal,mx⟩ := w
  have co := (continuous_twoDist (center a) (center b) 1 a.r b.r).continuousAt (x:=0)
  have small := (show ContinuousAt (fun t => U*(twoDist (center a) (center b) 1 a.r b.r t-0)) 0 from
    continuousAt_const.mul (co.sub continuousAt_const)).eventually
    (gt_mem_nhds (show U*(twoDist (center a) (center b) 1 a.r b.r 0-0) < price (xs ++ a.cost::b.cost::ys)
      by simpa only [twoDist_zero _ _ zero_lt_one,sub_zero,mul_one] using gt))
  filter_upwards [two_sweep h pa pb,small,
    price_editTwo_ev xs a.cost b.cost ys (balanced_tight_at run bal) lo] with t e lt cost
  obtain ⟨cs,ms,order⟩ := e
  have r := minimal_bad_strict mn.1 ms order (lt.trans_eq cost.1.symm)
    (fun L R ss c l => mn.2 L R ss c (by simpa [editTwo] using l))
  obtain ⟨us,hu,len,eq⟩ := normalized r
  have best := mx us hu (by simpa [editTwo] using len)
  rw [sub_zero,cost.1] at eq
  have u := mn.1
  have pos : 0 < price us := by
    by_contra! le
    have x := mul_nonpos_of_nonneg_of_nonpos (endpoint_lt r).le le
    linarith [Real.pi_pos]
  exact le_of_mul_le_mul_right (by rw [one_mul,← eq];exact best) pos

theorem ordinary_not_loose (h : Adj xs ys a b) (pa : ∀ i, 0 < a.cost.rail i)
    (pb : ∀ i, 0 < b.cost.rail i) (w : Worst U (xs ++ a.cost::b.cost::ys)) :
    ¬ Loose xs a.cost := by
  intro lo
  have ok := two_no_drop h pa pb w lo
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) :=
    by simpa using (show ContinuousAt (fun t : ℝ => -t) 0 by fun_prop).tendsto
  have pair := twoDist_finite_diff_lt (center a) (center b) (slice_bound h.left)
    h.lt (slice_bound h.right) h.ga.1 h.gb.1
  have impossible : ∀ᶠ t in 𝓝[≠] (0:ℝ), False := by
    filter_upwards [nhdsWithin_le_nhds ok,nhdsWithin_le_nhds (neg.eventually ok),
      nhdsWithin_le_nhds pair,self_mem_nhdsWithin] with t e f g ne
    have u := g ne
    linarith
  exact impossible.exists.choose_spec

theorem slice_head {l r : ℝ} {s : Step} (u : Slice l r q (s::ys) z) :
    ∃ v, ∃ d : DiskData q v, s = d.cost ∧ Good d ∧ l < d.x ∧ (ys ≠ [] → SplitGate v) ∧
      Slice d.x r v ys z := by
  cases u with
  | cons d g lt k rest => exact ⟨_,d,rfl,g,lt,k,rest⟩

theorem loose_forces_contact {s t : Step} (w : Worst U (xs ++ s::t::ys)) (lo : Loose xs s) :
    (∃ i, s.rail i = 0) ∨ (∃ i, t.rail i = 0) := by
  obtain ⟨p,q,d,rfl,g,_,_,_,_,sp,sq,pre,post,_⟩ := Lean18B.split_unit w.1
  obtain ⟨z,b,rfl,gb,lt,sz,post'⟩ := slice_head post
  have h : Adj xs ys d b := ⟨g,gb,pre,post',lt,sp,sq (by simp),sz⟩
  by_contra! pos
  exact ordinary_not_loose h
    (fun i => lt_of_le_of_ne (mul_nonneg d.hr (sub_nonneg.mpr (d.order i))) (pos.1 i).symm)
    (fun i => lt_of_le_of_ne (mul_nonneg b.hr (sub_nonneg.mpr (b.order i))) (pos.2 i).symm) w lo

#print axioms loose_forces_contact

end
end DT.Turn

