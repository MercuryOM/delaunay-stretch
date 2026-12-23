import Bend
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

def Gain (xs ys : List Step) (s : Step) (i : Bool) : Prop :=
  (∃ δ dp dm : ℝ,
    advance s (finish xs (flat 0)) i + 2*|δ| ≤ finish xs (flat 0) i + s.rail i ∧
    Fits (xs ++ swapArc s i δ::ys) dp ∧ Fits (xs ++ swapArc s i (-δ)::ys) dm ∧
    dp+dm < 2) ∨
  (∃ δ d : ℝ, 0 < δ ∧
    advance s (finish xs (flat 0)) i + δ ≤ finish xs (flat 0) i + s.rail i ∧
    Fits (xs ++ trimArc s i δ::ys) d ∧ d < 1)

variable {p q : Sites} {xs ys : List Step} {d : DiskData p q} {U : ℝ}

namespace Touch
theorem strict_drop {xs ys : List Step} {U : ℝ} (h : Touch d)
    (c : Cut xs ys d) (mn : Minimal (xs ++ d.cost::ys).length U)
    (bad : U < price (xs ++ d.cost::ys))
    (sl : advance d.cost (finish xs (flat 0)) false < finish xs (flat 0) false + d.cost.rail false) :
    ∃ δ D : ℝ, 0 < δ ∧
      advance d.cost (finish xs (flat 0)) false + δ ≤ finish xs (flat 0) false + d.cost.rail false ∧
      Fits (xs ++ trimArc d.cost false δ::ys) D ∧ D < 1 := by
  have f := sweep_fit c h.patch mn bad (fun _ => 0) continuousAt_const rfl
  have t := turn_single (ofP (p true)) h.hp.1
  have room := eventually_arcLen_drop_mem_Ioo (half_toll_pos_of_splitGate h.hp)
    (half_toll_pos_of_splitGate h.hq) h.angles (sub_pos.mpr sl)
  obtain ⟨a,dlt,⟨pos,small⟩,ff⟩ := (t.and (room.and (f.filter_mono nhdsWithin_le_nhds))).exists
  have b := (lt_sub_iff_add_lt.mp (show dropAt d a < _ from small))
  refine ⟨dropAt d a,_,pos,by linarith,ff ?_,dlt⟩
  refine edit_price xs ys d.cost (trimArc d.cost false (dropAt d a)) 0 dist_nonneg rfl ?_
  intro i
  cases i
  · simp only [trimArc,ite_true];linarith
  · simp only [trimArc,Bool.true_eq_false,ite_false,add_zero]
    exact (tight _ d.cost dist_nonneg).2 true
end Touch
theorem ordinary_gain (h : Cut xs ys d) (pos : ∀ i, 0 < d.cost.rail i)
    (hx : 0 < d.x) (hx1 : d.x < 1)
    (mn : Minimal (xs ++ d.cost::ys).length U)
    (bad : U < price (xs ++ d.cost::ys)) (i : Bool)
    (sl : advance d.cost (finish xs (flat 0)) i < finish xs (flat 0) i + d.cost.rail i) :
    Gain xs ys d.cost i := by
  let a := advance d.cost (finish xs (flat 0)) i
  let b := finish xs (flat 0) i + d.cost.rail i
  let j := swing d i
  have room : ∀ᶠ t in 𝓝 (0:ℝ), a + 2*|d.r*t| < b :=
    (show ContinuousAt (fun t : ℝ => a + 2*|d.r*t|) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using (show a < b from sl)))
  have ok := sweep_fit h (shiftPatch h.good pos i) mn bad (fun t => d.r*t)
    (by fun_prop) (by ring)
  have both : ∀ᶠ t in 𝓝[>] (0:ℝ), j.D t + j.D (-t) < 2 := by
    have aux := turn_pair (center d) hx hx1
    cases i <;> simp only [j,Hinge.D,swing,Bool.false_eq_true,ite_false,ite_true,neg_neg]
    · simpa only [add_comm] using aux
    · exact aux
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by simpa using (show ContinuousAt (fun t : ℝ => -t) 0 by fun_prop).tendsto
  obtain ⟨t,lt,r,fp,fm⟩ := (both.and ((room.and (ok.and (neg.eventually ok))).filter_mono nhdsWithin_le_nhds)).exists
  refine .inl ⟨d.r*t,j.D t,j.D (-t),r.le,?_,?_,lt⟩
  · apply fp
    refine slack_edit xs ys d.cost (swapArc d.cost i _) i _ dist_nonneg rfl ?_ (by simp [swapArc]) (by cases i <;> simp [swapArc])
    change a + 2*(d.r*t) ≤ b
    linarith [le_abs_self (d.r*t)]
  · rw [← mul_neg]
    apply fm
    refine slack_edit xs ys d.cost (swapArc d.cost i _) i _ dist_nonneg rfl ?_ (by simp [swapArc]) (by cases i <;> simp [swapArc])
    change a + 2*(d.r*(-t)) ≤ b
    linarith [neg_le_abs (d.r*t)]
theorem mirror_gain (c : Cut xs ys d) (mn : Minimal (xs ++ d.cost::ys).length U)
    (hp : SplitGate p) (hq : SplitGate q)
    (bad : U < price (xs ++ d.cost::ys)) (top : 0 < d.cost.rail true) (bot : d.cost.rail false = 0)
    (sl : advance d.cost (finish xs (flat 0)) true < finish xs (flat 0) true + d.cost.rail true) :
    Gain xs ys d.cost true := by
  have touch : Touch (flipDisk d) := ⟨Good_flipDisk c.good,SplitGate_flipSites hp,
    SplitGate_flipSites hq,by simpa using bot,by simpa using top⟩
  have sf : finish (flipSteps xs) (flat 0) = fun i => finish xs (flat 0) (!i) :=
    funext (flip_finish xs (flat 0))
  have small : Minimal (flipSteps xs ++ (flipDisk d).cost :: flipSteps ys).length U := by
    simpa using mn
  have big : U < price (flipSteps xs ++ (flipDisk d).cost :: flipSteps ys) := by
    simpa using (bad.trans_eq (flip_price (xs ++ d.cost::ys)).symm)
  obtain ⟨δ,D,pos,le,f,b⟩ := touch.strict_drop c.mirror small big (by rw [sf,flipDisk_cost];exact sl)
  rw [sf,flipDisk_cost] at le
  rw [flipDisk_cost] at f
  exact .inr ⟨δ,D,pos,le,fits_trim_lower_of_upper f,b⟩

theorem can_gain {s : Step} (chain : StrictRun 0 (xs ++ s::ys) 1)
    (mn : Minimal (xs ++ s::ys).length U) (bad : U < price (xs ++ s::ys))
    (i : Bool) (pos : 0 < s.rail i)
    (sl : advance s (finish xs (flat 0)) i < finish xs (flat 0) i + s.rail i) :
    Gain xs ys s i := by
  obtain ⟨p,q,d,rfl,g,_,_,first,last,sp,sq,pre,post,_,_,_,_,_,_,hx,hx1⟩ :=
    Lean18B.split_unit chain
  have c : Cut xs ys d := ⟨g,sp,sq,pre,post⟩
  by_cases a : 0 < d.cost.rail (!i)
  · have h := ordinary_gain c (by intro j; cases i <;> cases j <;> first | exact pos | exact a) hx hx1 mn bad i sl
    exact h
  have z : d.cost.rail (!i) = 0 :=
    le_antisymm (le_of_not_gt a) (mul_nonneg d.hr (sub_nonneg.mpr (d.order _)))
  have eq : p (!i) = q (!i) := dist_le_zero.mp ((Lean16B.dist_le_rail d (!i)).trans z.le)
  have nz {v : Sites} (h : SplitGate v) : v (!i) 1 ≠ 0 := by
    cases i
    · exact h.1.ne'
    · exact h.2.ne
  have hp : SplitGate p := by
    apply sp
    intro e
    have ne : ys ≠ [] := by
      intro k
      rw [(first e).1,(last k).1] at eq
      have ef : (0:ℝ) = 1 := congrArg (fun a : P => a 0) eq
      exact zero_ne_one ef
    apply nz (sq ne)
    rw [← eq,(first e).1];rfl
  have hq : SplitGate q := by
    apply sq
    intro e
    apply nz hp
    rw [eq,(last e).1];rfl
  cases i
  · exact .inr (Touch.strict_drop ⟨g,hp,hq,z,pos⟩ c mn bad sl)
  · exact mirror_gain c mn hp hq bad pos z sl

theorem max_balanced {ss : List Step} (run : StrictRun 0 ss 1)
    (mn : Minimal ss.length U) (bad : U < price ss)
    (mx : ∀ us, StrictRun 0 us 1 → us.length = ss.length → price us ≤ price ss) :
    price ss = total ss := by
  by_contra ne
  obtain ⟨as,s,bs,i,rfl,g,pos,sl⟩ := live_rail run ne
  have m : ∀ us, StrictRun 0 us 1 → us.length = (as++s::bs).length →
      DT.Penalty.score 0 us ≤ DT.Penalty.score 0 (as++s::bs) := by simpa [DT.Penalty.score] using mx
  have hq : 0 < DT.Penalty.score 0 (as++s::bs) := by
    simp only [DT.Penalty.score,zero_mul,sub_zero]
    linarith [mn.1,Real.pi_pos]
  rcases can_gain run mn bad i pos sl with ⟨δ,x,y,r,a,b,k⟩|⟨δ,D,_,r,f,k⟩
  · exact (not_le_of_gt k) (no_pair m hq g r a b)
  have u := compare_fit m f
  have e := edit_price as bs s (trimArc s i δ) 0 g rfl (by
    intro j
    by_cases hj : j = i
    · subst j
      simp only [trimArc,ite_true];linarith
    · simp only [trimArc,if_neg hj,add_zero]
      exact (tight _ s g).2 j)
  have b := mul_lt_mul_of_pos_right k hq
  simp only [DT.Penalty.score,zero_mul,sub_zero] at u b
  linarith
#print axioms max_balanced
end
end DT.Turn
