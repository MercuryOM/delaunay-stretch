import ReverseLocal
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

variable {xs ys : List Step} {s t : Step} {U : ℝ}

lemma ends_right {x : ℝ} {p : Sites} (h : Slice x 1 p ys (pole 1))
    (sp : ys ≠ [] → SplitGate p) : Ends p := by
  by_cases e : ys = []
  · subst ys;cases h; exact .inr ⟨1,rfl⟩
  exact .inl (sp e)

lemma share_left {p q : Sites} {d : DiskData p q} (g : Good d) (hp : Ends p)
    (hq : SplitGate q) (ht : d.cost.rail true = 0) : SplitGate p := by
  rcases hp with a|⟨x,rfl⟩
  · exact a
  · exact (Lean18Q.first_disk_cannot_upper_contact d hq ht).elim

lemma share_right {p q : Sites} {d : DiskData p q} (g : Good d) (hp : SplitGate p)
    (hq : Ends q) (ht : d.cost.rail true = 0) : SplitGate q := by
  have k := hp.1
  rw [← upper_site_eq_of_rail_zero d g ht] at k
  rcases hq with a|⟨x,rfl⟩
  · exact a
  · exact (lt_irrefl (0:ℝ) k).elim

theorem mixed_top (w : Worst U (xs++s::t::ys)) (lo : Loose xs s)
    (c : (s.rail true = 0 ∧ Regular t) ∨ (Regular s ∧ t.rail true = 0)) : False := by
  obtain ⟨p,q,d,rfl,g,hp,_,_,_,sp,sq,pre,post,_⟩ := Lean18B.split_unit w.1
  obtain ⟨z,e,rfl,ge,lt,sz,r⟩ := slice_head post
  have hq := sq (by simp)
  have hz := ends_right r sz
  have adj : Adj xs ys d e := ⟨g,ge,pre,r,lt,sp,hq,sz⟩
  have st := stable adj w lo (end_signed hp) (end_signed hz)
  rcases c with ⟨a,b⟩ | ⟨a,b⟩
  · have u := share_left g hp hq a
    have m : Mixed d e := ⟨⟨g,u,hq,a,rail_live w.1 true a⟩,ge,lt,b⟩
    exact m.impossible (end_signed hz) st
  · have u := share_right ge hq hz b
    have v : 0 < e.cost.rail false := rail_live (xs:=xs++[d.cost]) (ys:=ys) (by simpa using w.1) true b
    have m : Mixed (reverseD e) (reverseD d) :=
      ⟨⟨ge,u,hq,by simpa using b,by simpa using v⟩,g,neg_lt_neg lt,fun i => by rw [reverse_rail];exact a i⟩
    exact m.impossible (end_signed (s:=p) hp) (reverse_stable st)

lemma reg_flip {s : Step} (h : Regular s) : Regular (flipStep s) := fun i => h (!i)

theorem no_loose (w : Worst U (xs++s::t::ys)) : ¬ Loose xs s := by
  intro lo
  have m := flip_worst w
  rw [flipSteps_append,flipSteps_cons,flipSteps_cons] at m
  rcases only_mixed w lo with ⟨a,i,b⟩ | ⟨⟨i,a⟩,b⟩
  · cases i
    · exact mixed_top m (loose_flip lo) (.inr ⟨reg_flip a,b⟩)
    · exact mixed_top w lo (.inr ⟨a,b⟩)
  · cases i
    · exact mixed_top m (loose_flip lo) (.inl ⟨a,reg_flip b⟩)
    · exact mixed_top w lo (.inl ⟨a,b⟩)

theorem worst_saturated {ss : List Step} (w : Worst U ss) : Saturated ss := by
  obtain ⟨bs,hs,_,_,a⟩ := Lean18P.balanced_strictRun_sat_or_unsat w.1 w.2.2.2.1
  rcases a with sat|⟨j,l,r,lo,_⟩
  · exact ⟨bs,hs,sat⟩
  · cases j with
    | zero => omega
    | succ j =>
      obtain ⟨xs,s,t,ys,rfl,h,_⟩ := expose hs w j r lo
      exact (no_loose w h).elim

theorem saturated_witness (hu : π/2 ≤ U) (bad : ¬ Universal U) :
    ∃ ss, Worst U ss ∧ Saturated ss := by
  obtain ⟨ss,w⟩ := least_witness hu bad
  exact ⟨ss,w,worst_saturated w⟩

theorem upper_reduction (hu : π/2 ≤ U)
    (sat : ∀ ss, StrictRun 0 ss 1 → price ss = total ss → Saturated ss → price ss ≤ U) :
    Universal U := by
  by_contra bad
  obtain ⟨ss,w,h⟩ := saturated_witness hu bad
  exact (not_le_of_gt w.2.2.1) (sat ss w.1 w.2.2.2.1 h)

#print axioms no_loose
#print axioms worst_saturated
#print axioms saturated_witness
#print axioms upper_reduction

end
end DT.Turn

