import SameGate
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

open DT.Lean18B

theorem rail_live {xs ys : List Step} {s : Step} (run : StrictRun 0 (xs++s::ys) 1)
    (i : Bool) (z : s.rail i = 0) : 0 < s.rail (!i) := by
  obtain ⟨p,q,d,rfl,_,_,_,_,_,_,_,_,_,lt,_⟩ := split_unit run
  by_contra! a
  have eq : p = q := by
    funext j
    apply dist_le_zero.mp
    apply (Lean16B.dist_le_rail d j).trans
    cases i <;> cases j <;> first | exact z.le | exact a
  rw [eq] at lt
  exact (lt_irrefl _ lt)

theorem flip_worst {ss : List Step} {U : ℝ} (h : Worst U ss) : Worst U (flipSteps ss) := by
  obtain ⟨run,mn,bad,_,mx⟩ := h
  have r := StrictRun.flip run
  have m : Minimal (flipSteps ss).length U := by rwa [flipSteps_length]
  have b := bad.trans_eq (flip_price ss).symm
  have best : ∀ us, StrictRun 0 us 1 → us.length = (flipSteps ss).length → price us ≤ price (flipSteps ss) :=
    fun us g l => (mx us g (l.trans (flipSteps_length ss))).trans_eq (flip_price ss).symm
  exact ⟨r,m,b,max_balanced r m b best,best⟩

theorem loose_flip {xs : List Step} {s : Step} (lo : Loose xs s) :
    Loose (flipSteps xs) (flipStep s) := by
  have sf : finish (flipSteps xs) (flat 0) = fun i => finish xs (flat 0) (!i) :=
    funext (flip_finish xs (flat 0))
  unfold Loose
  rw [sf,abs_sub_comm]
  exact lo

variable {xs ys : List Step} {s t : Step} {U : ℝ}

theorem upper_pair_false (w : Worst U (xs++s::t::ys)) (lo : Loose xs s)
    (x : s.rail true = 0) (y : t.rail true = 0) : False := by
  have a := rail_live w.1 true x
  have b := rail_live (xs:=xs++[s]) (ys:=ys) (by simpa using w.1) true y
  obtain ⟨p,q,d,rfl,g,_,_,l,_,sp,sq,pre,post,_⟩ := split_unit w.1
  obtain ⟨z,e,rfl,ge,lt,sz,r⟩ := slice_head post
  have gate := sq (by simp)
  have hp : SplitGate p := by
    apply sp
    intro h
    have eq := upper_site_eq_of_rail_zero d g x
    have gt := gate.1
    rw [eq,(l h).1] at gt
    exact (lt_irrefl (0:ℝ)) gt
  have hz : SplitGate z := by
    apply sz
    intro h
    have eq := upper_site_eq_of_rail_zero e ge y
    have gt := gate.1
    rw [← eq] at gt
    have zz : z = pole 1 := by subst ys;cases r;rfl
    rw [zz] at gt
    exact (lt_irrefl (0:ℝ)) gt
  exact same_impossible ⟨g,ge,pre,r,lt,sp,gate,sz⟩ ⟨g,hp,gate,x,a⟩ ⟨ge,gate,hz,y,b⟩ w lo

theorem no_same (w : Worst U (xs++s::t::ys)) (lo : Loose xs s) (i : Bool)
    (x : s.rail i = 0) (y : t.rail i = 0) : False := by
  cases i
  · have u := flip_worst w
    rw [flipSteps_append,flipSteps_cons,flipSteps_cons] at u
    exact upper_pair_false u (loose_flip lo) x y
  · exact upper_pair_false w lo x y

def Regular (s : Step) := ∀ i, 0 < s.rail i

theorem classify_gate (w : Worst U (xs++s::t::ys)) (lo : Loose xs s) :
    (Regular s ∧ ∃ i, t.rail i = 0) ∨
    ((∃ i, s.rail i = 0) ∧ Regular t) ∨
    (∃ i, s.rail i = 0 ∧ t.rail (!i) = 0) := by
  have hr := w.1
  have ht : StrictRun 0 ((xs++[s]) ++ t::ys) 1 := by simpa using hr
  have reg {u v : List Step} {a : Step} (r : StrictRun 0 (u++a::v) 1)
      (ne : ¬ ∃ i, a.rail i = 0) : Regular a := by
    obtain ⟨_,_,d,rfl,_⟩ := split_unit r
    exact fun i => lt_of_le_of_ne (mul_nonneg d.hr (sub_nonneg.mpr (d.order i))) (fun e => ne ⟨i,e.symm⟩)
  by_cases x : ∃ i, s.rail i = 0
  · by_cases y : ∃ i, t.rail i = 0
    · obtain ⟨i,h⟩ := x
      obtain ⟨j,k⟩ := y
      have eq : j = (!i) := by
        have ne : i ≠ j := by rintro rfl;exact no_same w lo i h k
        cases i <;> cases j <;> simp_all
      exact .inr (.inr ⟨i,h,eq ▸ k⟩)
    · exact .inr (.inl ⟨x,reg ht y⟩)
  exact .inl ⟨reg hr x,(loose_forces_contact w lo).resolve_left x⟩
#print axioms classify_gate

end
end DT.Turn

