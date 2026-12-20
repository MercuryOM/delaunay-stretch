import Ordinary
import Trim
import Lean18B
import Lean18H
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

theorem flip_finish (xs : List Step) (p : Pair) (i : Bool) :
    finish (flipSteps xs) (fun j => p (!j)) i = finish xs p (!i) := by
  induction xs generalizing p with
  | nil => rfl
  | cons s ss ih =>
    have a : advance (flipStep s) (fun j => p (!j)) = fun j => advance s p (!j) := by
      funext j; rfl
    simp only [flipSteps_cons,finish,a,ih]

theorem flip_price (xs : List Step) : price (flipSteps xs) = price xs := by
  unfold price
  rw [show finish (flipSteps xs) (flat 0) true = finish xs (flat 0) false from flip_finish xs (flat 0) true,
      show finish (flipSteps xs) (flat 0) false = finish xs (flat 0) true from flip_finish xs (flat 0) false,min_comm]

variable {p q : Sites} {xs ys : List Step} {d : DiskData p q} {U : ℝ}

theorem Cut.mirror (h : Cut xs ys d) : Cut (flipSteps xs) (flipSteps ys) (flipDisk d) := by
  refine ⟨Good_flipDisk h.good,fun ne => SplitGate_flipSites (h.sp ?_),
    fun ne => SplitGate_flipSites (h.sq ?_),?_,?_⟩
  · exact fun e => ne (by rw [e,flipSteps_nil])
  · exact fun e => ne (by rw [e,flipSteps_nil])
  · have u := h.left.flip; rw [flipSites_pole] at u; exact u
  · have u := h.right.flip; rw [flipSites_pole] at u; exact u

theorem mirror_edit (c : Cut xs ys d) (mn : Minimal (xs ++ d.cost::ys).length U)
    (hp : SplitGate p) (hq : SplitGate q)
    (bad : U < price (xs ++ d.cost::ys)) (top : 0 < d.cost.rail true) (bot : d.cost.rail false = 0)
    (sl : advance d.cost (finish xs (flat 0)) true < finish xs (flat 0) true + d.cost.rail true) :
    CanImprove xs ys d.cost true := by
  have touch : Touch (flipDisk d) := ⟨Good_flipDisk c.good,SplitGate_flipSites hp,
    SplitGate_flipSites hq,by simpa using bot,by simpa using top⟩
  have sf : finish (flipSteps xs) (flat 0) = fun i => finish xs (flat 0) (!i) :=
    funext (flip_finish xs (flat 0))
  have small : Minimal (flipSteps xs ++ (flipDisk d).cost :: flipSteps ys).length U := by
    simpa using mn
  have big : U < price (flipSteps xs ++ (flipDisk d).cost :: flipSteps ys) := by
    simpa using (bad.trans_eq (flip_price (xs ++ d.cost::ys)).symm)
  obtain ⟨δ,D,pos,le,f,b⟩ := touch.possible c.mirror small big (by rw [sf,flipDisk_cost];exact sl)
  rw [sf,flipDisk_cost] at le
  rw [flipDisk_cost] at f
  exact .inr ⟨δ,D,pos,le,fits_trim_lower_of_upper f,b⟩

theorem can_edit {s : Step} (chain : StrictRun 0 (xs ++ s::ys) 1)
    (mn : Minimal (xs ++ s::ys).length U) (bad : U < price (xs ++ s::ys))
    (i : Bool) (pos : 0 < s.rail i)
    (sl : advance s (finish xs (flat 0)) i < finish xs (flat 0) i + s.rail i) :
    CanImprove xs ys s i := by
  obtain ⟨p,q,d,rfl,g,_,_,first,last,sp,sq,pre,post,_,_,_,_,_,_,hx,hx1⟩ :=
    Lean18B.split_unit chain
  have c : Cut xs ys d := ⟨g,sp,sq,pre,post⟩
  by_cases a : 0 < d.cost.rail (!i)
  · exact ordinary c (by intro j; cases i <;> cases j <;> first | exact pos | exact a) hx hx1 mn bad i sl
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
  · exact .inr (Touch.possible ⟨g,hp,hq,z,pos⟩ c mn bad sl)
  · exact mirror_edit c mn hp hq bad pos z sl

theorem balanced_maximum {N : ℕ} (hu : π/2 ≤ U)
    (ih : ∀ L R ys, StrictRun L ys R → ys.length < N → price ys ≤ U * (R - L))
    (bad : ∃ xs, StrictRun 0 xs 1 ∧ xs.length = N ∧ U < price xs) :
    ∃ zs, StrictRun 0 zs 1 ∧ zs.length = N ∧ U < price zs ∧ price zs = total zs ∧
      ∀ us, StrictRun 0 us 1 → us.length = N → price us = total us → price us ≤ price zs := by
  rcases reduction hu ih bad with done | ⟨xs,ys,s,i,h,len,b,pos,sl,no⟩
  · exact done
  · exact (no (can_edit h (by rw [len]; exact ⟨hu,ih⟩) b i pos sl)).elim

#print axioms can_edit
#print axioms balanced_maximum

end
end DT.Turn

