import Clean
open Real
namespace DT.Ladder
noncomputable section
inductive StrictTail : ℝ → Sites → List Step → ℝ → Prop
| last {x : ℝ} {p q : Sites} (d : DiskData p q) :
    x < d.x → atX p < d.rightX →
    StrictTail x p [d.resetRight.cost] d.rightX
| next {x v : ℝ} {p q : Sites} {ss : List Step} (d : DiskData p q) :
    x < d.x → SplitGate q → atX p < atX q → StrictTail d.x q ss v →
    StrictTail x p (d.cost::ss) v

inductive StrictRun : ℝ → List Step → ℝ → Prop
| first {v : ℝ} {p q : Sites} {ss : List Step} (d : DiskData p q) :
    SplitGate q → d.leftX < atX q → StrictTail d.x q ss v →
    StrictRun d.leftX (d.resetLeft.cost::ss) v

variable {a b : Tile} {mid : List Tile} {u v : Port} {x : ℝ}

theorem peel {ds : List Tile} (h : Tape true (a::ds) u v) (ne : ds ≠ []) :
    u=a.src ∧ SplitGate a.dst.pt ∧ Tape true ds a.dst v := by
  cases h with
  | single => exact (ne rfl).elim
  | cons d op tail => exact ⟨rfl,a.d.stop_sign (op rfl),tail⟩

theorem strict_tail (t : Tape true (mid++[b]) u v) (start : SplitGate u.pt)
    (order : Strong (mid++[b])) (lower : ∀ d ∈ mid++[b], x < d.d.x)
    (rise : ∀ d ∈ mid++[b], Rising d.src.pt d.dst.pt) :
    StrictTail x u.pt (extend ((mid++[b]).map Tile.bill) (flat 0) b.cell.c) b.d.rightX := by
  induction mid generalizing u x with
  | nil =>
    simp only [List.nil_append] at t
    cases t with
    | single =>
      have H := StrictTail.last b.d (lower b (by simp)) ((b.bounds.1 start).2)
      rw [endcost] at H
      exact H
    | cons _ _ rest => exact (rest.ne rfl).elim
  | cons d ds ih =>
    obtain ⟨rfl,op,rest⟩ := peel (a:=d) (ds:=ds++[b]) t (by simp)
    obtain ⟨lo,ord⟩ := List.pairwise_cons.mp order
    have tail := ih rest op ord lo (fun z hz => rise z (List.mem_cons_of_mem _ hz))
    have join := StrictTail.next d.d (lower d (by simp)) op (rise d (by simp) start op) tail
    cases ds <;> simpa [extend,flat,Tile.bill] using join

theorem strict_restored (t : Tape true (a::(mid++[b])) u v)
    (c : Clean (a::(mid++[b]))) :
    StrictRun a.d.leftX (restore a b mid) b.d.rightX := by
  obtain ⟨_,op,tail⟩ := peel t (by simp)
  obtain ⟨lo,ord⟩ := List.pairwise_cons.mp c.1
  have rest := strict_tail tail op ord lo (fun z hz => c.2.2 z (List.mem_cons_of_mem _ hz))
  have join := StrictRun.first a.d op (a.bounds.2 op).1 rest
  rw [startcost] at join
  cases mid <;> simpa [restore,extend] using join

theorem reduce_strict {cs : List ℝ} {ss : List Step} {l r U : ℝ}
    (hu : π/2 ≤ U) (g : Measured ss cs (pole l) (pole r))
    (order : cs.Pairwise (· ≤ ·)) (fail : U*(r-l) < price ss) :
    ∃ L R ys, StrictRun L ys R ∧ ys.length ≤ ss.length ∧ U*(R-L) < price ys := by
  have zero : Gate (flat 0) (toll (pole l)) := by intro i;simp [flat,toll,pole]
  obtain ⟨ts,hz,chain,cost,rank,back⟩ := get_tape g (flat 0) zero
  rw [← rank] at order
  have weak : Weak ts := List.pairwise_map.mp order
  let A := portOf (pole l) (flat 0) zero
  let B := portOf (pole r) (finish ss (flat 0)) hz
  have lm : Mark A true := ⟨rfl,fun _ _ => le_rfl⟩
  have rm : Mark B true := ⟨rfl,fun _ _ => le_rfl⟩
  have ex : Excess U A B true true := by
    change U*(r-l) < finish ss (flat 0) true - 0
    rw [sub_zero]
    exact fail.trans_le (min_le_left _ _)
  obtain ⟨ys,p,q,i,j,t,good,two,ml,mr,bad,result⟩ := trim hu chain weak back lm rm ex
  obtain ⟨a,b,mid,e,gt⟩ := lift_block t two ml mr bad
  subst ys
  obtain ⟨rfl,rfl⟩ := tape_ends t
  have length : ts.length=ss.length := by rw [← cost,List.length_map]
  refine ⟨_,_,_,strict_restored t good,?_,gt⟩
  have h : (a::(mid++[b])).length ≤ ts.length := result.elim (fun e => le_of_eq (congrArg List.length e)) le_of_lt
  simpa only [restore,extend_length,List.length_map,← length] using h
#print axioms strict_restored
#print axioms reduce_strict
end
end DT.Ladder
