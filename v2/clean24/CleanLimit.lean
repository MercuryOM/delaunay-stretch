import Lean16C
open Real
namespace DT.Ladder
theorem tape_poles_strict {a b : Tile} {mid : List Tile} {u v : Port} {l r : ℝ}
    (t : Tape true (a::(mid++[b])) u v) (good : Clean (a::(mid++[b])))
    (left : u.pt = pole l) (right : v.pt = pole r) :
    StrictRun l ((a::(mid++[b])).map Tile.bill) r := by
  obtain ⟨rfl,rfl⟩ := tape_ends t
  have head {z : Tile} {ts : List Tile} {x y : Port} (tt : Tape true (z::ts) x y)
      (ne : ts ≠ []) : OpenPort z.dst := by
    cases tt with
    | single => exact (ne rfl).elim
    | cons _ h _ => exact h rfl
  have op := head t (by simp)
  have last {ts : List Tile} {w : Port} (h : Tape true (ts++[b]) w b.dst)
      (o : OpenPort w) : OpenPort b.src := by
    induction ts generalizing w with
    | nil =>
      simp only [List.nil_append] at h
      cases h with
      | single => exact o
      | cons _ _ rest => exact (rest.ne rfl).elim
    | cons c cs ih =>
      exact ih (peel h (by simp)).2.2 (head h (by simp))
  have ob := last (peel t (by simp)).2.2 op
  have ha : ∀ i, a.cell.a i = 0 := by
    intro i
    rcases a.cell.first i (by rw [left];rfl) with z|z
    · exact z
    · apply False.elim
      apply op i
      rw [← a.cell.still i (by linarith [a.cell.hb i,a.cell.hc i]),left];rfl
  have hb : ∀ i, b.cell.c i = 0 := by
    intro i
    rcases b.cell.last i (by rw [right];rfl) with z|z
    · apply False.elim
      apply ob i
      rw [b.cell.still i (by linarith [b.cell.ha i,b.cell.hb i]),right];rfl
    · exact z
  have L : a.d.leftX = l := by
    have e := a.cell.start_point true (ha true)
    rw [left] at e
    exact congrArg (fun p : P => p 0) e.symm
  have R : b.d.rightX = r := by
    have e := b.cell.finish_point true (hb true)
    rw [right] at e
    exact congrArg (fun p : P => p 0) e.symm
  have bg : b.bill.gate = 0 := by
    change toll b.dst.pt = 0
    rw [right];simp [toll,pole]
  have bst : (⟨b.bill.rail,0⟩ : Step) = b.bill := by rw [← bg]
  have ext0 (ts : List Tile) :
      extend ((ts++[b]).map Tile.bill) (flat 0) b.cell.c = (ts++[b]).map Tile.bill := by
    induction ts with
    | nil => simp [extend,flat,hb,bst]
    | cons d ds ih =>
      cases ds <;> simp [extend,flat,hb,bst] at ih ⊢
      exact ih
  have e : restore a b mid = (a::(mid++[b])).map Tile.bill := by
    have h := ext0 mid
    cases mid <;> simp [restore,extend,ha,flat,hb,bst] at h ⊢
    exact h
  have fin := strict_restored t good
  rwa [L,R,e] at fin

theorem tape_ends_false {p q : Port} {a b : Tile} {mid : List Tile} (t : Tape false (a::(mid++[b])) p q) :
    p=a.src ∧ q=b.dst := by
  have front {z : Tile} {rest : List Tile} {x y : Port} (h : Tape false (z::rest) x y) :
      x=z.src := by cases h <;> rfl
  refine ⟨front t,?_⟩
  have last {w : List Tile} {u v : Port} (h : Tape false w u v) :
      w.getLast?.map Tile.dst = some v := by
    induction h with
    | single => simp
    | cons d ok tail ih => rw [List.getLast?_cons_of_ne_nil tail.ne];exact ih
  have h := last t
  rw [List.getLast?_cons_of_ne_nil (by simp),List.getLast?_concat] at h
  exact (Option.some.inj h).symm
theorem minimal_bad_strict {cs : List ℝ} {ss : List Step} {l r U : ℝ}
    (hu : π/2 ≤ U) (g : Measured ss cs (pole l) (pole r))
    (order : cs.Pairwise (· ≤ ·)) (fail : U*(r-l) < price ss)
    (ih : ∀ L R ys, StrictRun L ys R → ys.length < ss.length → price ys ≤ U*(R-L)) :
    StrictRun l ss r := by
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
  rcases result with e | smaller
  · subst ts
    obtain ⟨left,right⟩ := tape_ends_false chain
    rw [← cost]
    exact tape_poles_strict t good (by rw [← left];rfl) (by rw [← right];rfl)
  · exact (not_le_of_gt gt (ih _ _ _ (strict_restored t good)
      (by simpa only [restore,extend_length,List.length_map,← length] using smaller))).elim
#print axioms minimal_bad_strict
end DT.Ladder
