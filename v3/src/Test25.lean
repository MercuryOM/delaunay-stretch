import Cell25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

lemma turn_offset (a x y z : P) : turn (x-a) (y-a) (z-a) = turn x y z := by
  simp only [turn,PiLp.sub_apply];ring
lemma cp_offset (a x y z : P) : cp (x-a) (y-a) (z-a) = cp x y z := by
  simp only [cp,PiLp.sub_apply];ring
lemma inc_offset (a x y z w : P) : inc (x-a) (y-a) (z-a) (w-a) = inc x y z w := by
  simp only [inc_by_dot,turn_offset,cp_offset]
lemma four_offset {x y a : P} {W : Set P}
    (h : Four ((fun x => x-a) '' W) (x-a) (y-a)) : Four W x y := by
  obtain ⟨_,⟨z,j,rfl⟩,_,⟨w,k,rfl⟩,m,n,t⟩ := h
  rw [turn_offset] at m n
  rw [inc_offset] at t
  exact ⟨z,j,w,k,m,n,t⟩

structure Dot where
  s : Source
  t : ℕ
  deriving Repr
def Dot.cell (q : Dot) : Cell := ⟨q.s,q.t,q.t⟩
def Dot.test (q : Dot) (u : Bool) := q.s.allowed u && q.cell.ok
def Dot.box (q : Dot) := q.cell.span.body.xy
lemma Dot.in_bank {q : Dot} {u : Bool} (p : Plan) (v : q.test u = true) :
    ∃ z ∈ (fun x => x-p.E) '' available p u, q.box.mem z := by
  obtain ⟨k,t⟩ := Bool.and_eq_true_iff.mp v
  obtain ⟨z,w,c⟩ := Cell.witness (c:=q.cell) p t k
  exact ⟨z-p.E,⟨z,w,rfl⟩,c⟩

inductive Proof
 | byGap
 | byPair (a b : Dot)
 | west (n : ℕ) (l h : Proof)
 | east (n : ℕ) (l h : Proof)
 deriving Repr

def examine (u : Bool) (x y : Cell) : Proof → Bool
 | .byGap => x.ok && y.ok && gap x.span y.span
 | .byPair a b => x.ok && y.ok && a.test u && b.test u &&
    clash x.span.body.xy y.span.body.xy a.box b.box
 | .west n l h => examine u (x.low n) y l && examine u (x.high n) y h
 | .east n l h => examine u x (y.low n) l && examine u x (y.high n) h

variable {u : Bool} {x y : Cell} {t : Proof}
lemma done (p : Plan) (v : examine u x y t = true) :
    Tiles p.built (available p u) (x.set p) (y.set p) := by
  induction t generalizing x y with
  | byGap =>
    simp only [examine,Bool.and_eq_true] at v
    intro a h b k
    exact agrees_of_dist_ge (offset_gap p (gap_ok v.2 (Cell.inside p v.1.1 h) (Cell.inside p v.1.2 k)))
  | byPair a b =>
    simp only [examine,Bool.and_eq_true] at v
    obtain ⟨⟨⟨⟨i,j⟩,m⟩,n⟩,e⟩ := v
    obtain ⟨z,hz,w⟩ := Dot.in_bank p m
    obtain ⟨z',hz',w'⟩ := Dot.in_bank p n
    intro l hl r hr
    exact agrees_of_four (four_offset (a:=p.E)
      (clash_ok e (Cell.inside p i hl).1.xy (Cell.inside p j hr).1.xy w w' hz hz'))
  | west n l h il ih =>
    simp only [examine,Bool.and_eq_true] at v
    intro a k
    rcases children p x n k with q|q
    · exact il v.1 a q
    · exact ih v.2 a q
  | east n l h il ih =>
    simp only [examine,Bool.and_eq_true] at v
    intro a k b m
    rcases children p y n m with q|q
    · exact il v.1 a k b q
    · exact ih v.2 a k b q

def Won (p : Plan) (u : Bool) (a b : Source) :=
  Tiles p.built (available p u) (loc p a) (loc p b)
theorem win {a b : Source} (p : Plan)
    (v : examine u (root a) (root b) t = true) : Won p u a b := by
  have y := done p v
  rw [root_set,root_set] at y
  exact y
#print axioms win

end DT.Tiles25

