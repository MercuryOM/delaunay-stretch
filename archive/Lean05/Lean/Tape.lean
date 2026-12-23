import Geometry
open Real
namespace DT.Ladder
noncomputable section

-- Keep the actual disk coordinates and incidences, not only step costs.
structure Tile where
  src : Port
  dst : Port
  d : DiskData src.pt dst.pt
  f : Across d.cost src.lab dst.lab

def Tile.cell (t : Tile) : Cell t.src t.dst := t.d.build t.src.gate t.f
def Tile.bill (t : Tile) := t.d.cost

inductive Tape (mode : Bool) : List Tile → Port → Port → Prop
| single (d : Tile) : Tape mode [d] d.src d.dst
| cons (d : Tile) {r : Port} {ss : List Tile} :
    (mode = true → OpenPort d.dst) → Tape mode ss d.dst r →
    Tape mode (d::ss) d.src r

variable {p q : Port} {xs : List Tile} {i j : Bool} {U : ℝ} {mode : Bool}

theorem Tape.forget (h : Tape mode xs p q) : Strand mode (xs.map Tile.bill) p q := by
  induction h with
  | single d => exact .single d.cell
  | cons d ok _ ih => exact .cons d.cell ok ih

theorem Tape.ne (h : Tape mode xs p q) : xs ≠ [] := by cases h <;> simp

theorem splitTape (chain : Tape false xs p q) :
    Tape true xs p q ∨
    ∃ (a b : List Tile) (r : Port) (k : Bool),
      xs=a++b ∧ Tape false a p r ∧ Tape false b r q ∧ Mark r k := by
  induction chain with
  | single d => exact .inl (.single d)
  | @cons d r ss _ tail ih =>
    rcases pick d.dst with clear|⟨k,cut⟩
    · rcases ih with openTail|⟨a,b,s,k,e,x,y,c⟩
      · exact .inl (.cons d (fun _ => clear) openTail)
      · exact .inr ⟨d::a,b,s,k,by rw [e];rfl,.cons d (by simp) x,y,c⟩
    · exact .inr ⟨[d],ss,d.dst,k,rfl,.single d,tail,cut⟩

theorem isolate (hu : π/2 ≤ U) (chain : Tape false xs p q)
    (l : Mark p i) (rgt : Mark q j) (bad : Excess U p q i j) :
    ∃ (ys : List Tile) (a b : Port) (u v : Bool),
      ys <:+: xs ∧ 2 ≤ ys.length ∧ Tape true ys a b ∧
      Mark a u ∧ Mark b v ∧ Excess U a b u v := by
  induction xs using WellFounded.induction (measure (fun s : List Tile => s.length)).wf
    generalizing p q i j with
  | h xs ih =>
    rcases splitTape chain with whole|⟨a,b,m,k,e,f,g,c⟩
    · have two : 2 ≤ xs.length := by
        cases whole with
        | single d =>
          have le := d.cell.short_run l rgt
          have sign := sub_nonneg.mpr (d.cell.order l rgt)
          exact (not_lt_of_ge (le.trans (mul_le_mul_of_nonneg_right hu sign)) bad).elim
        | cons d _ tail => have := List.length_pos_iff.mpr tail.ne;simp;omega
      exact ⟨xs,p,q,i,j,List.infix_refl _,two,whole,l,rgt,bad⟩
    · have A := List.length_pos_iff.mpr f.ne
      have B := List.length_pos_iff.mpr g.ne
      have ha : a.length < xs.length := by rw [e,List.length_append];omega
      have hb : b.length < xs.length := by rw [e,List.length_append];omega
      by_cases left : Excess U p m i k
      · obtain ⟨ys,p',q',i',j',inc,rest⟩ := ih a ha f l c left
        exact ⟨ys,p',q',i',j',by rw [e];exact inc.trans List.infix_append_left,rest⟩
      · have right : Excess U m q k j := by unfold Excess at *;linarith
        obtain ⟨ys,p',q',i',j',inc,rest⟩ := ih b hb g c rgt right
        exact ⟨ys,p',q',i',j',by rw [e];exact inc.trans List.infix_append_right,rest⟩

theorem ends_of_tape (chain : Tape true xs p q) (two : 2 ≤ xs.length)
    (l : Mark p i) (r : Mark q j) :
    ∃ (a b : Tile) (middle : List Tile), xs = a :: (middle ++ [b]) ∧
      p = a.src ∧ q = b.dst ∧ p.pt i = a.cell.L ∧ q.pt j = b.cell.R := by
  have back {ys : List Tile} {m n : Port} (t : Tape true ys m n)
      (o : OpenPort m) (mark : Mark n j) :
      ∃ (b : Tile) (mid : List Tile), ys = mid ++ [b] ∧ n = b.dst ∧ n.pt j=b.cell.R := by
    induction t with
    | single b => exact ⟨b,[],rfl,rfl,b.cell.last_of_open mark o⟩
    | cons d ok _ ih =>
      obtain ⟨b,w,e,u,v⟩ := ih (ok rfl) mark
      exact ⟨b,d::w,by rw [e];rfl,u,v⟩
  cases chain with
  | single => simp at two
  | cons d ok tail =>
    obtain ⟨b,w,e,u,v⟩ := back tail (ok rfl) r
    exact ⟨d,b,w,by rw [e],rfl,u,d.cell.first_of_open l (ok rfl),v⟩
#print axioms isolate
#print axioms ends_of_tape
end
end DT.Ladder
