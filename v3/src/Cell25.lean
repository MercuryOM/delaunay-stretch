import Portion25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean24M

inductive Source
  | main (i : Fin 8)
  | copy (n : ℕ) (i : Fin 8)
  deriving DecidableEq, Repr

def keyMain : Fin 8 → PartID
  | 0 => .path .cent
  | 1 => .path .top
  | 2 => .path .bot
  | 3 => .line .z
  | 4 => .line .c
  | 5 => .line .b
  | 6 => .line .t
  | _ => .line .u
def keyCopy : Fin 8 → PartID
  | 0 => .path .arc
  | 1 => .path .apex
  | 2 => .path .shortT
  | 3 => .path .shortB
  | 4 => .line .w
  | 5 => .line .p
  | 6 => .line .r
  | _ => .extras
def Source.key : Source → PartID
  | .main i => keyMain i
  | .copy _ i => keyCopy i
def Source.shift : Source → ℕ
  | .main _ => 0
  | .copy n _ => n
def Source.allowed (useHead : Bool) : Source → Bool
  | .main _ => useHead
  | .copy _ _ => true

noncomputable def available (p : Plan) (useHead : Bool) := if useHead then p.built.K else p.pool
noncomputable def loc (p : Plan) : Source → Part
  | .main i => headPart p i
  | .copy n i => p.rep n '' unitPart p i

lemma key_main (p : Plan) (i : Fin 8) : (keyMain i).all p = headPart p i := by
  fin_cases i <;> rfl
lemma key_copy (p : Plan) (i : Fin 8) : (keyCopy i).all p = unitPart p i := by
  fin_cases i
  · rfl
  · exact Road.whole_apex p
  · exact Road.whole_shortT p
  · exact Road.whole_shortB p
  all_goals rfl

lemma loc_eq (p : Plan) (s : Source) : p.rep s.shift '' s.key.all p = loc p s := by
  cases s with
  | main i =>
    simp only [Source.shift,Source.key,loc,key_main]
    have h : p.rep 0 = id := funext (rep_zero p)
    rw [h,image_id]
  | copy n i => simp only [Source.shift,Source.key,loc,key_copy]

lemma loc_in {u : Bool} {s : Source} (p : Plan) (v : s.allowed u = true) :
    ground (loc p s) ⊆ available p u := by
  cases s with
  | main i =>
    have : u = true := v
    subst u
    rintro _ ⟨x,m,rfl⟩
    exact Or.inl (Or.inl (Or.inl ⟨x,headPart_subset_head p i m,rfl⟩))
  | copy n i =>
    have h := ground_rep_unitPart_subset_pool p n i
    cases u with
    | false => exact h
    | true => exact h.trans (Lean23J.pool_subset_K p)

structure Cell where
  s : Source
  l : ℕ
  h : ℕ
  deriving Repr
def root (s : Source) : Cell := ⟨s,0,s.key.edge⟩
def Cell.ok (c : Cell) := c.s.key.limits c.l c.h
def Cell.span (c : Cell) := c.s.key.cover c.s.shift c.l c.h
noncomputable def Cell.set (p : Plan) (c : Cell) :=
  p.rep c.s.shift '' (c.s.key.portion p c.l c.h)
def Cell.low (c : Cell) (n : ℕ) := {c with h := n}
def Cell.high (c : Cell) (n : ℕ) := {c with l := c.s.key.ceil n}

lemma root_set (p : Plan) (s : Source) : (root s).set p = loc p s := by
  simp only [Cell.set,root,PartID.whole,loc_eq]
lemma children (p : Plan) (c : Cell) (n : ℕ) :
    c.set p ⊆ (c.low n).set p ∪ (c.high n).set p := by
  unfold Cell.set
  rw [Cell.low,Cell.high]
  simp only [← image_union]
  exact image_mono (PartID.bisect p _ _ _ _)

lemma Cell.inside {c : Cell} (p : Plan) (k : c.ok = true) {x : Site} (v : x ∈ c.set p) :
    c.span.mem (offset p x) := by
  obtain ⟨a,w,rfl⟩ := v
  exact PartID.encloses p k w
lemma Cell.witness {u : Bool} {c : Cell} (p : Plan) (k : c.ok = true) (v : c.s.allowed u = true) :
    ∃ z ∈ available p u, c.span.body.xy.mem (z-p.E) := by
  have r := k
  simp only [Cell.ok,PartID.limits,Bool.and_eq_true,decide_eq_true_eq] at r
  obtain ⟨w,h⟩ := PartID.part_point p r.1.1 r.1.2
  have f : p.rep c.s.shift w ∈ loc p c.s :=
    loc_eq p c.s ▸ (show p.rep c.s.shift w ∈ p.rep c.s.shift '' c.s.key.all p from
      ⟨w,PartID.part_subset p r.1.2 h,rfl⟩)
  exact ⟨_,loc_in p v ⟨_,f,rfl⟩,(c.inside p k (x:=p.rep c.s.shift w) ⟨w,h,rfl⟩).1.xy⟩
#print axioms root_set
#print axioms Cell.witness

end DT.Tiles25

