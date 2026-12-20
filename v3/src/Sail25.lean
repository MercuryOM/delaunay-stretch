import Gust25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

set_option maxHeartbeats 3200000
variable {p : Plan} {x y : Cell} {a b : Skip} {u : Bool}

inductive Sail
 | gap
 | use (l r : Sign)
 | fan (j n : ℕ)
 | west (n : ℕ) (l h : Sail)
 | east (n : ℕ) (l h : Sail)
 deriving Repr
def blow (u : Bool) (a b : Skip) (x y : Cell) : Sail → Bool
 | .gap => examine u x y .byGap
 | .use l r => x.ok && y.ok && l.ok u x y a b && r.ok u x y a b &&
     blockSign (l.value x y) (r.value x y)
 | .fan j n => decide (0 < n) && decide (n < cap) && x.ok && y.ok &&
     meet x.span.body.xy y.span.body.xy (repeatB j topCB).xy (repeatB j (arcB (ivAt n))).xy
 | .west n l h => blow u a b (x.low n) y l && blow u a b (x.high n) y h
 | .east n l h => blow u a b x (y.low n) l && blow u a b x (y.high n) h

lemma sail (p : Plan) {t : Sail} (k : blow u a b x y t = true) :
    Partial p u x y a b := by
  induction t generalizing x y with
  | gap => exact Partial.any (done (t:=.byGap) p k)
  | use l r =>
    simp only [blow,Bool.and_eq_true] at k
    exact gust l r k.1.1.1.1 k.1.1.1.2 k.1.1.2 k.1.2 k.2
  | fan j n =>
    simp only [blow,Bool.and_eq_true,decide_eq_true_eq] at k
    exact Partial.any (fan j n k.1.1.1.1 k.1.1.1.2 k.1.1.2 k.1.2 k.2)
  | west n l h il ih =>
    simp only [blow,Bool.and_eq_true] at k
    exact Partial.west n (il k.1) (ih k.2)
  | east n l h il ih =>
    simp only [blow,Bool.and_eq_true] at k
    exact Partial.east n (il k.1) (ih k.2)

def Retained (p : Plan) (u : Bool) (s t : Source) (a b : Skip) :=
  ∀ x ∈ loc p s, ∀ y ∈ loc p t, Eligible p s a x → Eligible p t b y →
    Agrees p.built (available p u) x y
lemma partial_iff {s t : Source} : Partial p u (root s) (root t) a b ↔ Retained p u s t a b := by
  simp only [Partial,Cell.port,root_set]
  constructor
  · exact fun k x i y j l m => k x ⟨i,l⟩ y ⟨j,m⟩
  exact fun k x i y j => k x i.1 y j.1 i.2 j.2
lemma voyage {s t : Source} (p : Plan) {v : Sail} (k : blow u a b (root s) (root t) v = true) :
    Retained p u s t a b := partial_iff.mp (sail p k)
lemma total {s t : Source} (k : Retained p u s t keep keep) : Won p u s t :=
  Partial.endpoints (partial_iff.mpr k)
def noFirst : Skip := ⟨true,false⟩
def noLast : Skip := ⟨false,true⟩
lemma Eligible.kept (p : Plan) (s : Source) (x : Site) : Eligible p s keep x :=
  ⟨by simp [keep],by simp [keep]⟩

variable {s t : Source}
lemma Retained.inFirst (k : Retained p u s t noFirst b)
    (v : Tiles p.built (available p u) {s.pole p true} (loc p t)) : Retained p u s t keep b := by
  intro x i y j _ m
  by_cases h : x = s.pole p true
  · exact v _ h _ j
  exact k _ i _ j ⟨fun _ => h,by simp [noFirst]⟩ m
lemma Retained.inLast (k : Retained p u s t noLast b)
    (v : Tiles p.built (available p u) {s.pole p false} (loc p t)) : Retained p u s t keep b := by
  intro x i y j _ m
  by_cases h : x = s.pole p false
  · exact v _ h _ j
  exact k _ i _ j ⟨by simp [noLast],fun _ => h⟩ m
lemma Retained.outFirst (k : Retained p u s t a noFirst)
    (v : Tiles p.built (available p u) (loc p s) {t.pole p true}) : Retained p u s t a keep := by
  intro x i y j m _
  by_cases h : y = t.pole p true
  · exact v _ i _ h
  exact k _ i _ j m ⟨fun _ => h,by simp [noFirst]⟩
lemma Retained.outLast (k : Retained p u s t a noLast)
    (v : Tiles p.built (available p u) (loc p s) {t.pole p false}) : Retained p u s t a keep := by
  intro x i y j m _
  by_cases h : y = t.pole p false
  · exact v _ i _ h
  exact k _ i _ j m ⟨by simp [noLast],fun _ => h⟩

#print axioms sail
#print axioms voyage

end DT.Tiles25

