import Merge25
import Lean23H
import Slots25
import Brace25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean24M DT.Lean23J
set_option maxHeartbeats 1400000
set_option linter.constructorNameAsVariable false
def leave (f : Bool) := if f then noFirst else noLast
lemma admissible_other {s : Source} {p : Plan} {x : Site} {b : Bool}
    (h : x ≠ s.pole p b) : Eligible p s (leave b) x := by
  cases b <;> simp [leave,noFirst,noLast,Eligible] <;> exact h
lemma pole_member (p : Plan) (s : Source) (b : Bool) (h : s.key ≠ .extras) :
    s.pole p b ∈ loc p s := by
  rw [← loc_eq,Source.pole]
  apply mem_image_of_mem
  cases e : s.key with
  | path r =>
    exact ⟨_,by cases b;exact ⟨Road.le p r,le_rfl⟩;exact ⟨le_rfl,Road.le p r⟩,rfl⟩
  | line f => exact Or.inl rfl
  | extras => exact False.elim (h e)

lemma finish {p : Plan} {u : Bool} {s t : Source} (first : Bool)
    (poles : s.pole p first = t.pole p true) (i : s.key ≠ .extras) (j : t.key ≠ .extras)
    (x : Won p u s s) (y : Won p u t t)
    (q : Partial p u (root s) (root t) (leave first) noFirst) :
    Won p u s t := by
  intro a ha b hb
  by_cases w : a = s.pole p first
  · exact y _ (w.symm ▸ poles.symm ▸ pole_member p t true j) _ hb
  by_cases g : b = t.pole p true
  · exact x _ ha _ (g.symm ▸ poles ▸ pole_member p s first i)
  exact partial_iff.mp q _ ha _ hb (admissible_other w) (admissible_other (b:=true) g)

lemma joint14 (p : Plan) : (Source.main 1).pole p true = (Source.main 4).pole p true := by
  change p.rep 0 (p.s.rail 1 (-p.X),p.u (-p.X)) = p.rep 0 (centralC p.X,2*p.X)
  simp [Plan.u,labelTop,p.ideal.top]
lemma joint23 (p : Plan) : (Source.main 2).pole p true = (Source.main 3).pole p true :=
  congrArg (p.rep 0) (zsite p)
lemma joint16 (p : Plan) : (Source.main 1).pole p false = (Source.main 6).pole p true := rfl
lemma joint25 (p : Plan) : (Source.main 2).pole p false = (Source.main 5).pole p true := rfl
lemma joint116 (p : Plan) : (Source.copy 0 3).pole p true = (Source.main 6).pole p true :=
  lowShortB p 0
lemma joint117 (p : Plan) : (Source.copy 0 3).pole p false = (Source.main 7).pole p true := rfl
lemma joint1013 (p : Plan) : (Source.copy 0 2).pole p false = (Source.copy 0 5).pole p true := rfl
lemma joint1913 (p : Plan) : (Source.copy 1 3).pole p true = (Source.copy 0 5).pole p true := by
  rw [lowShortB]
  exact (rep_zero p (p.rep 1 p.topSite)).symm
lemma joint1914 (p : Plan) : (Source.copy 1 3).pole p false = (Source.copy 0 6).pole p true := by
  rw [highShortB]
  exact (rep_zero p (p.rep 2 p.botSite)).symm
lemma self19 (p : Plan) : Won p false (.copy 1 3) (.copy 1 3) := by
  unfold Won
  rw [jumpB]
  exact Lean23H.tiles_rep_lower_short_pool p (by decide)
#print axioms finish

end DT.Tiles25

