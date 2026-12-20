import Germ25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean23J DT.Lean24M
set_option linter.constructorNameAsVariable false

def Drive (X Y : Part) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, y.2-x.2 ≤ dist x.1 y.1

def Local (X : Part) (a : Site) (A D : Room) (p : Plan) :=
  A.mem (offset p a) ∧ ∀ x ∈ X, Germ a x D

variable {a b x y : Site} {A B C D : Room} {X Y : Part} {p : Plan}
lemma Same.strict (h : A.mem (offset p a)) (j : B.mem (offset p b))
    (k : A.2.2.hi < B.2.2.lo) : a.2 < b.2 := by
  have r : A.2.2.hi / SR < B.2.2.lo / SR :=
    div_lt_div_of_pos_right (by exact_mod_cast k) SR_pos
  have z : a.2-p.L < b.2-p.L := h.2.2.2.trans_lt (r.trans_le j.2.2.1)
  linarith only [z]
lemma Same.drive (h : Same a b) (j : Local X a A C p) (k : Local Y b B D p)
    (e : testDir A B C = true) (f : testDir B A D = true) (g : A.2.2.hi < B.2.2.lo) :
    Drive X Y := fun _ i _ l =>
  h.reach (Same.strict j.1 k.1 g) (testDir_ok p e j.1 k.1 (j.2 _ i))
    (testDir_ok p f k.1 j.1 (k.2 _ l))

lemma Drive.tiles (p : Plan) {W : Set P} (u : Drive X Y) (v : Drive Y X) :
    Tiles p.built W X Y := by
  intro x h y m
  have i := v y m x h
  rw [dist_comm] at i
  exact agrees_of_dist_ge (abs_le.mpr ⟨by linarith only [i],u _ h _ m⟩)
lemma Drive.stepIn {Z : Part} (k : Drive X Y) (h : ∀ z ∈ Z, ∃ x ∈ X, Step x z) : Drive Z Y := by
  intro z hz y hy
  obtain ⟨x,hx,l⟩ := h z hz
  exact Step.bound l (Step.self y) (k x hx y hy)
lemma Drive.stepOut {Z : Part} (k : Drive X Y) (h : ∀ z ∈ Z, ∃ y ∈ Y, Step z y) : Drive X Z := by
  intro x hx z hz
  obtain ⟨y,hy,l⟩ := h z hz
  exact Step.bound (Step.self x) l (k x hx y hy)
lemma Drive.sub {X' Y' : Part} (k : Drive X Y) (u : X' ⊆ X) (v : Y' ⊆ Y) : Drive X' Y' :=
  fun _ i _ j => k _ (u i) _ (v j)

lemma Beam.local_at (p : Plan) (b : Beam) :
    Local (Beam.whole p b) (Beam.origin p b) b.anch b.allDir p :=
  ⟨Beam.anch_ok p b, fun _ h => Beam.germ p b h⟩

lemma Local.shift (m : Local X a A D p) (i : ℕ) :
    Local (p.rep i '' X) (p.rep i a) (repeatB i A) (repeatB i D) p := by
  refine ⟨repeat_ok i m.1,?_⟩
  rintro _ ⟨x,h,rfl⟩
  exact Germ.shift p (m.2 _ h) i

lemma Drive.fast (p : Plan) (s t : Source)
    (k : (root s).ok = true) (l : (root t).ok = true)
    (v : way (root s).span.left (root t).span.right = true) : Drive (loc p s) (loc p t) := by
  rw [← root_set,← root_set]
  intro x hx y hy
  obtain ⟨_,a,_,h,_,u,_⟩ := Cell.inside p k hx
  obtain ⟨_,_,b,_,j,_,r⟩ := Cell.inside p l hy
  have w := Step.bound u r (way_ok v h j)
  simpa only [offset,dist_sub_right,sub_sub_sub_cancel_right] using w

lemma Local.base (b : Beam) (p : Plan) :
    Beam.origin p b ∈ Beam.whole p b := Or.inl rfl
lemma stepFirst (p : Plan) (r : Road) {a : Site} (h : a ∈ Road.whole p r) :
    Step (Road.atRaw p r (Road.lo p r)) a := by
  obtain ⟨s,m,rfl⟩ := h
  exact Road.walks p r _ ⟨le_rfl,m.1.trans m.2⟩ _ m m.1
lemma stepLast (p : Plan) (r : Road) {a : Site} (h : a ∈ Road.whole p r) :
    Step a (Road.atRaw p r (Road.hi p r)) := by
  obtain ⟨s,m,rfl⟩ := h
  exact Road.walks p r _ m _ ⟨m.1.trans m.2,le_rfl⟩ m.2
lemma turnFirst (p : Plan) (x : Site) (h : x ∈ p.turn) : Step p.botSite x := by
  rw [← Lean23L.turn_low_eq_botSite p];exact stepFirst p .arc h
lemma turnLast (p : Plan) (x : Site) (h : x ∈ p.turn) : Step x p.exitSite := by
  rw [← Lean23L.turn_high_eq_exitSite p];exact stepLast p .arc h
lemma shortTopLast (p : Plan) (x : Site) (h : x ∈ p.rep 1 '' p.upper p.H) :
    Step x (p.rep 1 p.topSite) := stepLast p .shortT ((Road.whole_shortT p).symm ▸ h)
lemma shortBotLast (p : Plan) (x : Site) (h : x ∈ p.rep 1 '' p.lower p.H) :
    Step x (p.rep 1 p.botSite) := stepLast p .shortB ((Road.whole_shortB p).symm ▸ h)

lemma loc0 (p : Plan) (i : Fin 8) : loc p (.copy 0 i) = unitPart p i := by
  have h : p.rep 0 = id := funext (rep_zero p)
  rw [loc,h,image_id]
lemma loc0sub (p : Plan) (i : Fin 8) : loc p (.copy 0 i) ⊆ unitPart p i := (loc0 p i).le
lemma loc0sub' (p : Plan) (i : Fin 8) : unitPart p i ⊆ loc p (.copy 0 i) := (loc0 p i).ge

#print axioms Drive.fast
#print axioms Same.drive

end DT.Tiles25

