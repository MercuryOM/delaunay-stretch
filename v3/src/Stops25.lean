import RailGate25
import Sail25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean23J DT.Lean24M
set_option maxHeartbeats 2200000
set_option maxRecDepth 16384

lemma lowArc (p : Plan) (n : ℕ) :
    (Source.copy n 0).pole p true = p.rep n p.botSite :=
  congrArg (p.rep n) (Lean23L.turn_low_eq_botSite p)
lemma highArc (p : Plan) (n : ℕ) :
    (Source.copy n 0).pole p false = p.rep n p.exitSite :=
  congrArg (p.rep n) (Lean23L.turn_high_eq_exitSite p)
lemma lowShortT (p : Plan) (n : ℕ) :
    (Source.copy n 2).pole p true = p.rep n p.exitSite :=
  congrArg (p.rep n) (Lean23L.rep_one_upperH_eq_exitSite p)
lemma highShortT (p : Plan) (n : ℕ) :
    (Source.copy n 2).pole p false = p.rep (n+1) p.topSite :=
  (rep_add p n 1 p.topSite).symm
lemma lowShortB (p : Plan) (n : ℕ) :
    (Source.copy n 3).pole p true = p.rep n p.topSite :=
  congrArg (p.rep n) (Lean23L.rep_one_lowerH_eq_topSite p)
lemma highShortB (p : Plan) (n : ℕ) :
    (Source.copy n 3).pole p false = p.rep (n+1) p.botSite :=
  (rep_add p n 1 p.botSite).symm
lemma locQ (p : Plan) (n : ℕ) :
    {(Source.copy n 3).pole p true} = loc p (.copy n 1) := by
  rw [locTop,lowShortB]
lemma locPset (p : Plan) :
    {(Source.copy 0 5).pole p true} = loc p (.copy 1 1) := by
  rw [locTop]; exact congrArg (fun z => ({z} : Part)) (rep_zero p (p.rep 1 p.topSite))

lemma jumpB (p : Plan) (n : ℕ) :
    loc p (.copy n 3) = p.rep (n+1) '' p.lower p.H := by
  change p.rep n '' (p.rep 1 '' p.lower p.H) = _
  rw [image_image];exact congrArg (fun f => f '' p.lower p.H) (funext fun x => (rep_add p n 1 x).symm)
lemma jumpT (p : Plan) (n : ℕ) :
    loc p (.copy n 2) = p.rep (n+1) '' p.upper p.H := by
  change p.rep n '' (p.rep 1 '' p.upper p.H) = _
  rw [image_image];exact congrArg (fun f => f '' p.upper p.H) (funext fun x => (rep_add p n 1 x).symm)
lemma topIncl (p : Plan) (n : ℕ) : loc p (.copy n 1) ⊆ loc p (.copy n 3) := by
  rw [locTop]
  apply singleton_subset_iff.mpr
  exact ⟨_,(loc0 p 3) ▸ locPoint p,rfl⟩
lemma alwaysBL (p : Plan) (n : ℕ) : Won p false (.copy n 3) (.copy n 2) := by
  unfold Won
  rw [jumpB,jumpT]
  exact Lean24L.tiles_rep_short_lower_upper_pool p (by omega)
lemma qShortT (p : Plan) (n : ℕ) : Won p false (.copy n 1) (.copy n 2) :=
  tiles_mono_parts (topIncl p n) Subset.rfl (alwaysBL p n)

lemma rayBaseT (p : Plan) :
    {(Source.main 6).pole p true} = loc p (.copy 0 1) := by
  rw [locTop];rfl
lemma upperBaseT (p : Plan) :
    {(Source.main 1).pole p false} = loc p (.copy 0 1) := by
  rw [locTop];rfl
lemma fromPool {p : Plan} {s t : Source} (v : Won p false s t) : Won p true s t :=
  tiles_mono_W p (pool_subset_K p) v

lemma exitsub (p : Plan) (j : ℕ) : {(Source.copy j 4).pole p true} ⊆ loc p (.copy j 0) :=
  singleton_subset_iff.mpr (Lean23L.rep_exitSite_mem_rep_turn p j)
lemma shortBsub (p : Plan) : {(Source.copy 1 0).pole p true} ⊆ loc p (.copy 0 3) := by
  rw [lowArc];exact singleton_subset_iff.mpr (locU p)
#print axioms qShortT

end DT.Tiles25

