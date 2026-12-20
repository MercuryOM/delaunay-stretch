import Aim25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean23J DT.Lean24M
set_option maxHeartbeats 2500000
set_option maxRecDepth 16384
set_option linter.constructorNameAsVariable false

lemma btD (p : Plan) : Drive (loc p (.main 5)) (loc p (.main 6)) := by
  
  
  exact Same.drive (sameBT p) (Beam.local_at p .b)
    (Beam.local_at p .t) (by rfl) (by rfl) (by decide +kernel)
theorem k05a06_ok (p : Plan) : Won p true (.main 5) (.main 6) := by
  exact Drive.tiles p (btD p) (Drive.fast p (.main 6) (.main 5) rfl rfl rfl)
#print axioms k05a06_ok

lemma twD (p : Plan) : Drive (loc p (.main 6)) (loc p (.copy 0 4)) := by
  rw [loc0 p 4]
  
  exact Same.drive (sameTW p) (Beam.local_at p .t)
    (Beam.local_at p .w) (by rfl) (by rfl) (by decide +kernel)
theorem k06a12_ok (p : Plan) : Won p true (.main 6) (.copy 0 4) := by
  exact Drive.tiles p (twD p) (Drive.fast p (.copy 0 4) (.main 6) rfl rfl rfl)
#print axioms k06a12_ok

lemma upD (p : Plan) : Drive (loc p (.main 7)) (loc p (.copy 0 5)) := by
  rw [loc0 p 5]
  
  exact Same.drive ((sameBT p).propagate p 1) (Beam.local_at p .u)
    (Beam.local_at p .p) (by rfl) (by rfl) (by decide +kernel)
theorem k07a13_ok (p : Plan) : Won p true (.main 7) (.copy 0 5) := by
  exact Drive.tiles p (upD p) (Drive.fast p (.copy 0 5) (.main 7) rfl rfl rfl)
#print axioms k07a13_ok

lemma pwD (p : Plan) : Drive (loc p (.copy 0 5)) (loc p (.copy 1 4)) := by
  rw [loc0 p 5]
  
  exact Same.drive ((sameTW p).propagate p 1) (Beam.local_at p .p)
    ((Beam.local_at p .w).shift 1) (by rfl) (by rfl) (by decide +kernel)
theorem k13a20_ok (p : Plan) : Won p false (.copy 0 5) (.copy 1 4) := by
  exact Drive.tiles p (pwD p) (Drive.fast p (.copy 1 4) (.copy 0 5) rfl rfl rfl)
#print axioms k13a20_ok

lemma rpD (p : Plan) : Drive (loc p (.copy 0 6)) (loc p (.copy 1 5)) := by
  rw [loc0 p 6]
  have m := (sameBT p).propagate p 2
  rw [show p.rep 2 p.topSite = p.rep 1 (p.rep 1 p.topSite) from rep_add p 1 1 _] at m
  exact Same.drive m (Beam.local_at p .r)
    ((Beam.local_at p .p).shift 1) (by rfl) (by rfl) (by decide +kernel)
theorem k14a21_ok (p : Plan) : Won p false (.copy 0 6) (.copy 1 5) := by
  exact Drive.tiles p (rpD p) (Drive.fast p (.copy 1 5) (.copy 0 6) rfl rfl rfl)
#print axioms k14a21_ok

lemma takeT (p : Plan) : loc p (.copy 0 1) ⊆ loc p (.main 6) := by
  rw [loc0]; exact singleton_subset_iff.mpr (Local.base .t p)
theorem k05a09_ok (p : Plan) : Won p true (.main 5) (.copy 0 1) := by
  exact tiles_mono_parts (Subset.rfl) (takeT p) (k05a06_ok p)
theorem k09a12_ok (p : Plan) : Won p false (.copy 0 1) (.copy 0 4) := by
  have a : Drive (loc p (.copy 0 1)) (loc p (.copy 0 4)) :=
    (twD p).sub (takeT p) (Subset.rfl)
  exact Drive.tiles p a (Drive.fast p _ _ rfl rfl rfl)
theorem k07a17_ok (p : Plan) : Won p true (.main 7) (.copy 1 1) := by
  have l : loc p (.copy 1 1) ⊆ loc p (.copy 0 5) := by
    rw [loc0];rintro _ ⟨x,h,rfl⟩
    have e : x = p.topSite := h
    rw [e];exact Local.base .p p
  exact tiles_mono_parts Subset.rfl l (k07a13_ok p)
theorem k14a25_ok (p : Plan) : Won p false (.copy 0 6) (.copy 2 1) := by
  have l : loc p (.copy 2 1) ⊆ loc p (.copy 1 5) := by
    rintro _ ⟨x,h,rfl⟩
    have e : x = p.topSite := h
    exact ⟨p.rep 1 p.topSite,Local.base .p p,by rw [e]; exact (rep_add p 1 1 _).symm⟩
  exact tiles_mono_parts Subset.rfl l (k14a21_ok p)
theorem k01a05_ok (p : Plan) : Won p true (.main 1) (.main 5) := by
  refine Drive.tiles p (Drive.fast p _ _ rfl rfl rfl) ((btD p).stepOut ?_)
  intro x h
  exact ⟨p.topSite,Local.base .t p,stepLast p .top h⟩
theorem k07a10_ok (p : Plan) : Won p true (.main 7) (.copy 0 2) := by
  refine Drive.tiles p ((upD p).stepOut ?_) (Drive.fast p _ _ rfl rfl rfl)
  rw [loc0,loc0]
  exact fun x h => ⟨p.rep 1 p.topSite,Local.base .p p,shortTopLast p x h⟩
theorem k14a18_ok (p : Plan) : Won p false (.copy 0 6) (.copy 1 2) := by
  refine Drive.tiles p ((rpD p).stepOut ?_) (Drive.fast p _ _ rfl rfl rfl)
  rintro _ ⟨x,h,rfl⟩
  exact ⟨p.rep 1 (p.rep 1 p.topSite),⟨p.rep 1 p.topSite,Local.base .p p,rfl⟩,
    step_rep p 1 (shortTopLast p x h)⟩
theorem k06a08_ok (p : Plan) : Won p true (.main 6) (.copy 0 0) := by
  refine Drive.tiles p ((twD p).stepOut ?_) ((btD p).stepIn ?_)
  · rw [loc0,loc0];exact fun x h => ⟨p.exitSite,Local.base .w p,turnLast p x h⟩
  · rw [loc0];exact fun x h => ⟨p.botSite,Local.base .b p,turnFirst p x h⟩
theorem k13a16_ok (p : Plan) : Won p false (.copy 0 5) (.copy 1 0) := by
  refine Drive.tiles p ((pwD p).stepOut ?_) ((upD p).stepIn ?_)
  · rintro _ ⟨x,h,rfl⟩
    exact ⟨p.rep 1 p.exitSite,⟨p.exitSite,Local.base .w p,rfl⟩,step_rep p 1 (turnLast p x h)⟩
  · rintro _ ⟨x,h,rfl⟩
    exact ⟨p.rep 1 p.botSite,Local.base .u p,step_rep p 1 (turnFirst p x h)⟩
#print axioms k13a16_ok

end DT.Tiles25

