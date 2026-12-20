import Family25
import Lean25G
import Lean25E
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean24M
set_option maxHeartbeats 2500000
set_option maxRecDepth 16384
lemma sameZC (p : Plan) : Same (Beam.origin p .z) (Beam.origin p .c) := by
  have h := Lean23F.dist_centralZ_centralArcPt p (u:=1) ⟨zero_le_one,le_rfl⟩
  simpa only [Same,Beam.origin,centralArcPt_one,mul_one,p.ideal.sel.a.eq,sub_zero] using! h
lemma zcD (p : Plan) : Drive (loc p (.main 3)) (loc p (.main 4)) :=
  Same.drive (sameZC p) (Beam.local_at p .z) (Beam.local_at p .c) (by rfl) (by rfl) (by decide +kernel)

lemma zsite (p : Plan) : Road.atRaw p .bot (Road.lo p .bot) = Beam.origin p .z := by
  simp [Road.atRaw,Road.lo,Beam.origin,Plan.v,labelBot,p.ideal.bot]

theorem k02a04_ok (p : Plan) : Won p true (.main 2) (.main 4) := by
  refine Drive.tiles p ((zcD p).stepIn ?_) (Drive.fast p _ _ rfl rfl rfl)
  intro x h
  exact ⟨Beam.origin p .z,Local.base .z p,by rw [← zsite];exact stepFirst p .bot h⟩
theorem k11a12_ok (p : Plan) : Won p false (.copy 0 3) (.copy 0 4) := by
  refine Drive.tiles p ((twD p).stepIn ?_) (Drive.fast p _ _ rfl rfl rfl)
  rw [loc0]
  intro x h
  refine ⟨p.topSite,Local.base .t p,?_⟩
  rw [← Lean23L.rep_one_lowerH_eq_topSite]
  exact stepFirst p .shortB ((Road.whole_shortB p).symm ▸ h)
theorem k11a17_ok (p : Plan) : Won p false (.copy 0 3) (.copy 1 1) := by
  unfold Won
  rw [locTop]
  exact tiles_mono_parts Subset.rfl (singleton_subset_iff.mpr (locP p)) (tiles_symm (k10a11_ok p))
theorem k01a03_ok (p : Plan) : Won p true (.main 1) (.main 3) := by
  exact Lean25G.tiles_upper_rz_K p
theorem k02a06_ok (p : Plan) : Won p true (.main 2) (.main 6) := by
  exact Lean25G.tiles_lower_rt_K p
theorem k02a08_ok (p : Plan) : Won p true (.main 2) (.copy 0 0) := by
  unfold Won
  rw [loc0]
  exact tiles_symm (arcJoin (Lean23P.botSite_lower_tiles p) (Lean25C.exitSite_lower_tiles p)
    (Lean25E.turn_interior_lower_tiles p))
#print axioms k02a04_ok
#print axioms k11a12_ok
#print axioms k11a17_ok
#print axioms k01a03_ok
#print axioms k02a06_ok
#print axioms k02a08_ok

end DT.Tiles25

