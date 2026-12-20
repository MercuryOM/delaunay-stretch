import Saturate25
import Lean23E
import Lean23K
import Lean24I
import Lean24J
import Lean24K
import Lean24L
import Lean25A
import Lean25B
import Lean25C
import Lean25D
import Lean25F
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean23J DT.Lean24M
set_option maxHeartbeats 2500000
set_option maxRecDepth 16384
set_option linter.constructorNameAsVariable false
lemma locTop (p : Plan) (n : ℕ) : loc p (.copy n 1) = {p.rep n p.topSite} :=
  image_singleton
lemma locExit (p : Plan) : p.exitSite ∈ loc p (.copy 0 2) := by
  rw [loc0,← Lean23L.rep_one_upperH_eq_exitSite]
  exact ⟨_,⟨p.H,⟨le_rfl,Road.le p .shortT⟩,rfl⟩,rfl⟩
lemma locPoint (p : Plan) : p.topSite ∈ loc p (.copy 0 3) := by
  rw [loc0,← Lean23L.rep_one_lowerH_eq_topSite]
  exact ⟨_,⟨p.H,⟨le_rfl,Road.le p .shortB⟩,rfl⟩,rfl⟩
lemma locP (p : Plan) : p.rep 1 p.topSite ∈ loc p (.copy 0 2) := by
  rw [loc0]
  exact ⟨_,⟨p.G,⟨Road.le p .shortT,le_rfl⟩,rfl⟩,rfl⟩
lemma locU (p : Plan) : p.rep 1 p.botSite ∈ loc p (.copy 0 3) := by
  rw [loc0]
  exact ⟨_,⟨p.G,⟨Road.le p .shortB,le_rfl⟩,rfl⟩,rfl⟩
lemma locTop0 (p : Plan) : loc p (.copy 0 1) = {p.topSite} := loc0 p 1
lemma arcJoin {p : Plan} {K : Set P} {Y : Part}
    (h : Tiles p.built K {p.botSite} Y)
    (i : Tiles p.built K {p.exitSite} Y)
    (j : Tiles p.built K (p.turn \ {p.botSite,p.exitSite}) Y) : Tiles p.built K p.turn Y := by
  intro x hx
  by_cases e : x = p.botSite
  · exact h _ e
  by_cases f : x = p.exitSite
  · exact i _ f
  exact j _ ⟨hx,by simp [e,f]⟩

theorem k00a00_ok (p : Plan) : Won p true (.main 0) (.main 0) := by
  exact Lean23F.tiles_central_self p _
#print axioms k00a00_ok

theorem k00a01_ok (p : Plan) : Won p true (.main 0) (.main 1) := by
  exact Lean25A.central_upper_tiles p
#print axioms k00a01_ok

theorem k00a02_ok (p : Plan) : Won p true (.main 0) (.main 2) := by
  exact Lean23O.central_lower_tiles p
#print axioms k00a02_ok

theorem k00a03_ok (p : Plan) : Won p true (.main 0) (.main 3) := by
  exact Lean24J.central_rz_tiles_K p
#print axioms k00a03_ok

theorem k00a04_ok (p : Plan) : Won p true (.main 0) (.main 4) := by
  exact Lean24K.central_tiles_rc p
#print axioms k00a04_ok

theorem k01a01_ok (p : Plan) : Won p true (.main 1) (.main 1) := by
  exact Lean25A.main_upper_self_tiles p
#print axioms k01a01_ok

theorem k01a02_ok (p : Plan) : Won p true (.main 1) (.main 2) := by
  exact Lean24L.tiles_primary_upper_lower_K p
#print axioms k01a02_ok

theorem k02a02_ok (p : Plan) : Won p true (.main 2) (.main 2) := by
  exact Lean24L.tiles_primary_lower_self_K p
#print axioms k02a02_ok

theorem k03a03_ok (p : Plan) : Won p true (.main 3) (.main 3) := by
  exact Lean23E.plan_rz_tiles _ _
#print axioms k03a03_ok

theorem k04a04_ok (p : Plan) : Won p true (.main 4) (.main 4) := by
  exact Lean23E.plan_rc_tiles p _ _
#print axioms k04a04_ok

theorem k05a05_ok (p : Plan) : Won p true (.main 5) (.main 5) := by
  exact Lean23E.plan_rb_tiles p _ _
#print axioms k05a05_ok

theorem k06a06_ok (p : Plan) : Won p true (.main 6) (.main 6) := by
  exact Lean23E.plan_rt_tiles p _ _
#print axioms k06a06_ok

theorem k07a07_ok (p : Plan) : Won p true (.main 7) (.main 7) := by
  exact Lean23E.plan_ru_tiles p _ _
#print axioms k07a07_ok

theorem k03a04_ok (p : Plan) : Won p true (.main 3) (.main 4) := by
  exact Lean24I.tiles_rz_rc p
#print axioms k03a04_ok

theorem k03a05_ok (p : Plan) : Won p true (.main 3) (.main 5) := by
  exact Lean24I.tiles_rz_rb p
#print axioms k03a05_ok

theorem k03a06_ok (p : Plan) : Won p true (.main 3) (.main 6) := by
  exact Lean24I.tiles_rz_rt p
#print axioms k03a06_ok

theorem k03a07_ok (p : Plan) : Won p true (.main 3) (.main 7) := by
  exact Lean24I.tiles_rz_ru p
#print axioms k03a07_ok

theorem k08a08_ok (p : Plan) : Won p false (.copy 0 0) (.copy 0 0) := by
  exact Lean23F.tiles_rep_turn_self p _ 0
#print axioms k08a08_ok

theorem k08a09_ok (p : Plan) : Won p false (.copy 0 0) (.copy 0 1) := by
  unfold Won
  simp only [locTop]
  exact Lean23F.tiles_rep_turn_topSite p _ 0
#print axioms k08a09_ok

theorem k09a09_ok (p : Plan) : Won p false (.copy 0 1) (.copy 0 1) := by
  unfold Won
  simp only [locTop]
  exact Lean23F.tiles_rep_topSite_self p _ 0
#print axioms k09a09_ok

theorem k10a10_ok (p : Plan) : Won p false (.copy 0 2) (.copy 0 2) := by
  unfold Won
  simp only [loc0]
  exact Lean25B.tiles_rep_one_short_upper_pool p
#print axioms k10a10_ok

theorem k10a11_ok (p : Plan) : Won p false (.copy 0 2) (.copy 0 3) := by
  unfold Won
  simp only [loc0]
  exact Lean24L.tiles_rep1_short_upper_lower_pool p
#print axioms k10a11_ok

theorem k11a11_ok (p : Plan) : Won p false (.copy 0 3) (.copy 0 3) := by
  unfold Won
  simp only [loc0]
  exact Lean24L.tiles_rep1_lower_short_pool p
#print axioms k11a11_ok

theorem k12a12_ok (p : Plan) : Won p false (.copy 0 4) (.copy 0 4) := by
  unfold Won
  simp only [loc0]
  exact Lean23E.plan_rw0_tiles p _ _
#print axioms k12a12_ok

theorem k12a15_ok (p : Plan) : Won p false (.copy 0 4) (.copy 0 7) := by
  unfold Won
  simp only [loc0]
  exact tiles_symm (Lean24H.rw0_tiles_extra p)
#print axioms k12a15_ok

theorem k13a13_ok (p : Plan) : Won p false (.copy 0 5) (.copy 0 5) := by
  unfold Won
  simp only [loc0]
  exact Lean23E.plan_rp0_tiles p _ _
#print axioms k13a13_ok

theorem k13a15_ok (p : Plan) : Won p false (.copy 0 5) (.copy 0 7) := by
  unfold Won
  simp only [loc0]
  exact tiles_symm (Lean24H.rp0_tiles_extra p)
#print axioms k13a15_ok

theorem k14a14_ok (p : Plan) : Won p false (.copy 0 6) (.copy 0 6) := by
  unfold Won
  simp only [loc0]
  exact Lean23E.plan_rr0_tiles p _ _
#print axioms k14a14_ok

theorem k14a15_ok (p : Plan) : Won p false (.copy 0 6) (.copy 0 7) := by
  unfold Won
  simp only [loc0]
  exact tiles_symm (Lean24H.rr0_tiles_extra p)
#print axioms k14a15_ok

theorem k15a15_ok (p : Plan) : Won p false (.copy 0 7) (.copy 0 7) := by
  unfold Won
  simp only [loc0]
  exact Lean23K.extra_tiles_pool p
#print axioms k15a15_ok

theorem k01a08_ok (p : Plan) : Won p true (.main 1) (.copy 0 0) := by
  unfold Won
  simp only [loc0]
  exact tiles_symm (arcJoin (Lean23P.botSite_upper_tiles p _) (Lean25D.exitSite_upper_tiles p) (Lean25F.turn_sdiff_endpoints_upper_tiles p))
#print axioms k01a08_ok

theorem k01a09_ok (p : Plan) : Won p true (.main 1) (.copy 0 1) := by
  unfold Won
  rw [locTop0]
  exact tiles_mono_parts Subset.rfl (singleton_subset_iff.mpr (Lean23L.topSite_mem_upper_negX p)) (k01a01_ok p)
#print axioms k01a09_ok

theorem k02a09_ok (p : Plan) : Won p true (.main 2) (.copy 0 1) := by
  unfold Won
  rw [locTop0]
  exact tiles_mono_parts Subset.rfl (singleton_subset_iff.mpr (Lean23L.topSite_mem_upper_negX p)) (tiles_symm (k01a02_ok p))
#print axioms k02a09_ok

theorem k06a09_ok (p : Plan) : Won p true (.main 6) (.copy 0 1) := by
  exact tiles_mono_parts Subset.rfl (takeT p) (k06a06_ok p)
#print axioms k06a09_ok

theorem k09a10_ok (p : Plan) : Won p false (.copy 0 1) (.copy 0 2) := by
  unfold Won
  rw [locTop0]
  exact tiles_mono_parts (singleton_subset_iff.mpr (locPoint p)) Subset.rfl (tiles_symm (k10a11_ok p))
#print axioms k09a10_ok

theorem k09a11_ok (p : Plan) : Won p false (.copy 0 1) (.copy 0 3) := by
  unfold Won
  rw [locTop0]
  exact tiles_mono_parts (singleton_subset_iff.mpr (locPoint p)) Subset.rfl (k11a11_ok p)
#print axioms k09a11_ok

theorem k10a17_ok (p : Plan) : Won p false (.copy 0 2) (.copy 1 1) := by
  unfold Won
  simp only [locTop]
  exact tiles_mono_parts Subset.rfl (singleton_subset_iff.mpr (locP p)) (k10a10_ok p)
#print axioms k10a17_ok

theorem k13a17_ok (p : Plan) : Won p false (.copy 0 5) (.copy 1 1) := by
  unfold Won
  simp only [locTop]
  exact tiles_mono_parts Subset.rfl (singleton_subset_iff.mpr (show p.rep 1 p.topSite ∈ loc p (.copy 0 5) by rw [loc0];exact Local.base .p p)) (k13a13_ok p)
#print axioms k13a17_ok

end DT.Tiles25

