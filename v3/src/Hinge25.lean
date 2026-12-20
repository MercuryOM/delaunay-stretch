import Fence25
import Lean25L
import Branch0G25
import Branch1G25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean23J DT.Lean24M DT.Lean25L
set_option maxHeartbeats 2200000
set_option linter.constructorNameAsVariable false

def Duet (p : Plan) (i j : Fin 8) (n : ℕ) :=
  Won p true (.copy 0 i) (.copy n j) ∧ Won p false (.copy 1 i) (.copy (1+n) j)
lemma nodeD (p : Plan) : Duet p 0 7 0 := ⟨e0D p,e1D p⟩
lemma duet {p : Plan} {i j : Fin 8} {n : ℕ} (k : Won p false (.copy 0 i) (.copy n j)) : Duet p i j n := by
  refine ⟨fromPool k,?_⟩
  unfold Won at k
  rw [loc0] at k
  exact periodic_part_of_unit_part p 1 n i j k

def leftCorner (j : ℕ) : Cell := ⟨.copy j 3,75000000000000000000,cap⟩
def rightCorner (j : ℕ) : Cell := ⟨.copy (j+1) 0,0,3125000000000000000⟩
lemma left_edge (p : Plan) (j : ℕ) : (leftCorner j).set p ⊆ p.rep (j+1) '' lowerNear p := by
  rintro _ ⟨_,⟨u,t,rfl⟩,rfl⟩
  change u ∈ Icc (tau 75000000000000000000) (tau cap) at t
  have m : u ∈ Icc ((3:ℝ)/4) 1 := by
    rw [tau1,show tau 75000000000000000000 = 3/4 by norm_num [tau,S,SR]] at t
    exact t
  let g := blend p.H p.G u
  have h : g ∈ Icc gNear p.G := by
    have v := blend_mono p.pars.hHG m.1
    have l := blend_mem p.pars.hHG (show u ∈ Icc (0:ℝ) 1 from ⟨by linarith [m.1],m.2⟩)
    obtain ⟨_,_,_,r,z⟩ := Lean20A.ideal_root_tight p.ideal
    refine ⟨?_,l.2⟩
    have w : gNear ≤ blend p.H p.G (3/4) := by
      unfold gNear blend Plan.H
      linarith only [r.1,z.1]
    exact w.trans v
  exact ⟨_,⟨g,h,rfl⟩,rep_add p j 1 _⟩

lemma right_edge (p : Plan) (j : ℕ) : (rightCorner j).set p ⊆ p.rep (j+1) '' turnNear p := by
  rintro _ ⟨_,⟨u,t,rfl⟩,rfl⟩
  change u ∈ Icc (tau 0) (tau 3125000000000000000) at t
  rw [tau0,show tau 3125000000000000000 = 1/32 by norm_num [tau,SR,S]] at t
  have a := high_ok p
  have b := low_ok p
  have bound : p.high - p.low ≤ 2 := by
    have le : highIv.hi / SR - lowIv.lo/SR ≤ 2 := by
      norm_num [SR,S];norm_num [highIv,lowIv,intervalH,intervalG,BI,BBZ,GGZ,
        Lean20A.rBZ,Lean20A.rGZ,Lean20A.rHZ,Lean20A.h0MidZ,Iv.neg,Iv.add,Iv.sub]
    exact (sub_le_sub a.2 b.1).trans le
  have d : blend p.low p.high u ∈ Icc p.low (p.low + dθNear) := by
    have h := sub_nonneg.mpr p.corners.1.le
    unfold blend dθNear
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg h t.1)
    linarith only [bound,mul_le_mul_of_nonneg_left t.2 h]
  exact ⟨_,⟨_,d,rfl⟩,rfl⟩

lemma hook0 (p : Plan) : Partial p true (leftCorner 0) (rightCorner 0) noLast noFirst :=
  Partial.any (tiles_mono_parts (left_edge p 0) (right_edge p 0) (tiles_rep1_lower_turn_near_K p))
lemma hook1 (p : Plan) : Partial p false (leftCorner 1) (rightCorner 1) noLast noFirst :=
  Partial.any (tiles_mono_parts (left_edge p 1) (right_edge p 1) (tiles_rep_lower_turn_near_pool p (by decide)))

lemma seam_done {p : Plan} {j : ℕ} {u : Bool}
    (v : Partial p u (root (.copy j 3)) (root (.copy (j+1) 0)) noLast noFirst) :
    Won p u (.copy j 3) (.copy (j+1) 0) := by
  refine total (((partial_iff.mp v).inLast ?_).outFirst ?_)
  · rw [highShortB]
    have m := Lean23L.rep_botSite_mem_rep_turn p (j+1)
    exact tiles_mono_parts (singleton_subset_iff.mpr m) Subset.rfl (Lean23F.tiles_rep_turn_self p _ (j+1))
  rw [lowArc,jumpB]
  have m : p.rep (j+1) p.botSite ∈ p.rep (j+1) '' p.lower p.H :=
    ⟨p.botSite,⟨p.G,⟨p.pars.hHG,le_rfl⟩,rfl⟩,rfl⟩
  cases u
  · exact tiles_mono_parts Subset.rfl (singleton_subset_iff.mpr m) (Lean23H.tiles_rep_lower_short_pool p (by omega))
  · exact tiles_mono_parts Subset.rfl (singleton_subset_iff.mpr m) (Lean23H.tiles_rep_lower_short_K p (by omega))
#print axioms nodeD
#print axioms hook0
#print axioms hook1
#print axioms seam_done

end DT.Tiles25

