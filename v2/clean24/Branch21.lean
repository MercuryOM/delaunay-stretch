import Trace21
import Lean20E
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section
open DT.Lean20E
def Tubes (U X : ℝ) (x : ℝ → ℝ) : Prop :=
      (∀ z ∈ Icc (-879 / 1000 : ℝ) (-17 / 20), segPoly Data.odeSeg0 z < x z ∧ segKlb Data.odeSeg0 z ≤ profile U x z) ∧
      (∀ z ∈ Icc (-17 / 20 : ℝ) (-41 / 50), segPoly Data.odeSeg1 z < x z ∧ segKlb Data.odeSeg1 z ≤ profile U x z) ∧
      (∀ z ∈ Icc (-41 / 50 : ℝ) (-763 / 1000), segPoly Data.odeSeg2 z < x z ∧ segKlb Data.odeSeg2 z ≤ profile U x z) ∧
      (∀ z ∈ Icc (-763 / 1000 : ℝ) (-X), segPoly Data.odeSeg3 z < x z ∧ segKlb Data.odeSeg3 z ≤ profile U x z) ∧
      (∀ z ∈ Icc (-X) (-1 / 2 : ℝ), segPoly Data.odeSeg4 z < x z ∧ segKlb Data.odeSeg4 z ≤ profile U x z) ∧
      (∀ z ∈ Icc (-1 / 2 : ℝ) (-1 / 5 : ℝ), segPoly Data.odeSeg5 z < x z ∧ segKlb Data.odeSeg5 z ≤ profile U x z) ∧
      (∀ z ∈ Icc (-1 / 5 : ℝ) (1 / 20 : ℝ), segPoly Data.odeSeg6 z < x z ∧ segKlb Data.odeSeg6 z ≤ profile U x z) ∧
      (∀ z ∈ Icc (1 / 20 : ℝ) (1 / 4 : ℝ), segPoly Data.odeSeg7 z < x z ∧ segKlb Data.odeSeg7 z ≤ profile U x z) ∧
      (∀ z ∈ Icc (1 / 4 : ℝ) (21 / 50 : ℝ), segPoly Data.odeSeg8 z < x z ∧ segKlb Data.odeSeg8 z ≤ profile U x z) ∧
      (∀ z ∈ Icc (21 / 50 : ℝ) (592 / 1000 : ℝ), segPoly Data.odeSeg9 z < x z ∧ segKlb Data.odeSeg9 z ≤ profile U x z)

open DT.Anchored19 DT.Transfer19 DT.Lean20E
structure Branch (U X : ℝ) (x : ℝ → ℝ) : Prop where
  a : Central U X x
  tr : TraceZ U x
  tubes : Tubes U X x

variable {U X G B : ℝ} {x : ℝ → ℝ}
theorem Selected.extend (s : Selected U X x G B) :
    ∃ y : ℝ → ℝ, Selected U X y G B ∧ Branch U X y := by
  have a := s.a
  have m : -X ∈ times X := ⟨le_rfl,by linarith [(DT.dottie_X_bounds a.hx a.eq).1]⟩
  have d := DT.odeDen_le_neg_on_admissibleTube (UIv_subset_tube a.u)
    (in_tube_time a.hx a.eq m) (a.tube m)
  have lt : DT.odeDen U (-X) (x (-X)) < 0 := by linarith
  obtain ⟨y,ini,c,_,der,range,steps⟩ := existsUnique_ode_on_ZDom (is_wide a.u) a.hx.1 a.hx.2
    a.eq (show 0 < x (-X) by linarith [a.ix.1]) (by linarith [a.ix.2]) lt a.init
  have ce : Central U X y := by
    refine ⟨a.u,a.hx,a.eq,by rw [ini]; exact a.ix,?_,?_⟩
    · unfold profile;rw [ini];exact a.init
    intro z hz
    have h := in_tube_time a.hx a.eq hz
    exact der z ⟨by linarith [h.1],by linarith [h.2]⟩
  exact ⟨y,s.transfer ce,ce,
    ⟨c,by rw [ZDom,interior_Icc];exact der,
      fun z m => ⟨(range z m).1.le,(range z m).2.1⟩,fun z m => (range z m).2.2⟩,steps⟩

structure Supplement (U X : ℝ) (x : ℝ → ℝ) : Prop where
  gap : GapZ U x
  cap : CapZ U x
  seam : Seam U (profile U x)
  edges : Edges U (profile U x)
  out : Exterior U (profile U x)
  central : CentralTest U X x
  mix : MixCheck U (profile U x)

theorem Selected.global_of (s : Selected U X x G B)
    (test : DT.Fast19.test = true) (cj : CJ UOut) (base : BaseSwitch UOut X)
    (check : ∀ y, Branch U X y → Supplement U X y) : DT.Universal U := by
  obtain ⟨y,t,b⟩ := s.extend
  have h := check y b
  have u := is_wide t.a.u
  have le : UOut ≤ U := le_trans (by norm_num [UOut,UWideLo]) u.1
  exact finite_upperZ u t.a.hx.1 t.a.hx.2 t.a.eq b.tr t.a.init h.gap h.cap
    (DT.Fast19.box_of_test test) (cj_mono le cj) h.seam h.edges (t.far h.out)
    h.central h.mix (base_mono le base)

#print axioms Selected.extend
#print axioms Selected.global_of
end
end DT.Path19
