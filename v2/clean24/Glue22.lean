import Grid22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Central22
noncomputable section

open DT.I22 DT.I22.B
variable {U X z a : ℝ} {x : ℝ → ℝ} {i j : B}

theorem PP (b : Branch U X x) (t : run pitch 0 512 = true) :
    ∀ a ∈ Icc (prop3A X) (prop3A X+prop3Rad),
      prop3PhiPP U (profile U x) (D1 U x) (D2 U x) prop3Slope X a ≤ 0 := by
  intro a ha
  obtain ⟨l,r⟩ := endpoints b ha
  obtain ⟨j,h,m⟩ := cover l r (by decide)
  have v := prop3_dom_subset b.a.hx.1 b.a.hx.2 b.a.eq ha
  apply (phi_mem b (Ioo_subset_Icc_self v) m).nonpos
  unfold run at t
  exact List.all_eq_true.mp t j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

theorem from_run (b : Branch U X x) (t : run pitch 0 512 = true) :
    CentralTest U X x := by
  have l : prop3A X ≤ prop3A X + prop3Rad := by unfold prop3Rad;linarith
  have r := (prop3_dom_subset b.a.hx.1 b.a.hx.2 b.a.eq (right_mem_Icc.mpr l)).2
  have j {z : ℝ} (m : z ∈ Icc (-763/1000:ℝ) 0) : z ∈ interior ZDom := by
    rw [ZDom, interior_Icc];exact ⟨by linarith [m.1],by linarith [m.2]⟩
  have good {a : ℝ} (ha : a ∈ Icc (prop3A X) (prop3A X+prop3Rad)) :=
    prop3_angles_in_no_kink_dom b.a.hx.1 b.a.hx.2 b.a.eq ha
  have u := prop3Phi_nonpos_of_pp_nonpos b.a.hx.1 b.a.hx.2 b.a.eq b.a.init l r
    (fun _ h => (b.tr.jet (j (good h).1)).1) (fun _ h => (b.tr.jet (j (good h).1)).2)
    (fun _ h => (b.tr.jet (j (good h).2)).1) (fun _ h => (b.tr.jet (j (good h).2)).2) (PP b t)
  exact ⟨_,⟨l,le_rfl⟩,PP b t,fun a h => u a ⟨l.trans h.1,h.2⟩⟩
#print axioms from_run
end
end DT.Central22
