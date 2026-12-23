import Wings21
open Real Set Filter Topology DT.Lean17J DT.Lean17J.Data DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Lean20E DT.Lean18J DT.Anchored19
namespace DT.Outer21
noncomputable section

open DT.Lean20F
variable {U X : ℝ} {x : ℝ → ℝ}
lemma segment_ready (b : Branch U X x) (s : OdeSegCert) (m : s ∈ odeSegCerts) :
    OnPiece (profile U x) s ∧ 0 < s.klbDen ∧ 0 < s.g0.2 ∧ 0 < s.g1.2 ∧ qVal s.g0 < qVal s.g1 := by
  simp only [odeSegCerts,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨?_,by decide,by decide,by decide,odeSeg0_sound.2.1⟩
    intro z hz
    apply (b.tubes.1 z ?_).2
    norm_num [qToR,odeSeg0] at hz ⊢
    exact hz
  · refine ⟨?_,by decide,by decide,by decide,odeSeg1_sound.2.1⟩
    intro z hz
    apply (b.tubes.2.1 z ?_).2
    norm_num [qToR,odeSeg1] at hz ⊢
    exact hz
  · refine ⟨?_,by decide,by decide,by decide,odeSeg2_sound.2.1⟩
    intro z hz
    apply (b.tubes.2.2.1 z ?_).2
    norm_num [qToR,odeSeg2] at hz ⊢
    exact hz
  · refine ⟨?_,by decide,by decide,by decide,odeSeg3_sound.2.1⟩
    exact leftWing b
  · refine ⟨?_,by decide,by decide,by decide,odeSeg4_sound.2.1⟩
    exact rightWing b
  · refine ⟨?_,by decide,by decide,by decide,odeSeg5_sound.2.1⟩
    intro z hz
    apply (b.tubes.2.2.2.2.2.1 z ?_).2
    norm_num [qToR,odeSeg5] at hz ⊢
    exact hz
  · refine ⟨?_,by decide,by decide,by decide,odeSeg6_sound.2.1⟩
    intro z hz
    apply (b.tubes.2.2.2.2.2.2.1 z ?_).2
    norm_num [qToR,odeSeg6] at hz ⊢
    exact hz
  · refine ⟨?_,by decide,by decide,by decide,odeSeg7_sound.2.1⟩
    intro z hz
    apply (b.tubes.2.2.2.2.2.2.2.1 z ?_).2
    norm_num [qToR,odeSeg7] at hz ⊢
    exact hz
  · refine ⟨?_,by decide,by decide,by decide,odeSeg8_sound.2.1⟩
    intro z hz
    apply (b.tubes.2.2.2.2.2.2.2.2.1 z ?_).2
    norm_num [qToR,odeSeg8] at hz ⊢
    exact hz
  · refine ⟨?_,by decide,by decide,by decide,odeSeg9_sound.2.1⟩
    intro z hz
    apply (b.tubes.2.2.2.2.2.2.2.2.2 z ?_).2
    norm_num [qToR,odeSeg9] at hz ⊢
    exact hz

theorem physical (b : Branch U X x) (s : OdeSegCert) (m : s ∈ odeSegCerts) :
    ∀ z ∈ Icc (qVal s.g0) (qVal s.g1),
      evalPow1 s.klbNums ((z - qVal s.g0) / (qVal s.g1 - qVal s.g0)) / (s.klbDen : ℝ) ≤ profile U x z := by
  intro z h
  obtain ⟨a,w,_⟩ := segment_ready b s m
  have t := a z h
  unfold segKlb at t
  rw [spEval_spNorm w] at t
  exact t

theorem unitKlb (b : Branch U X x) :
    ∀ s ∈ odeSegCerts, Lean21O.segKlbOk (profile U x) s := by
  intro s m
  obtain ⟨_,_,l,r,t⟩ := segment_ready b s m
  exact Lean21O.segKlbOk_of_phys l r (physical b s m) t
#print axioms physical
#print axioms unitKlb
end
end DT.Outer21
