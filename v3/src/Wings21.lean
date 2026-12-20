import Overlap21
import BaseO21
open Real Set Filter Topology DT.Lean17J DT.Lean17J.Data DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Lean20E DT.Lean18J DT.Anchored19
namespace DT.Outer21
noncomputable section


variable {U X z : ℝ} {x : ℝ → ℝ}
lemma bound3 (m : z ∈ overlap) : segPoly odeSeg3 z ≤ 0.876836 := by
  let t := (z-qToR odeSeg3.g0)/(qToR odeSeg3.g1-qToR odeSeg3.g0)
  have a : 0.99995 ≤ t ∧ t ≤ 1 := by
    unfold t;norm_num [qToR,odeSeg3]
    constructor <;> linarith [m.1,m.2]
  unfold segPoly
  rw [spEval_spNorm (by decide)]
  change evalPow1 odeSeg3.pNums t / (odeSeg3.pDen:ℝ) ≤ _
  have t0 : 0 ≤ t := by linarith [a.1]
  have t2 : t^2 ≤ 1 := by simpa using pow_le_pow_left₀ t0 a.2 2
  have t3 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.99995) a.1 3
  norm_num [evalPow1,odeSeg3,Finset.sum_range_succ,List.getD]
  linarith [a.1]

lemma bound4 (m : z ∈ overlap) : segPoly odeSeg4 z ≤ 0.876836 := by
  let t := (z-qToR odeSeg4.g0)/(qToR odeSeg4.g1-qToR odeSeg4.g0)
  have a : 0 ≤ t ∧ t ≤ 0.00001 := by
    unfold t;norm_num [qToR,odeSeg4]
    constructor <;> linarith [m.1,m.2]
  unfold segPoly
  rw [spEval_spNorm (by decide)]
  change evalPow1 odeSeg4.pNums t / (odeSeg4.pDen:ℝ) ≤ _
  norm_num [evalPow1,odeSeg4,Finset.sum_range_succ,List.getD]
  linarith [a.1,pow_le_pow_left₀ a.1 a.2 2,pow_nonneg a.1 3,pow_le_pow_left₀ a.1 a.2 4,
    pow_le_pow_left₀ a.1 a.2 5,pow_nonneg a.1 6]

def OnPiece (K : ℝ → ℝ) (s : OdeSegCert) :=
  ∀ z ∈ Icc (qToR s.g0) (qToR s.g1), segKlb s z ≤ K z

theorem leftWing (b : Branch U X x) : OnPiece (profile U x) odeSeg3 := by
  intro z m
  have a := m
  norm_num [qToR,odeSeg3] at a
  by_cases h : z ≤ -X
  · exact (b.tubes.2.2.2.1 z ⟨by linarith [a.1],h⟩).2
  have l := dottie_X_tight b.a.hx b.a.eq
  norm_num [Iv.mem,XIv,XLoZ,XHiZ,SR,S] at l
  have o : z ∈ overlap := ⟨by linarith [l.2],by linarith [a.2]⟩
  exact klb_from_overlap b o m odeSeg3_sound (bound3 o)

theorem rightWing (b : Branch U X x) : OnPiece (profile U x) odeSeg4 := by
  intro z m
  have a := m
  norm_num [qToR,odeSeg4] at a
  by_cases h : -X ≤ z
  · exact (b.tubes.2.2.2.2.1 z ⟨h,by linarith [a.2]⟩).2
  have l := dottie_X_tight b.a.hx b.a.eq
  norm_num [Iv.mem,XIv,XLoZ,XHiZ,SR,S] at l
  have o : z ∈ overlap := ⟨by linarith [a.1],by linarith [l.1]⟩
  exact klb_from_overlap b o m odeSeg4_sound (bound4 o)
#print axioms leftWing
#print axioms rightWing
end
end DT.Outer21
