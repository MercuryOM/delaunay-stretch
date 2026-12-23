import Depend19
import Minimum19
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section
open DT.Anchored19
open DT.Transfer19

def Q : Set (ℝ × ℝ) :=
  Icc ((gBIv.lo:ℝ)/SR) ((gBIv.hi:ℝ)/SR) ×ˢ Icc ((bBIv.lo:ℝ)/SR) ((bBIv.hi:ℝ)/SR)
lemma q_compact : IsCompact Q := isCompact_Icc.prod isCompact_Icc
lemma q_mid : (GGR,BBR) ∈ Q := by
  norm_num [Q,gBIv,bBIv,GGR,BBR,GGZ,BBZ,RBOXZ,SR,S]
variable {X : ℝ} {f : ℝ → ℝ → ℝ}
lemma jointK (hf : ∀ u ∈ us, Central u X (f u)) :
    ContinuousOn (fun p : ℝ × ℝ => profile p.1 (f p.1) p.2) (us ×ˢ coreI) := by
  have a := path_joint hf
  let y := fun p : ℝ × ℝ => f p.1 p.2
  have c : ContinuousOn y (us ×ˢ coreI) := a
  unfold profile DT.odeK0
  refine ContinuousOn.div
    (f:=fun p : ℝ × ℝ => 1-2*y p^2 + p.1*(y p^3*cos p.2+(1-y p^2)*sin p.2))
    (g:=fun p : ℝ × ℝ => (√(1-y p^2))^3) (by fun_prop)
    ((continuous_sqrt.comp_continuousOn (continuousOn_const.sub (c.pow 2))).pow 3) ?_
  intro p hp
  have e := hf p.1 hp.1
  have v : 0 ≤ y p ∧ y p < 1 := tube_range (e.tube (in_time e.hx e.eq hp.2))
  exact pow_ne_zero 3 (sqrt_pos.mpr (by nlinarith [v.1,v.2] : 0 < 1-y p^2)).ne'

lemma jointM (hf : ∀ u ∈ us, Central u X (f u)) :
    ContinuousOn (fun p : ℝ × ℝ × ℝ => M p.1 (f p.1) p.2.1 p.2.2) (us ×ˢ Q) := by
  let A := us ×ˢ Q
  have ct : ContinuousOn (fun p : ℝ × ℝ × ℝ => switchA p.2.2) A := by
    intro p hp
    exact ((hasDerivAt_switchA (b_range hp.2.2)).continuousAt.comp (f:=fun p : ℝ × ℝ × ℝ => p.2.2)
      (continuous_snd.comp continuous_snd).continuousAt).continuousWithinAt
  have ch : ContinuousOn (fun p : ℝ × ℝ × ℝ => hOf p.2.1 p.2.2) A := by
    unfold hOf
    exact ((continuous_fst.comp continuous_snd).continuousOn.neg.sub
      (continuous_snd.comp continuous_snd).continuousOn).add ct
  have k₁ : ContinuousOn (fun p : ℝ × ℝ × ℝ => profile p.1 (f p.1) p.2.1) A :=
    (jointK hf).comp (f:=fun p : ℝ × ℝ × ℝ => (p.1,p.2.1)) (by fun_prop)
      (fun _ h => ⟨h.1,g_mem_Icc_of_box h.2.1⟩)
  have k₂ : ContinuousOn (fun p : ℝ × ℝ × ℝ => profile p.1 (f p.1) (hOf p.2.1 p.2.2)) A :=
    (jointK hf).comp (f:=fun p : ℝ × ℝ × ℝ => (p.1,hOf p.2.1 p.2.2))
      (continuous_fst.continuousOn.prodMk ch) (fun p h => by
        have r := hOf_mem_Icc_of_box h.2.1 h.2.2
        exact ⟨h.1,r.1,by linarith [r.2]⟩)
  unfold M KF F_0
  have uu : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.1) A := continuous_fst.continuousOn
  have gg : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.1) A := (continuous_fst.comp continuous_snd).continuousOn
  have bb : ContinuousOn (fun p : ℝ × ℝ × ℝ => p.2.2) A := (continuous_snd.comp continuous_snd).continuousOn
  exact ((bb.neg.sub ((uu.mul (Real.continuous_cos.comp_continuousOn bb)).mul (Real.continuous_cos.comp_continuousOn gg))).add ((Real.continuous_sin.comp_continuousOn bb).mul k₁)).sub
    ((ct.neg.sub ((uu.mul (Real.continuous_cos.comp_continuousOn ct)).mul (Real.continuous_cos.comp_continuousOn ch))).add ((Real.continuous_sin.comp_continuousOn ct).mul k₂))

def cost (f : ℝ → ℝ → ℝ) (u : ℝ) (p : ℝ × ℝ) := M u (f u) p.1 p.2
lemma value_cts (hf : ∀ u ∈ us, Central u X (f u)) (r : ℝ → ℝ × ℝ)
    (hr : ∀ u ∈ us, rootTableCore u (f u) (r u).1 (r u).2) :
    ContinuousOn (fun u => cost f u (r u)) us := by
  have uni := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod q_compact).uniformContinuousOn_of_continuous (jointM hf))
  have low {u} (m : u ∈ us) {p : ℝ × ℝ} (h : p ∈ Q) : cost f u (r u) ≤ cost f u p := by
    have w := valley_lower (hf u m).jet (hr u m) (g:=p.1) (b:=p.2) h.1 h.2
    exact le_trans (le_add_of_nonneg_right (by positivity)) w
  have mem {u} (m : u ∈ us) : r u ∈ Q := ⟨(hr u m).1,(hr u m).2.1⟩
  rw [Metric.continuousOn_iff]
  intro u mu ε e
  obtain ⟨δ,d,hδ⟩ := uni ε e
  refine ⟨δ,d,fun v mv h => ?_⟩
  have k {p : ℝ × ℝ} (inQ : p ∈ Q) : |cost f v p - cost f u p| < ε := by
    rw [← Real.dist_eq]
    exact hδ (v,p) ⟨mv,inQ⟩ (u,p) ⟨mu,inQ⟩ (by simpa [Prod.dist_eq,d] using h)
  rw [Real.dist_eq,abs_lt]
  constructor
  · linarith [(abs_lt.mp (k (mem mv))).1,low mu (mem mv)]
  · linarith [(abs_lt.mp (k (mem mu))).2,low mv (mem mu)]

end
end DT.Path19

