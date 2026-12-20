import Blocks20
import Lean20K
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section

open DT.Lean20K
structure BoundaryData (D : RealConfigJointData) : Prop where
  hCore_compact : IsCompact D.Core
  hT0_compact : IsCompact D.T0
  hCore_B : insert zCorner (cArc D.X '' Icc 0 1) ⊆ D.Core
  hT0_B : arcTarget D.F₀ D.l₀ D.r₀ D.apex₀ ⊆ D.T0
  h0_Core_corners : ∀ z ∈ D.Core, dist D.F₀.center z = D.F₀.r →
      z ∈ arcCorners D.F₀ D.l₀ D.r₀ D.apex₀
  h1_Core_corners : ∀ z ∈ D.Core, dist (simIter D.E D.k 1 D.F₀.center) z = D.k ^ 1 * D.F₀.r →
      z ∈ simIter D.E D.k 1 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀
  h1_T0_corners : ∀ z ∈ D.T0, dist (simIter D.E D.k 1 D.F₀.center) z = D.k ^ 1 * D.F₀.r →
      z ∈ simIter D.E D.k 1 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀
  h2_T0_corners : ∀ z ∈ D.T0, dist (simIter D.E D.k 2 D.F₀.center) z = D.k ^ 2 * D.F₀.r →
      z ∈ simIter D.E D.k 2 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀
  hguards_core : ∀ n, Axial D.Core (Zheight n)
  hE1_lo : -0.42 ≤ D.E 1
  hE1_hi : D.E 1 ≤ 0.25
  hCore_wing : ∀ p ∈ D.Core, p 0 ≠ 0 → -1.18 < p 1 ∧ p 1 < 1 ∧ -1 - p 1 < p 0
theorem from_templates {D : RealConfigJointData} {h : P → ℝ} {U : ℝ} {lag : ℕ}
    (bd : BoundaryData D) (blocks : Blocks D h lag)
    (k : selfScale D h) (mh : MirrorLabels D h)
    (core : Charted D.Core h) (tpl : Charted D.T0 h)
    (cont : ContinuousOn h D.K)
    (cal : h D.E - h (mirrorX D.E) = U * dist (mirrorX D.E) D.E) :
    Witnesses U ∧ (∀ u : ℝ, Universal u → U ≤ u) := by
  obtain ⟨hCore_compact,hT0_compact,hCore_B,hT0_B,h0_Core_corners,h1_Core_corners,
    h1_T0_corners,h2_T0_corners,hguards_core,hE1_lo,hE1_hi,hCore_wing⟩ := bd
  obtain ⟨A_core, A_T0, depth, subdiv, minSub, d_c,
    hdepth_mono, hdepth_lim, hsub_mono, hminSub_lim, hminSub_le,
    _, hT0_err_anti, hdc_lim, _, hsub_lim,
    hCore_sub, hCore_onB, hT0_sub, hT0_onB, _⟩ :=
    exists_template_siteApprox_for_lower D hCore_compact hT0_compact hCore_B hT0_B
  obtain ⟨R⟩ := DT.realize_samples (K := D.K) (fullConfigSiteApprox A_core A_T0 D.E D.hk0 D.hk1 D.hT0_max depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti)
  obtain ⟨T', _, hsubK, hends, hsamp, hspokes, _, _, _, _⟩ :=
    D.joint_real_config_from_template A_core A_T0 depth hdepth_mono hdepth_lim
      subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti d_c hdc_lim hsub_lim
      hCore_sub hCore_onB hT0_sub hT0_onB
      h0_Core_corners h1_Core_corners h1_T0_corners h2_T0_corners R
  have hcenter : Center T' D.K :=
    { top := axial_top_of_core_sampling D A_core d_c hdc_lim hCore_sub
      base := axial_base_of_core_sampling D A_core d_c hCore_sub
      guards := axial_guards_of_core D hguards_core
      wings := wings_of_core_and_E1 D hE1_lo hE1_hi hCore_wing
      F := D.F_c
      X := D.X
      width := D.hX_width
      arc := by
        intro p hp hp0 hnorm
        have hcent := D.global_empty_all .center
        have hdist : dist D.F_c.center p = D.F_c.r := by
          rw [D.hc_center, D.hc_r, dist_zero_left]
          nlinarith [norm_nonneg p]
        rcases hcent.2 p hp hdist with rfl | ⟨t, ht, htp⟩
        · exfalso
          have h0 : (D.F_c.atAngle (3 * Real.pi / 2)) 0 = 0 := by
            rw [centralCircle_atAngle_apex_eq_zCorner D.F_c D.hc_center D.hc_r]; simp [zCorner]
          exact hp0 h0
        · exact ⟨t, ht, htp⟩
      spokes := hspokes .center }
  have hcomp : IsCompact D.K :=
    isCompact_fullConfig hCore_compact hT0_compact D.hk0 D.hk1 D.hm0 (by norm_num : (0 : ℝ) ≤ 987) D.hT0_max
  have long := blocks.all_long k mh hcenter hcomp hsubK hsamp hspokes
  exact chart_lower T' (mirrorX D.E) D.E hends (mirrorX_E_ne_E D) D.K hcomp hsubK h cont cal long
    (full_charted k mh core tpl)
#print axioms from_templates
end
end DT.Layer20
