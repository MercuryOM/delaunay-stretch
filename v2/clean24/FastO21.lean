import Inline21
import EarlyO21
namespace DT.Lean21O
open Set Real
open DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean20F DelaunayLean.ExactUpper
noncomputable section
set_option maxHeartbeats 1750000
lemma pick_ratio {x y z : ℝ} (m : z ∈ Icc x y) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x+(y-x)*t = z := by
  rcases (m.1.trans m.2).eq_or_lt with a|a
  · exact ⟨0,le_rfl,zero_le_one,by linarith [m.1,m.2]⟩
  have p := sub_pos.mpr a
  exact ⟨(z-x)/(y-x), div_nonneg (sub_nonneg.mpr m.1) p.le,
    (div_le_one p).mpr (by linarith [m.2]),by field_simp;ring⟩
section
attribute [local irreducible] Data.profPow3 Data.job3Certs spQAdd spQSub spQMul spQLe spNorm spAdd spSub spMul spScale spEvalKlbSub spSinBounds spCosBounds spSinQBound spCosQBound buildBivarPows
theorem checkJob3ExactLink_sound {U : ℝ} {K0 : ℝ → ℝ} {b : Data.Job3Cert}
    (hb : b ∈ Data.job3Certs)
    (hU : U ∈ Icc UWideLo UWideHi)
    (hsegKlb : ∀ seg ∈ Data.odeSegCerts, segKlbOk K0 seg)
    {g q : ℝ}
    (hg : g ∈ GDom)
    (hz_mem : g - q ∈ Icc (qVal b.z0) (qVal b.z1))
    (hq_mem : q ∈ Icc (qVal b.q0) (qVal b.q1))
    (hbr : (b.branch = 0 ∧ g ≤ θLo) ∨ (b.branch = 1 ∧ θLo ≤ g)) :
    B_prof U (max 0 (θLo - g)) g yLo < D_q U K0 q g yLo := by
  inline_defs =>
    have hmeta := List.all_eq_true.mp job3Certs_meta_ok b hb
    unfold job3CertMetaOk at hmeta
    simp only [Bool.and_eq_true] at hmeta
    have hbr01 := hmeta.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hsegIdx := of_decide_eq_true (hmeta.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2)
    have hs0d := of_decide_eq_true (hmeta.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2)
    have hs1d := of_decide_eq_true (hmeta.1.1.1.1.1.1.1.1.1.1.1.1.1.2)
    have hklbd := of_decide_eq_true (hmeta.1.1.1.1.1.1.1.1.1.1.1.1.2)
    have hz0d := of_decide_eq_true (hmeta.1.1.1.1.1.1.1.1.1.1.1.2)
    have hz1d := of_decide_eq_true (hmeta.1.1.1.1.1.1.1.1.1.1.2)
    have hq0d := of_decide_eq_true (hmeta.1.1.1.1.1.1.1.1.1.2)
    have hq1d := of_decide_eq_true (hmeta.1.1.1.1.1.1.1.1.2)
    have hs0_le_z0 := hmeta.1.1.1.1.1.1.1.2
    have hz0_le_z1 := hmeta.1.1.1.1.1.1.2
    have hz1_le_s1 := hmeta.1.1.1.1.1.2
    have hq0_le_q1 := hmeta.1.1.1.1.2
    have hs_cross := of_decide_eq_true (hmeta.1.1.1.2)
    have hpoly_rect := hmeta.1.1.2
    have hsin_len := of_decide_eq_true (hmeta.1.2)
    have hcos_len := of_decide_eq_true (hmeta.2)
    simp only [Bool.or_eq_true,beq_iff_eq] at hbr01
    let seg := Data.odeSegCerts.getD b.segIdx Data.odeSeg0
    have hseg_mem : seg ∈ Data.odeSegCerts := by
      have : seg = Data.odeSegCerts[b.segIdx]'hsegIdx := by
        simp [seg, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsegIdx]
      rw [this]; exact List.getElem_mem hsegIdx
    have hslt : qVal seg.g0 < qVal seg.g1 := qVal_lt_of_cross hs0d hs1d hs_cross
    have hz0_ge : qVal seg.g0 ≤ qVal b.z0 := (spQLe_iff hs0d hz0d).mp hs0_le_z0
    have hzle : qVal b.z0 ≤ qVal b.z1 := (spQLe_iff hz0d hz1d).mp hz0_le_z1
    have hz1_le : qVal b.z1 ≤ qVal seg.g1 := (spQLe_iff hz1d hs1d).mp hz1_le_s1
    have hqle : qVal b.q0 ≤ qVal b.q1 := (spQLe_iff hq0d hq1d).mp hq0_le_q1
    obtain ⟨s,hs0,hs1,hzs⟩ := pick_ratio hz_mem
    obtain ⟨t,ht0,ht1,hqt⟩ := pick_ratio hq_mem
    have hlink := List.all_eq_true.mp job3Certs_link b hb
    unfold checkJob3ExactLink at hlink
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hlink
    obtain ⟨hscale_pos, hcoeffs⟩ := hlink
    have hPg_eq : (if b.branch == 0 then pg0Cached else pg1Cached) = spPgAtY24 b.branch := by
      rcases hbr01 with h0 | h1
      · rw [h0]; rfl
      · rw [h1]; rfl
    have hPerr := P_prof_err_le hg hbr
    dsimp only at hPerr
    have hklb := klb_with_kink_le_Kbar hs0d hs1d hklbd hz0d hz1d hslt hz0_ge hzle hz1_le hs0 hs1 (hsegKlb seg hseg_mem)
    dsimp only at hklb
    rw [hzs] at hklb
    have htrig := job3Certs_trig_sound hb hs0 hs1 ht0 ht1
    dsimp only at htrig
    have herr_gt_d := htrig.1
    have hsinq_d := htrig.2.1
    have herr_sq_d := htrig.2.2.1
    have hcosq_d := htrig.2.2.2.1
    have herr_cq_d := htrig.2.2.2.2.1
    have hsing_bd := htrig.2.2.2.2.2.1
    have hcosg_bd := htrig.2.2.2.2.2.2.1
    have hsinq_bd := htrig.2.2.2.2.2.2.2.1
    have hcosq_bd := htrig.2.2.2.2.2.2.2.2
    rw [hzs, hqt, show g - q + q = g by ring] at hsing_bd hcosg_bd
    rw [hqt] at hsinq_bd hcosq_bd
    have hdz_d := spQSub_den_pos hz1d hz0d
    have hdq_d := spQSub_den_pos hq1d hq0d
    have hg0_d := spQAdd_den_pos hz0d hq0d
    have hg1_d := spQAdd_den_pos hz1d hq1d
    have hgm_d := spQMul_den_pos (b:=(1,2)) (spQAdd_den_pos hg0_d hg1_d) (by norm_num : 0 < (2 : Nat))
    have hmid := spTrigMidpoint_sound hgm_d
    dsimp only at hmid
    have hcgm_d := hmid.2.2.2.2.1
    have hsgm_d := hmid.2.2.2.2.2.1
    have hUQ_d : 0 < ((159349860184618 : Int), (10 ^ 14 : Nat)).2 := by norm_num
    have hUErr_d : 0 < ((1 : Int), (10 ^ 14 : Nat)).2 := by norm_num
    have hPg_d : 0 < (spPgAtY24 b.branch).2 := (spPgAtY24_sound b.branch g).1
    have htot := job3_err_tot_sound hPerr.1 herr_cq_d hUQ_d herr_gt_d herr_sq_d hUErr_d
    dsimp only at htot
    have hrect' : ∀ a < b.poly.length, (b.poly.getD a []).length = (b.poly.getD 0 []).length := by
      intro a ha
      have hlen := List.all_eq_true.mp hpoly_rect b.poly[a] (List.getElem_mem ha)
      simp only [beq_iff_eq] at hlen
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha] using hlen
    have hpoly_le := job3_poly_le_exact
      (poly:=b.poly) (sc:=b.scale) (P_g := spPgAtY24 b.branch)
      (y0 := (24, 100)) (one_m_y2 := (9424, 10000))
      (g0 := spQAdd b.z0 b.q0) (dz := spQSub b.z1 b.z0) (dq := spQSub b.q1 b.q0)
      (u0 := spQSub (spQAdd b.z0 b.q0) (spQMul (spQAdd (spQAdd b.z0 b.q0) (spQAdd b.z1 b.q1)) (1, 2)))
      (UQ := (159349860184618, 10 ^ 14))
      hPg_d hklb.1 hsinq_d hcosq_d (by norm_num) (by norm_num) hg0_d hdz_d hdq_d
      (spQSub_den_pos hg0_d hgm_d) hsgm_d hcgm_d htot.1 hUQ_d hscale_pos hsin_len hcos_len hrect' hs0 ht0
      (by
        intro a ha bb hbb
        have h := hcoeffs a (by simpa only [hPg_eq] using ha) bb (by simpa only [hPg_eq] using hbb)
        simpa only [Bool.and_eq_true,decide_eq_true_eq,hPg_eq, job3TermPg, job3TermCs, job3SinG, job3CosG] using h)
    have hg_arg : qVal (spQAdd b.z0 b.q0) + qVal (spQSub b.z1 b.z0) * s + qVal (spQSub b.q1 b.q0) * t = g := by
      rw [qVal_spQAdd hz0d hq0d, qVal_spQSub hz1d hz0d, qVal_spQSub hq1d hq0d]; linarith only [hzs,hqt]
    have hu_arg : qVal (spQSub (spQAdd b.z0 b.q0) (spQMul (spQAdd (spQAdd b.z0 b.q0) (spQAdd b.z1 b.q1)) (1, 2))) +
        qVal (spQSub b.z1 b.z0) * s + qVal (spQSub b.q1 b.q0) * t =
        g - qVal (spQMul (spQAdd (spQAdd b.z0 b.q0) (spQAdd b.z1 b.q1)) (1, 2)) := by
      rw [qVal_spQSub hg0_d hgm_d]; linarith only [hg_arg]
    rw [hg_arg, hu_arg] at hpoly_le
    have hy0_v : qVal (24, 100) = yLo := by unfold qVal yLo; norm_num
    have homy_v : qVal (9424, 10000) = 1 - yLo ^ 2 := by unfold qVal yLo; norm_num
    rw [hy0_v, homy_v] at hpoly_le
    have hpos : 0 < evalPow2 b.poly s t / (b.scale : ℝ) :=
      div_pos (job3Certs_real_pos hb ⟨hs0, hs1⟩ ⟨ht0, ht1⟩) (Nat.cast_pos.mpr hscale_pos)
    have hU_err : |U - qVal (159349860184618, 10 ^ 14)| ≤ qVal (1, 10 ^ 14) := by
      unfold qVal; rw [abs_le]; have := hU.1; have := hU.2; unfold UWideLo UWideHi at hU
      push_cast; constructor <;> linarith only [hU.1,hU.2]
    have hres := job3_real_gap_pos
      (by unfold yLo; norm_num) (by unfold yLo; norm_num)
      (by unfold qVal; norm_num) (by unfold qVal; norm_num)
      hU_err hPerr.2 hklb.2 hcosq_bd hsing_bd hcosg_bd hsinq_bd htot.2 hpos hpoly_le
    unfold B_prof D_q
    linarith only [hres]
end
/-! ## 5. `job3Certs` 覆盖性定理与 `DT.Path19.Edges.three` 对接 -/

theorem job3Certs_cover {g q : ℝ} (hg : g ∈ GDom) (hq : q ∈ QDom) :
    ∃ b ∈ Data.job3Certs,
      g - q ∈ Icc (qVal b.z0) (qVal b.z1) ∧
      q ∈ Icc (qVal b.q0) (qVal b.q1) ∧
      ((b.branch = 0 ∧ g ≤ θLo) ∨ (b.branch = 1 ∧ θLo ≤ g)) := by
  have hg1 : (-837 / 1000 : ℝ) ≤ g := hg.1
  have hg2 : g ≤ (55 / 100 : ℝ) := hg.2
  have hq1 : (-42 / 1000 : ℝ) ≤ q := by have := hq.1; unfold qMax at this; linarith
  have hq2 : q ≤ (42 / 1000 : ℝ) := by have := hq.2; unfold qMax at this; linarith
  set z := g - q
  have hz_lo : (-879 / 1000 : ℝ) ≤ z := by dsimp only [z]; linarith
  have hz_hi : z ≤ (592 / 1000 : ℝ) := by dsimp only [z]; linarith
  by_cases hgl : g ≤ θLo
  · -- branch = 0
    have hz_u : z ≤ (-1 / 5 : ℝ) := by dsimp only [z]; unfold θLo at hgl; linarith
    by_cases h0 : z ≤ (-17 / 20 : ℝ)
    · exact ⟨Data.job3Certs[0]'(by decide), List.getElem_mem _,
        ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
        ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
        Or.inl ⟨by decide, hgl⟩⟩
    · by_cases h1 : z ≤ (-41 / 50 : ℝ)
      · exact ⟨Data.job3Certs[1]'(by decide), List.getElem_mem _,
          ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
          ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
          Or.inl ⟨by decide, hgl⟩⟩
      · by_cases h2 : z ≤ (-763 / 1000 : ℝ)
        · exact ⟨Data.job3Certs[2]'(by decide), List.getElem_mem _,
            ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
            ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
            Or.inl ⟨by decide, hgl⟩⟩
        · by_cases h3 : z ≤ (-147817 / 200000 : ℝ)
          · exact ⟨Data.job3Certs[3]'(by decide), List.getElem_mem _,
              ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
              ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
              Or.inl ⟨by decide, hgl⟩⟩
          · by_cases h4 : z ≤ (-1 / 2 : ℝ)
            · exact ⟨Data.job3Certs[4]'(by decide), List.getElem_mem _,
                ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
                ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
                Or.inl ⟨by decide, hgl⟩⟩
            · exact ⟨Data.job3Certs[5]'(by decide), List.getElem_mem _,
                ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
                ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
                Or.inl ⟨by decide, hgl⟩⟩
  · -- branch = 1
    have hgr : θLo ≤ g := le_of_not_ge hgl
    have hz_l : (-619543 / 1000000 : ℝ) ≤ z := by dsimp only [z]; unfold θLo at hgr; linarith
    by_cases h6 : z ≤ (-1 / 2 : ℝ)
    · exact ⟨Data.job3Certs[6]'(by decide), List.getElem_mem _,
        ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
        ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
        Or.inr ⟨by decide, hgr⟩⟩
    · by_cases h7 : z ≤ (-1 / 5 : ℝ)
      · exact ⟨Data.job3Certs[7]'(by decide), List.getElem_mem _,
          ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
          ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
          Or.inr ⟨by decide, hgr⟩⟩
      · by_cases h8 : z ≤ (1 / 20 : ℝ)
        · exact ⟨Data.job3Certs[8]'(by decide), List.getElem_mem _,
            ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
            ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
            Or.inr ⟨by decide, hgr⟩⟩
        · by_cases h9 : z ≤ (1 / 4 : ℝ)
          · exact ⟨Data.job3Certs[9]'(by decide), List.getElem_mem _,
              ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
              ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
              Or.inr ⟨by decide, hgr⟩⟩
          · by_cases h10 : z ≤ (21 / 50 : ℝ)
            · exact ⟨Data.job3Certs[10]'(by decide), List.getElem_mem _,
                ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
                ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
                Or.inr ⟨by decide, hgr⟩⟩
            · exact ⟨Data.job3Certs[11]'(by decide), List.getElem_mem _,
                ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
                ⟨by simp [Data.job3Certs, qVal]; linarith, by simp [Data.job3Certs, qVal]; linarith⟩,
                Or.inr ⟨by decide, hgr⟩⟩

/-- **主定理（严格版）**：在 `U ∈ [UWideLo, UWideHi]` 与全部 10 段 ODE 下界 `segKlbOk` 下，
    `y = yLo` 接缝上严格成立 `B_prof U (max 0 (θLo - g)) g yLo < D_q U K0 q g yLo`。 -/
theorem edges_three_strict_of_segKlb {U : ℝ} {K0 : ℝ → ℝ}
    (hU : U ∈ Icc UWideLo UWideHi)
    (hsegKlb : ∀ seg ∈ Data.odeSegCerts, segKlbOk K0 seg) :
    ∀ g ∈ GDom, ∀ q ∈ QDom, B_prof U (max 0 (θLo - g)) g yLo < D_q U K0 q g yLo := by
  intro g hg q hq
  obtain ⟨b, hb, hz, hqm, hbr⟩ := job3Certs_cover hg hq
  exact checkJob3ExactLink_sound hb hU hsegKlb hg hz hqm hbr

/-- **主定理（直接对齐 `DT.Path19.Edges.three` 类型）**。 -/
theorem edges_three_of_segKlb {U : ℝ} {K0 : ℝ → ℝ}
    (hU : U ∈ Icc UWideLo UWideHi)
    (hsegKlb : ∀ seg ∈ Data.odeSegCerts, segKlbOk K0 seg) :
    ∀ g ∈ GDom, ∀ q ∈ QDom, B_prof U (max 0 (θLo - g)) g yLo ≤ D_q U K0 q g yLo :=
  fun g hg q hq => (edges_three_strict_of_segKlb hU hsegKlb g hg q hq).le

/-- **直接构造 `DT.Path19.Edges`**：只需传入 `one`（`job1`）与 `two`（`job2`），
    `three`（`job3`）由本模块无额外假设闭合。 -/
theorem mkEdges_of_segKlb {U : ℝ} {K0 : ℝ → ℝ}
    (hU : U ∈ Icc UWideLo UWideHi)
    (hsegKlb : ∀ seg ∈ Data.odeSegCerts, segKlbOk K0 seg)
    (hone : ∀ y ∈ YDom, ∀ q ∈ QDom, B_prof U 0 gLo y ≤ D_q U K0 q gLo y)
    (htwo : ∀ y ∈ YDom, ∀ q ∈ QDom, B_prof U 0 gHi y ≤ D_q U K0 q gHi y) :
    DT.Path19.Edges U K0 :=
  { one := hone
    two := htwo
    three := edges_three_of_segKlb hU hsegKlb }

/-- **直接对接 `DT.Lean17J.K_pw_eq_B_on_yLo_seam`**。 -/
theorem K_pw_eq_B_on_yLo_seam_of_segKlb {U a g : ℝ} {K0 : ℝ → ℝ}
    (hU : U ∈ Icc UWideLo UWideHi)
    (hsegKlb : ∀ seg ∈ Data.odeSegCerts, segKlbOk K0 seg)
    (hg : g ∈ GDom)
    (ha0 : 0 ≤ a) (ha1 : a ≤ π / 2)
    (hB_anti : ∀ a₀, 0 ≤ a₀ → a₀ ≤ a → B_prof U a g yLo ≤ B_prof U a₀ g yLo) :
    K_pw U K0 a g yLo = B_prof U a g yLo :=
  K_pw_eq_B_on_yLo_seam ha0 ha1 hB_anti (edges_three_of_segKlb hU hsegKlb g hg)

end

/-! ## 6. 公理审计 -/

#print axioms spEvalKlbSub_sound
#print axioms spPgAtY24_sound
#print axioms job3Certs_meta_ok
#print axioms job3Certs_cover
#print axioms checkJob3ExactLink_sound
#print axioms edges_three_strict_of_segKlb
#print axioms edges_three_of_segKlb
#print axioms mkEdges_of_segKlb
#print axioms K_pw_eq_B_on_yLo_seam_of_segKlb

end DT.Lean21O
