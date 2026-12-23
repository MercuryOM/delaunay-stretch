import Inline21
import BaseG21
import Lean20F
namespace DT.Lean20G

open Set Real
open DelaunayLean.ExactUpper
open DT.Lean17J
open DT.Lean17J.Data
open DT.Lean18J

noncomputable section
section
attribute [local irreducible] Data.profPow3 spQAdd spQSub spQMul spQLe spNorm spAdd spSub spMul spScale spEvalKlbSub spSinBounds spCosBounds spSinQBound spCosQBound job12Py

lemma abs_qToR {w : Int × Nat} (h : 0 < w.2) (a : w.1.natAbs ≤ w.2) : |qToR w| ≤ 1 := by
  rw [qToR,abs_div,abs_of_pos (a:=(w.2:ℝ)) (Nat.cast_pos.mpr h)]
  apply (div_le_one (Nat.cast_pos.mpr h)).mpr
  simpa using (show (w.1.natAbs:ℝ) ≤ (w.2:ℝ) by exact_mod_cast a)
def packetOK (poly : List (List Int)) (scale : Nat)
    (By klb_q cos_q sin_q : SP1) (y0 dy UQ cg sg err_tot : Int × Nat) : Bool :=
  let nq := max poly.length (max klb_q.1.length (max cos_q.1.length sin_q.1.length))
  let ny := max ((poly.getD 0 []).length) By.1.length
  scale > 0 &&
  (List.range nq).all (fun a =>
    (List.range ny).all (fun k =>
      let t_By : Int × Nat := if a == 0 then (-By.1.getD k 0, By.2) else (0, 1)
      let t_klb : Int × Nat := if k == 0 then (klb_q.1.getD a 0, klb_q.2) else (0, 1)
      let t_const : Int × Nat := if a == 0 && k == 0 then spQSub (1, 1) err_tot else (0, 1)
      let t_cos : Int × Nat := if k == 0 then (-cos_q.1.getD a 0, cos_q.2) else (0, 1)
      let y_k : Int × Nat := if k == 0 then y0 else if k == 1 then dy else (0, 1)
      let t_yg : Int × Nat := if a == 0 then spQMul (-y_k.1, y_k.2) (spQAdd (1, 1) (spQMul UQ sg)) else (0, 1)
      let t_sin : Int × Nat := spQMul (spQMul UQ cg) (spQMul y_k (sin_q.1.getD a 0, sin_q.2))
      let fij := spQAdd (spQAdd (spQAdd (spQAdd (spQAdd t_By t_klb) t_const) t_cos) t_yg) t_sin
      spQLe ((poly.getD a []).getD k 0, scale) fij))

def newLink (g_val : Int × Nat) (b : Data.Job12Cert) : Bool :=
  let seg := Data.odeSegCerts.getD b.segIdx Data.odeSeg0
  let tg := spQMul g_val (invL0Num, invL0Den)
  let P_y := job12Py tg
  let err_P := spQMul (Int.ofNat absDPdtgNum, Data.profDen.toNat) (1, 10 ^ 16)
  let cLo := (spCosBounds g_val g_val).1
  let cHi := (spCosBounds g_val g_val).2
  let sLo := (spSinBounds g_val g_val).1
  let sHi := (spSinBounds g_val g_val).2
  let cl : Int × Nat := (cLo.1.getD 0 0, cLo.2)
  let ch : Int × Nat := (cHi.1.getD 0 0, cHi.2)
  let sl : Int × Nat := (sLo.1.getD 0 0, sLo.2)
  let sh : Int × Nat := (sHi.1.getD 0 0, sHi.2)
  let cg := spQMul (spQAdd cl ch) (1, 2)
  let sg := spQMul (spQAdd sl sh) (1, 2)
  let ec := spQMul (spQSub ch cl) (1, 2)
  let es := spQMul (spQSub sh sl) (1, 2)
  let err_g0 := if spQLe ec es then es else ec
  let UQ : Int × Nat := (159349860184618, 10 ^ 14)
  let UErr : Int × Nat := (1, 10 ^ 14)
  let dq := spQSub b.q1 b.q0
  let dy := spQSub b.y1 b.y0
  let z0 := spQSub g_val b.q1
  let z1 := spQSub g_val b.q0
  let klb := spEvalKlbSub seg z0 z1
  let klb_q0 := (klb.1.foldl (fun (acc, cur) c =>
    (spAdd acc (spScale c klb.2 cur), spMul cur ([1, -1], 1))) (spConst 0 1, spConst 1 1)).1
  let klb_q := if spQLe z1 (-763, 1000) then
    let c0 := spQMul (38, 10) (spQSub (-763, 1000) z1)
    let c1 := spQMul (38, 10) dq
    spAdd klb_q0 (spNorm ([c0.1 * Int.ofNat c1.2, c1.1 * Int.ofNat c0.2], c0.2 * c1.2))
  else klb_q0
  let sin_q := (spSinQBound b.q0 b.q1).1
  let err_sq := (spSinQBound b.q0 b.q1).2
  let cos_q := (spCosQBound b.q0 b.q1).1
  let err_cq := (spCosQBound b.q0 b.q1).2
  let err_tot := spQAdd (spQAdd (spQAdd err_P err_cq)
    (spQMul UQ (spQAdd (spQMul (2, 1) err_g0) err_sq))) (spQMul (2, 1) UErr)
  let y_lin : SP1 := spNorm ([b.y0.1 * Int.ofNat dy.2, dy.1 * Int.ofNat b.y0.2], b.y0.2 * dy.2)
  let By0 := (P_y.foldl (fun (acc, cur) c =>
    (spAdd acc (spScale c.1 c.2 cur), spMul cur y_lin)) (spConst 0 1, spConst 1 1)).1
  let By := spMul By0 (spSub (spConst 1 1) (spMul y_lin y_lin))
  packetOK b.poly b.scale By klb_q cos_q sin_q b.y0 dy UQ cg sg err_tot

theorem packet_ok
    {poly : List (List Int)} {scale : Nat} {By klb_q cos_q sin_q : SP1}
    {y0 dy UQ cg sg err_tot : Int × Nat} {s t y : ℝ}
    (hByD : 0 < By.2) (hklbD : 0 < klb_q.2)
    (hcosD : 0 < cos_q.2) (hsinD : 0 < sin_q.2)
    (hy0D : 0 < y0.2) (hdyD : 0 < dy.2)
    (hUQD : 0 < UQ.2) (hcgD : 0 < cg.2) (hsgD : 0 < sg.2) (herrD : 0 < err_tot.2)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hy_eq : y = qToR y0 + qToR dy * t)
    (hny2 : 2 ≤ (poly.getD 0 []).length)
    (hrowLen : ∀ row ∈ poly, row.length ≤ (poly.getD 0 []).length)
    (hpoly_ne : 0 < poly.length)
    (pkt : packetOK poly scale By klb_q cos_q sin_q y0 dy UQ cg sg err_tot = true) :
    0 < scale ∧ evalPow2 poly s t / (scale : ℝ) ≤
      -spEval By t + spEval klb_q s + (1 - qToR err_tot) - spEval cos_q s -
      y * (1 + qToR UQ * qToR sg) + qToR UQ * qToR cg * y * spEval sin_q s := by
  simp only [packetOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at pkt
  obtain ⟨q,coeff⟩ := pkt
  refine ⟨q,job12_poly_sum_le q hByD hklbD hcosD hsinD hy0D hdyD hUQD hcgD hsgD herrD hs0 ht0 hy_eq hny2 hrowLen hpoly_ne ?_⟩
  intro a ha k hk
  have v := coeff a ha k hk
  simp only [← Bool.and_eq_true] at v
  exact v

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3200000 in
theorem job12ExactLink_sound {U : ℝ} {K0 : ℝ → ℝ} {g_val : Int × Nat} {b : Data.Job12Cert}
    (hlink : newLink g_val b = true)
    (hmeta : checkJob12Meta g_val b = true)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 < evalPow2 b.poly s t)
    (henv : Job12Env U K0 g_val b)
    {q y : ℝ}
    (hq : q ∈ Icc (qToR b.q0) (qToR b.q1))
    (hy : y ∈ Icc (qToR b.y0) (qToR b.y1)) :
    B_prof U 0 (qToR g_val) y < D_q U K0 q (qToR g_val) y := by
  inline_defs =>
    have hm := job12Meta_of_check hmeta
    have hgD := hm.hgD; have hgAbs := hm.hgAbs; have hklbD := hm.hklbD
    have hsg0D := hm.hsg0D; have hsg1D := hm.hsg1D; have hsgLt := hm.hsgLt
    have hq0D := hm.hq0D; have hq1D := hm.hq1D; have hy0D := hm.hy0D; have hy1D := hm.hy1D
    have hqLt := hm.hqLt; have hyLt := hm.hyLt; have hy0NN := hm.hy0NN; have hy1LE := hm.hy1LE
    have hcLoD := hm.hcLoD; have hcHiD := hm.hcHiD; have hsLoD := hm.hsLoD; have hsHiD := hm.hsHiD
    have hcgAbs := hm.hcgAbs; have hny2 := hm.hny2; have hrowLen := hm.hrowLen
    set seg := Data.odeSegCerts.getD b.segIdx Data.odeSeg0
    set g := qToR g_val
    have hsgR : qToR seg.g0 < qToR seg.g1 := lt_of_cross hsg0D hsg1D hsgLt
    have hqR : qToR b.q0 < qToR b.q1 := lt_of_cross hq0D hq1D hqLt
    have hyR : qToR b.y0 < qToR b.y1 := lt_of_cross hy0D hy1D hyLt
    set s : ℝ := (q - qToR b.q0) / (qToR b.q1 - qToR b.q0)
    set t : ℝ := (y - qToR b.y0) / (qToR b.y1 - qToR b.y0)
    have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hq.1) (sub_nonneg.mpr hqR.le)
    have hs1 : s ≤ 1 := (div_le_one (sub_pos.mpr hqR)).mpr (sub_le_sub_right hq.2 _)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hyR.le)
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hyR)).mpr (sub_le_sub_right hy.2 _)
    have hq_eq : q = qToR b.q0 + (qToR b.q1 - qToR b.q0) * s := by
      have hne : qToR b.q1 - qToR b.q0 ≠ 0 := (sub_pos.mpr hqR).ne'
      dsimp [s]; field_simp [hne]; ring
    have hy_eq : y = qToR b.y0 + (qToR b.y1 - qToR b.y0) * t := by
      have hne : qToR b.y1 - qToR b.y0 ≠ 0 := (sub_pos.mpr hyR).ne'
      dsimp [t]; field_simp [hne]; ring
    have hy01 : y ∈ Icc (0 : ℝ) 1 := by
      have h0 : 0 ≤ qToR b.y0 := div_nonneg (by exact_mod_cast hy0NN) (Nat.cast_nonneg _)
      have h1 : qToR b.y1 ≤ 1 := (div_le_one (Nat.cast_pos.mpr hy1D)).mpr (by
        have := (Int.cast_le (R := ℝ)).mpr hy1LE; simpa [Int.ofNat_eq_natCast] using this)
      exact ⟨h0.trans hy.1, hy.2.trans h1⟩
    have hg_abs : |g| ≤ 1 := by
      unfold g qToR
      rw [abs_div, abs_of_pos (a := (g_val.2 : ℝ)) (Nat.cast_pos.mpr hgD)]
      refine (div_le_one (Nat.cast_pos.mpr hgD)).mpr ?_
      have : (g_val.1.natAbs : ℝ) ≤ (g_val.2 : ℝ) := by exact_mod_cast hgAbs
      have hab : |(g_val.1 : ℝ)| = (g_val.1.natAbs : ℝ) := by
        cases g_val.1 with
        | ofNat n => simp
        | negSucc n =>
          simp only [Int.natAbs_negSucc, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
          rw [abs_of_neg (by linarith [Nat.cast_nonneg (α := ℝ) n])]; push_cast; ring
      linarith
  
  
  
  
    let tg := spQMul g_val (invL0Num, invL0Den)
    let P_y := job12Py tg
    let err_P := spQMul (Int.ofNat absDPdtgNum, Data.profDen.toNat) (1, 10 ^ 16)
    let cLo := (spCosBounds g_val g_val).1
    let cHi := (spCosBounds g_val g_val).2
    let sLo := (spSinBounds g_val g_val).1
    let sHi := (spSinBounds g_val g_val).2
    let cl : Int × Nat := (cLo.1.getD 0 0, cLo.2)
    let ch : Int × Nat := (cHi.1.getD 0 0, cHi.2)
    let sl : Int × Nat := (sLo.1.getD 0 0, sLo.2)
    let sh : Int × Nat := (sHi.1.getD 0 0, sHi.2)
    let cg := spQMul (spQAdd cl ch) (1, 2)
    let sg := spQMul (spQAdd sl sh) (1, 2)
    let ec := spQMul (spQSub ch cl) (1, 2)
    let es := spQMul (spQSub sh sl) (1, 2)
    let err_g0 := if spQLe ec es then es else ec
    let UQ : Int × Nat := (159349860184618, 10 ^ 14)
    let UErr : Int × Nat := (1, 10 ^ 14)
    let dq := spQSub b.q1 b.q0
    let dy := spQSub b.y1 b.y0
    let z0 := spQSub g_val b.q1
    let z1 := spQSub g_val b.q0
    let klb := spEvalKlbSub seg z0 z1
    let klb_q0 := (klb.1.foldl (fun (acc, cur) c =>
      (spAdd acc (spScale c klb.2 cur), spMul cur ([1, -1], 1))) (spConst 0 1, spConst 1 1)).1
    let klb_q := if spQLe z1 (-763, 1000) then
      let c0 := spQMul (38, 10) (spQSub (-763, 1000) z1)
      let c1 := spQMul (38, 10) dq
      spAdd klb_q0 (spNorm ([c0.1 * Int.ofNat c1.2, c1.1 * Int.ofNat c0.2], c0.2 * c1.2))
    else klb_q0
    let sin_q := (spSinQBound b.q0 b.q1).1
    let err_sq := (spSinQBound b.q0 b.q1).2
    let cos_q := (spCosQBound b.q0 b.q1).1
    let err_cq := (spCosQBound b.q0 b.q1).2
    let err_tot := spQAdd (spQAdd (spQAdd err_P err_cq)
      (spQMul UQ (spQAdd (spQMul (2, 1) err_g0) err_sq))) (spQMul (2, 1) UErr)
    let y_lin : SP1 := spNorm ([b.y0.1 * Int.ofNat dy.2, dy.1 * Int.ofNat b.y0.2], b.y0.2 * dy.2)
    let By0 := (P_y.foldl (fun (acc, cur) c =>
      (spAdd acc (spScale c.1 c.2 cur), spMul cur y_lin)) (spConst 0 1, spConst 1 1)).1
    let By := spMul By0 (spSub (spConst 1 1) (spMul y_lin y_lin))
    let nq := max b.poly.length (max klb_q.1.length (max cos_q.1.length sin_q.1.length))
    let ny := max ((b.poly.getD 0 []).length) By.1.length
    -- 各分母严格正
    have hinvL0D : 0 < invL0Den := by unfold invL0Den; exact pow_pos (by decide : 0 < 10) 17
    have htgD : 0 < tg.2 := spQMul_den_pos hgD hinvL0D
    have hpdD : 0 < Data.profDen.toNat := profDen_toNat_pos
    have herrPD : 0 < err_P.2 := spQMul_den_pos hpdD (pow_pos (by decide : 0 < 10) 16)
    have hcgD : 0 < cg.2 :=
      spQMul_den_pos (a := spQAdd cl ch) (b := (1, 2))
        (spQAdd_den_pos (a := cl) (b := ch) hcLoD hcHiD) (by decide : 0 < 2)
    have hsgD : 0 < sg.2 :=
      spQMul_den_pos (a := spQAdd sl sh) (b := (1, 2))
        (spQAdd_den_pos (a := sl) (b := sh) hsLoD hsHiD) (by decide : 0 < 2)
    have hecD : 0 < ec.2 :=
      spQMul_den_pos (a := spQSub ch cl) (b := (1, 2))
        (spQSub_den_pos (a := ch) (b := cl) hcHiD hcLoD) (by decide : 0 < 2)
    have hesD : 0 < es.2 :=
      spQMul_den_pos (a := spQSub sh sl) (b := (1, 2))
        (spQSub_den_pos (a := sh) (b := sl) hsHiD hsLoD) (by decide : 0 < 2)
    have herrg0D : 0 < err_g0.2 := by
      by_cases h : spQLe ec es = true
      · simp [err_g0, h, hesD]
      · simp [err_g0, h, hecD]
    have hUQD : 0 < UQ.2 := by dsimp [UQ]; exact pow_pos (by decide : 0 < 10) 14
    have hUErrD : 0 < UErr.2 := by dsimp [UErr]; exact pow_pos (by decide : 0 < 10) 14
    have hdqD : 0 < dq.2 := spQSub_den_pos hq1D hq0D
    have hdyD : 0 < dy.2 := spQSub_den_pos hy1D hy0D
    have hz0D : 0 < z0.2 := spQSub_den_pos hgD hq1D
    have hz1D : 0 < z1.2 := spQSub_den_pos hgD hq0D
    have hklbSub := spEvalKlbSub_sound (seg := seg) (z0 := z0) (z1 := z1) hklbD hsg0D hsg1D hz0D hz1D hsgR (1 - s)
    have hklb_d : 0 < klb.2 := hklbSub.1
    have hklbq0 := spEval_rev_sound klb hklb_d s
    have hklbq0_d : 0 < klb_q0.2 := hklbq0.1
    have hklbq_d : 0 < klb_q.2 := by
      dsimp [klb_q]; split_ifs
      · apply spAdd_den_pos hklbq0_d
        apply spNorm_den_pos
        exact Nat.mul_pos (spQMul_den_pos (by norm_num) (spQSub_den_pos (by norm_num) hz1D))
          (spQMul_den_pos (by norm_num) hdqD)
      · exact hklbq0_d
    have ⟨hsinq_d, herrsq_d⟩ := spSinQBound_den_pos hq0D hq1D
    have ⟨hcosq_d, herrcq_d⟩ := spCosQBound_den_pos hq0D hq1D
    have herrtot_d : 0 < err_tot.2 :=
      spQAdd_den_pos (spQAdd_den_pos (spQAdd_den_pos herrPD herrcq_d)
        (spQMul_den_pos hUQD (spQAdd_den_pos (spQMul_den_pos (by norm_num) herrg0D) herrsq_d)))
        (spQMul_den_pos (by norm_num) hUErrD)
    have ⟨hylin_d, hylin_e⟩ := spEval_lin b.y0 dy hy0D hdyD t
    have hylin_eq : spEval y_lin t = y := by
      rw [hylin_e, qToR_spQSub hy1D hy0D, hy_eq]
    have hBy0 := spEval_foldl_q P_y y_lin (job12Py_mem_den_pos htgD) hylin_d t
    have hBy_d : 0 < By.2 :=
      spMul_den_pos hBy0.1 (spSub_den_pos (a := spConst 1 1) (by norm_num [spConst]) (spMul_den_pos hylin_d hylin_d))
    have hBy_eq : spEval By t = (1 - y ^ 2) * (evalPow3 Data.profPow3 1 (qToR tg) y / (Data.profDen : ℝ)) := by
      show spEval (spMul By0 (spSub (spConst 1 1) (spMul y_lin y_lin))) t = _
      rw [spEval_spMul hBy0.1 (spSub_den_pos (a := spConst 1 1) (by norm_num [spConst]) (spMul_den_pos hylin_d hylin_d)),
          spEval_spSub (a := spConst 1 1) (by norm_num [spConst]) (spMul_den_pos hylin_d hylin_d),
          spEval_spConst, spEval_spMul hylin_d hylin_d, hBy0.2, hylin_eq, job12Py_eval tg htgD y]
      norm_num; ring
    -- 1. b.poly(s, t) / scale ≤ 逐系数求和 = F(s, t)
    have hnq_pos : 0 < nq := lt_of_lt_of_le (by
      have h := hpos 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
      by_contra! hle
      have : b.poly.length = 0 := by omega
      unfold evalPow2 at h; simp [this] at h) (le_max_left _ _)
    have hny_ge2 : 2 ≤ ny := hny2.trans (le_max_left _ _)
    -- 2. 各误差与下界组合
    have hP_err : |P_prof 0 g y - evalPow3 Data.profPow3 1 (qToR tg) y / (Data.profDen : ℝ)| ≤ qToR err_P := by
      rw [P_prof_eq_evalPow3 0 g y]
      simp only [zero_div, sub_zero]
      have hpi := abs_inv_pi_div_two_sub_invL0
      have hinv_mem := inv_pi_div_two_mem_Icc
      have htg_real : g / (π / 2) = g * (1 / (π / 2)) := by ring
      have htg0_real : qToR tg = g * invL0 := by
        rw [qToR_spQMul hgD hinvL0D]; unfold g qToR invL0Num invL0Den invL0; push_cast; ring
      have hdiff : |g / (π / 2) - qToR tg| ≤ 1 / 10 ^ 16 := by
        rw [htg_real, htg0_real, ← mul_sub, abs_mul]
        calc |g| * |1 / (π / 2) - invL0|
            ≤ 1 * invLErr := mul_le_mul hg_abs hpi (abs_nonneg _) zero_le_one
          _ = 1 / 10 ^ 16 := by unfold invLErr; ring
      have htg_abs1 : |g / (π / 2)| ≤ 1 := by
        rw [htg_real, abs_mul]
        have hpos_inv : 0 ≤ 1 / (π / 2) := by linarith [hinv_mem.1, show (0 : ℝ) < invLLo by unfold invLLo; norm_num]
        rw [abs_of_nonneg hpos_inv]
        have hle_inv : 1 / (π / 2) ≤ 1 := by linarith [hinv_mem.2, show invLHi < 1 by unfold invLHi; norm_num]
        nlinarith [hg_abs, abs_nonneg g]
      have htg0_abs1 : |qToR tg| ≤ 1 := by
        rw [htg0_real, abs_mul, show |invL0| = invL0 by unfold invL0; norm_num]
        nlinarith [hg_abs, abs_nonneg g, show invL0 < 1 by unfold invL0; norm_num]
      have hlip := profPow3_lipschitz_tg hy01 htg_abs1 htg0_abs1
      have hpd_pos : (0 : ℝ) < (Data.profDen : ℝ) := by norm_num [Data.profDen]
      have hpd_eq : ((Data.profDen.toNat : Nat) : ℝ) = (Data.profDen : ℝ) := profDen_toNat_cast
      rw [← sub_div, abs_div, abs_of_pos hpd_pos]
      have herr_eq : qToR err_P = ((absDPdtgNum : ℝ) * (1 / 10 ^ 16)) / (Data.profDen : ℝ) := by
        rw [qToR_spQMul hpdD (by norm_num)]; unfold qToR; rw [hpd_eq, Int.ofNat_eq_natCast]; push_cast; ring
      rw [herr_eq]
      exact div_le_div_of_nonneg_right (hlip.trans (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _))) hpd_pos.le
    have hTrig := Lean20F.spTrigMidpoint_sound hgD
    have hcos_g_err : |cos g - qToR cg| ≤ qToR err_g0 := hTrig.2.2.2.2.2.2.2.2.2.2.1
    have hsin_g_err : |sin g - qToR sg| ≤ qToR err_g0 := hTrig.2.2.2.2.2.2.2.2.2.2.2
    have hcg_abs : |qToR cg| ≤ 1 := abs_qToR hcgD hcgAbs
    have hU_err : |U - qToR UQ| ≤ qToR UErr := by
      have ⟨hU1, hU2⟩ := henv.hU
      have h1 : (159349860184617 : ℝ) / 10 ^ 14 ≤ U := hU1
      have h2 : U ≤ (159349860184619 : ℝ) / 10 ^ 14 := hU2
      unfold UQ UErr qToR; rw [abs_le]; constructor <;> push_cast <;> linarith
    have hUQ_nn : 0 ≤ qToR UQ := by unfold UQ qToR; norm_num
    have hsin_q_err : |sin q - spEval sin_q s| ≤ qToR err_sq := henv.hsin_q q hq
    have hcos_q_err : |cos q - spEval cos_q s| ≤ qToR err_cq := henv.hcos_q q hq
    -- klb_q(s) ≤ Kbar K0 (g - q)
    have hklb_le_Kbar : spEval klb_q s ≤ Kbar K0 (g - q) := by
      have hklbq0_eq : spEval klb_q0 s =
          spEval (spNorm (seg.klbNums, seg.klbDen))
            (((g - q) - qToR seg.g0) / (qToR seg.g1 - qToR seg.g0)) := by
        rw [hklbq0.2, hklbSub.2]
        congr 1
        rw [qToR_spQSub hgD hq1D, qToR_spQSub hgD hq0D, hq_eq]; ring
      have hklbq0_le : spEval klb_q0 s ≤ K0 (g - q) := by
        rw [hklbq0_eq]; exact henv.hode q hq
      unfold Kbar
      dsimp [klb_q]
      split_ifs with hz1_kink
      · have hz1_le : qToR z1 ≤ -763 / 1000 := by
          simpa [qToR] using qToR_le_of_spQLe hz1D (by norm_num) hz1_kink
        set c0 := spQMul (38, 10) (spQSub (-763, 1000) z1)
        set c1 := spQMul (38, 10) dq
        have hc0D : 0 < c0.2 := spQMul_den_pos (by norm_num) (spQSub_den_pos (by norm_num) hz1D)
        have hc1D : 0 < c1.2 := spQMul_den_pos (by norm_num) hdqD
        obtain ⟨hlinKD, hlinKR⟩ := spEval_lin c0 c1 hc0D hc1D s
        have hsp_eq : spEval (spAdd klb_q0
            (spNorm ([c0.1 * Int.ofNat c1.2, c1.1 * Int.ofNat c0.2], c0.2 * c1.2))) s =
            spEval klb_q0 s + (qToR c0 + qToR c1 * s) := by
          rw [spEval_spAdd hklbq0_d hlinKD, hlinKR]
        have heq_goal : spEval (spAdd klb_q0
            (spNorm ([c0.1 * Int.ofNat c1.2, c1.1 * Int.ofNat c0.2], c0.2 * c1.2))) s =
            spEval klb_q0 s +
            ((38 : ℝ) / 10 * (-763 / 1000 - (g - qToR b.q0)) +
             (38 : ℝ) / 10 * (qToR b.q1 - qToR b.q0) * s) := by
          rw [hsp_eq,
              qToR_spQMul (by norm_num) (spQSub_den_pos (by norm_num) hz1D),
              qToR_spQSub (by norm_num) hz1D,
              qToR_spQMul (by norm_num) hdqD,
              qToR_spQSub hgD hq0D, qToR_spQSub hq1D hq0D]
          change spEval klb_q0 s + ((((38 : Int) : ℝ) / ((10 : Nat) : ℝ)) * (((-763 : Int) : ℝ) / ((1000 : Nat) : ℝ) - (g - qToR b.q0)) +
            (((38 : Int) : ℝ) / ((10 : Nat) : ℝ)) * (qToR b.q1 - qToR b.q0) * s) = _
          push_cast; ring
        have hz1_R : qToR z1 = g - qToR b.q0 := qToR_spQSub hgD hq0D
        have hz_le : g - q ≤ -763 / 1000 := by linarith only [hq.1, hz1_le, hz1_R]
        have hmax : max (0 : ℝ) (-763 / 1000 - (g - q)) = -763 / 1000 - (g - q) :=
          max_eq_right (by linarith only [hz_le])
        rw [hmax]
        have hlin_val : (38 : ℝ) / 10 * (-763 / 1000 - (g - qToR b.q0)) +
            (38 : ℝ) / 10 * (qToR b.q1 - qToR b.q0) * s =
            (38 / 10 : ℝ) * (-763 / 1000 - (g - q)) := by
          rw [hq_eq]; ring
        change spEval (spAdd klb_q0
            (spNorm ([c0.1 * Int.ofNat c1.2, c1.1 * Int.ofNat c0.2], c0.2 * c1.2))) s ≤ _
        linarith only [heq_goal, hlin_val, hklbq0_le]
      · have hmax_nn : 0 ≤ (38 / 10 : ℝ) * max 0 (-763 / 1000 - (g - q)) :=
          mul_nonneg (by norm_num) (le_max_left _ _)
        linarith [hklbq0_le, hmax_nn]
    -- err_tot 实数展开
    have herr_tot_eq : qToR err_tot =
        qToR err_P + qToR err_cq + qToR UQ * (2 * qToR err_g0 + qToR err_sq) + 2 * qToR UErr := by
      rw [qToR_spQAdd (spQAdd_den_pos (spQAdd_den_pos herrPD herrcq_d)
            (spQMul_den_pos hUQD (spQAdd_den_pos (spQMul_den_pos (by norm_num) herrg0D) herrsq_d)))
            (spQMul_den_pos (by norm_num) hUErrD),
          qToR_spQAdd (spQAdd_den_pos herrPD herrcq_d)
            (spQMul_den_pos hUQD (spQAdd_den_pos (spQMul_den_pos (by norm_num) herrg0D) herrsq_d)),
          qToR_spQAdd herrPD herrcq_d,
          qToR_spQMul hUQD (spQAdd_den_pos (spQMul_den_pos (by norm_num) herrg0D) herrsq_d),
          qToR_spQAdd (spQMul_den_pos (by norm_num) herrg0D) herrsq_d,
          qToR_spQMul (by norm_num) herrg0D,
          qToR_spQMul (by norm_num) hUErrD]
      unfold qToR; push_cast; ring
    -- 误差界：F_exact + err_tot ≤ D_q - B_prof
    set F_rhs : ℝ := -spEval By t + spEval klb_q s + (1 - qToR err_tot) - spEval cos_q s -
      y * (1 + qToR UQ * qToR sg) + qToR UQ * qToR cg * y * spEval sin_q s
    have hF_le_diff : F_rhs ≤ D_q U K0 q g y - B_prof U 0 g y := by
      unfold D_q B_prof; dsimp [F_rhs]; rw [hBy_eq]
      exact job12_error_bound_real hy01.1 hy01.2 hUQ_nn hcg_abs
        hP_err hcos_g_err hsin_g_err hU_err hsin_q_err hcos_q_err hklb_le_Kbar herr_tot_eq
    -- 3. 逐系数不等式 ⇒ b.poly(s, t) / scale ≤ F_rhs
    have hpoly_ne : 0 < b.poly.length := by
      have h := hpos 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
      by_contra! hle
      have : b.poly.length = 0 := by omega
      unfold evalPow2 at h; simp [this] at h
    have hpack : packetOK b.poly b.scale By klb_q cos_q sin_q b.y0 dy UQ cg sg err_tot = true := by
      exact hlink
    have hcombined := packet_ok (y:=y) hBy_d hklbq_d hcosq_d hsinq_d hy0D hdyD hUQD hcgD hsgD herrtot_d
      hs0 ht0 (by rw [qToR_spQSub hy1D hy0D, hy_eq]) hny2 hrowLen hpoly_ne hpack
    have hscale_pos := hcombined.1
    have hpoly_le : evalPow2 b.poly s t / (b.scale : ℝ) ≤ F_rhs := hcombined.2
    have hpos_div : 0 < evalPow2 b.poly s t / (b.scale : ℝ) :=
      div_pos (hpos s ⟨hs0, hs1⟩ t ⟨ht0, ht1⟩) (Nat.cast_pos.mpr hscale_pos)
    linarith only [hpos_div, hpoly_le, hF_le_diff]
end

/-! ## 5. `Data.job1Certs`（3 盒）与 `Data.job2Certs`（3 盒）真实核验、覆盖与 `Edges.one`/`two` 对接 -/


set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem cert1New : Data.job1Certs.all (newLink (-837,1000)) = true := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem cert2New : Data.job2Certs.all (newLink (55,100)) = true := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem job1Certs_meta : Data.job1Certs.all (checkJob12Meta (-837, 1000)) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem job2Certs_meta : Data.job2Certs.all (checkJob12Meta (55, 100)) = true := by decide

/-- 真实 `job1Certs` 任意盒内严格不等式 `B_prof U 0 gLo y < D_q U K0 q gLo y`。 -/
theorem job1Box_sound {U : ℝ} {K0 : ℝ → ℝ} {b : Data.Job12Cert} (hb : b ∈ Data.job1Certs)
    (henv : Job12Env U K0 (-837, 1000) b)
    {q y : ℝ} (hq : q ∈ Icc (qToR b.q0) (qToR b.q1)) (hy : y ∈ Icc (qToR b.y0) (qToR b.y1)) :
    B_prof U 0 gLo y < D_q U K0 q gLo y := by
  have hlink := (List.all_eq_true.mp cert1New) b hb
  have hmeta := (List.all_eq_true.mp job1Certs_meta) b hb
  have hg : qToR (-837, 1000) = gLo := by unfold qToR gLo; norm_num
  rw [← hg]
  exact job12ExactLink_sound hlink hmeta (fun s hs t ht => job1Certs_real_pos hb hs ht) henv hq hy

/-- 真实 `job2Certs` 任意盒内严格不等式 `B_prof U 0 gHi y < D_q U K0 q gHi y`。 -/
theorem job2Box_sound {U : ℝ} {K0 : ℝ → ℝ} {b : Data.Job12Cert} (hb : b ∈ Data.job2Certs)
    (henv : Job12Env U K0 (55, 100) b)
    {q y : ℝ} (hq : q ∈ Icc (qToR b.q0) (qToR b.q1)) (hy : y ∈ Icc (qToR b.y0) (qToR b.y1)) :
    B_prof U 0 gHi y < D_q U K0 q gHi y := by
  have hlink := (List.all_eq_true.mp cert2New) b hb
  have hmeta := (List.all_eq_true.mp job2Certs_meta) b hb
  have hg : qToR (55, 100) = gHi := by unfold qToR gHi; norm_num
  rw [← hg]
  exact job12ExactLink_sound hlink hmeta (fun s hs t ht => job2Certs_real_pos hb hs ht) henv hq hy

private def job12_coords (b : Data.Job12Cert) : (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) :=
  (b.q0, b.q1, b.y0, b.y1)

private theorem mem_job12_of_coords {L : List Data.Job12Cert} {q y : ℝ}
    (c : (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat))
    (hc : c ∈ L.map job12_coords)
    (hq : q ∈ Icc (qToR c.1) (qToR c.2.1))
    (hy : y ∈ Icc (qToR c.2.2.1) (qToR c.2.2.2)) :
    ∃ b ∈ L, q ∈ Icc (qToR b.q0) (qToR b.q1) ∧ y ∈ Icc (qToR b.y0) (qToR b.y1) := by
  obtain ⟨b, hb, heq⟩ := List.mem_map.mp hc
  unfold job12_coords at heq
  exact ⟨b, hb, by rw [← heq] at hq; exact hq, by rw [← heq] at hy; exact hy⟩

/-- `Data.job1Certs`（3 盒）完全覆盖 `QDom × YDom`。 -/
theorem cover_job1Certs {q y : ℝ} (hq : q ∈ QDom) (hy : y ∈ YDom) :
    ∃ b ∈ Data.job1Certs,
      q ∈ Icc (qToR b.q0) (qToR b.q1) ∧ y ∈ Icc (qToR b.y0) (qToR b.y1) := by
  have hco : Data.job1Certs.map job12_coords =
      [((13, 1000), (21, 500), (6, 25), (1, 1)),
       ((-17, 1000), (13, 1000), (6, 25), (1, 1)),
       ((-21, 500), (-17, 1000), (6, 25), (1, 1))] := by decide
  unfold QDom qMax at hq; unfold YDom yLo at hy
  by_cases h1 : 13 / 1000 ≤ q
  · exact mem_job12_of_coords ((13, 1000), (21, 500), (6, 25), (1, 1)) (by rw [hco]; decide)
      ⟨by unfold qToR; norm_num; linarith, by unfold qToR; norm_num; linarith [hq.2]⟩
      ⟨by unfold qToR; norm_num; linarith [hy.1], by unfold qToR; norm_num; linarith [hy.2]⟩
  · by_cases h2 : -17 / 1000 ≤ q
    · exact mem_job12_of_coords ((-17, 1000), (13, 1000), (6, 25), (1, 1)) (by rw [hco]; decide)
        ⟨by unfold qToR; norm_num; linarith, by unfold qToR; norm_num; linarith⟩
        ⟨by unfold qToR; norm_num; linarith [hy.1], by unfold qToR; norm_num; linarith [hy.2]⟩
    · exact mem_job12_of_coords ((-21, 500), (-17, 1000), (6, 25), (1, 1)) (by rw [hco]; decide)
        ⟨by unfold qToR; norm_num; linarith [hq.1], by unfold qToR; norm_num; linarith⟩
        ⟨by unfold qToR; norm_num; linarith [hy.1], by unfold qToR; norm_num; linarith [hy.2]⟩

/-- `Data.job2Certs`（3 盒）完全覆盖 `QDom × YDom`。 -/
theorem cover_job2Certs {q y : ℝ} (hq : q ∈ QDom) (hy : y ∈ YDom) :
    ∃ b ∈ Data.job2Certs,
      q ∈ Icc (qToR b.q0) (qToR b.q1) ∧ y ∈ Icc (qToR b.y0) (qToR b.y1) := by
  have hco : Data.job2Certs.map job12_coords =
      [((-21, 500), (21, 500), (6, 25), (31, 50)),
       ((-21, 500), (21, 500), (31, 50), (81, 100)),
       ((-21, 500), (21, 500), (81, 100), (1, 1))] := by decide
  unfold QDom qMax at hq; unfold YDom yLo at hy
  by_cases h1 : y ≤ 31 / 50
  · exact mem_job12_of_coords ((-21, 500), (21, 500), (6, 25), (31, 50)) (by rw [hco]; decide)
      ⟨by unfold qToR; norm_num; linarith [hq.1], by unfold qToR; norm_num; linarith [hq.2]⟩
      ⟨by unfold qToR; norm_num; linarith [hy.1], by unfold qToR; norm_num; linarith⟩
  · by_cases h2 : y ≤ 81 / 100
    · exact mem_job12_of_coords ((-21, 500), (21, 500), (31, 50), (81, 100)) (by rw [hco]; decide)
        ⟨by unfold qToR; norm_num; linarith [hq.1], by unfold qToR; norm_num; linarith [hq.2]⟩
        ⟨by unfold qToR; norm_num; linarith, by unfold qToR; norm_num; linarith⟩
    · exact mem_job12_of_coords ((-21, 500), (21, 500), (81, 100), (1, 1)) (by rw [hco]; decide)
        ⟨by unfold qToR; norm_num; linarith [hq.1], by unfold qToR; norm_num; linarith [hq.2]⟩
        ⟨by unfold qToR; norm_num; linarith, by unfold qToR; norm_num; linarith [hy.2]⟩

/-- 直接导出 `DT.Path19.Edges.one`（`g = gLo` 边）：
    `∀ y ∈ YDom, ∀ q ∈ QDom, B_prof U 0 gLo y ≤ D_q U K0 q gLo y`。 -/
theorem edges_one_of_certs {U : ℝ} {K0 : ℝ → ℝ}
    (henv : ∀ b ∈ Data.job1Certs, Job12Env U K0 (-837, 1000) b) :
    ∀ y ∈ YDom, ∀ q ∈ QDom, B_prof U 0 gLo y ≤ D_q U K0 q gLo y := by
  intro y hy q hq
  obtain ⟨b, hb, hqb, hyb⟩ := cover_job1Certs hq hy
  exact (job1Box_sound hb (henv b hb) hqb hyb).le

/-- 直接导出 `DT.Path19.Edges.two`（`g = gHi` 边）：
    `∀ y ∈ YDom, ∀ q ∈ QDom, B_prof U 0 gHi y ≤ D_q U K0 q gHi y`。 -/
theorem edges_two_of_certs {U : ℝ} {K0 : ℝ → ℝ}
    (henv : ∀ b ∈ Data.job2Certs, Job12Env U K0 (55, 100) b) :
    ∀ y ∈ YDom, ∀ q ∈ QDom, B_prof U 0 gHi y ≤ D_q U K0 q gHi y := by
  intro y hy q hq
  obtain ⟨b, hb, hqb, hyb⟩ := cover_job2Certs hq hy
  exact (job2Box_sound hb (henv b hb) hqb hyb).le

/-- 直接构造 `DT.Path19.Edges U K0`（将 `Edges.one`、`Edges.two` 替换为 `job1`/`job2` 证书，仅保留 `Edges.three`）。 -/
theorem edges_of_certs_and_three {U : ℝ} {K0 : ℝ → ℝ}
    (h1 : ∀ b ∈ Data.job1Certs, Job12Env U K0 (-837, 1000) b)
    (h2 : ∀ b ∈ Data.job2Certs, Job12Env U K0 (55, 100) b)
    (h3 : ∀ g ∈ GDom, ∀ q ∈ QDom, B_prof U (max 0 (θLo - g)) g yLo ≤ D_q U K0 q g yLo) :
    DT.Path19.Edges U K0 :=
  ⟨edges_one_of_certs h1, edges_two_of_certs h2, h3⟩

#print axioms job12ExactLink_sound
#print axioms job1Box_sound
#print axioms job2Box_sound
#print axioms edges_one_of_certs
#print axioms edges_two_of_certs
#print axioms edges_of_certs_and_three

end
end DT.Lean20G
