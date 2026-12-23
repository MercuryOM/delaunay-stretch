import Inline21
import BaseO21
import BaseP21
namespace DT.Lean21P

open Set Real
open DT.Lean17J DT.Lean18J DT.Lean20F
open DelaunayLean.ExactUpper

lemma bounded_paddable {n m : ℕ} (hnm : n ≤ m) {f : ℕ → ℝ}
    (hz : ∀ i, n ≤ i → i < m → f i = 0) :
    ∑ i ∈ Finset.range m, f i = ∑ i ∈ Finset.range n, f i := by
  symm
  apply Finset.sum_subset (Finset.range_mono hnm)
  intro i hi h
  exact hz _ (le_of_not_gt (fun h' => h (Finset.mem_range.mpr h'))) (Finset.mem_range.mp hi)
section
attribute [local irreducible] Data.profPow3 Data.job0Certs pLgyCached spQAdd spQSub spQMul spQLe spNorm spAdd spSub spMul spScale spEvalKlbSub spSinBounds spCosBounds spSinQBound spCosQBound buildBivarPows
set_option maxHeartbeats 6800000 in
/-- 对单个 `b ∈ Data.job0Certs`，显式假设 `U ∈ [UWideLo, UWideHi]` 与所属 ODE 段的真实下界，
    证明盒内每一点 `(z, q, y)` 都满足 `B_prof U (π/2) (z + q) y < D_q U K0 q (z + q) y`。 -/
theorem job0Box_sound {U : ℝ} {K0 : ℝ → ℝ} {b : Data.Job0Cert}
    (hb : b ∈ Data.job0Certs)
    (hU : U ∈ Icc UWideLo UWideHi)
    (hsegKlb : ∀ (hi : b.segIdx < Data.odeSegCerts.length),
      let seg := Data.odeSegCerts.getD b.segIdx Data.odeSeg0
      ∀ z ∈ Icc (qVal seg.g0) (qVal seg.g1),
        evalPow1 seg.klbNums ((z - qVal seg.g0) / (qVal seg.g1 - qVal seg.g0)) / (seg.klbDen : ℝ) ≤ K0 z)
    {z q y : ℝ}
    (hz : z ∈ Icc (qVal b.z0) (qVal b.z1))
    (hq : q ∈ Icc (qVal b.q0) (qVal b.q1))
    (hy : y ∈ Icc (qVal b.y0) (qVal b.y1)) :
    B_prof U (π / 2) (z + q) y < D_q U K0 q (z + q) y := by
  inline_defs =>
    -- 1. 解包元数据
    obtain ⟨hsegIdx, hz0d, hz1d, hq0d, hq1d, hy0d, hy1d, hsc_pos,
      hzlt, hqlt, hylt, hz0_seg, hz1_seg, hz0_dom, hz1_dom,
      hq0_dom, hq1_dom, hy0_dom, hy1_dom, hpoly_l0, hpoly_l12⟩ := job0Meta_unpack hb
    have ⟨hg0d, hg1d, hklbD, hglt_seg⟩ := seg_meta_unpack hsegIdx
    set seg := Data.odeSegCerts.getD b.segIdx Data.odeSeg0
    -- 2. 归一化参数 (s, t, u) ∈ [0, 1]³
    set s : ℝ := (z - qVal b.z0) / (qVal b.z1 - qVal b.z0)
    set t : ℝ := (q - qVal b.q0) / (qVal b.q1 - qVal b.q0)
    set u : ℝ := (y - qVal b.y0) / (qVal b.y1 - qVal b.y0)
    have hs : s ∈ Icc (0 : ℝ) 1 := by
      dsimp only [s]; constructor
      · exact div_nonneg (by linarith [hz.1]) (by linarith)
      · rw [div_le_one (by linarith)]; linarith [hz.2]
    have ht : t ∈ Icc (0 : ℝ) 1 := by
      dsimp only [t]; constructor
      · exact div_nonneg (by linarith [hq.1]) (by linarith)
      · rw [div_le_one (by linarith)]; linarith [hq.2]
    have hu : u ∈ Icc (0 : ℝ) 1 := by
      dsimp only [u]; constructor
      · exact div_nonneg (by linarith [hy.1]) (by linarith)
      · rw [div_le_one (by linarith)]; linarith [hy.2]
    have hz_eq : qVal b.z0 + (qVal b.z1 - qVal b.z0) * s = z := by
      dsimp only [s]; field_simp [sub_ne_zero.mpr hzlt.ne']; ring
    have hq_eq : qVal b.q0 + (qVal b.q1 - qVal b.q0) * t = q := by
      dsimp only [t]; field_simp [sub_ne_zero.mpr hqlt.ne']; ring
    have hy_eq : qVal b.y0 + (qVal b.y1 - qVal b.y0) * u = y := by
      dsimp only [u]; field_simp [sub_ne_zero.mpr hylt.ne']; ring
    -- 3. `evalPow3 b.poly s t u > 0`
    have hpos_poly : 0 < evalPow3 b.poly s t u := job0Certs_real_pos hb hs ht hu
    have hsc_R : (0 : ℝ) < (b.scale : ℝ) := Nat.cast_pos.mpr hsc_pos
    have hpos_scaled : 0 < evalPow3 b.poly s t u / (b.scale : ℝ) := div_pos hpos_poly hsc_R
    -- 4. 解包 `job0Certs_trig_sound`
    have htrig := job0Certs_trig_sound hb hs.1 hs.2 ht.1 ht.2
    dsimp only at htrig
    rw [hz_eq, hq_eq] at htrig
    -- 5. 解包 `checkJob0ExactLink b = true`
    have hlink := List.all_eq_true.mp job0Certs_link b hb
  
    let dz := spQSub b.z1 b.z0
    let dq := spQSub b.q1 b.q0
    let dy := spQSub b.y1 b.y0
    let klb0 := spEvalKlbSub seg b.z0 b.z1
    let klb := if spQLe b.z1 (-763, 1000) then
      let c0 := spQMul (38, 10) (spQSub (-763, 1000) b.z0)
      let c1 := spQMul (-38, 10) dz
      spAdd klb0 (spNorm ([c0.1 * Int.ofNat c1.2, c1.1 * Int.ofNat c0.2], c0.2 * c1.2))
    else klb0
    let g0 := spQAdd b.z0 b.q0
    let g1 := spQAdd b.z1 b.q1
    let gm := spQMul (spQAdd g0 g1) (1, 2)
    let rad_g := spQMul (spQSub g1 g0) (1, 2)
    let cLo := (spCosBounds gm gm).1
    let cHi := (spCosBounds gm gm).2
    let sLo := (spSinBounds gm gm).1
    let sHi := (spSinBounds gm gm).2
    let cl : Int × Nat := (cLo.1.getD 0 0, cLo.2)
    let ch : Int × Nat := (cHi.1.getD 0 0, cHi.2)
    let sl : Int × Nat := (sLo.1.getD 0 0, sLo.2)
    let sh : Int × Nat := (sHi.1.getD 0 0, sHi.2)
    let cgm := spQMul (spQAdd cl ch) (1, 2)
    let sgm := spQMul (spQAdd sl sh) (1, 2)
    let ec := spQMul (spQSub ch cl) (1, 2)
    let es := spQMul (spQSub sh sl) (1, 2)
    let err_g0 := if spQLe ec es then es else ec
    let u0 := spQSub g0 gm
    let Upow := buildBivarPows u0 dz dq 4
    let ds_seq : List (Int × Nat) := [sgm, cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2)]
    let dc_seq : List (Int × Nat) := [cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2), sgm]
    let facs : List Nat := [1, 1, 2, 6, 24]
    let sin_g (a bb : Nat) : Int × Nat :=
      (List.range 5).foldl (fun acc m =>
        let fs := spQMul (ds_seq.getD (m % 4) (0, 1)) (1, facs.getD m 1)
        let uv := ((Upow.getD m []).getD a []).getD bb (0, 1)
        spQAdd acc (spQMul fs uv)) (0, 1)
    let cos_g (a bb : Nat) : Int × Nat :=
      (List.range 5).foldl (fun acc m =>
        let fc := spQMul (dc_seq.getD (m % 4) (0, 1)) (1, facs.getD m 1)
        let uv := ((Upow.getD m []).getD a []).getD bb (0, 1)
        spQAdd acc (spQMul fc uv)) (0, 1)
    let rad_sum := (List.range 5).foldl (fun (acc, rp) m =>
      (spQAdd acc (spQMul rp (1, facs.getD m 1)), spQMul rp rad_g)) ((0, 1), (1, 1)) |>.1
    let err_gt := spQAdd (spQMul err_g0 rad_sum) (spQMul (rad_g.1 ^ 5, rad_g.2 ^ 5) (1, 120))
    let sin_q := (spSinQBound b.q0 b.q1).1
    let err_sq := (spSinQBound b.q0 b.q1).2
    let cos_q := (spCosQBound b.q0 b.q1).1
    let err_cq := (spCosQBound b.q0 b.q1).2
    let UQ : Int × Nat := (159349860184618, 10 ^ 14)
    let UErr : Int × Nat := (1, 10 ^ 14)
    let P_L_ERR := spQMul (Int.ofNat absDPdtgNum, Data.profDen.toNat) (1, 10 ^ 16)
    let err_tot := spQAdd (spQAdd (spQAdd (spQAdd P_L_ERR err_cq)
      (spQMul UQ (spQAdd (spQMul (2, 1) err_gt) err_sq))) (spQMul (2, 1) UErr))
      (spQMul UQ (spQMul err_gt err_sq))
    -- 分母正性
    have hdzd : 0 < dz.2 := spQSub_den_pos hz1d hz0d
    have hdqd : 0 < dq.2 := spQSub_den_pos hq1d hq0d
    have hdyd : 0 < dy.2 := spQSub_den_pos hy1d hy0d
    have hg0d' : 0 < g0.2 := spQAdd_den_pos hz0d hq0d
    have hg1d' : 0 < g1.2 := spQAdd_den_pos hz1d hq1d
    have hgmd : 0 < gm.2 := spQMul_den_pos (spQAdd_den_pos hg0d' hg1d') (by norm_num)
    have hu0d : 0 < u0.2 := spQSub_den_pos hg0d' hgmd
    have hklb0_res := spEvalKlbSub_sound hg0d hg1d hklbD hglt_seg hz0d hz1d s
    have hklb0d : 0 < klb0.2 := hklb0_res.1
    have hklbd : 0 < klb.2 := by
      dsimp only [klb]; split_ifs
      · exact spAdd_den_pos hklb0d (spNorm_den_pos (Nat.mul_pos
          (spQMul_den_pos (by norm_num) (spQSub_den_pos (by norm_num) hz0d))
          (spQMul_den_pos (by norm_num) hdzd)))
      · exact hklb0d
    have hcos_gm := Lean20F.spCosBounds_sound 0 hgmd hgmd
    have hsin_gm := Lean20F.spSinBounds_sound hgmd hgmd (show qVal gm ≤ qVal gm from le_rfl) (s := 0) (by norm_num) (by norm_num)
    have hcld : 0 < cl.2 := hcos_gm.1
    have hchd : 0 < ch.2 := hcos_gm.2.1
    have hsld : 0 < sl.2 := hsin_gm.1
    have hshd : 0 < sh.2 := hsin_gm.2.1
    have hcgmd : 0 < cgm.2 := spQMul_den_pos (spQAdd_den_pos hcld hchd) (by norm_num)
    have hsgmd : 0 < sgm.2 := spQMul_den_pos (spQAdd_den_pos hsld hshd) (by norm_num)
    have herr_gtd : 0 < err_gt.2 := htrig.1
    have hsin_qd : 0 < sin_q.2 := htrig.2.1
    have herr_sqd : 0 < err_sq.2 := htrig.2.2.1
    have hcos_qd : 0 < cos_q.2 := htrig.2.2.2.1
    have herr_cqd : 0 < err_cq.2 := htrig.2.2.2.2.1
    have hprofD_toNat_pos : 0 < Data.profDen.toNat := by unfold Data.profDen; norm_num
    have hPLERRd : 0 < P_L_ERR.2 := spQMul_den_pos hprofD_toNat_pos (by norm_num)
    have hUQd : 0 < UQ.2 := by norm_num
    have hUErrd : 0 < UErr.2 := by norm_num
    have herr_totd : 0 < err_tot.2 :=
      spQAdd_den_pos (spQAdd_den_pos (spQAdd_den_pos (spQAdd_den_pos hPLERRd herr_cqd)
        (spQMul_den_pos hUQd (spQAdd_den_pos (spQMul_den_pos (by norm_num) herr_gtd) herr_sqd)))
        (spQMul_den_pos (by norm_num) hUErrd))
        (spQMul_den_pos hUQd (spQMul_den_pos herr_gtd herr_sqd))
    -- Upow 分母正性
    have ⟨_, hUpow_all⟩ := buildBivarPows_sound hu0d hdzd hdqd 4 s t
    have hUpow_den : ∀ m ≤ 4, ∀ a bb, 0 < (((Upow.getD m []).getD a []).getD bb (0, 1)).2 := by
      intro m hm a bb
      obtain ⟨⟨_, hrow, htri⟩, _⟩ := hUpow_all m hm
      by_cases hab : m + 1 ≤ a + bb
      · rw [htri a bb hab]; norm_num
      · exact (hrow a (by omega)).2 bb (by omega)
    have hsin_g_den : ∀ a bb, 0 < (sin_g a bb).2 := by
      intro a bb
      refine (foldl_range_spQAdd_sound (n := 5) (f := fun m =>
        spQMul (spQMul (ds_seq.getD (m % 4) (0, 1)) (1, facs.getD m 1))
          (((Upow.getD m []).getD a []).getD bb (0, 1))) ?_).1
      intro m hm
      refine spQMul_den_pos (spQMul_den_pos ?_ ?_) (hUpow_den m (by omega) a bb)
      · have : m % 4 < 4 := Nat.mod_lt m (by omega)
        interval_cases (m % 4) <;> dsimp [ds_seq] <;> assumption
      · interval_cases m <;> dsimp [facs] <;> norm_num
    have hcos_g_den : ∀ a bb, 0 < (cos_g a bb).2 := by
      intro a bb
      refine (foldl_range_spQAdd_sound (n := 5) (f := fun m =>
        spQMul (spQMul (dc_seq.getD (m % 4) (0, 1)) (1, facs.getD m 1))
          (((Upow.getD m []).getD a []).getD bb (0, 1))) ?_).1
      intro m hm
      refine spQMul_den_pos (spQMul_den_pos ?_ ?_) (hUpow_den m (by omega) a bb)
      · have : m % 4 < 4 := Nat.mod_lt m (by omega)
        interval_cases (m % 4) <;> dsimp [dc_seq] <;> assumption
      · interval_cases m <;> dsimp [facs] <;> norm_num
    -- 逐系数不等式从 hlink 解包
  
    let dy_d := b.y0.2 * b.y1.2
    let y0_i := b.y0.1 * Int.ofNat b.y1.2
    let dy_i := b.y1.1 * Int.ofNat b.y0.2 - y0_i
    let P_gy_sh := pLgyCached.map (fun row => intPolyShift1 row y0_i dy_i dy_d)
    let dP_y := pLgyBaseDen * (dy_d ^ 9)
    let omy : List Int := [Int.ofNat (dy_d ^ 2) - y0_i * y0_i, -2 * y0_i * dy_i, -(dy_i * dy_i)]
    let d_omy := dy_d ^ 2
    let BP_y := P_gy_sh.map (fun row =>
      (List.range 12).map (fun m =>
        (List.range 3).foldl (fun acc r =>
          if r ≤ m then acc + row.getD (m - r) 0 * omy.getD r 0 else acc) 0))
    let dBP_y := dP_y * d_omy
    let d_all : Nat := g0.2 * dz.2 * dq.2
    let g0_i : Int := g0.1 * Int.ofNat (dz.2 * dq.2)
    let dz_i : Int := dz.1 * Int.ofNat (g0.2 * dq.2)
    let dq_i : Int := dq.1 * Int.ofNat (g0.2 * dz.2)
    let dP3_all := dBP_y * (d_all ^ 9)
    let d_all_pows := (List.range 10).map (fun j => Int.ofNat (d_all ^ (9 - j)))
    let nz := max b.poly.length (max klb.1.length 5)
    let nq := max (b.poly.getD 0 []).length (4 + sin_q.1.length)
    let ny := max ((b.poly.getD 0 []).getD 0 []).length 12
    have hpoly0_len : (b.poly.getD 0 []).length = 10 := by
      rw [getD_eq_getElem' b.poly (by omega : 0 < b.poly.length) []]
      exact (hpoly_l12 _ (List.getElem_mem (by omega))).1
    have hpoly00_len : ((b.poly.getD 0 []).getD 0 []).length = 12 := by
      rw [getD_eq_getElem' b.poly (by omega : 0 < b.poly.length) []]
      have hm := hpoly_l12 (b.poly[0]'(by omega)) (List.getElem_mem (by omega))
      have hk : 0 < (b.poly[0]'(by omega)).length := by rw [hm.1];decide
      rw [getD_eq_getElem' _ hk []]
      exact hm.2 _ (List.getElem_mem hk)
  
  
  
    have hnz_ge : 10 ≤ nz := by dsimp only [nz]; omega
    have hnq_ge : 10 ≤ nq := by dsimp only [nq]; omega
    have hny_ge : 12 ≤ ny := by dsimp only [ny]; omega
    have hdP3_pos : 0 < dP3_all := by
      dsimp only [dP3_all, dBP_y, dP_y, d_omy, d_all, dy_d, pLgyBaseDen, invL0Den]
      positivity
    -- 利用 Lean18J.checkJob0ExactLink.gpowsInt 直接建立 GpowI 规范（不透明局部变量，防止 whnf 展开）
    have hGspec_raw := (gpowsInt_spec
      (f := DT.Lean18J.checkJob0ExactLink.gpowsInt g0_i dz_i dq_i)
      (g0_i := g0_i) (dz_i := dz_i) (dq_i := dq_i)
      (gpowsInt_zero g0_i dz_i dq_i)
      (gpowsInt_succ g0_i dz_i dq_i)
      9 s t).2
    let GpowI := DT.Lean18J.checkJob0ExactLink.gpowsInt g0_i dz_i dq_i 9
    have hGspec : ∀ j ≤ 9, BivarIntShape (j + 1) (GpowI.getD j []) ∧
        bivarEvalInt (GpowI.getD j []) s t =
          ((g0_i : ℝ) + (dz_i : ℝ) * s + (dq_i : ℝ) * t) ^ j := hGspec_raw
  
    -- 逐系数实数不等式
    unfold checkJob0ExactLink at hlink
    rw [Bool.and_eq_true] at hlink
    have hcoeff_raw := hlink.2
    simp only [List.all_eq_true,List.mem_range] at hcoeff_raw
    have hcoeff : ∀ a < nz, ∀ bb < nq, ∀ m < ny,
        let t_klb : Int × Nat := if bb == 0 then (klb.1.getD a 0, klb.2) else (0, 1)
        let t_const0 : Int × Nat := if a == 0 && bb == 0 then spQSub (1, 1) err_tot else (0, 1)
        let t_cos : Int × Nat := if a == 0 then (-cos_q.1.getD bb 0, cos_q.2) else (0, 1)
        let sg_ab := if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then sin_g a bb else (0, 1)
        let cs_ab := (List.range (min (bb + 1) 5)).foldl (fun acc b1 =>
          let b2 := bb - b1
          if a ≤ 4 && a + b1 ≤ 4 && b2 < sin_q.1.length then
            spQAdd acc (spQMul (cos_g a b1) (sin_q.1.getD b2 0, sin_q.2))
          else acc) (0, 1)
        let rem0 := spQAdd (spQAdd t_klb t_const0) t_cos
        let yt : Int × Nat :=
          if m == 0 then
            let t_y0 := if a == 0 && bb == 0 then (-b.y0.1, b.y0.2) else (0, 1)
            let t_sg := spQMul (spQMul (-UQ.1, UQ.2) b.y0) sg_ab
            let t_cs := spQMul (spQMul UQ b.y0) cs_ab
            spQAdd (spQAdd (spQAdd rem0 t_y0) t_sg) t_cs
          else if m == 1 then
            let t_y1 := if a == 0 && bb == 0 then (-dy.1, dy.2) else (0, 1)
            let t_sg := spQMul (spQMul (-UQ.1, UQ.2) dy) sg_ab
            let t_cs := spQMul (spQMul UQ dy) cs_ab
            spQAdd (spQAdd t_y1 t_sg) t_cs
          else (0, 1)
        let p3_n : Int := -(List.range 10).foldl (fun acc j =>
          if a + bb ≤ j then
            acc + (BP_y.getD j []).getD m 0 * ((GpowI.getD j []).getD a []).getD bb 0 * d_all_pows.getD j 0
          else acc) 0
        ((((b.poly.getD a []).getD bb []).getD m 0 : Int) : ℝ) / (b.scale : ℝ) ≤
          qVal (p3_n, dP3_all) + qVal yt := by
      intro a ha bb hbb m hm
      have hyt_d : 0 < (
          let t_klb : Int × Nat := if bb == 0 then (klb.1.getD a 0, klb.2) else (0, 1)
          let t_const0 : Int × Nat := if a == 0 && bb == 0 then spQSub (1, 1) err_tot else (0, 1)
          let t_cos : Int × Nat := if a == 0 then (-cos_q.1.getD bb 0, cos_q.2) else (0, 1)
          let sg_ab := if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then sin_g a bb else (0, 1)
          let cs_ab := (List.range (min (bb + 1) 5)).foldl (fun acc b1 =>
            let b2 := bb - b1
            if a ≤ 4 && a + b1 ≤ 4 && b2 < sin_q.1.length then
              spQAdd acc (spQMul (cos_g a b1) (sin_q.1.getD b2 0, sin_q.2))
            else acc) (0, 1)
          let rem0 := spQAdd (spQAdd t_klb t_const0) t_cos
          if m == 0 then
            let t_y0 := if a == 0 && bb == 0 then (-b.y0.1, b.y0.2) else (0, 1)
            let t_sg := spQMul (spQMul (-UQ.1, UQ.2) b.y0) sg_ab
            let t_cs := spQMul (spQMul UQ b.y0) cs_ab
            spQAdd (spQAdd (spQAdd rem0 t_y0) t_sg) t_cs
          else if m == 1 then
            let t_y1 := if a == 0 && bb == 0 then (-dy.1, dy.2) else (0, 1)
            let t_sg := spQMul (spQMul (-UQ.1, UQ.2) dy) sg_ab
            let t_cs := spQMul (spQMul UQ dy) cs_ab
            spQAdd (spQAdd t_y1 t_sg) t_cs
          else (0, 1)).2 := by
        have ht_klb : 0 < (if bb == 0 then (klb.1.getD a 0, klb.2) else (0, 1)).2 := by
          split_ifs <;> [exact hklbd; norm_num]
        have ht_c0 : 0 < (if a == 0 && bb == 0 then spQSub (1, 1) err_tot else (0, 1)).2 := by
          split_ifs <;> [exact spQSub_den_pos (by norm_num) herr_totd; norm_num]
        have ht_cos : 0 < (if a == 0 then (-cos_q.1.getD bb 0, cos_q.2) else (0, 1)).2 := by
          split_ifs <;> [exact hcos_qd; norm_num]
        have hsg : 0 < (if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then sin_g a bb else (0, 1)).2 := by
          split_ifs <;> [exact hsin_g_den a bb; norm_num]
        have hcs : 0 < ((List.range (min (bb + 1) 5)).foldl (fun acc b1 =>
            let b2 := bb - b1
            if a ≤ 4 && a + b1 ≤ 4 && b2 < sin_q.1.length then
              spQAdd acc (spQMul (cos_g a b1) (sin_q.1.getD b2 0, sin_q.2))
            else acc) (0, 1)).2 := by
          induction (min (bb + 1) 5) with
          | zero => norm_num
          | succ k ihk =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            dsimp only
            split_ifs
            · exact spQAdd_den_pos ihk (spQMul_den_pos (hcos_g_den a k)
                (show 0 < (sin_q.1.getD (bb-k) 0,sin_q.2).2 from hsin_qd))
            · exact ihk
  
  
        have hrem0 := spQAdd_den_pos (spQAdd_den_pos ht_klb ht_c0) ht_cos
        have hy0t : 0 < (if a == 0 && bb == 0 then (-b.y0.1, b.y0.2) else (0, 1)).2 := by
          split_ifs <;> [exact hy0d; norm_num]
        have hy1t : 0 < (if a == 0 && bb == 0 then (-dy.1, dy.2) else (0, 1)).2 := by
          split_ifs <;> [exact hdyd; norm_num]
        have hnq : 0 < ((-UQ.1,UQ.2) : Int × Nat).2 := hUQd
        dsimp only
        by_cases m0 : (m == 0) = true
        · rw [if_pos m0]
          exact spQAdd_den_pos (spQAdd_den_pos (spQAdd_den_pos hrem0 hy0t)
            (spQMul_den_pos (spQMul_den_pos hnq hy0d) hsg))
            (spQMul_den_pos (spQMul_den_pos hUQd hy0d) hcs)
        rw [if_neg m0]
        by_cases m1 : (m == 1) = true
        · rw [if_pos m1]
          exact spQAdd_den_pos (spQAdd_den_pos hy1t
            (spQMul_den_pos (spQMul_den_pos hnq hdyd) hsg))
            (spQMul_den_pos (spQMul_den_pos hUQd hdyd) hcs)
        rw [if_neg m1];decide
  
  
  
  
  
  
  
  
  
      have hc := of_decide_eq_true (hcoeff_raw a ha bb hbb m hm)
      try dsimp only at hc
      let yt :=
        let t_klb : Int × Nat := if bb == 0 then (klb.1.getD a 0, klb.2) else (0, 1)
        let t_const0 : Int × Nat := if a == 0 && bb == 0 then spQSub (1, 1) err_tot else (0, 1)
        let t_cos : Int × Nat := if a == 0 then (-cos_q.1.getD bb 0, cos_q.2) else (0, 1)
        let sg_ab := if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then sin_g a bb else (0, 1)
        let cs_ab := (List.range (min (bb + 1) 5)).foldl (fun acc b1 =>
          let b2 := bb - b1
          if a ≤ 4 && a + b1 ≤ 4 && b2 < sin_q.1.length then
            spQAdd acc (spQMul (cos_g a b1) (sin_q.1.getD b2 0, sin_q.2))
          else acc) (0, 1)
        let rem0 := spQAdd (spQAdd t_klb t_const0) t_cos
        if m == 0 then
          let t_y0 := if a == 0 && bb == 0 then (-b.y0.1, b.y0.2) else (0, 1)
          let t_sg := spQMul (spQMul (-UQ.1, UQ.2) b.y0) sg_ab
          let t_cs := spQMul (spQMul UQ b.y0) cs_ab
          spQAdd (spQAdd (spQAdd rem0 t_y0) t_sg) t_cs
        else if m == 1 then
          let t_y1 := if a == 0 && bb == 0 then (-dy.1, dy.2) else (0, 1)
          let t_sg := spQMul (spQMul (-UQ.1, UQ.2) dy) sg_ab
          let t_cs := spQMul (spQMul UQ dy) cs_ab
          spQAdd (spQAdd t_y1 t_sg) t_cs
        else (0, 1)
      let p3_n : Int := -(List.range 10).foldl (fun acc j =>
        if a + bb ≤ j then
          acc + (BP_y.getD j []).getD m 0 * ((GpowI.getD j []).getD a []).getD bb 0 * d_all_pows.getD j 0
        else acc) 0
      have hdP3_R : (0 : ℝ) < (dP3_all : ℝ) := Nat.cast_pos.mpr hdP3_pos
      have hyt_R : (0 : ℝ) < (yt.2 : ℝ) := Nat.cast_pos.mpr hyt_d
      have hc_R : ((((b.poly.getD a []).getD bb []).getD m 0 : Int) : ℝ) * ((dP3_all : ℝ) * (yt.2 : ℝ)) ≤
          ((p3_n : ℝ) * (yt.2 : ℝ) + (yt.1 : ℝ) * (dP3_all : ℝ)) * (b.scale : ℝ) := by
        have hcast : (((((b.poly.getD a []).getD bb []).getD m 0 * Int.ofNat (dP3_all * yt.2)) : Int) : ℝ) ≤
            ((((p3_n * Int.ofNat yt.2 + yt.1 * Int.ofNat dP3_all) * Int.ofNat b.scale) : Int) : ℝ) := by
          exact (Int.cast_le (R:=ℝ)).mpr hc
        push_cast at hcast; simpa [Int.ofNat_eq_natCast] using hcast
      change ((((b.poly.getD a []).getD bb []).getD m 0 : Int) : ℝ) / (b.scale : ℝ) ≤ qVal (p3_n, dP3_all) + qVal yt
      unfold qVal
      rw [div_add_div _ _ hdP3_R.ne' hyt_R.ne', div_le_div_iff₀ hsc_R (mul_pos hdP3_R hyt_R)]
      linarith
    -- 6. 对三重求和乘非负单项式 u^m * t^bb * s^a ≥ 0
    have hpoly_sum : evalPow3 b.poly s t u / (b.scale : ℝ) =
        ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq, ∑ m ∈ Finset.range ny,
          ((((b.poly.getD a []).getD bb []).getD m 0 : Int) : ℝ) / (b.scale : ℝ) * u ^ m * t ^ bb * s ^ a := by
      rw [evalPow3_eq_sum, hpoly_l0, Finset.sum_div]
      rw [sum_range_eq_of_zero (n := 10) (m := nz) hnz_ge
        (fun a ha => Finset.sum_eq_zero fun bb _ => Finset.sum_eq_zero fun m _ => by
          rw [getD_eq_default' b.poly (by omega) []]; simp)]
      apply Finset.sum_congr rfl; intro a ha
      have ha' := Finset.mem_range.mp ha
      have hmat_len : (b.poly.getD a []).length = 10 := by
        rw [getD_eq_getElem' b.poly (by omega : a < b.poly.length) []]
        exact (hpoly_l12 _ (List.getElem_mem (by omega))).1
      rw [hmat_len, Finset.sum_div]
      rw [sum_range_eq_of_zero (n := 10) (m := nq) hnq_ge
        (fun bb hbb => Finset.sum_eq_zero fun m _ => by
          rw [getD_eq_default' (b.poly.getD a []) (by omega) []]; simp)]
      apply Finset.sum_congr rfl; intro bb hbb
      have hbb' := Finset.mem_range.mp hbb
      have hrow_len : ((b.poly.getD a []).getD bb []).length = 12 := by
        rw [getD_eq_getElem' b.poly (by omega : a < b.poly.length) []]
        have hm := hpoly_l12 (b.poly[a]'(by omega)) (List.getElem_mem (by omega))
        have hk : bb < (b.poly[a]'(by omega)).length := by rw [hm.1];omega
        rw [getD_eq_getElem' _ hk []]
        exact hm.2 _ (List.getElem_mem hk)
  
  
      rw [hrow_len, Finset.sum_div]
      rw [sum_range_eq_of_zero (n := 12) (m := ny) hny_ge
        (fun m hm => by rw [getD_eq_default' ((b.poly.getD a []).getD bb []) (by omega) 0]; simp)]
      apply Finset.sum_congr rfl; intro m _; ring
    have hsum_le : evalPow3 b.poly s t u / (b.scale : ℝ) ≤
        (∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq, ∑ m ∈ Finset.range ny,
          qVal (-(List.range 10).foldl (fun acc j =>
            if a + bb ≤ j then
              acc + (BP_y.getD j []).getD m 0 * ((GpowI.getD j []).getD a []).getD bb 0 * d_all_pows.getD j 0
            else acc) 0, dP3_all) * u ^ m * t ^ bb * s ^ a) +
        (∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq, ∑ m ∈ Finset.range ny,
          qVal (
            let t_klb : Int × Nat := if bb == 0 then (klb.1.getD a 0, klb.2) else (0, 1)
            let t_const0 : Int × Nat := if a == 0 && bb == 0 then spQSub (1, 1) err_tot else (0, 1)
            let t_cos : Int × Nat := if a == 0 then (-cos_q.1.getD bb 0, cos_q.2) else (0, 1)
            let sg_ab := if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then sin_g a bb else (0, 1)
            let cs_ab := (List.range (min (bb + 1) 5)).foldl (fun acc b1 =>
              let b2 := bb - b1
              if a ≤ 4 && a + b1 ≤ 4 && b2 < sin_q.1.length then
                spQAdd acc (spQMul (cos_g a b1) (sin_q.1.getD b2 0, sin_q.2))
              else acc) (0, 1)
            let rem0 := spQAdd (spQAdd t_klb t_const0) t_cos
            if m == 0 then
              let t_y0 := if a == 0 && bb == 0 then (-b.y0.1, b.y0.2) else (0, 1)
              let t_sg := spQMul (spQMul (-UQ.1, UQ.2) b.y0) sg_ab
              let t_cs := spQMul (spQMul UQ b.y0) cs_ab
              spQAdd (spQAdd (spQAdd rem0 t_y0) t_sg) t_cs
            else if m == 1 then
              let t_y1 := if a == 0 && bb == 0 then (-dy.1, dy.2) else (0, 1)
              let t_sg := spQMul (spQMul (-UQ.1, UQ.2) dy) sg_ab
              let t_cs := spQMul (spQMul UQ dy) cs_ab
              spQAdd (spQAdd t_y1 t_sg) t_cs
            else (0, 1)) * u ^ m * t ^ bb * s ^ a) := by
      rw [hpoly_sum]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun bb hbb => Finset.sum_le_sum fun m hm => ?_
      have hle := hcoeff a (Finset.mem_range.mp ha) bb (Finset.mem_range.mp hbb) m (Finset.mem_range.mp hm)
      have hmon : 0 ≤ u ^ m * t ^ bb * s ^ a :=
        mul_nonneg (mul_nonneg (pow_nonneg hu.1 m) (pow_nonneg ht.1 bb)) (pow_nonneg hs.1 a)
      nlinarith
    -- 7. 化简第一部分求和（negP3）
    have hnegP3_eq := negP3_sum_eq hg0d' hdzd hdqd hy0d hdyd hnz_ge hnq_ge hny_ge b.y1 hy1d s t u hGspec
    dsimp only at hnegP3_eq
    have hg_val_eq : qVal g0 + qVal dz * s + qVal dq * t = z + q := by
      rw [qVal_spQAdd hz0d hq0d, qVal_spQSub hz1d hz0d, qVal_spQSub hq1d hq0d]
      linarith [hz_eq, hq_eq]
    rw [hg_val_eq, hy_eq] at hnegP3_eq
    -- 8. 化简第二部分求和（y_terms）
    have hu_g_eq : qVal u0 + qVal dz * s + qVal dq * t = (z + q) - qVal gm := by
      rw [qVal_spQSub hg0d' hgmd]; linarith [hg_val_eq]
    have hsinG_eq := eval_sinG_eq hu0d hdzd hdqd hsgmd hcgmd s t
    dsimp only at hsinG_eq; rw [hu_g_eq] at hsinG_eq
    have hcosG_eq := eval_cosG_eq hu0d hdzd hdqd hsgmd hcgmd s t
    dsimp only at hcosG_eq; rw [hu_g_eq] at hcosG_eq
    have hyt_sum_eq :
        (∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq, ∑ m ∈ Finset.range ny,
          qVal (
            let t_klb : Int × Nat := if bb == 0 then (klb.1.getD a 0, klb.2) else (0, 1)
            let t_const0 : Int × Nat := if a == 0 && bb == 0 then spQSub (1, 1) err_tot else (0, 1)
            let t_cos : Int × Nat := if a == 0 then (-cos_q.1.getD bb 0, cos_q.2) else (0, 1)
            let sg_ab := if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then sin_g a bb else (0, 1)
            let cs_ab := (List.range (min (bb + 1) 5)).foldl (fun acc b1 =>
              let b2 := bb - b1
              if a ≤ 4 && a + b1 ≤ 4 && b2 < sin_q.1.length then
                spQAdd acc (spQMul (cos_g a b1) (sin_q.1.getD b2 0, sin_q.2))
              else acc) (0, 1)
            let rem0 := spQAdd (spQAdd t_klb t_const0) t_cos
            if m == 0 then
              let t_y0 := if a == 0 && bb == 0 then (-b.y0.1, b.y0.2) else (0, 1)
              let t_sg := spQMul (spQMul (-UQ.1, UQ.2) b.y0) sg_ab
              let t_cs := spQMul (spQMul UQ b.y0) cs_ab
              spQAdd (spQAdd (spQAdd rem0 t_y0) t_sg) t_cs
            else if m == 1 then
              let t_y1 := if a == 0 && bb == 0 then (-dy.1, dy.2) else (0, 1)
              let t_sg := spQMul (spQMul (-UQ.1, UQ.2) dy) sg_ab
              let t_cs := spQMul (spQMul UQ dy) cs_ab
              spQAdd (spQAdd t_y1 t_sg) t_cs
            else (0, 1)) * u ^ m * t ^ bb * s ^ a) =
        spEval klb s + (1 - qVal err_tot) - spEval cos_q t - y -
          qVal UQ * y * sinT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm) +
          qVal UQ * y * cosT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm) * spEval sin_q t := by
      have hklb_sum : ∑ a ∈ Finset.range nz, (qVal (klb.1.getD a 0, klb.2)) * s ^ a = spEval klb s := by
        exact (DT.Lean21O.spEval_eq_sum (a:=klb) (n:=nz) (by unfold nz;omega) s).symm
  
  
      have hcos_sum : ∑ bb ∈ Finset.range nq, qVal (-cos_q.1.getD bb 0, cos_q.2) * t ^ bb = -spEval cos_q t := by
        have hlen_cq : cos_q.1.length ≤ nq := (spCosQBound_length_le b.q0 b.q1).trans (by omega)
        rw [DT.Lean21O.spEval_eq_sum hlen_cq t,← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl;intro bb _
        rw [qVal_neg_pair (cos_q.1.getD bb 0,cos_q.2)];ring
  
  
  
  
      have hinner_m : ∀ a bb,
          ∑ m ∈ Finset.range ny, qVal (
            let t_klb : Int × Nat := if bb == 0 then (klb.1.getD a 0, klb.2) else (0, 1)
            let t_const0 : Int × Nat := if a == 0 && bb == 0 then spQSub (1, 1) err_tot else (0, 1)
            let t_cos : Int × Nat := if a == 0 then (-cos_q.1.getD bb 0, cos_q.2) else (0, 1)
            let sg_ab := if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then sin_g a bb else (0, 1)
            let cs_ab := (List.range (min (bb + 1) 5)).foldl (fun acc b1 =>
              let b2 := bb - b1
              if a ≤ 4 && a + b1 ≤ 4 && b2 < sin_q.1.length then
                spQAdd acc (spQMul (cos_g a b1) (sin_q.1.getD b2 0, sin_q.2))
              else acc) (0, 1)
            let rem0 := spQAdd (spQAdd t_klb t_const0) t_cos
            if m == 0 then
              let t_y0 := if a == 0 && bb == 0 then (-b.y0.1, b.y0.2) else (0, 1)
              let t_sg := spQMul (spQMul (-UQ.1, UQ.2) b.y0) sg_ab
              let t_cs := spQMul (spQMul UQ b.y0) cs_ab
              spQAdd (spQAdd (spQAdd rem0 t_y0) t_sg) t_cs
            else if m == 1 then
              let t_y1 := if a == 0 && bb == 0 then (-dy.1, dy.2) else (0, 1)
              let t_sg := spQMul (spQMul (-UQ.1, UQ.2) dy) sg_ab
              let t_cs := spQMul (spQMul UQ dy) cs_ab
              spQAdd (spQAdd t_y1 t_sg) t_cs
            else (0, 1)) * u ^ m =
          (if bb = 0 then qVal (klb.1.getD a 0, klb.2) else 0) +
          (if a = 0 ∧ bb = 0 then 1 - qVal err_tot else 0) +
          (if a = 0 then qVal (-cos_q.1.getD bb 0, cos_q.2) else 0) -
          (if a = 0 ∧ bb = 0 then y else 0) -
          qVal UQ * y * qVal (if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then sin_g a bb else (0, 1)) +
          qVal UQ * y * qVal ((List.range (min (bb + 1) 5)).foldl (fun acc b1 =>
            let b2 := bb - b1
            if a ≤ 4 && a + b1 ≤ 4 && b2 < sin_q.1.length then
              spQAdd acc (spQMul (cos_g a b1) (sin_q.1.getD b2 0, sin_q.2))
            else acc) (0, 1)) := by
        intro a bb
        rw [sum_range_eq_of_zero (n := 2) (m := ny) (by omega)
          (fun m hm => by
            have h0 : (m == 0) = false := beq_false_of_ne (by omega)
            have h1 : (m == 1) = false := beq_false_of_ne (by omega)
            simp [h0, h1, qVal])]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
        simp only [zero_add,show ((1:ℕ) == 0) = false by decide,Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, pow_zero, pow_one, mul_one]
        have ht_klb : 0 < (if bb == 0 then (klb.1.getD a 0, klb.2) else (0, 1)).2 := by
          split_ifs <;> [exact hklbd; norm_num]
        have ht_c0 : 0 < (if a == 0 && bb == 0 then spQSub (1, 1) err_tot else (0, 1)).2 := by
          split_ifs <;> [exact spQSub_den_pos (by norm_num) herr_totd; norm_num]
        have ht_cos : 0 < (if a == 0 then (-cos_q.1.getD bb 0, cos_q.2) else (0, 1)).2 := by
          split_ifs <;> [exact hcos_qd; norm_num]
        have hsg : 0 < (if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then sin_g a bb else (0, 1)).2 := by
          split_ifs <;> [exact hsin_g_den a bb; norm_num]
        have hcs : 0 < ((List.range (min (bb + 1) 5)).foldl (fun acc b1 =>
            let b2 := bb - b1
            if a ≤ 4 && a + b1 ≤ 4 && b2 < sin_q.1.length then
              spQAdd acc (spQMul (cos_g a b1) (sin_q.1.getD b2 0, sin_q.2))
            else acc) (0, 1)).2 := by
          induction (min (bb + 1) 5) with
          | zero => norm_num
          | succ k ihk =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            dsimp only
            split_ifs
            · exact spQAdd_den_pos ihk (spQMul_den_pos (hcos_g_den a k)
                (show 0 < (sin_q.1.getD (bb-k) 0,sin_q.2).2 from hsin_qd))
            · exact ihk
  
  
        have hrem0 := spQAdd_den_pos (spQAdd_den_pos ht_klb ht_c0) ht_cos
        have hy0t : 0 < (if a == 0 && bb == 0 then (-b.y0.1, b.y0.2) else (0, 1)).2 := by
          split_ifs <;> [exact hy0d; norm_num]
        have hy1t : 0 < (if a == 0 && bb == 0 then (-dy.1, dy.2) else (0, 1)).2 := by
          split_ifs <;> [exact hdyd; norm_num]
        have hnq_neg : 0 < ((-UQ.1,UQ.2) : Int × Nat).2 := hUQd
        rw [qVal_spQAdd (spQAdd_den_pos (spQAdd_den_pos hrem0 hy0t)
            (spQMul_den_pos (spQMul_den_pos hnq_neg hy0d) hsg))
            (spQMul_den_pos (spQMul_den_pos hUQd hy0d) hcs),
          qVal_spQAdd (spQAdd_den_pos hrem0 hy0t)
            (spQMul_den_pos (spQMul_den_pos hnq_neg hy0d) hsg),
          qVal_spQAdd hrem0 hy0t,
          qVal_spQAdd (spQAdd_den_pos ht_klb ht_c0) ht_cos,
          qVal_spQAdd ht_klb ht_c0,
          qVal_spQMul (spQMul_den_pos hnq_neg hy0d) hsg,
          qVal_spQMul hnq_neg hy0d,
          qVal_spQMul (spQMul_den_pos hUQd hy0d) hcs,
          qVal_spQMul hUQd hy0d,
          qVal_spQAdd (spQAdd_den_pos hy1t (spQMul_den_pos (spQMul_den_pos hnq_neg hdyd) hsg))
            (spQMul_den_pos (spQMul_den_pos hUQd hdyd) hcs),
          qVal_spQAdd hy1t (spQMul_den_pos (spQMul_den_pos hnq_neg hdyd) hsg),
          qVal_spQMul (spQMul_den_pos hnq_neg hdyd) hsg,
          qVal_spQMul hnq_neg hdyd,
          qVal_spQMul (spQMul_den_pos hUQd hdyd) hcs,
          qVal_spQMul hUQd hdyd]
        rw [qVal_neg_pair UQ]
        have hy_comb : qVal b.y0 + qVal dy * u = y := by
          rw [qVal_spQSub hy1d hy0d, hy_eq]
        have hklb_if : qVal (if bb == 0 then (klb.1.getD a 0, klb.2) else (0, 1)) =
            if bb = 0 then qVal (klb.1.getD a 0, klb.2) else 0 := by
          by_cases hb0 : bb = 0 <;> simp [hb0, qVal]
        have hc0_if : qVal (if a == 0 && bb == 0 then spQSub (1, 1) err_tot else (0, 1)) =
            if a = 0 ∧ bb = 0 then 1 - qVal err_tot else 0 := by
          by_cases hab0 : a = 0 ∧ bb = 0
          · simp only [Bool.and_eq_true, beq_iff_eq, hab0.1, hab0.2, true_and, ↓reduceIte]
            rw [qVal_spQSub (a:=(1,1)) (by norm_num) herr_totd]
            norm_num [qVal]
          · simp [hab0, qVal]
        have hcos_if : qVal (if a == 0 then (-cos_q.1.getD bb 0, cos_q.2) else (0, 1)) =
            if a = 0 then qVal (-cos_q.1.getD bb 0, cos_q.2) else 0 := by
          by_cases ha0 : a = 0 <;> simp [ha0, qVal]
        have hy_if : qVal (if a == 0 && bb == 0 then (-b.y0.1, b.y0.2) else (0, 1)) +
            qVal (if a == 0 && bb == 0 then (-dy.1, dy.2) else (0, 1)) * u =
            if a = 0 ∧ bb = 0 then -y else 0 := by
          by_cases hab0 : a = 0 ∧ bb = 0
          · simp only [Bool.and_eq_true, beq_iff_eq, hab0.1, hab0.2, true_and, ↓reduceIte]
            rw [qVal_neg_pair b.y0, qVal_neg_pair dy]; linarith only [hy_comb]
          · simp [hab0, qVal]
        rw [hklb_if, hc0_if, hcos_if]
        have hneg : (if a = 0 ∧ bb = 0 then -y else 0) = -(if a = 0 ∧ bb = 0 then y else 0) := by split <;> simp
        rw [hneg] at hy_if
        linear_combination hy_if + (-qVal UQ * qVal (if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then sin_g a bb else (0, 1)) +
          qVal UQ * qVal ((List.range (min (bb + 1) 5)).foldl (fun acc b1 =>
            let b2 := bb - b1
            if a ≤ 4 && a + b1 ≤ 4 && b2 < sin_q.1.length then
              spQAdd acc (spQMul (cos_g a b1) (sin_q.1.getD b2 0, sin_q.2))
            else acc) (0, 1))) * hy_comb
      have hsg_zero : ∀ a bb, ¬(a + bb ≤ 4) → qVal (sin_g a bb) = 0 := by
        intro a bb hab
        have hev := (foldl_range_spQAdd_sound (n := 5) (f := fun m =>
          spQMul (spQMul (ds_seq.getD (m % 4) (0, 1)) (1, facs.getD m 1))
            (((Upow.getD m []).getD a []).getD bb (0, 1))) (fun m hm => by
            refine spQMul_den_pos (spQMul_den_pos ?_ ?_) (hUpow_den m (by omega) a bb)
            · have : m % 4 < 4 := Nat.mod_lt m (by omega)
              interval_cases (m % 4) <;> dsimp [ds_seq] <;> assumption
            · interval_cases m <;> dsimp [facs] <;> norm_num)).2
        rw [hev]
        apply Finset.sum_eq_zero; intro m hm
        have hm' := Finset.mem_range.mp hm
        obtain ⟨⟨_, _, htri⟩, _⟩ := hUpow_all m (by omega)
        have hz := htri a bb (by omega)
        have hfd : 0 < (spQMul (ds_seq.getD (m % 4) (0, 1)) (1, facs.getD m 1)).2 := by
          refine spQMul_den_pos ?_ ?_
          · have : m % 4 < 4 := Nat.mod_lt m (by omega)
            interval_cases (m % 4) <;> dsimp [ds_seq] <;> assumption
          · interval_cases m <;> dsimp [facs] <;> norm_num
        rw [qVal_spQMul hfd (by rw [hz]; norm_num), hz]; simp [qVal]
      have hcg_zero : ∀ a bb, ¬(a + bb ≤ 4) → qVal (cos_g a bb) = 0 := by
        intro a bb hab
        have hev := (foldl_range_spQAdd_sound (n := 5) (f := fun m =>
          spQMul (spQMul (dc_seq.getD (m % 4) (0, 1)) (1, facs.getD m 1))
            (((Upow.getD m []).getD a []).getD bb (0, 1))) (fun m hm => by
            refine spQMul_den_pos (spQMul_den_pos ?_ ?_) (hUpow_den m (by omega) a bb)
            · have : m % 4 < 4 := Nat.mod_lt m (by omega)
              interval_cases (m % 4) <;> dsimp [dc_seq] <;> assumption
            · interval_cases m <;> dsimp [facs] <;> norm_num)).2
        rw [hev]
        apply Finset.sum_eq_zero; intro m hm
        have hm' := Finset.mem_range.mp hm
        obtain ⟨⟨_, _, htri⟩, _⟩ := hUpow_all m (by omega)
        have hz := htri a bb (by omega)
        have hfd : 0 < (spQMul (dc_seq.getD (m % 4) (0, 1)) (1, facs.getD m 1)).2 := by
          refine spQMul_den_pos ?_ ?_
          · have : m % 4 < 4 := Nat.mod_lt m (by omega)
            interval_cases (m % 4) <;> dsimp [dc_seq] <;> assumption
          · interval_cases m <;> dsimp [facs] <;> norm_num
        rw [qVal_spQMul hfd (by rw [hz]; norm_num), hz]; simp [qVal]
      have hsg_sum : ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
          qVal (if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then sin_g a bb else (0, 1)) * t ^ bb * s ^ a =
          sinT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm) := by
        rw [← hsinG_eq]
        rw [sum_range_eq_of_zero (n := 5) (m := nz) (by omega)
          (fun a ha => Finset.sum_eq_zero fun bb _ => by
            have : (a ≤ 4) = false := by simp; omega
            simp [this, qVal])]
        apply Finset.sum_congr rfl; intro a ha
        have ha' := Finset.mem_range.mp ha
        rw [sum_range_eq_of_zero (n := 5) (m := nq) (by omega)
          (fun bb hbb => by
            have : (bb ≤ 4) = false := by simp; omega
            simp [this, qVal])]
        apply Finset.sum_congr rfl; intro bb hbb
        have hbb' := Finset.mem_range.mp hbb
        by_cases hab : a + bb ≤ 4
        · simp only [Bool.and_eq_true,decide_eq_true_eq,show a ≤ 4 by omega,show bb ≤ 4 by omega,hab,and_self,↓reduceIte]
          rfl
        · simp only [Bool.and_eq_true,decide_eq_true_eq,hab,and_false,↓reduceIte]
          have he : qVal (sin_g a bb) = 0 := hsg_zero a bb hab
          change qVal (0,1)*t^bb*s^a = qVal (sin_g a bb)*t^bb*s^a
          rw [he];simp [qVal]
  
      have hcs_sum : ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
          qVal ((List.range (min (bb + 1) 5)).foldl (fun acc b1 =>
            let b2 := bb - b1
            if a ≤ 4 && a + b1 ≤ 4 && b2 < sin_q.1.length then
              spQAdd acc (spQMul (cos_g a b1) (sin_q.1.getD b2 0, sin_q.2))
            else acc) (0, 1)) * t ^ bb * s ^ a =
          cosT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm) * spEval sin_q t := by
        have hcs_eval : ∀ a bb,
            qVal ((List.range (min (bb + 1) 5)).foldl (fun acc b1 =>
              let b2 := bb - b1
              if a ≤ 4 && a + b1 ≤ 4 && b2 < sin_q.1.length then
                spQAdd acc (spQMul (cos_g a b1) (sin_q.1.getD b2 0, sin_q.2))
              else acc) (0, 1)) =
            ∑ b1 ∈ Finset.range (min (bb + 1) 5),
              if a ≤ 4 ∧ a + b1 ≤ 4 ∧ bb - b1 < sin_q.1.length then
                qVal (cos_g a b1) * qVal (sin_q.1.getD (bb - b1) 0, sin_q.2)
              else 0 := by
          intro a bb
          have hstep : ∀ k,
              0 < ((List.range k).foldl (fun acc b1 =>
                if a ≤ 4 && a + b1 ≤ 4 && bb - b1 < sin_q.1.length then
                  spQAdd acc (spQMul (cos_g a b1) (sin_q.1.getD (bb - b1) 0, sin_q.2))
                else acc) (0, 1)).2 ∧
              qVal ((List.range k).foldl (fun acc b1 =>
                if a ≤ 4 && a + b1 ≤ 4 && bb - b1 < sin_q.1.length then
                  spQAdd acc (spQMul (cos_g a b1) (sin_q.1.getD (bb - b1) 0, sin_q.2))
                else acc) (0, 1)) =
              ∑ b1 ∈ Finset.range k,
                if a ≤ 4 ∧ a + b1 ≤ 4 ∧ bb - b1 < sin_q.1.length then
                  qVal (cos_g a b1) * qVal (sin_q.1.getD (bb - b1) 0, sin_q.2)
                else 0 := by
            intro k; induction k with
            | zero => simp [qVal]
            | succ k ihk =>
              rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
                Finset.sum_range_succ]
  
              by_cases hc : a ≤ 4 ∧ a + k ≤ 4 ∧ bb - k < sin_q.1.length
              · have hcb : (a ≤ 4 && a + k ≤ 4 && bb - k < sin_q.1.length) = true := by
                  simp [hc.1, hc.2.1, hc.2.2]
                rw [if_pos hcb,if_pos hc]
                refine ⟨spQAdd_den_pos ihk.1 (spQMul_den_pos (hcos_g_den a k) (show 0 < (sin_q.1.getD (bb-k) 0,sin_q.2).2 from hsin_qd)), ?_⟩
                rw [qVal_spQAdd ihk.1 (spQMul_den_pos (hcos_g_den a k) (show 0 < (sin_q.1.getD (bb-k) 0,sin_q.2).2 from hsin_qd)),
                  qVal_spQMul (hcos_g_den a k) (show 0 < (sin_q.1.getD (bb-k) 0,sin_q.2).2 from hsin_qd), ihk.2]
              · have hcb : (a ≤ 4 && a + k ≤ 4 && bb - k < sin_q.1.length) = false := by
                  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
                rw [if_neg (by rw [hcb];decide),if_neg hc,add_zero]
                exact ihk
          exact (hstep (min (bb + 1) 5)).2
        rw [← hcosG_eq, Finset.sum_mul]
        rw [sum_range_eq_of_zero (n := 5) (m := nz) (by omega)
          (fun a ha => Finset.sum_eq_zero fun bb _ => by
            rw [hcs_eval a bb]
            have : ∑ b1 ∈ Finset.range (min (bb + 1) 5),
                (if a ≤ 4 ∧ a + b1 ≤ 4 ∧ bb - b1 < sin_q.1.length then
                  qVal (cos_g a b1) * qVal (sin_q.1.getD (bb - b1) 0, sin_q.2) else 0) = 0 :=
              Finset.sum_eq_zero fun b1 _ => by split_ifs with hc <;> [omega; rfl]
            rw [this]; simp)]
        apply Finset.sum_congr rfl; intro a ha
        have ha' := Finset.mem_range.mp ha
        rw [Finset.sum_mul]
        have hconv_q : ∑ bb ∈ Finset.range nq,
              (∑ b1 ∈ Finset.range (min (bb + 1) 5),
                if a ≤ 4 ∧ a + b1 ≤ 4 ∧ bb - b1 < sin_q.1.length then
                  qVal (cos_g a b1) * qVal (sin_q.1.getD (bb - b1) 0, sin_q.2)
                else 0) * t ^ bb * s ^ a =
            ∑ b1 ∈ Finset.range 5,
              qVal (cos_g a b1) * t ^ b1 * s ^ a * spEval sin_q t := by
          calc ∑ bb ∈ Finset.range nq,
                (∑ b1 ∈ Finset.range (min (bb + 1) 5),
                  if a ≤ 4 ∧ a + b1 ≤ 4 ∧ bb - b1 < sin_q.1.length then
                    qVal (cos_g a b1) * qVal (sin_q.1.getD (bb - b1) 0, sin_q.2)
                  else 0) * t ^ bb * s ^ a
              = ∑ bb ∈ Finset.range nq, ∑ b1 ∈ Finset.range 5,
                  (if b1 ≤ bb ∧ bb - b1 < sin_q.1.length then
                    qVal (cos_g a b1) * qVal (sin_q.1.getD (bb - b1) 0, sin_q.2) else 0) *
                  t ^ bb * s ^ a := by
                apply Finset.sum_congr rfl; intro bb _
                rw [Finset.sum_mul, Finset.sum_mul]
                have hsub := bounded_paddable (n := min (bb + 1) 5) (m := 5) (min_le_right _ _)
                  (f := fun b1 =>
                    (if b1 ≤ bb ∧ bb - b1 < sin_q.1.length then
                      qVal (cos_g a b1) * qVal (sin_q.1.getD (bb - b1) 0, sin_q.2) else 0) *
                    t ^ bb * s ^ a)
                  (fun b1 hb1 hc => by simp [show ¬(b1 ≤ bb) by omega])
                rw [hsub]
                apply Finset.sum_congr rfl; intro b1 hb1
                have hb1' := Finset.mem_range.mp hb1
                have hle_bb : b1 ≤ bb := by omega
                by_cases hab : a + b1 ≤ 4
                · by_cases hb2 : bb - b1 < sin_q.1.length
                  · simp [show a ≤ 4 by omega, hab, hle_bb, hb2]
                  · simp [show a ≤ 4 by omega, hab, hle_bb, hb2]
                · simp [show a ≤ 4 by omega, hab, hle_bb, hcg_zero a b1 hab]
            _ = ∑ b1 ∈ Finset.range 5, ∑ bb ∈ Finset.range nq,
                  (if b1 ≤ bb ∧ bb - b1 < sin_q.1.length then
                    qVal (cos_g a b1) * qVal (sin_q.1.getD (bb - b1) 0, sin_q.2) else 0) *
                  t ^ bb * s ^ a := Finset.sum_comm
            _ = ∑ b1 ∈ Finset.range 5, qVal (cos_g a b1) * t ^ b1 * s ^ a * spEval sin_q t := by
                apply Finset.sum_congr rfl; intro b1 hb1
                have hb1' := Finset.mem_range.mp hb1
                have h1 : ∑ bb ∈ Finset.range nq,
                      (if b1 ≤ bb ∧ bb - b1 < sin_q.1.length then
                        qVal (cos_g a b1) * qVal (sin_q.1.getD (bb - b1) 0, sin_q.2) else 0) *
                      t ^ bb * s ^ a =
                    ∑ bb ∈ (Finset.range nq).filter (fun bb => b1 ≤ bb ∧ bb - b1 < sin_q.1.length),
                      qVal (cos_g a b1) * qVal (sin_q.1.getD (bb - b1) 0, sin_q.2) * t ^ bb * s ^ a := by
                  rw [Finset.sum_filter]
                  apply Finset.sum_congr rfl; intro bb _; split_ifs <;> simp
                rw [h1]
                have h2 : ∑ bb ∈ (Finset.range nq).filter (fun bb => b1 ≤ bb ∧ bb - b1 < sin_q.1.length),
                      qVal (cos_g a b1) * qVal (sin_q.1.getD (bb - b1) 0, sin_q.2) * t ^ bb * s ^ a =
                    ∑ b2 ∈ Finset.range sin_q.1.length,
                      qVal (cos_g a b1) * qVal (sin_q.1.getD b2 0, sin_q.2) * t ^ (b2 + b1) * s ^ a := by
                  refine Finset.sum_bij (fun bb _ => bb - b1) ?_ ?_ ?_ ?_
                  · intro bb hbb; simp only [Finset.mem_filter, Finset.mem_range] at hbb ⊢; exact hbb.2.2
                  · intro x hx y hy heq
                    simp only [Finset.mem_filter] at hx hy; omega
                  · intro b2 hb2; simp only [Finset.mem_range] at hb2
                    refine ⟨b2 + b1, ?_, by omega⟩
                    simp only [Finset.mem_filter, Finset.mem_range]
                    exact ⟨by dsimp [nq]; omega, by omega, by omega⟩
                  · intro bb hbb; simp only [Finset.mem_filter] at hbb
                    rw [show bb - b1 + b1 = bb by omega]
                rw [h2]; unfold spEval evalPow1; rw [Finset.sum_div, Finset.mul_sum]
                apply Finset.sum_congr rfl; intro b2 _; unfold qVal; rw [pow_add]; ring
        rw [← hconv_q]
        apply Finset.sum_congr rfl; intro bb _; rw [hcs_eval a bb]
      calc ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq, ∑ m ∈ Finset.range ny, _ * u ^ m * t ^ bb * s ^ a
          = ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
              ((if bb = 0 then qVal (klb.1.getD a 0, klb.2) else 0) +
               (if a = 0 ∧ bb = 0 then 1 - qVal err_tot else 0) +
               (if a = 0 then qVal (-cos_q.1.getD bb 0, cos_q.2) else 0) -
               (if a = 0 ∧ bb = 0 then y else 0) -
               qVal UQ * y * qVal (if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then sin_g a bb else (0, 1)) +
               qVal UQ * y * qVal ((List.range (min (bb + 1) 5)).foldl (fun acc b1 =>
                 let b2 := bb - b1
                 if a ≤ 4 && a + b1 ≤ 4 && b2 < sin_q.1.length then
                   spQAdd acc (spQMul (cos_g a b1) (sin_q.1.getD b2 0, sin_q.2))
                 else acc) (0, 1))) * t ^ bb * s ^ a := by
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro bb _
            rw [← Finset.sum_mul, ← Finset.sum_mul, hinner_m a bb]
        _ = spEval klb s + (1 - qVal err_tot) - spEval cos_q t - y -
              qVal UQ * y * sinT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm) +
              qVal UQ * y * cosT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm) * spEval sin_q t := by
            simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
            have h1 : ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
                (if bb = 0 then qVal (klb.1.getD a 0, klb.2) else 0) * t ^ bb * s ^ a = spEval klb s := by
              rw [← hklb_sum]; apply Finset.sum_congr rfl; intro a _
              rw [Finset.sum_eq_single 0]
              · simp
              · intro bb _ hne; simp [hne]
              · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
            have h2 : ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
                (if a = 0 ∧ bb = 0 then 1 - qVal err_tot else 0) * t ^ bb * s ^ a = 1 - qVal err_tot := by
              rw [Finset.sum_eq_single 0]
              · rw [Finset.sum_eq_single 0]
                · simp
                · intro bb _ hne; simp [hne]
                · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
              · intro a _ hne; exact Finset.sum_eq_zero fun bb _ => by simp [hne]
              · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
            have h3 : ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
                (if a = 0 then qVal (-cos_q.1.getD bb 0, cos_q.2) else 0) * t ^ bb * s ^ a = -spEval cos_q t := by
              rw [Finset.sum_eq_single 0]
              · simp only [↓reduceIte, pow_zero, mul_one]; exact hcos_sum
              · intro a _ hne; exact Finset.sum_eq_zero fun bb _ => by simp [hne]
              · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
            have h4 : ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
                (if a = 0 ∧ bb = 0 then y else 0) * t ^ bb * s ^ a = y := by
              rw [Finset.sum_eq_single 0]
              · rw [Finset.sum_eq_single 0]
                · simp
                · intro bb _ hne; simp [hne]
                · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
              · intro a _ hne; exact Finset.sum_eq_zero fun bb _ => by simp [hne]
              · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
            have h5 : ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
                qVal UQ * y * qVal (if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then sin_g a bb else (0, 1)) * t ^ bb * s ^ a =
                qVal UQ * y * sinT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm) := by
              rw [← hsg_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bb _; ring
            have h6 : ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
                qVal UQ * y * qVal ((List.range (min (bb + 1) 5)).foldl (fun acc b1 =>
                  let b2 := bb - b1
                  if a ≤ 4 && a + b1 ≤ 4 && b2 < sin_q.1.length then
                    spQAdd acc (spQMul (cos_g a b1) (sin_q.1.getD b2 0, sin_q.2))
                  else acc) (0, 1)) * t ^ bb * s ^ a =
                qVal UQ * y * cosT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm) * spEval sin_q t := by
              rw [mul_assoc, ← hcs_sum, Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
              rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro bb _; ring
            rw [h1, h2, h3, h4, h5, h6]; ring
    -- 9. 结合 klb ≤ Kbar K0 z 与完整误差预算闭合
    have hz_seg : z ∈ Icc (qVal seg.g0) (qVal seg.g1) :=
      ⟨(spQLe_real hg0d hz0d hz0_seg).trans hz.1, hz.2.trans (spQLe_real hz1d hg1d hz1_seg)⟩
    have hklb_le : spEval klb s ≤ Kbar K0 z := by
      have hk0 : spEval klb0 s ≤ K0 z := by
        have heq := hklb0_res.2
        rw [hz_eq] at heq
        exact heq.le.trans (hsegKlb hsegIdx z hz_seg)
      unfold Kbar
      dsimp only [klb]
      split_ifs with hz1k
      · have hz1_le : qVal b.z1 ≤ -763 / 1000 := by
          have := spQLe_real hz1d (by norm_num : 0 < ((-763 : Int), (1000 : Nat)).2) hz1k
          simpa [qVal] using this
        have hc0d : 0 < (spQMul (38, 10) (spQSub (-763, 1000) b.z0)).2 :=
          spQMul_den_pos (by norm_num) (spQSub_den_pos (by norm_num) hz0d)
        have hc1d : 0 < (spQMul (-38, 10) dz).2 := spQMul_den_pos (by norm_num) hdzd
        rw [spEval_spAdd hklb0d (spNorm_den_pos (Nat.mul_pos hc0d hc1d)),
          spEval_spNorm (Nat.mul_pos hc0d hc1d)]
        have hlin : spEval ([
            (spQMul (38, 10) (spQSub (-763, 1000) b.z0)).1 * Int.ofNat (spQMul (-38, 10) dz).2,
            (spQMul (-38, 10) dz).1 * Int.ofNat (spQMul (38, 10) (spQSub (-763, 1000) b.z0)).2],
            (spQMul (38, 10) (spQSub (-763, 1000) b.z0)).2 * (spQMul (-38, 10) dz).2) s =
            (38 / 10 : ℝ) * (-763 / 1000 - z) := by
          unfold spEval evalPow1
          simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
            List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_one, mul_one, zero_add]
          have hc0R : ((spQMul (38, 10) (spQSub (-763, 1000) b.z0)).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc0d.ne'
          have hc1R : ((spQMul (-38, 10) dz).2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc1d.ne'
          have hadd : ((((spQMul (38, 10) (spQSub (-763, 1000) b.z0)).1 * Int.ofNat (spQMul (-38, 10) dz).2 : Int) : ℝ) +
              (((spQMul (-38, 10) dz).1 * Int.ofNat (spQMul (38, 10) (spQSub (-763, 1000) b.z0)).2 : Int) : ℝ) * s) /
              (((spQMul (38, 10) (spQSub (-763, 1000) b.z0)).2 * (spQMul (-38, 10) dz).2 : Nat) : ℝ) =
              qVal (spQMul (38, 10) (spQSub (-763, 1000) b.z0)) + qVal (spQMul (-38, 10) dz) * s := by
            unfold qVal; push_cast; simp only [Int.ofNat_eq_natCast]; push_cast
            field_simp [hc0R, hc1R]
          rw [hadd, qVal_spQMul (by norm_num) (spQSub_den_pos (by norm_num) hz0d),
            qVal_spQSub (by norm_num) hz0d, qVal_spQMul (by norm_num) hdzd, qVal_spQSub hz1d hz0d]
          norm_num [qVal] at hz_eq ⊢;linarith only [hz_eq]
        rw [hlin]
        have hmax : max (0 : ℝ) (-763 / 1000 - z) = -763 / 1000 - z :=
          max_eq_right (by linarith [hz.2])
        rw [hmax]; linarith
      · linarith [mul_nonneg (show (0 : ℝ) ≤ 38 / 10 by norm_num) (le_max_left (0 : ℝ) (-763 / 1000 - z))]
    -- 边界 |z + q| ≤ 1, |y| ≤ 1, 0 ≤ y ≤ 1
    have hz_dom : z ∈ ZDom := by
      unfold ZDom
      have h1 := spQLe_real (by norm_num : 0 < ((-879 : Int), (1000 : Nat)).2) hz0d hz0_dom
      have h2 := spQLe_real hz1d (by norm_num : 0 < ((592 : Int), (1000 : Nat)).2) hz1_dom
      norm_num [qVal] at h1 h2 hz
      exact ⟨by linarith only [h1,hz.1], by linarith only [h2,hz.2]⟩
    have hq_dom : q ∈ QDom := by
      unfold QDom qMax
      have h1 := spQLe_real (by norm_num : 0 < ((-21 : Int), (500 : Nat)).2) hq0d hq0_dom
      have h2 := spQLe_real hq1d (by norm_num : 0 < ((21 : Int), (500 : Nat)).2) hq1_dom
      norm_num [qVal] at h1 h2 hq
      exact ⟨by linarith only [h1,hq.1], by linarith only [h2,hq.2]⟩
    have hy_dom : y ∈ YDom := by
      unfold YDom yLo
      have h1 := spQLe_real (by norm_num : 0 < ((6 : Int), (25 : Nat)).2) hy0d hy0_dom
      have h2 := spQLe_real hy1d (by norm_num : 0 < ((1 : Int), (1 : Nat)).2) hy1_dom
      norm_num [qVal] at h1 h2 hy
      exact ⟨by linarith only [h1,hy.1], by linarith only [h2,hy.2]⟩
    have hg_abs : |z + q| ≤ 1 := by
      unfold ZDom at hz_dom; unfold QDom qMax at hq_dom
      rw [abs_le]; constructor <;> linarith only [hz_dom.1, hz_dom.2, hq_dom.1, hq_dom.2]
    have hy_abs : |y| ≤ 1 := by
      unfold YDom yLo at hy_dom; rw [abs_le]; constructor <;> linarith only [hy_dom.1, hy_dom.2]
    have h1my2 : 0 ≤ 1 - y ^ 2 ∧ 1 - y ^ 2 ≤ 1 := by
      unfold YDom yLo at hy_dom; constructor <;> nlinarith only [hy_dom.1, hy_dom.2]
    -- 误差项逐项控制
    have hPL_err : |P_prof (π / 2) (z + q) y -
        evalPow2 (Data.profPow3.getD 0 []) ((z + q) * invL0) y / (Data.profDen : ℝ)| ≤ qVal P_L_ERR :=
      abs_P_prof_right_sub_pLgy hg_abs hy_abs
    have hP_bnd : -(1 - y ^ 2) * (evalPow2 (Data.profPow3.getD 0 []) ((z + q) * invL0) y / (Data.profDen : ℝ)) ≤
        -(1 - y ^ 2) * P_prof (π / 2) (z + q) y + qVal P_L_ERR := by
      have h1 := (abs_le.mp hPL_err).2
      have hPL_nn : 0 ≤ qVal P_L_ERR := (abs_nonneg _).trans hPL_err
      linarith only [mul_le_mul_of_nonneg_left h1 h1my2.1, mul_le_of_le_one_left hPL_nn h1my2.2]
    have hU_err : |U - qVal UQ| ≤ qVal UErr := abs_U_sub_UQ_le hU
    have hUQ_nn : 0 ≤ qVal UQ := by unfold qVal; norm_num
    have hsin_err : |sin (z + q) - sinT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm)| ≤ qVal err_gt :=
      htrig.2.2.2.2.2.1
    have hcos_err : |cos (z + q) - cosT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm)| ≤ qVal err_gt :=
      htrig.2.2.2.2.2.2.1
    have hsq_err : |sin q - spEval sin_q t| ≤ qVal err_sq := htrig.2.2.2.2.2.2.2.1
    have hcq_err : |cos q - spEval cos_q t| ≤ qVal err_cq := htrig.2.2.2.2.2.2.2.2
    have hsin_g_le : |sin (z + q)| ≤ 1 := Real.abs_sin_le_one _
    have hcos_g_le : |cos (z + q)| ≤ 1 := Real.abs_cos_le_one _
    have hsin_q_le : |sin q| ≤ 1 := Real.abs_sin_le_one _
    have hterm_cq : -spEval cos_q t ≤ -cos q + qVal err_cq := by linarith only [(abs_le.mp hcq_err).2]
    have hterm_sg : -qVal UQ * y * sinT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm) ≤
        -U * y * sin (z + q) + (qVal UErr + qVal UQ * qVal err_gt) := by
      have hsplit : U * y * sin (z + q) - qVal UQ * y * sinT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm) =
          (U - qVal UQ) * y * sin (z + q) +
          qVal UQ * y * (sin (z + q) - sinT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm)) := by ring
      have hb1 : (U - qVal UQ) * y * sin (z + q) ≤ qVal UErr := by
        calc (U - qVal UQ) * y * sin (z + q)
            ≤ |(U - qVal UQ) * y * sin (z + q)| := le_abs_self _
          _ = |U - qVal UQ| * |y| * |sin (z + q)| := by rw [abs_mul, abs_mul]
          _ ≤ qVal UErr * 1 * 1 := by exact mul_le_mul (mul_le_mul hU_err hy_abs (abs_nonneg _) ((abs_nonneg _).trans hU_err)) hsin_g_le (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans hU_err) zero_le_one)
          _ = qVal UErr := by ring
      have hb2 : qVal UQ * y * (sin (z + q) - sinT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm)) ≤
          qVal UQ * qVal err_gt := by
        calc qVal UQ * y * (sin (z + q) - sinT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm))
            ≤ |qVal UQ * y * (sin (z + q) - sinT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm))| := le_abs_self _
          _ = qVal UQ * |y| * |sin (z + q) - sinT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm)| := by
              rw [abs_mul, abs_mul, abs_of_nonneg hUQ_nn]
          _ ≤ qVal UQ * 1 * qVal err_gt := by exact mul_le_mul (mul_le_mul_of_nonneg_left hy_abs hUQ_nn) hsin_err (abs_nonneg _) (mul_nonneg hUQ_nn zero_le_one)
          _ = qVal UQ * qVal err_gt := by ring
      linarith only [hsplit,hb1,hb2]
    have hterm_cs : qVal UQ * y * cosT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm) * spEval sin_q t ≤
        U * y * cos (z + q) * sin q +
          (qVal UErr + qVal UQ * (qVal err_gt + qVal err_sq + qVal err_gt * qVal err_sq)) := by
      let dU := U - qVal UQ
      let dc := cos (z + q) - cosT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm)
      let ds := sin q - spEval sin_q t
      have hsplit : qVal UQ * y * cosT4Approx (qVal sgm) (qVal cgm) ((z + q) - qVal gm) * spEval sin_q t -
          U * y * cos (z + q) * sin q =
          -(dU * y * cos (z + q) * sin q) -
          qVal UQ * y * (dc * sin q) -
          qVal UQ * y * (cos (z + q) * ds) +
          qVal UQ * y * (dc * ds) := by dsimp only [dU, dc, ds]; ring
      have h1 : -(dU * y * cos (z + q) * sin q) ≤ qVal UErr := by
        calc -(dU * y * cos (z + q) * sin q) ≤ |dU * y * cos (z + q) * sin q| := neg_le_abs _
          _ = |dU| * |y| * |cos (z + q)| * |sin q| := by simp only [abs_mul]
          _ ≤ qVal UErr * 1 * 1 * 1 := by
            have p := (abs_nonneg _).trans hU_err
            have xa := mul_le_mul hU_err hy_abs (abs_nonneg _) p
            have xb := mul_le_mul xa hcos_g_le (abs_nonneg _) (mul_nonneg p zero_le_one)
            exact mul_le_mul xb hsin_q_le (abs_nonneg _) (by simpa using p)
          _ = qVal UErr := by ring
      have h2 : -(qVal UQ * y * (dc * sin q)) ≤ qVal UQ * qVal err_gt := by
        calc -(qVal UQ * y * (dc * sin q)) ≤ |qVal UQ * y * (dc * sin q)| := neg_le_abs _
          _ = qVal UQ * |y| * (|dc| * |sin q|) := by simp only [abs_mul, abs_of_nonneg hUQ_nn]
          _ ≤ qVal UQ * 1 * (qVal err_gt * 1) := by
            have e := mul_le_mul hcos_err hsin_q_le (abs_nonneg _) ((abs_nonneg _).trans hcos_err)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hy_abs hUQ_nn) e (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hUQ_nn zero_le_one)
          _ = qVal UQ * qVal err_gt := by ring
      have h3 : -(qVal UQ * y * (cos (z + q) * ds)) ≤ qVal UQ * qVal err_sq := by
        calc -(qVal UQ * y * (cos (z + q) * ds)) ≤ |qVal UQ * y * (cos (z + q) * ds)| := neg_le_abs _
          _ = qVal UQ * |y| * (|cos (z + q)| * |ds|) := by simp only [abs_mul, abs_of_nonneg hUQ_nn]
          _ ≤ qVal UQ * 1 * (1 * qVal err_sq) := by
            have e := mul_le_mul hcos_g_le hsq_err (abs_nonneg _) ((abs_nonneg _).trans hcos_g_le)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hy_abs hUQ_nn) e (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hUQ_nn zero_le_one)
          _ = qVal UQ * qVal err_sq := by ring
      have h4 : qVal UQ * y * (dc * ds) ≤ qVal UQ * (qVal err_gt * qVal err_sq) := by
        calc qVal UQ * y * (dc * ds) ≤ |qVal UQ * y * (dc * ds)| := le_abs_self _
          _ = qVal UQ * |y| * (|dc| * |ds|) := by simp only [abs_mul, abs_of_nonneg hUQ_nn]
          _ ≤ qVal UQ * 1 * (qVal err_gt * qVal err_sq) := by
            have e := mul_le_mul hcos_err hsq_err (abs_nonneg _) ((abs_nonneg _).trans hcos_err)
            exact mul_le_mul (mul_le_mul_of_nonneg_left hy_abs hUQ_nn) e (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg hUQ_nn zero_le_one)
          _ = qVal UQ * (qVal err_gt * qVal err_sq) := by ring
      linarith only [hsplit,h1,h2,h3,h4]
    have herr_tot_val : qVal err_tot =
        qVal P_L_ERR + qVal err_cq + qVal UQ * (2 * qVal err_gt + qVal err_sq) +
        2 * qVal UErr + qVal UQ * (qVal err_gt * qVal err_sq) := by
      have ha1 := spQAdd_den_pos hPLERRd herr_cqd
      have ha2 := spQAdd_den_pos (spQMul_den_pos (a:=(2,1)) (by norm_num) herr_gtd) herr_sqd
      have ha3 := spQMul_den_pos hUQd ha2
      have ha4 := spQAdd_den_pos ha1 ha3
      have ha5 := spQMul_den_pos (a:=(2,1)) (by norm_num) hUErrd
      have ha6 := spQAdd_den_pos ha4 ha5
      have ha7 := spQMul_den_pos hUQd (spQMul_den_pos herr_gtd herr_sqd)
      dsimp only [err_tot]
      rw [qVal_spQAdd ha6 ha7, qVal_spQAdd ha4 ha5, qVal_spQAdd ha1 ha3,
        qVal_spQAdd hPLERRd herr_cqd, qVal_spQMul hUQd ha2,
        qVal_spQAdd (spQMul_den_pos (by norm_num) herr_gtd) herr_sqd,
        qVal_spQMul (by norm_num) herr_gtd, qVal_spQMul (by norm_num) hUErrd,
        qVal_spQMul hUQd (spQMul_den_pos herr_gtd herr_sqd), qVal_spQMul herr_gtd herr_sqd]
      simp only [qVal]; push_cast; ring
    -- 终局合并
    rw [hnegP3_eq, hyt_sum_eq] at hsum_le
    unfold D_q B_prof
    rw [show (z + q) - q = z by ring]
    linarith only [hpos_scaled, hsum_le, hP_bnd, hklb_le, hterm_cq, hterm_sg, hterm_cs, herr_tot_val]
end

/-! ## 8. 42 盒覆盖 `ZDom × QDom × YDom`（核内纯布尔检查）与 `DT.Path19.Seam` 接入 -/

private def checkBoxCovers (i : ℕ) (z0 z1 q0 q1 y0 y1 : Int × Nat) : Bool :=
  match Data.job0Certs[i]? with
  | none => false
  | some b =>
    spQLe b.z0 z0 && spQLe z1 b.z1 &&
    spQLe b.q0 q0 && spQLe q1 b.q1 &&
    spQLe b.y0 y0 && spQLe y1 b.y1

private theorem cover_of_check {i : ℕ} {z0 z1 q0 q1 y0 y1 : Int × Nat} {z q y : ℝ}
    (hz0d : 0 < z0.2) (hz1d : 0 < z1.2) (hq0d : 0 < q0.2) (hq1d : 0 < q1.2)
    (hy0d : 0 < y0.2) (hy1d : 0 < y1.2)
    (hok : checkBoxCovers i z0 z1 q0 q1 y0 y1 = true)
    (hz : qVal z0 ≤ z ∧ z ≤ qVal z1)
    (hq : qVal q0 ≤ q ∧ q ≤ qVal q1)
    (hy : qVal y0 ≤ y ∧ y ≤ qVal y1) :
    ∃ b ∈ Data.job0Certs,
      z ∈ Icc (qVal b.z0) (qVal b.z1) ∧
      q ∈ Icc (qVal b.q0) (qVal b.q1) ∧
      y ∈ Icc (qVal b.y0) (qVal b.y1) := by
  unfold checkBoxCovers at hok
  cases hg : Data.job0Certs[i]? with
  | none => simp [hg] at hok
  | some b =>
    simp only [hg, Bool.and_eq_true] at hok
    have hb : b ∈ Data.job0Certs := List.mem_of_getElem? hg
    obtain ⟨_, bz0d, bz1d, bq0d, bq1d, by0d, by1d, _⟩ := job0Meta_unpack hb
    rcases hok with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    exact ⟨b, hb,
      ⟨(spQLe_real bz0d hz0d h1).trans hz.1, hz.2.trans (spQLe_real hz1d bz1d h2)⟩,
      ⟨(spQLe_real bq0d hq0d h3).trans hq.1, hq.2.trans (spQLe_real hq1d bq1d h4)⟩,
      ⟨(spQLe_real by0d hy0d h5).trans hy.1, hy.2.trans (spQLe_real hy1d by1d h6)⟩⟩

private def coverSpec : List (Nat × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat)) := [
  (0,  (-879, 1000),     (-17, 20),        (-21, 500), (21, 500), (6, 25),   (1, 1)),
  (1,  (-17, 20),        (-41, 50),        (-21, 500), (21, 500), (6, 25),   (1, 1)),
  (2,  (-41, 50),        (-763, 1000),     (-21, 500), (21, 500), (6, 25),   (43, 100)),
  (3,  (-41, 50),        (-763, 1000),     (-21, 500), (0, 1),    (43, 100), (31, 50)),
  (4,  (-41, 50),        (-763, 1000),     (0, 1),     (21, 500), (43, 100), (21, 40)),
  (5,  (-41, 50),        (-763, 1000),     (0, 1),     (21, 500), (21, 40),  (31, 50)),
  (6,  (-41, 50),        (-763, 1000),     (-21, 500), (21, 500), (31, 50),  (1, 1)),
  (7,  (-763, 1000),     (-147817, 200000),(-21, 500), (21, 500), (6, 25),   (43, 100)),
  (8,  (-763, 1000),     (-147817, 200000),(-21, 500), (0, 1),    (43, 100), (31, 50)),
  (9,  (-763, 1000),     (-147817, 200000),(0, 1),     (21, 500), (43, 100), (21, 40)),
  (10, (-763, 1000),     (-147817, 200000),(0, 1),     (21, 500), (21, 40),  (31, 50)),
  (11, (-763, 1000),     (-147817, 200000),(-21, 500), (0, 1),    (31, 50),  (81, 100)),
  (12, (-763, 1000),     (-147817, 200000),(0, 1),     (21, 500), (31, 50),  (81, 100)),
  (13, (-763, 1000),     (-147817, 200000),(-21, 500), (21, 500), (81, 100), (1, 1)),
  (14, (-369543, 500000),(-619543, 1000000),(-21, 500),(21, 500), (6, 25),   (31, 50)),
  (15, (-369543, 500000),(-1358629, 2000000),(-21, 500),(0, 1),   (31, 50),  (81, 100)),
  (16, (-1358629, 2000000),(-619543, 1000000),(-21, 500),(0, 1),  (31, 50),  (81, 100)),
  (17, (-369543, 500000),(-1358629, 2000000),(0, 1),   (21, 500), (31, 50),  (81, 100)),
  (18, (-1358629, 2000000),(-619543, 1000000),(0, 1),  (21, 500), (31, 50),  (81, 100)),
  (19, (-369543, 500000),(-619543, 1000000),(-21, 500),(21, 500), (81, 100), (1, 1)),
  (20, (-619543, 1000000),(-1, 2),         (-21, 500), (21, 500), (6, 25),   (31, 50)),
  (21, (-619543, 1000000),(-1, 2),         (-21, 500), (21, 500), (31, 50),  (81, 100)),
  (22, (-619543, 1000000),(-1, 2),         (-21, 500), (21, 500), (81, 100), (1, 1)),
  (23, (-1, 2),          (-7, 20),         (-21, 500), (21, 500), (6, 25),   (31, 50)),
  (24, (-1, 2),          (-7, 20),         (-21, 500), (21, 500), (31, 50),  (81, 100)),
  (25, (-1, 2),          (-7, 20),         (-21, 500), (21, 500), (81, 100), (1, 1)),
  (26, (-7, 20),         (-1, 5),          (-21, 500), (21, 500), (6, 25),   (31, 50)),
  (27, (-7, 20),         (-1, 5),          (-21, 500), (21, 500), (31, 50),  (81, 100)),
  (28, (-7, 20),         (-1, 5),          (-21, 500), (21, 500), (81, 100), (1, 1)),
  (29, (-1, 5),          (-3, 40),         (-21, 500), (21, 500), (6, 25),   (31, 50)),
  (30, (-1, 5),          (-3, 40),         (-21, 500), (21, 500), (31, 50),  (81, 100)),
  (31, (-1, 5),          (-3, 40),         (-21, 500), (21, 500), (81, 100), (1, 1)),
  (32, (-3, 40),         (1, 20),          (-21, 500), (21, 500), (6, 25),   (31, 50)),
  (33, (-3, 40),         (1, 20),          (-21, 500), (21, 500), (31, 50),  (81, 100)),
  (34, (-3, 40),         (1, 20),          (-21, 500), (21, 500), (81, 100), (1, 1)),
  (35, (1, 20),          (3, 20),          (-21, 500), (21, 500), (6, 25),   (31, 50)),
  (36, (1, 20),          (3, 20),          (-21, 500), (21, 500), (31, 50),  (81, 100)),
  (37, (1, 20),          (3, 20),          (-21, 500), (21, 500), (81, 100), (1, 1)),
  (38, (3, 20),          (1, 4),           (-21, 500), (21, 500), (6, 25),   (31, 50)),
  (39, (3, 20),          (1, 4),           (-21, 500), (21, 500), (31, 50),  (1, 1)),
  (40, (1, 4),           (21, 50),         (-21, 500), (21, 500), (6, 25),   (1, 1)),
  (41, (21, 50),         (74, 125),        (-21, 500), (21, 500), (6, 25),   (1, 1))
]

theorem job0CoverTable_ok :
    coverSpec.all (fun e => checkBoxCovers e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2.1 e.2.2.2.2.2.1 e.2.2.2.2.2.2) = true := by
  decide

private theorem cover_idx {i : ℕ} {z0 z1 q0 q1 y0 y1 : Int × Nat} {z q y : ℝ}
    (hmem : (i, z0, z1, q0, q1, y0, y1) ∈ coverSpec)
    (hz0d : 0 < z0.2 := by norm_num) (hz1d : 0 < z1.2 := by norm_num)
    (hq0d : 0 < q0.2 := by norm_num) (hq1d : 0 < q1.2 := by norm_num)
    (hy0d : 0 < y0.2 := by norm_num) (hy1d : 0 < y1.2 := by norm_num)
    (hz : qVal z0 ≤ z ∧ z ≤ qVal z1)
    (hq : qVal q0 ≤ q ∧ q ≤ qVal q1)
    (hy : qVal y0 ≤ y ∧ y ≤ qVal y1) :
    ∃ b ∈ Data.job0Certs,
      z ∈ Icc (qVal b.z0) (qVal b.z1) ∧
      q ∈ Icc (qVal b.q0) (qVal b.q1) ∧
      y ∈ Icc (qVal b.y0) (qVal b.y1) :=
  cover_of_check hz0d hz1d hq0d hq1d hy0d hy1d
    (List.all_eq_true.mp job0CoverTable_ok _ hmem) hz hq hy

set_option maxHeartbeats 800000 in
/-- `job0Certs` 中全部 42 个三维盒严密覆盖 `ZDom × QDom × YDom`。 -/
theorem job0Certs_cover {z q y : ℝ}
    (hz : z ∈ ZDom) (hq : q ∈ QDom) (hy : y ∈ YDom) :
    ∃ b ∈ Data.job0Certs,
      z ∈ Icc (qVal b.z0) (qVal b.z1) ∧
      q ∈ Icc (qVal b.q0) (qVal b.q1) ∧
      y ∈ Icc (qVal b.y0) (qVal b.y1) := by
  unfold ZDom at hz; unfold QDom qMax at hq; unfold YDom yLo at hy
  obtain ⟨hzlo, hzhi⟩ := hz; obtain ⟨hqlo, hqhi⟩ := hq; obtain ⟨hylo, hyhi⟩ := hy
  by_cases hz0 : z ≤ -17 / 20
  · exact cover_idx (i := 0) (z0 := (-879, 1000)) (z1 := (-17, 20)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (6, 25)) (y1 := (1, 1)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
  · by_cases hz1 : z ≤ -41 / 50
    · exact cover_idx (i := 1) (z0 := (-17, 20)) (z1 := (-41, 50)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (6, 25)) (y1 := (1, 1)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
    · by_cases hz2 : z ≤ -763 / 1000
      · by_cases hy1 : y ≤ 43 / 100
        · exact cover_idx (i := 2) (z0 := (-41, 50)) (z1 := (-763, 1000)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (6, 25)) (y1 := (43, 100)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
        · by_cases hy2 : y ≤ 31 / 50
          · by_cases hq0 : q ≤ 0
            · exact cover_idx (i := 3) (z0 := (-41, 50)) (z1 := (-763, 1000)) (q0 := (-21, 500)) (q1 := (0, 1)) (y0 := (43, 100)) (y1 := (31, 50)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
            · by_cases hy3 : y ≤ 21 / 40
              · exact cover_idx (i := 4) (z0 := (-41, 50)) (z1 := (-763, 1000)) (q0 := (0, 1)) (q1 := (21, 500)) (y0 := (43, 100)) (y1 := (21, 40)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
              · exact cover_idx (i := 5) (z0 := (-41, 50)) (z1 := (-763, 1000)) (q0 := (0, 1)) (q1 := (21, 500)) (y0 := (21, 40)) (y1 := (31, 50)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
          · exact cover_idx (i := 6) (z0 := (-41, 50)) (z1 := (-763, 1000)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (31, 50)) (y1 := (1, 1)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
      · by_cases hz3 : z ≤ -147817 / 200000
        · by_cases hy1 : y ≤ 43 / 100
          · exact cover_idx (i := 7) (z0 := (-763, 1000)) (z1 := (-147817, 200000)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (6, 25)) (y1 := (43, 100)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
          · by_cases hy2 : y ≤ 31 / 50
            · by_cases hq0 : q ≤ 0
              · exact cover_idx (i := 8) (z0 := (-763, 1000)) (z1 := (-147817, 200000)) (q0 := (-21, 500)) (q1 := (0, 1)) (y0 := (43, 100)) (y1 := (31, 50)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
              · by_cases hy3 : y ≤ 21 / 40
                · exact cover_idx (i := 9) (z0 := (-763, 1000)) (z1 := (-147817, 200000)) (q0 := (0, 1)) (q1 := (21, 500)) (y0 := (43, 100)) (y1 := (21, 40)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                · exact cover_idx (i := 10) (z0 := (-763, 1000)) (z1 := (-147817, 200000)) (q0 := (0, 1)) (q1 := (21, 500)) (y0 := (21, 40)) (y1 := (31, 50)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
            · by_cases hy3 : y ≤ 81 / 100
              · by_cases hq0 : q ≤ 0
                · exact cover_idx (i := 11) (z0 := (-763, 1000)) (z1 := (-147817, 200000)) (q0 := (-21, 500)) (q1 := (0, 1)) (y0 := (31, 50)) (y1 := (81, 100)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                · exact cover_idx (i := 12) (z0 := (-763, 1000)) (z1 := (-147817, 200000)) (q0 := (0, 1)) (q1 := (21, 500)) (y0 := (31, 50)) (y1 := (81, 100)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
              · exact cover_idx (i := 13) (z0 := (-763, 1000)) (z1 := (-147817, 200000)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (81, 100)) (y1 := (1, 1)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
        · by_cases hz4 : z ≤ -619543 / 1000000
          · by_cases hy1 : y ≤ 31 / 50
            · exact cover_idx (i := 14) (z0 := (-369543, 500000)) (z1 := (-619543, 1000000)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (6, 25)) (y1 := (31, 50)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
            · by_cases hy2 : y ≤ 81 / 100
              · by_cases hq0 : q ≤ 0
                · by_cases hz4a : z ≤ -1358629 / 2000000
                  · exact cover_idx (i := 15) (z0 := (-369543, 500000)) (z1 := (-1358629, 2000000)) (q0 := (-21, 500)) (q1 := (0, 1)) (y0 := (31, 50)) (y1 := (81, 100)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                  · exact cover_idx (i := 16) (z0 := (-1358629, 2000000)) (z1 := (-619543, 1000000)) (q0 := (-21, 500)) (q1 := (0, 1)) (y0 := (31, 50)) (y1 := (81, 100)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                · by_cases hz4a : z ≤ -1358629 / 2000000
                  · exact cover_idx (i := 17) (z0 := (-369543, 500000)) (z1 := (-1358629, 2000000)) (q0 := (0, 1)) (q1 := (21, 500)) (y0 := (31, 50)) (y1 := (81, 100)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                  · exact cover_idx (i := 18) (z0 := (-1358629, 2000000)) (z1 := (-619543, 1000000)) (q0 := (0, 1)) (q1 := (21, 500)) (y0 := (31, 50)) (y1 := (81, 100)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
              · exact cover_idx (i := 19) (z0 := (-369543, 500000)) (z1 := (-619543, 1000000)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (81, 100)) (y1 := (1, 1)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
          · by_cases hz5 : z ≤ -1 / 2
            · by_cases hy1 : y ≤ 31 / 50
              · exact cover_idx (i := 20) (z0 := (-619543, 1000000)) (z1 := (-1, 2)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (6, 25)) (y1 := (31, 50)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
              · by_cases hy2 : y ≤ 81 / 100
                · exact cover_idx (i := 21) (z0 := (-619543, 1000000)) (z1 := (-1, 2)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (31, 50)) (y1 := (81, 100)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                · exact cover_idx (i := 22) (z0 := (-619543, 1000000)) (z1 := (-1, 2)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (81, 100)) (y1 := (1, 1)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
            · by_cases hz6 : z ≤ -7 / 20
              · by_cases hy1 : y ≤ 31 / 50
                · exact cover_idx (i := 23) (z0 := (-1, 2)) (z1 := (-7, 20)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (6, 25)) (y1 := (31, 50)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                · by_cases hy2 : y ≤ 81 / 100
                  · exact cover_idx (i := 24) (z0 := (-1, 2)) (z1 := (-7, 20)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (31, 50)) (y1 := (81, 100)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                  · exact cover_idx (i := 25) (z0 := (-1, 2)) (z1 := (-7, 20)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (81, 100)) (y1 := (1, 1)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
              · by_cases hz7 : z ≤ -1 / 5
                · by_cases hy1 : y ≤ 31 / 50
                  · exact cover_idx (i := 26) (z0 := (-7, 20)) (z1 := (-1, 5)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (6, 25)) (y1 := (31, 50)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                  · by_cases hy2 : y ≤ 81 / 100
                    · exact cover_idx (i := 27) (z0 := (-7, 20)) (z1 := (-1, 5)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (31, 50)) (y1 := (81, 100)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                    · exact cover_idx (i := 28) (z0 := (-7, 20)) (z1 := (-1, 5)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (81, 100)) (y1 := (1, 1)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                · by_cases hz8 : z ≤ -3 / 40
                  · by_cases hy1 : y ≤ 31 / 50
                    · exact cover_idx (i := 29) (z0 := (-1, 5)) (z1 := (-3, 40)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (6, 25)) (y1 := (31, 50)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                    · by_cases hy2 : y ≤ 81 / 100
                      · exact cover_idx (i := 30) (z0 := (-1, 5)) (z1 := (-3, 40)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (31, 50)) (y1 := (81, 100)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                      · exact cover_idx (i := 31) (z0 := (-1, 5)) (z1 := (-3, 40)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (81, 100)) (y1 := (1, 1)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                  · by_cases hz9 : z ≤ 1 / 20
                    · by_cases hy1 : y ≤ 31 / 50
                      · exact cover_idx (i := 32) (z0 := (-3, 40)) (z1 := (1, 20)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (6, 25)) (y1 := (31, 50)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                      · by_cases hy2 : y ≤ 81 / 100
                        · exact cover_idx (i := 33) (z0 := (-3, 40)) (z1 := (1, 20)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (31, 50)) (y1 := (81, 100)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                        · exact cover_idx (i := 34) (z0 := (-3, 40)) (z1 := (1, 20)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (81, 100)) (y1 := (1, 1)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                    · by_cases hz10 : z ≤ 3 / 20
                      · by_cases hy1 : y ≤ 31 / 50
                        · exact cover_idx (i := 35) (z0 := (1, 20)) (z1 := (3, 20)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (6, 25)) (y1 := (31, 50)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                        · by_cases hy2 : y ≤ 81 / 100
                          · exact cover_idx (i := 36) (z0 := (1, 20)) (z1 := (3, 20)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (31, 50)) (y1 := (81, 100)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                          · exact cover_idx (i := 37) (z0 := (1, 20)) (z1 := (3, 20)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (81, 100)) (y1 := (1, 1)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                      · by_cases hz11 : z ≤ 1 / 4
                        · by_cases hy1 : y ≤ 31 / 50
                          · exact cover_idx (i := 38) (z0 := (3, 20)) (z1 := (1, 4)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (6, 25)) (y1 := (31, 50)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                          · exact cover_idx (i := 39) (z0 := (3, 20)) (z1 := (1, 4)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (31, 50)) (y1 := (1, 1)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                        · by_cases hz12 : z ≤ 21 / 50
                          · exact cover_idx (i := 40) (z0 := (1, 4)) (z1 := (21, 50)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (6, 25)) (y1 := (1, 1)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)
                          · exact cover_idx (i := 41) (z0 := (21, 50)) (z1 := (74, 125)) (q0 := (-21, 500)) (q1 := (21, 500)) (y0 := (6, 25)) (y1 := (1, 1)) (by decide) (hz := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hq := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩) (hy := ⟨by unfold qVal; norm_num; linarith, by unfold qVal; norm_num; linarith⟩)

/-- **终局定理**：显式假设真实参数 `U ∈ [UWideLo, UWideHi]` 与 10 段 `odeSegCerts` 上的
    真实 ODE 下界 `segKlb`，无条件闭合 `DT.Path19.Seam U K0`。 -/
theorem job0_seam_holds {U : ℝ} {K0 : ℝ → ℝ}
    (hU : U ∈ Icc UWideLo UWideHi)
    (hsegKlb : ∀ i (hi : i < Data.odeSegCerts.length),
      let seg := Data.odeSegCerts.getD i Data.odeSeg0
      ∀ z ∈ Icc (qVal seg.g0) (qVal seg.g1),
        evalPow1 seg.klbNums ((z - qVal seg.g0) / (qVal seg.g1 - qVal seg.g0)) / (seg.klbDen : ℝ) ≤ K0 z) :
    DT.Path19.Seam U K0 := by
  intro g hg y hy q hq
  have hz : g - q ∈ ZDom := sub_mem_ZDom hg hq
  obtain ⟨b, hb, hzb, hqb, hyb⟩ := job0Certs_cover hz hq hy
  have hlt := job0Box_sound hb hU (fun hi => hsegKlb b.segIdx hi) hzb hqb hyb
  rw [show (g - q) + q = g by ring] at hlt
  exact hlt.le

end DT.Lean21P

#print axioms DT.Lean21P.odeSegCerts_meta_ok
#print axioms DT.Lean21P.job0Certs_meta_ok
#print axioms DT.Lean21P.job0CoverTable_ok
#print axioms DT.Lean21P.spEvalKlbSub_sound
#print axioms DT.Lean21P.P_prof_lipschitz_tg
#print axioms DT.Lean21P.abs_P_prof_right_sub_pLgy
#print axioms DT.Lean21P.job0Box_sound
#print axioms DT.Lean21P.job0Certs_cover
#print axioms DT.Lean21P.job0_seam_holds