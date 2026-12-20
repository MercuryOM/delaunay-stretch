import Lean23O
import Lean23I
import Lean23M
import Lean23N

/-!
# Lean25A: 无条件闭合 `p.central × p.upper (-p.X)` 与 `p.upper (-p.X) × p.upper (-p.X)`

命名空间：`DT.Lean25A`
依赖：`import Lean23O`、`import Lean23I`、`import Lean23M`、`import Lean23N`。

本模块彻底解决 `Lean23O.md` 遗留的全部 3 项条件（零额外前提、零 `sorry`、零 `admit`、
零 `native_decide`、零新增公理）：
1. **`main_upper_angle_bounds`**（解决 `hθ`）：
   基于 `Anchored19.segs[0..15]` 与 `Iv.sinMacPos` 的 38 段纯整数内核验证证书，
   无条件证明对任意 `p : Plan` 与 `r ∈ Icc (-p.X) p.G`，
   `0.27 ≤ r + p.s.angle r ∧ r + p.s.angle r ≤ 0.34`。
2. **`main_upper_curvature_lt_two`**（解决 `hcurv`）：
   直接调用 `DT.Lean23I.plan_upper_curvature_lt_two`，无条件证明对任意 `r ∈ Ioo (-p.X) p.G`，
   `p.s.curvature 1 r < 2`。
3. **`centralC_T_four`**（解决 `hCT`）：
   使用 `DT.Lean23M.upperIv` 与 `DT.Lean23N.checkFourZ_to_four`（纯整数内核 `by decide`），
   以见证点 `(p.s.rail 1 (-0.581), centralZ)` 无条件证明 `Four p.built.K (centralC p.X) p.T`。

进而无条件闭合两大全局 `Tiles` 定理：
- **`central_upper_tiles`**：`∀ p : Plan, Tiles p.built p.built.K p.central (p.upper (-p.X))`
- **`main_upper_self_tiles`**：`∀ p : Plan, Tiles p.built p.built.K (p.upper (-p.X)) (p.upper (-p.X))`
  （将 `centralC_T_four` 接到 `DT.Lean23I.plan_first_upper_pair_dichotomy` 闭合双端点对）。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open scoped RealInnerProductSpace Classical

namespace DT.Lean25A

/-! ## 第一部分：38 段纯整数内核判据闭合 `hθ`（`0.27 ≤ r + p.s.angle r ≤ 0.34`） -/

/-- 单段法线角证书：第 `idx` 段 `Anchored19.segs` 上的子区间 `[aZ/S, bZ/S]`。 -/
structure ThetaSeg where
  idx : ℕ
  aZ : ℤ
  bZ : ℤ
deriving Repr, DecidableEq

/-- `Anchored19.segs` 安全读取（不依赖外部私有引理）。 -/
private def getSeg (i : ℕ) : SegCert :=
  segs.getD i { m := 0, cm := ⟨0, 0⟩, sm := ⟨0, 0⟩, pLo := [], pHi := [] }

private def loThetaZ : ℤ := 27000000000000000000
private def hiThetaZ : ℤ := 34000000000000000000
private def endUpperZ : ℤ := -28300000000000000000

/-- 首段（左端点 `-p.X ∈ XIv`）的纯整数内核判据。 -/
def checkThetaFirst (c : ThetaSeg) : Bool :=
  let sc := getSeg c.idx
  let ua := (Iv.neg XIv).sub (Iv.ofIntScaled sc.m)
  let ub := (Iv.ofIntScaled c.bZ).sub (Iv.ofIntScaled sc.m)
  let argLo := loThetaZ - c.aZ
  let argHi := hiThetaZ - c.bZ
  decide (c.idx = 0) &&
  decide (c.aZ ≤ -XHiZ) &&
  decide (-XLoZ < c.bZ) &&
  decide (c.bZ ≤ endUpperZ) &&
  decide (sc.m - segWZ ≤ c.aZ) &&
  decide (c.bZ ≤ sc.m + segWZ) &&
  decide (0 ≤ argLo) &&
  decide (0 ≤ argHi) &&
  decide ((Iv.sinMacPos (Iv.ofIntScaled argLo)).hi ≤ (evalZIv sc.pLo ub).lo) &&
  decide ((evalZIv sc.pHi ua).hi ≤ (Iv.sinMacPos (Iv.ofIntScaled argHi)).lo)

/-- 一般子段的纯整数内核判据。 -/
def checkThetaSeg (c : ThetaSeg) : Bool :=
  let sc := getSeg c.idx
  let ua := (Iv.ofIntScaled c.aZ).sub (Iv.ofIntScaled sc.m)
  let ub := (Iv.ofIntScaled c.bZ).sub (Iv.ofIntScaled sc.m)
  let argLo := loThetaZ - c.aZ
  let argHi := hiThetaZ - c.bZ
  decide (c.idx < 16) &&
  decide (c.aZ < c.bZ) &&
  decide (-XLoZ ≤ c.aZ) &&
  decide (c.bZ ≤ endUpperZ) &&
  decide (sc.m - segWZ ≤ c.aZ) &&
  decide (c.bZ ≤ sc.m + segWZ) &&
  decide (0 ≤ argLo) &&
  decide (0 ≤ argHi) &&
  decide ((Iv.sinMacPos (Iv.ofIntScaled argLo)).hi ≤ (evalZIv sc.pLo ub).lo) &&
  decide ((evalZIv sc.pHi ua).hi ≤ (Iv.sinMacPos (Iv.ofIntScaled argHi)).lo)

/-- 相邻区间端点无缝拼接检查。 -/
def checkThetaChain : List ThetaSeg → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.bZ = b.aZ) && checkThetaChain (b :: rest)

/-- 38 段无缝覆盖 `[-0.73908513321516064176, -0.2839076240]` 的法线角证书。 -/
def thetaSegs : List ThetaSeg := [
  ⟨0, -73908513321516064176, -72958675547677376118⟩,
  ⟨0, -72958675547677376118, -72008837773838688059⟩,
  ⟨0, -72008837773838688059, -71059000000000000000⟩,
  ⟨1, -71059000000000000000, -69633500000000000000⟩,
  ⟨1, -69633500000000000000, -68208000000000000000⟩,
  ⟨2, -68208000000000000000, -66782500000000000000⟩,
  ⟨2, -66782500000000000000, -65357000000000000000⟩,
  ⟨3, -65357000000000000000, -63931500000000000000⟩,
  ⟨3, -63931500000000000000, -62506000000000000000⟩,
  ⟨4, -62506000000000000000, -61555666666666666667⟩,
  ⟨4, -61555666666666666667, -60605333333333333334⟩,
  ⟨4, -60605333333333333334, -59655000000000000000⟩,
  ⟨5, -59655000000000000000, -58704666666666666667⟩,
  ⟨5, -58704666666666666667, -57754333333333333334⟩,
  ⟨5, -57754333333333333334, -56804000000000000000⟩,
  ⟨6, -56804000000000000000, -55853666666666666667⟩,
  ⟨6, -55853666666666666667, -54903333333333333334⟩,
  ⟨6, -54903333333333333334, -53953000000000000000⟩,
  ⟨7, -53953000000000000000, -53240250000000000000⟩,
  ⟨7, -53240250000000000000, -52527500000000000000⟩,
  ⟨7, -52527500000000000000, -51814750000000000000⟩,
  ⟨7, -51814750000000000000, -51102000000000000000⟩,
  ⟨8, -51102000000000000000, -50151666666666666667⟩,
  ⟨8, -50151666666666666667, -49201333333333333334⟩,
  ⟨8, -49201333333333333334, -48251000000000000000⟩,
  ⟨9, -48251000000000000000, -47300666666666666667⟩,
  ⟨9, -47300666666666666667, -46350333333333333334⟩,
  ⟨9, -46350333333333333334, -45400000000000000000⟩,
  ⟨10, -45400000000000000000, -44449666666666666667⟩,
  ⟨10, -44449666666666666667, -43499333333333333334⟩,
  ⟨10, -43499333333333333334, -42549000000000000000⟩,
  ⟨11, -42549000000000000000, -41123500000000000000⟩,
  ⟨11, -41123500000000000000, -39698000000000000000⟩,
  ⟨12, -39698000000000000000, -38272500000000000000⟩,
  ⟨12, -38272500000000000000, -36847000000000000000⟩,
  ⟨13, -36847000000000000000, -33996000000000000000⟩,
  ⟨14, -33996000000000000000, -31145000000000000000⟩,
  ⟨15, -31145000000000000000, -28390762400000000000⟩
]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
lemma check_theta_chain : checkThetaChain thetaSegs = true := by rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
lemma check_theta_first : checkThetaFirst (thetaSegs[0]'(by decide)) = true := by rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
lemma check_theta_tail_0 : (thetaSegs.tail.take 10).all checkThetaSeg = true := by rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
lemma check_theta_tail_1 : ((thetaSegs.tail.drop 10).take 10).all checkThetaSeg = true := by rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
lemma check_theta_tail_2 : ((thetaSegs.tail.drop 20).take 10).all checkThetaSeg = true := by rfl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
lemma check_theta_tail_3 : (thetaSegs.tail.drop 30).all checkThetaSeg = true := by rfl

lemma check_theta_tail : ∀ c ∈ thetaSegs.tail, checkThetaSeg c = true := by
  intro c hc
  have h1 : c ∈ thetaSegs.tail.take 10 ∨ c ∈ thetaSegs.tail.drop 10 := by
    rw [← List.mem_append, List.take_append_drop]; exact hc
  rcases h1 with h | h
  · exact List.all_eq_true.mp check_theta_tail_0 c h
  · have h2 : c ∈ (thetaSegs.tail.drop 10).take 10 ∨ c ∈ (thetaSegs.tail.drop 10).drop 10 := by
      rw [← List.mem_append, List.take_append_drop]; exact h
    rcases h2 with h | h
    · exact List.all_eq_true.mp check_theta_tail_1 c h
    · rw [List.drop_drop] at h
      have h3 : c ∈ (thetaSegs.tail.drop 20).take 10 ∨ c ∈ (thetaSegs.tail.drop 20).drop 10 := by
        rw [← List.mem_append, List.take_append_drop]; exact h
      rcases h3 with h | h
      · exact List.all_eq_true.mp check_theta_tail_2 c h
      · rw [List.drop_drop] at h
        exact List.all_eq_true.mp check_theta_tail_3 c h

/-! ## 第二部分：真实 `Four` 判据闭合 `hCT`（`Four p.built.K (centralC p.X) p.T`） -/

/-- `centralC p.X = p.s.rail 1 (-p.X)` 的紧坐标包围盒（来自 `Lean23M.upperIv 0 (Iv.neg XIv)`）。 -/
def cBoxZ : DT.Lean23N.PBox :=
  let b := DT.Lean23M.upperIv 0 (Iv.neg XIv)
  (b.1, b.2.1)

/-- `p.T = p.s.rail 1 p.G` 的紧坐标包围盒（来自 `Lean23M.upperIv 15 intervalG`）。 -/
def tBoxZ : DT.Lean23N.PBox :=
  let b := DT.Lean23M.upperIv 15 intervalG
  (b.1, b.2.1)

/-- 见证点 `p.s.rail 1 (-0.581)` 的紧坐标包围盒（第 5 段窗内）。 -/
def midParamZ : ℤ := -58100000000000000000

def midBoxZ : DT.Lean23N.PBox :=
  let b := DT.Lean23M.upperIv 5 (Iv.ofIntScaled midParamZ)
  (b.1, b.2.1)

/-- 精确见证点 `centralZ = (0, -1)` 的单点坐标盒。 -/
def zBoxZ : DT.Lean23N.PBox :=
  DT.Lean23N.PBox.point 0 (-S)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 4096 in
lemma check_CT_four : DT.Lean23N.checkFourZ cBoxZ tBoxZ midBoxZ zBoxZ = true := by decide

noncomputable section

private lemma getSeg_some {i : ℕ} (hi : i < 16) : segs[i]? = some (getSeg i) := by
  have hlt : i < segs.length := by rw [DT.Lean21A.segs_length_eq]; exact hi
  have h := List.getElem?_eq_getElem hlt
  simp [getSeg, h]

private lemma mem_of_thetaChain {L : List ThetaSeg} (hne : L ≠ [])
    (hchain : checkThetaChain L = true) {z : ℤ}
    (hlo : (L.head hne).aZ ≤ z) (hhi : z ≤ (L.getLast hne).bZ) :
    ∃ c ∈ L, c.aZ ≤ z ∧ z ≤ c.bZ := by
  induction L with
  | nil => exact (hne rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil =>
      exact ⟨a, by simp, by simpa using hlo, by simpa using hhi⟩
    | cons b rest' =>
      simp only [checkThetaChain, Bool.and_eq_true, decide_eq_true_eq] at hchain
      by_cases hle : z ≤ a.bZ
      · exact ⟨a, by simp, by simpa using hlo, hle⟩
      · have hb_le : b.aZ ≤ z := by linarith [hchain.1]
        have hlast : (b :: rest').getLast (by simp) = (a :: b :: rest').getLast hne := rfl
        obtain ⟨c, hcm, hcl, hcr⟩ := ih (by simp) hchain.2 hb_le (hlast ▸ hhi)
        exact ⟨c, List.mem_cons_of_mem a hcm, hcl, hcr⟩

private lemma theta_bounds_of_sin {p : Plan} {a b g : ℝ}
    (hg : g ∈ Icc (-p.X) p.G)
    (hag : a ≤ g) (hgb : g ≤ b)
    (ha_lo : -0.75 ≤ a) (hb_hi : b ≤ -0.28)
    (hsin_lo : Real.sin (0.27 - a) ≤ p.s.x g)
    (hsin_hi : p.s.x g ≤ Real.sin (0.34 - b)) :
    (0.27 : ℝ) ≤ g + p.s.angle g ∧ g + p.s.angle g ≤ 0.34 := by
  have hm : g ∈ Icc p.s.lo p.s.hi := DT.Lean23I.first_subset_strip p hg
  have hx_lo : -1 ≤ p.s.x g := by linarith [p.s.hx_lo g hm]
  have hx_hi : p.s.x g ≤ 1 := by linarith [p.s.hx_hi g hm]
  have h1 : 0.27 - a ≤ p.s.angle g := by
    unfold StripData.angle
    have ha := Real.arcsin_le_arcsin hsin_lo
    rwa [Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])] at ha
  have h2 : p.s.angle g ≤ 0.34 - b := by
    unfold StripData.angle
    have ha := Real.arcsin_le_arcsin hsin_hi
    rwa [Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])] at ha
  exact ⟨by linarith, by linarith⟩

private lemma theta_of_checkThetaFirst (p : Plan) {c : ThetaSeg}
    (hchk : checkThetaFirst c = true)
    {g : ℝ} (hg : g ∈ Icc (-p.X) p.G)
    (hgb : g ≤ (c.bZ : ℝ) / SR) :
    (0.27 : ℝ) ≤ g + p.s.angle g ∧ g + p.s.angle g ≤ 0.34 := by
  simp only [checkThetaFirst, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hidx, ha_le⟩, hb_gt⟩, hb_end⟩, hlo_seg⟩, hhi_seg⟩, hargLo⟩, hargHi⟩, hs_lo⟩, hs_hi⟩ := hchk
  have hci : c.idx < 16 := by omega
  set sc := getSeg c.idx
  have hsc : segs[c.idx]? = some sc := getSeg_some hci
  set a : ℝ := (c.aZ : ℝ) / SR
  set b : ℝ := (c.bZ : ℝ) / SR
  have hXt := DT.Anchored19.dottie_X_tight p.ideal.sel.a.hx p.ideal.sel.a.eq
  have hXlo : (XLoZ : ℝ) / SR ≤ p.X := hXt.1
  have hXhi : p.X ≤ (XHiZ : ℝ) / SR := hXt.2
  have hnegX_iv : (Iv.neg XIv).mem (-p.X) := Iv.mem_neg hXt
  have ha_le_negX : a ≤ -p.X := by
    have h1 : a ≤ ((-XHiZ : ℤ) : ℝ) / SR := div_le_div_of_nonneg_right (by exact_mod_cast ha_le) SR_pos.le
    rw [Int.cast_neg, neg_div] at h1
    linarith [hXhi]
  have hnegX_le_b : -p.X ≤ b := by
    have h1 : ((-XLoZ : ℤ) : ℝ) / SR < b := div_lt_div_of_pos_right (by exact_mod_cast hb_gt) SR_pos
    rw [Int.cast_neg, neg_div] at h1
    linarith [hXlo]
  have hb_le_end : b ≤ -0.283 := by
    have h1 : b ≤ (endUpperZ : ℝ) / SR := div_le_div_of_nonneg_right (by exact_mod_cast hb_end) SR_pos.le
    exact h1.trans (by unfold endUpperZ SR S; norm_num)
  have hnegX_lo_seg : ((sc.m - segWZ : ℤ) : ℝ) / SR ≤ -p.X := by
    have h0 : (getSeg 0).m - segWZ ≤ -XHiZ := by decide
    have h1 : (((getSeg 0).m - segWZ : ℤ) : ℝ) / SR ≤ ((-XHiZ : ℤ) : ℝ) / SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast h0) SR_pos.le
    rw [Int.cast_neg, neg_div] at h1
    have hsc0 : sc = getSeg 0 := by simp [sc, hidx]
    rw [hsc0]; linarith [hXhi]
  have hb_hi_seg : b ≤ ((sc.m + segWZ : ℤ) : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hhi_seg) SR_pos.le
  have hnegX_times : -p.X ∈ times p.X := entry p
  have hb_times : b ∈ times p.X := ⟨hnegX_le_b, hb_le_end⟩
  have hg_times : g ∈ times p.X := DT.Lean23I.first_subset_times p hg
  have ha_x := DT.Lean21A.ideal_seg_x_bounds p.ideal c.idx hci sc hsc
    hnegX_lo_seg (hnegX_le_b.trans hb_hi_seg) le_rfl hnegX_times.2
  have hb_x := DT.Lean21A.ideal_seg_x_bounds p.ideal c.idx hci sc hsc
    (hnegX_lo_seg.trans hnegX_le_b) hb_hi_seg hnegX_le_b hb_times.2
  have hua : ((Iv.neg XIv).sub (Iv.ofIntScaled sc.m)).mem (-p.X - (sc.m : ℝ) / SR) :=
    Iv.mem_sub hnegX_iv (Iv.mem_ofIntScaled sc.m)
  have hub : ((Iv.ofIntScaled c.bZ).sub (Iv.ofIntScaled sc.m)).mem (b - (sc.m : ℝ) / SR) :=
    Iv.mem_sub (Iv.mem_ofIntScaled c.bZ) (Iv.mem_ofIntScaled sc.m)
  have hx_anti := DT.Lean23I.plan_x_antitone_times p
  have hx_lo : ((evalZIv sc.pLo ((Iv.ofIntScaled c.bZ).sub (Iv.ofIntScaled sc.m))).lo : ℝ) / SR ≤ p.s.x g :=
    ((mem_evalZIv sc.pLo _ hub).1.trans hb_x.2.1).trans (hx_anti hg_times hb_times hgb)
  have hx_hi : p.s.x g ≤ ((evalZIv sc.pHi ((Iv.neg XIv).sub (Iv.ofIntScaled sc.m))).hi : ℝ) / SR :=
    (hx_anti hnegX_times hg_times hg.1).trans (ha_x.2.2.trans (mem_evalZIv sc.pHi _ hua).2)
  have hargLo_eq : ((loThetaZ - c.aZ : ℤ) : ℝ) / SR = 0.27 - a := by
    rw [Int.cast_sub, sub_div]; unfold loThetaZ a SR S; ring
  have hargHi_eq : ((hiThetaZ - c.bZ : ℤ) : ℝ) / SR = 0.34 - b := by
    rw [Int.cast_sub, sub_div]; unfold hiThetaZ b SR S; ring
  have hargLo_nn : 0 ≤ 0.27 - a := by
    rw [← hargLo_eq]; exact div_nonneg (by exact_mod_cast hargLo) SR_pos.le
  have hargHi_nn : 0 ≤ 0.34 - b := by
    rw [← hargHi_eq]; exact div_nonneg (by exact_mod_cast hargHi) SR_pos.le
  have hsin_lo_mem := Iv.mem_sinMacPos hargLo_nn (hargLo_eq ▸ Iv.mem_ofIntScaled (loThetaZ - c.aZ))
  have hsin_hi_mem := Iv.mem_sinMacPos hargHi_nn (hargHi_eq ▸ Iv.mem_ofIntScaled (hiThetaZ - c.bZ))
  have hsin_lo : Real.sin (0.27 - a) ≤ p.s.x g :=
    hsin_lo_mem.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hs_lo) SR_pos.le).trans hx_lo)
  have hsin_hi : p.s.x g ≤ Real.sin (0.34 - b) :=
    hx_hi.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hs_hi) SR_pos.le).trans hsin_hi_mem.1)
  have ha_ge : -0.75 ≤ a := by
    have h0 : (-75000000000000000000 : ℤ) ≤ (getSeg 0).m - segWZ := by decide
    have h1 : (((getSeg 0).m - segWZ : ℤ) : ℝ) / SR ≤ a :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by simpa [sc, hidx] using hlo_seg)) SR_pos.le
    have h2 : ((-75000000000000000000 : ℤ) : ℝ) / SR ≤ (((getSeg 0).m - segWZ : ℤ) : ℝ) / SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast h0) SR_pos.le
    exact le_trans (by unfold SR S; norm_num) (h2.trans h1)
  exact theta_bounds_of_sin hg (ha_le_negX.trans hg.1) hgb ha_ge (by linarith) hsin_lo hsin_hi

private lemma theta_of_checkThetaSeg (p : Plan) {c : ThetaSeg}
    (hchk : checkThetaSeg c = true)
    {g : ℝ} (hg : g ∈ Icc (-p.X) p.G)
    (hag : (c.aZ : ℝ) / SR ≤ g) (hgb : g ≤ (c.bZ : ℝ) / SR) :
    (0.27 : ℝ) ≤ g + p.s.angle g ∧ g + p.s.angle g ≤ 0.34 := by
  simp only [checkThetaSeg, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hlt⟩, ha_X⟩, hb_end⟩, hlo_seg⟩, hhi_seg⟩, hargLo⟩, hargHi⟩, hs_lo⟩, hs_hi⟩ := hchk
  set sc := getSeg c.idx
  have hsc : segs[c.idx]? = some sc := getSeg_some hi
  set a : ℝ := (c.aZ : ℝ) / SR
  set b : ℝ := (c.bZ : ℝ) / SR
  have hab : a ≤ b := div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) SR_pos.le
  have ha_lo_seg : ((sc.m - segWZ : ℤ) : ℝ) / SR ≤ a :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlo_seg) SR_pos.le
  have hb_hi_seg : b ≤ ((sc.m + segWZ : ℤ) : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hhi_seg) SR_pos.le
  have hXt := DT.Anchored19.dottie_X_tight p.ideal.sel.a.hx p.ideal.sel.a.eq
  have hXlo : (XLoZ : ℝ) / SR ≤ p.X := hXt.1
  have ha_ge_negX : -p.X ≤ a := by
    have h1 : ((-XLoZ : ℤ) : ℝ) / SR ≤ a := div_le_div_of_nonneg_right (by exact_mod_cast ha_X) SR_pos.le
    rw [Int.cast_neg, neg_div] at h1
    linarith [hXlo]
  have hb_le_end : b ≤ -0.283 := by
    have h1 : b ≤ (endUpperZ : ℝ) / SR := div_le_div_of_nonneg_right (by exact_mod_cast hb_end) SR_pos.le
    exact h1.trans (by unfold endUpperZ SR S; norm_num)
  have ha_times : a ∈ times p.X := ⟨ha_ge_negX, hab.trans hb_le_end⟩
  have hb_times : b ∈ times p.X := ⟨ha_ge_negX.trans hab, hb_le_end⟩
  have hg_times : g ∈ times p.X := DT.Lean23I.first_subset_times p hg
  have ha_x := DT.Lean21A.ideal_seg_x_bounds p.ideal c.idx hi sc hsc
    ha_lo_seg (hab.trans hb_hi_seg) ha_times.1 ha_times.2
  have hb_x := DT.Lean21A.ideal_seg_x_bounds p.ideal c.idx hi sc hsc
    (ha_lo_seg.trans hab) hb_hi_seg hb_times.1 hb_times.2
  have hua : ((Iv.ofIntScaled c.aZ).sub (Iv.ofIntScaled sc.m)).mem (a - (sc.m : ℝ) / SR) :=
    Iv.mem_sub (Iv.mem_ofIntScaled c.aZ) (Iv.mem_ofIntScaled sc.m)
  have hub : ((Iv.ofIntScaled c.bZ).sub (Iv.ofIntScaled sc.m)).mem (b - (sc.m : ℝ) / SR) :=
    Iv.mem_sub (Iv.mem_ofIntScaled c.bZ) (Iv.mem_ofIntScaled sc.m)
  have hx_anti := DT.Lean23I.plan_x_antitone_times p
  have hx_lo : ((evalZIv sc.pLo ((Iv.ofIntScaled c.bZ).sub (Iv.ofIntScaled sc.m))).lo : ℝ) / SR ≤ p.s.x g :=
    ((mem_evalZIv sc.pLo _ hub).1.trans hb_x.2.1).trans (hx_anti hg_times hb_times hgb)
  have hx_hi : p.s.x g ≤ ((evalZIv sc.pHi ((Iv.ofIntScaled c.aZ).sub (Iv.ofIntScaled sc.m))).hi : ℝ) / SR :=
    (hx_anti ha_times hg_times hag).trans (ha_x.2.2.trans (mem_evalZIv sc.pHi _ hua).2)
  have hargLo_eq : ((loThetaZ - c.aZ : ℤ) : ℝ) / SR = 0.27 - a := by
    rw [Int.cast_sub, sub_div]; unfold loThetaZ a SR S; ring
  have hargHi_eq : ((hiThetaZ - c.bZ : ℤ) : ℝ) / SR = 0.34 - b := by
    rw [Int.cast_sub, sub_div]; unfold hiThetaZ b SR S; ring
  have hargLo_nn : 0 ≤ 0.27 - a := by
    rw [← hargLo_eq]; exact div_nonneg (by exact_mod_cast hargLo) SR_pos.le
  have hargHi_nn : 0 ≤ 0.34 - b := by
    rw [← hargHi_eq]; exact div_nonneg (by exact_mod_cast hargHi) SR_pos.le
  have hsin_lo_mem := Iv.mem_sinMacPos hargLo_nn (hargLo_eq ▸ Iv.mem_ofIntScaled (loThetaZ - c.aZ))
  have hsin_hi_mem := Iv.mem_sinMacPos hargHi_nn (hargHi_eq ▸ Iv.mem_ofIntScaled (hiThetaZ - c.bZ))
  have hsin_lo : Real.sin (0.27 - a) ≤ p.s.x g :=
    hsin_lo_mem.2.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hs_lo) SR_pos.le).trans hx_lo)
  have hsin_hi : p.s.x g ≤ Real.sin (0.34 - b) :=
    hx_hi.trans ((div_le_div_of_nonneg_right (by exact_mod_cast hs_hi) SR_pos.le).trans hsin_hi_mem.1)
  have ha_ge : -0.75 ≤ a := by
    have h1 : (-0.75 : ℝ) ≤ -p.X := by linarith [p.pars.hX_bounds.2]
    linarith
  exact theta_bounds_of_sin hg hag hgb ha_ge (by linarith) hsin_lo hsin_hi

/-- **无条件闭合 `hθ`**：对任意 `p : Plan` 与 `r ∈ Icc (-p.X) p.G`，
    `0.27 ≤ r + p.s.angle r ∧ r + p.s.angle r ≤ 0.34`。 -/
theorem main_upper_angle_bounds (p : Plan) :
    ∀ r ∈ Icc (-p.X) p.G, (0.27 : ℝ) ≤ r + p.s.angle r ∧ r + p.s.angle r ≤ 0.34 := by
  intro r hr
  by_cases h0 : r ≤ ((thetaSegs[0]'(by decide)).bZ : ℝ) / SR
  · exact theta_of_checkThetaFirst p check_theta_first hr h0
  · push Not at h0
    have hG_hi : r ≤ ((-28390762400000000000 : ℤ) : ℝ) / SR := by
      have ht := abs_le.mp (DT.Lean20A.ideal_root_tight p.ideal).1
      have hnum : GGR + DT.Lean20A.rGR ≤ ((-28390762400000000000 : ℤ) : ℝ) / SR := by
        unfold GGR DT.Lean20A.rGR GGZ DT.Lean20A.rGZ SR S; norm_num
      linarith [hr.2]
    have hne : thetaSegs ≠ [] := by decide
    have hXt := DT.Anchored19.dottie_X_tight p.ideal.sel.a.hx p.ideal.sel.a.eq
    have hXhi : p.X ≤ (XHiZ : ℝ) / SR := hXt.2
    have hlo_all : ((thetaSegs.head hne).aZ : ℝ) / SR ≤ r := by
      have h1 : (thetaSegs.head hne).aZ = -XHiZ := rfl
      rw [h1, Int.cast_neg, neg_div]; linarith [hXhi, hr.1]
    have hhi_all : r ≤ ((thetaSegs.getLast hne).bZ : ℝ) / SR := by
      have h1 : (thetaSegs.getLast hne).bZ = -28390762400000000000 := rfl
      rw [h1]; exact hG_hi
    -- 直接使用缩放区间上 `r` 所在段
    have hmem_seg : ∃ c ∈ thetaSegs, (c.aZ : ℝ) / SR ≤ r ∧ r ≤ (c.bZ : ℝ) / SR := by
      have hchain_real : ∀ L : List ThetaSeg, (hL : L ≠ []) → checkThetaChain L = true →
          ((L.head hL).aZ : ℝ) / SR ≤ r → r ≤ ((L.getLast hL).bZ : ℝ) / SR →
          ∃ c ∈ L, (c.aZ : ℝ) / SR ≤ r ∧ r ≤ (c.bZ : ℝ) / SR := by
        intro L hL hch hl hh
        induction L with
        | nil => exact (hL rfl).elim
        | cons a rest ih =>
          cases rest with
          | nil => exact ⟨a, by simp, by simpa using hl, by simpa using hh⟩
          | cons b rest' =>
            simp only [checkThetaChain, Bool.and_eq_true, decide_eq_true_eq] at hch
            by_cases hle : r ≤ (a.bZ : ℝ) / SR
            · exact ⟨a, by simp, by simpa using hl, hle⟩
            · push Not at hle
              have hb_le : (b.aZ : ℝ) / SR ≤ r := by
                have heq : (a.bZ : ℝ) / SR = (b.aZ : ℝ) / SR := by rw [hch.1]
                linarith
              have hlast : (b :: rest').getLast (by simp) = (a :: b :: rest').getLast hL := rfl
              obtain ⟨c, hcm, hcl, hcr⟩ := ih (by simp) hch.2 hb_le (hlast ▸ hh)
              exact ⟨c, List.mem_cons_of_mem a hcm, hcl, hcr⟩
      exact hchain_real thetaSegs hne check_theta_chain hlo_all hhi_all
    obtain ⟨c, hcm, hcl, hcr⟩ := hmem_seg
    rcases (by simpa [thetaSegs] using hcm : c = thetaSegs[0]'(by decide) ∨ c ∈ thetaSegs.tail) with rfl | htail
    · exact absurd hcr (not_le_of_gt h0)
    · exact theta_of_checkThetaSeg p (check_theta_tail c htail) hr hcl hcr

/-- **无条件闭合 `hcurv`**：复用 `DT.Lean23I.plan_upper_curvature_lt_two`。 -/
theorem main_upper_curvature_lt_two (p : Plan) :
    ∀ r ∈ Ioo (-p.X) p.G, p.s.curvature 1 r < 2 :=
  fun _ hr => DT.Lean23I.plan_upper_curvature_lt_two p (Ioo_subset_Icc_self hr)

/-- **无条件闭合 `hCT`**：见证点 `(p.s.rail 1 (-0.581), centralZ)` 给出 `Four p.built.K (centralC p.X) p.T`。 -/
theorem centralC_T_four (p : Plan) : Four p.built.K (centralC p.X) p.T := by
  have hp := p.pars
  have hXt := DT.Anchored19.dottie_X_tight p.ideal.sel.a.hx p.ideal.sel.a.eq
  have hC_mem : cBoxZ.mem (centralC p.X) := by
    have h := DT.Lean23M.upperIv_mem (p := p) (i := 0) (z := -p.X) (iv := Iv.neg XIv)
      (by decide) (entry p) (DT.Radial21.window_bounds p) (Iv.mem_neg hXt)
    rw [p.ideal.top] at h
    exact ⟨h.1, h.2.1⟩
  have hT_mem : tBoxZ.mem p.T := by
    obtain ⟨hGt, hGw, hGi⟩ := goodG p
    have h := DT.Lean23M.upperIv_mem (p := p) (i := 15) (z := p.G) (iv := intervalG)
      (by decide) hGt hGw hGi
    exact ⟨h.1, h.2.1⟩
  set gm : ℝ := (midParamZ : ℝ) / SR
  have hgm_first : gm ∈ Icc (-p.X) p.G := by
    have hlo : -p.X ≤ gm := by
      unfold gm midParamZ SR S; linarith [hp.hX_bounds.1]
    have hhi : gm ≤ p.G := by
      unfold gm midParamZ SR S; linarith [hp.hG_icc.1]
    exact ⟨hlo, hhi⟩
  have hgm_times : gm ∈ times p.X := DT.Lean23I.first_subset_times p hgm_first
  have hgm_win : DT.Radial21.Window 5 gm := by
    rw [DT.Radial21.Window, ctr, mid, w_eq, abs_le]
    have hgm_val : gm = -0.581 := by unfold gm midParamZ SR S; norm_num
    have h5 : (readSeg 5).m = -58229500000000000000 := by decide
    rw [h5, hgm_val]
    unfold SR S; norm_num
  have hmid_mem : midBoxZ.mem (p.s.rail 1 gm) := by
    have h := DT.Lean23M.upperIv_mem (p := p) (i := 5) (z := gm) (iv := Iv.ofIntScaled midParamZ)
      (by decide) hgm_times hgm_win (Iv.mem_ofIntScaled midParamZ)
    exact ⟨h.1, h.2.1⟩
  have hz_mem : zBoxZ.mem centralZ := by
    have hz0 : centralZ 0 = 0 := by simp [centralZ, vec2]
    have hz1 : centralZ 1 = -1 := by simp [centralZ, vec2]
    refine ⟨?_, ?_⟩
    · rw [hz0]; simpa [zBoxZ, DT.Lean23N.PBox.point] using Iv.mem_ofIntScaled 0
    · rw [hz1]
      have := Iv.mem_ofIntScaled (-S)
      have heq : ((-S : ℤ) : ℝ) / SR = -1 := by unfold SR S; norm_num
      rwa [heq] at this
  exact DT.Lean23N.checkFourZ_to_four check_CT_four hC_mem hT_mem hmid_mem hz_mem
    (DT.Lean23O.upper_mem_K p hgm_first) (DT.Lean23O.centralZ_mem_K p)

/-! ## 第三部分：两大无条件全域 `Tiles` 主定理 -/

/-- **无条件完整定理 1：`p.central` 对 `p.upper (-p.X)` 全域 `Tiles`。** -/
theorem central_upper_tiles (p : Plan) :
    Tiles p.built p.built.K p.central (p.upper (-p.X)) :=
  DT.Lean23O.central_upper_tiles_of_angle_and_C p
    (main_upper_angle_bounds p)
    (main_upper_curvature_lt_two p)
    (centralC_T_four p)

/-- **无条件完整定理 2：主上轨对自身 `p.upper (-p.X) × p.upper (-p.X)` 全域 `Tiles`。** -/
theorem main_upper_self_tiles (p : Plan) :
    Tiles p.built p.built.K (p.upper (-p.X)) (p.upper (-p.X)) := by
  rintro x ⟨g_p, hp, rfl⟩ y ⟨g_q, hq, rfl⟩
  dsimp only
  by_cases heq : g_p = g_q
  · subst heq
    exact DT.Lean23O.agrees_same_point p rfl rfl
  · refine DT.Lean23O.agrees_of_support_false p (fun s v hsupp => ?_)
    rcases DT.Lean23I.plan_first_upper_pair_dichotomy p hp hq heq hsupp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [p.ideal.top] at hsupp
      exact excludes_four hsupp (centralC_T_four p)
    · rw [p.ideal.top] at hsupp
      exact excludes_four (support_swap hsupp) (centralC_T_four p)

#print axioms main_upper_angle_bounds
#print axioms main_upper_curvature_lt_two
#print axioms centralC_T_four
#print axioms central_upper_tiles
#print axioms main_upper_self_tiles

end

end DT.Lean25A
