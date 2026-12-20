import Lean23I
import Lean23L
import Lean23R
import Lean24H

/-!
# Lean25R：保护射线 `p.rw0` 对 `p.rep 1 '' p.upper p.H` 的 `Tiles` 完整证明

命名空间：`DT.Lean25R`
交付目录：`scratch/Lean25R`
依赖：`import Lean23I`、`import Lean23L`、`import Lean23R`、`import Lean24H`

## 主要结论

对任意 `p : Plan`，在真实挡点集 `p.pool` 下（无任何 `p.Bounds` 或额外假设）完整闭合：

```lean
theorem tiles_rw0_rep1_upper (p : Plan) :
    Tiles p.built p.pool p.rw0 (p.rep 1 '' p.upper p.H)
```

零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23I DT.Lean23L DT.Lean23M DT.Lean23N DT.Lean23R DT.Lean24H
open scoped RealInnerProductSpace

namespace DT.Lean25R

set_option maxRecDepth 8192

/-! ## 第一部分：可计算整数区间工具与证书检查 -/

/-- `ZIv` 辅助：在归一化坐标下检查 `blockDet ν p q z < 0`。 -/
def checkBlockDetNegZ (nu p q z : PBox) : Bool :=
  let dqx := (ZIv.ofIv q.1).sub (ZIv.ofIv p.1)
  let dqy := (ZIv.ofIv q.2).sub (ZIv.ofIv p.2)
  let dzx := (ZIv.ofIv z.1).sub (ZIv.ofIv p.1)
  let dzy := (ZIv.ofIv z.2).sub (ZIv.ofIv p.2)
  let nux := ZIv.ofIv nu.1
  let nuy := ZIv.ofIv nu.2
  let iq := (nux.mul dqx).add (nuy.mul dqy)
  let iz := (nux.mul dzx).add (nuy.mul dzy)
  let lq := dqx.sq.add dqy.sq
  let lz := dzx.sq.add dzy.sq
  ((lz.mul iq).sub (lq.mul iz)).negB

/-- 由 `upperIv` 与 `topH0Iv, topH1Iv, dTptHIv` 计算归一化曲线点盒 `γ(g)`。 -/
def normGammaBox (idx : ℕ) (gIv : Iv) : PBox :=
  let u := upperIv idx gIv
  ((u.1.sub topH0Iv).div dTptHIv, (topH1Iv.sub u.2.1).div dTptHIv)

/-- 由 `upperIv` 在两个端点 `aIv, bIv` 上构造单调矩形包围 `γ(g)`（`a ≤ g ≤ b`）。 -/
def normGammaRangeBox (idx : ℕ) (aIv bIv : Iv) : PBox :=
  let ga := normGammaBox idx aIv
  let gb := normGammaBox idx bIv
  (⟨ga.1.lo, gb.1.hi⟩, ⟨ga.2.lo, gb.2.hi⟩)

/-- `c = sqrt(1 - x²)` 的 `Iv` 上下界检查器。 -/
def checkSqrtCBounds (xIv : Iv) (cLoZ cHiZ : ℤ) : Bool :=
  let oneMinusSq := oneIv.sub xIv.sq
  decide (0 ≤ cLoZ) && decide (cLoZ ≤ cHiZ) &&
  decide (cLoZ * cLoZ ≤ oneMinusSq.lo * S) &&
  decide (oneMinusSq.hi * S ≤ cHiZ * cHiZ)

/-- 计算 `ν(g) = (cos g * c - sin g * x, -(sin g * c + cos g * x))` 的 `PBox`。 -/
def nuAtBox (gZ : ℤ) (xIv cIv : Iv) : PBox :=
  let gIv := Iv.ofIntScaled gZ
  let cg := Iv.cosMac gIv
  let sg := Iv.sinMacNeg gIv
  ((cg.mul cIv).sub (sg.mul xIv), ((sg.mul cIv).add (cg.mul xIv)).neg)

/-- 单个 `odeR > -c` 验证段。 -/
structure OdeLowerSeg where
  idx : ℕ
  aZ : ℤ
  bZ : ℤ
  cLoZ : ℤ

/-- 内核检查 `odeNum U g x + cLo * odeDen U g x < 0`。 -/
def checkOdeLowerSeg (s : OdeLowerSeg) : Bool :=
  let sc := readSeg s.idx
  let ua := (Iv.ofIntScaled s.aZ).sub (Iv.ofIntScaled sc.m)
  let ub := (Iv.ofIntScaled s.bZ).sub (Iv.ofIntScaled sc.m)
  let xIv := (⟨(evalZIv sc.pLo ub).lo, (evalZIv sc.pHi ua).hi⟩ : Iv)
  let gA := Iv.ofIntScaled s.aZ
  let gB := Iv.ofIntScaled s.bZ
  let cosG := (⟨(Iv.cosMac gA).lo, (Iv.cosMac gB).hi⟩ : Iv)
  let sinG := (⟨(Iv.sinMacNeg gA).lo, (Iv.sinMacNeg gB).hi⟩ : Iv)
  let uIv := (⟨159340000000000000000, 159360000000000000000⟩ : Iv)
  let cIv := Iv.ofIntScaled s.cLoZ
  let oneMinusX2 := oneIv.sub xIv.sq
  let numIv := oneMinusX2.mul (oneIv.sub (uIv.mul ((xIv.mul cosG).add sinG)))
  let denIv := (oneIv.add (xIv.sq.add xIv.sq)).sub
    (uIv.mul (((xIv.mul cosG).add ((xIv.mul cosG).add (xIv.mul cosG))).add (oneMinusX2.mul sinG)))
  let fIv := numIv.add (cIv.mul denIv)
  decide (s.idx < 16) &&
  decide (s.aZ < s.bZ) &&
  decide (-39900000000000000000 ≤ s.aZ) &&
  decide (s.bZ ≤ -28390000000000000000) &&
  decide (sc.m - segWZ ≤ s.aZ) &&
  decide (s.bZ ≤ sc.m + segWZ) &&
  decide (0 ≤ s.cLoZ) &&
  decide (s.cLoZ * s.cLoZ ≤ oneMinusX2.lo * S) &&
  decide (denIv.hi < 0) &&
  decide (fIv.hi < 0)

def odeLowerSegs : List OdeLowerSeg := [
  ⟨11, -39900000000000000000, -39698000000000000000, 77000000000000000000⟩,
  ⟨12, -39698000000000000000, -38272000000000000000, 77300000000000000000⟩,
  ⟨12, -38272000000000000000, -36847000000000000000, 78000000000000000000⟩,
  ⟨13, -36847000000000000000, -35421500000000000000, 78800000000000000000⟩,
  ⟨13, -35421500000000000000, -33996000000000000000, 79500000000000000000⟩,
  ⟨14, -33996000000000000000, -32570500000000000000, 80200000000000000000⟩,
  ⟨14, -32570500000000000000, -31145000000000000000, 80900000000000000000⟩,
  ⟨15, -31145000000000000000, -28390000000000000000, 81500000000000000000⟩
]

lemma check_odeLower_all : odeLowerSegs.all checkOdeLowerSeg = true := by decide

/-- `g_mid = -0.354215` 与 `g_split = -0.35675` 处归一化包围盒。 -/
def gMidZ : ℤ := -35421500000000000000
def zMidNBox : PBox := normGammaBox 13 (Iv.ofIntScaled gMidZ)

def gSplitZ : ℤ := -35675000000000000000
def sSplitNBox : SBox :=
  let u := upperIv 13 (Iv.ofIntScaled gSplitZ)
  let topHL := lHTightIv.add rhoHTightIv
  ((u.1.sub topH0Iv).div dTptHIv,
   (topH1Iv.sub u.2.1).div dTptHIv,
   (u.2.2.sub topHL).div dTptHIv)

def q0NBox : SBox := rw0Box 0
def q0PBox : PBox := (q0NBox.1, q0NBox.2.1)
def ex4PBox : PBox := ((extraBox 4).1, (extraBox 4).2.1)
def YnPBox : PBox := (YnBoxLit.1, YnBoxLit.2.1)
def dW0PBox : PBox := (cosW0Iv, sinW0Iv)

lemma check_four_Y_W : checkFourZ YnPBox zeroBox.xy q0PBox zMidNBox = true := by decide
lemma check_four_Y_q0 : checkFourZ YnPBox q0PBox ex4PBox zMidNBox = true := by decide
lemma check_dist_split_q0 : checkDistZ sSplitNBox q0NBox = true := by decide

/-- `l ≥ 1` 时 `Four(Y, t*d, 1.18*t*d, z_mid)` 的整数符号检查（`0 < t ≤ 0.3232`）。 -/
def checkYCrossDPos : Bool :=
  (((ZIv.ofIv dW0PBox.1).mul (ZIv.ofIv YnPBox.2)).sub
   ((ZIv.ofIv dW0PBox.2).mul (ZIv.ofIv YnPBox.1))).pos

def checkYTurnZMid : Bool :=
  let tMax : Iv := ⟨0, 32320000000000000000⟩
  let t0 := turnZ YnPBox zeroBox.xy zMidNBox
  let dzx := (ZIv.ofIv zMidNBox.1).sub (ZIv.ofIv YnPBox.1)
  let dzy := (ZIv.ofIv zMidNBox.2).sub (ZIv.ofIv YnPBox.2)
  let t1 := ((ZIv.ofIv dW0PBox.1).mul dzy).sub ((ZIv.ofIv dW0PBox.2).mul dzx)
  t0.negB && (t0.add ((ZIv.ofIv tMax).mul t1)).negB

def checkYIncIv : Bool :=
  let yxI := YnPBox.1; let yyI := YnPBox.2
  let zxI := zMidNBox.1; let zyI := zMidNBox.2
  let dxI := dW0PBox.1; let dyI := dW0PBox.2
  let tMax : Iv := ⟨0, 32320000000000000000⟩
  let lam : Iv := ⟨118000000000000000000, 118000000000000000000⟩
  let dyxI := yxI.sub zxI; let dyyI := yyI.sub zyI
  let tqpI := (dxI.mul yyI).sub (dyI.mul yxI)
  let tzm0I := (yyI.mul zxI).sub (yxI.mul zyI)
  let tzm1I := (dxI.mul (zyI.sub yyI)).sub (dyI.mul (zxI.sub yxI))
  let cpm0I := (dyxI.mul zxI.neg).add (dyyI.mul zyI.neg)
  let cpm1I := (dyxI.mul dxI).add (dyyI.mul dyI)
  let ydI := (dxI.mul yxI).add (dyI.mul yyI)
  let valIv := (tqpI.mul (cpm0I.add (tMax.mul cpm1I))).sub
               ((tzm0I.add (tMax.mul tzm1I)).mul (ydI.neg.add (lam.mul tMax)))
  decide (valIv.hi < 0)

def checkYTurnZMidIv : Bool :=
  let tMax : Iv := ⟨0, 32320000000000000000⟩
  let t0I := (YnPBox.2.mul zMidNBox.1).sub (YnPBox.1.mul zMidNBox.2)
  let t1I := (dW0PBox.1.mul (zMidNBox.2.sub YnPBox.2)).sub (dW0PBox.2.mul (zMidNBox.1.sub YnPBox.1))
  let uI := t0I.add (tMax.mul t1I)
  decide (t0I.hi < 0) && decide (uI.hi < 0)

def checkYCrossDIv : Bool :=
  decide (0 < ((dW0PBox.1.mul YnPBox.2).sub (dW0PBox.2.mul YnPBox.1)).lo)

lemma check_Y_cross_d_pos : checkYCrossDIv = true := by decide
lemma check_Y_turn_zMid : checkYTurnZMidIv = true := by decide
lemma check_Y_inc_iv : checkYIncIv = true := by decide

/-- `i = 0` 在 `[-0.35675, -0.28390]` 上的 9 段 `extra 4` 阻挡证书。 -/
structure Ex4CertSeg where
  idx : ℕ
  aZ : ℤ
  bZ : ℤ
  caLoZ : ℤ
  caHiZ : ℤ
  cbLoZ : ℤ
  cbHiZ : ℤ

def checkEx4CertSeg (s : Ex4CertSeg) : Bool :=
  let sc := readSeg s.idx
  let ua := (Iv.ofIntScaled s.aZ).sub (Iv.ofIntScaled sc.m)
  let ub := (Iv.ofIntScaled s.bZ).sub (Iv.ofIntScaled sc.m)
  let xa := (⟨(evalZIv sc.pLo ua).lo, (evalZIv sc.pHi ua).hi⟩ : Iv)
  let xb := (⟨(evalZIv sc.pLo ub).lo, (evalZIv sc.pHi ub).hi⟩ : Iv)
  let cA : Iv := ⟨s.caLoZ, s.caHiZ⟩
  let cB : Iv := ⟨s.cbLoZ, s.cbHiZ⟩
  let nuA := nuAtBox s.aZ xa cA
  let nuB := nuAtBox s.bZ xb cB
  let nuRng : PBox := (⟨nuB.1.lo, nuA.1.hi⟩, ⟨nuB.2.lo, nuA.2.hi⟩)
  let gam := normGammaRangeBox s.idx (Iv.ofIntScaled s.aZ) (Iv.ofIntScaled s.bZ)
  decide (s.idx < 16) &&
  decide (s.aZ < s.bZ) &&
  decide (-39900000000000000000 ≤ s.aZ) &&
  decide (s.bZ ≤ -28390000000000000000) &&
  decide (sc.m - segWZ ≤ s.aZ) &&
  decide (s.bZ ≤ sc.m + segWZ) &&
  checkSqrtCBounds xa s.caLoZ s.caHiZ &&
  checkSqrtCBounds xb s.cbLoZ s.cbHiZ &&
  checkBlockDetNegZ nuRng gam q0PBox ex4PBox

def ex4CertSegs : List Ex4CertSeg := [
  ⟨13, -35675000000000000000, -35620000000000000000, 79418360457117515776, 79420360457117499392, 79445586382823030784, 79447586382823014400⟩,
  ⟨13, -35620000000000000000, -35550000000000000000, 79445586382823030784, 79447586382823014400, 79480192612871438336, 79482192612871421952⟩,
  ⟨13, -35550000000000000000, -35421500000000000000, 79480192612871438336, 79482192612871421952, 79543589031227998208, 79545589031227981824⟩,
  ⟨13, -35421500000000000000, -35200000000000000000, 79543589031227998208, 79545589031227981824, 79652471827214286848, 79654471827214286848⟩,
  ⟨13, -35200000000000000000, -34800000000000000000, 79652471827214286848, 79654471827214286848, 79847838930562875392, 79849838930562859008⟩,
  ⟨13, -34800000000000000000, -33996000000000000000, 79847838930562875392, 79849838930562859008, 80235677985318797312, 80237677985318797312⟩,
  ⟨14, -33996000000000000000, -32600000000000000000, 80235677985318797312, 80237677985318797312, 80894049606799671296, 80896049606799654912⟩,
  ⟨14, -32600000000000000000, -31145000000000000000, 80894049606799671296, 80896049606799654912, 81560554584019566592, 81562554584019566592⟩,
  ⟨15, -31145000000000000000, -28390000000000000000, 81560554584019566592, 81562554584019566592, 82769994509440253952, 82771994509440253952⟩
]

lemma check_ex4_all : ex4CertSegs.all checkEx4CertSeg = true := by decide

/-- 端点 `p.H`、`p.G` 的 `x` 检查。 -/
def xHIv : Iv :=
  let sc := readSeg 11
  let ua := (Iv.ofIntScaled (-39900000000000000000)).sub (Iv.ofIntScaled sc.m)
  let ub := (Iv.ofIntScaled (-39897000000000000000)).sub (Iv.ofIntScaled sc.m)
  ⟨(evalZIv sc.pLo ub).lo, (evalZIv sc.pHi ua).hi⟩

def xGIv : Iv :=
  let sc := readSeg 15
  let ua := (Iv.ofIntScaled (-28392000000000000000)).sub (Iv.ofIntScaled sc.m)
  let ub := (Iv.ofIntScaled (-28390000000000000000)).sub (Iv.ofIntScaled sc.m)
  ⟨(evalZIv sc.pLo ub).lo, (evalZIv sc.pHi ua).hi⟩

lemma check_xH_lo : (63400000000000000000 : ℤ) ≤ xHIv.lo := by decide
lemma check_xG_hi : xGIv.hi ≤ (56200000000000000000 : ℤ) := by decide
lemma check_H_range : (-39900000000000000000 : ℤ) ≤ intervalH.lo ∧ intervalH.hi ≤ (-39897000000000000000 : ℤ) := by decide
lemma check_G_range : (-28392000000000000000 : ℤ) ≤ intervalG.lo ∧ intervalG.hi ≤ (-28390000000000000000 : ℤ) := by decide

noncomputable section

open scoped Classical
open DT.Lean23K

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hmono : MonotoneOn (fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop) (by fun_prop) ?_
    intro t ht
    have ht0 : 0 ≤ t := mem_Ici.mp (interior_subset ht)
    have hd : HasDerivAt (fun u => 1 - u ^ 2 / 2 + u ^ 4 / 24 - cos u)
        (-t + t ^ 3 / 6 + sin t) t := by
      have h1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24) (-t + t ^ 3 / 6) t := by
        have a := ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_pow 2 t).div_const 2))).add
          ((hasDerivAt_pow 4 t).div_const 24)
        exact a.congr_deriv (by ring)
      exact (h1.sub (hasDerivAt_cos t)).congr_deriv (by ring)
    rw [hd.deriv]
    -- sin t ≥ t - t³/6 for t ≥ 0
    have hs : t - t ^ 3 / 6 ≤ sin t := by
      have hm : MonotoneOn (fun u => sin u - (u - u ^ 3 / 6)) (Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (by fun_prop) (by fun_prop) ?_
        intro u hu
        have hu0 : 0 ≤ u := mem_Ici.mp (interior_subset hu)
        have hdu : HasDerivAt (fun r => sin r - (r - r ^ 3 / 6)) (cos u - (1 - u ^ 2 / 2)) u := by
          have a := (hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)
          exact ((hasDerivAt_sin u).sub a).congr_deriv (by ring)
        rw [hdu.deriv]
        linarith [one_sub_sq_div_two_le_cos u]
      have := hm (show (0 : ℝ) ∈ Ici 0 by simp) ht0 ht0
      simp at this; linarith
    linarith
  have := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp at this; linarith

private lemma sin_ge_sub_cube {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ sin x := by
  have hm : MonotoneOn (fun u => sin u - (u - u ^ 3 / 6)) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro u _
    have hdu : HasDerivAt (fun r => sin r - (r - r ^ 3 / 6)) (cos u - (1 - u ^ 2 / 2)) u := by
      have a := (hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)
      exact ((hasDerivAt_sin u).sub a).congr_deriv (by ring)
    rw [hdu.deriv]; linarith [one_sub_sq_div_two_le_cos u]
  have := hm (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp at this; linarith

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hm : MonotoneOn (fun u => u - u ^ 3 / 6 + u ^ 5 / 120 - sin u) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
    intro u hu
    have hu0 : 0 ≤ u := mem_Ici.mp (interior_subset hu)
    have hdu : HasDerivAt (fun r => r - r ^ 3 / 6 + r ^ 5 / 120 - sin r)
        (1 - u ^ 2 / 2 + u ^ 4 / 24 - cos u) u := by
      have a := ((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
        ((hasDerivAt_pow 5 u).div_const 120)
      exact (a.sub (hasDerivAt_sin u)).congr_deriv (by ring)
    rw [hdu.deriv]; linarith [cos_le_taylor4 hu0]
  have := hm (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp at this; linarith

private lemma inc_by_dot_local (x y z w : P) :
    inc x y z w = turn x y z * ((x 0 - w 0) * (y 0 - w 0) + (x 1 - w 1) * (y 1 - w 1)) -
      turn x y w * ((x 0 - z 0) * (y 0 - z 0) + (x 1 - z 1) * (y 1 - z 1)) := by
  rw [inc_eq_incRel]; unfold incRel turn; ring

/-! ## 第二部分：基础辅助、`coeffW0` 界与 `pool` 隶属 -/

private lemma norm_sq_eq (v : P) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [norm2]; ring

private lemma dist_sq_eq (u v : P) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]; simp only [PiLp.sub_apply]

private lemma conjY_smul (a : ℝ) (u : P) : conjY (a • u) = a • conjY u := by
  apply PiLp.ext; intro i; fin_cases i
  · simp [conjY_apply_zero]
  · simp [conjY_apply_one]

private lemma conjY_sub (u v : P) : conjY (u - v) = conjY u - conjY v := by
  apply PiLp.ext; intro i; fin_cases i
  · simp [conjY_apply_zero]
  · simp [conjY_apply_one]; ring

private lemma hasDerivAt_conjY {f : ℝ → P} {f' : P} {g : ℝ} (h : HasDerivAt f f' g) :
    HasDerivAt (fun t => conjY (f t)) (conjY f') g := by
  have h1 : HasDerivAt (fun t => f t 1) (f' 1) g :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt g h
  have hfn : (fun t => conjY (f t)) = (fun t => f t - (2 * f t 1) • vec2 0 1) := by
    funext t; apply PiLp.ext; intro i; fin_cases i
    · simp [conjY_apply_zero, vec2]
    · simp [conjY_apply_one, vec2]; ring
  have hd : HasDerivAt (fun t => f t - (2 * f t 1) • vec2 0 1)
      (f' - (2 * f' 1) • vec2 0 1) g :=
    h.sub ((h1.const_mul 2).smul_const (vec2 0 1))
  have hval : f' - (2 * f' 1) • vec2 0 1 = conjY f' := by
    apply PiLp.ext; intro i; fin_cases i
    · simp [conjY_apply_zero, vec2]
    · simp [conjY_apply_one, vec2]; ring
  rw [hfn, ← hval]; exact hd

private lemma oneIv_mem : oneIv.mem (1 : ℝ) := by
  simp only [Iv.mem, oneIv, Iv.ofIntScaled]
  change SR / SR ≤ 1 ∧ 1 ≤ SR / SR
  rw [div_self SR_ne]; exact ⟨le_rfl, le_rfl⟩

private lemma readSeg_some {i : ℕ} (hi : i < 16) : segs[i]? = some (readSeg i) := by
  have hlt : i < segs.length := by rw [DT.Lean21A.segs_length_eq]; exact hi
  have h := List.getElem?_eq_getElem hlt
  simp [readSeg, h]

private lemma window_of_seg_bounds {idx : ℕ} {z : ℝ}
    (_hi : idx < 16)
    (hl : (((readSeg idx).m - segWZ : ℤ) : ℝ) / SR ≤ z)
    (hr : z ≤ (((readSeg idx).m + segWZ : ℤ) : ℝ) / SR) :
    DT.Radial21.Window idx z := by
  rw [DT.Radial21.Window, ctr, mid, w_eq, abs_le]
  have h1 : ((readSeg idx).m : ℝ) / SR - (segWZ : ℝ) / SR ≤ z := by
    push_cast [sub_div] at hl; exact hl
  have h2 : z ≤ ((readSeg idx).m : ℝ) / SR + (segWZ : ℝ) / SR := by
    push_cast [add_div] at hr; exact hr
  have hw : (segWZ : ℝ) / SR = 0.014255 := by norm_num [segWZ, SR, S]
  rw [hw] at h1 h2
  constructor <;> linarith

lemma rw0_guard_mem_unit (p : Plan) (l : ℕ) :
    Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l ∈ p.unit :=
  Or.inr (Or.inl (Or.inl (Or.inl (mem_insert_of_mem _ ⟨l, rfl⟩))))

lemma rw0_guard_fst_mem_pool (p : Plan) (l : ℕ) :
    (Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 ∈ p.pool :=
  mem_pool_of_mem_unit p (rw0_guard_mem_unit p l)

lemma rep1_upper_mem_unit (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    p.rep 1 (p.s.rail 1 g, p.u g) ∈ p.unit :=
  Or.inl (Or.inr ⟨(p.s.rail 1 g, p.u g), Or.inl ⟨g, hg, rfl⟩, rfl⟩)

lemma rep1_upper_fst_mem_pool (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    (p.rep 1 (p.s.rail 1 g, p.u g)).1 ∈ p.pool :=
  mem_pool_of_mem_unit p (rep1_upper_mem_unit p hg)

lemma coeffW0_0_eq : coeffW0 0 = (-0.19917340968779884 : ℝ) := by
  unfold coeffW0; simp [List.getD]

lemma coeffW0_ge1_bounds {l : ℕ} (hl : 1 ≤ l) :
    (-0.056 : ℝ) ≤ coeffW0 l ∧ coeffW0 l ≤ (0.048 : ℝ) := by
  set k := min l 45 with hk
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 45 := by omega
  interval_cases k <;> (unfold coeffW0; rw [← hk]; norm_num [List.getD])

lemma coeffW0_all_abs_le (l : ℕ) : |coeffW0 l| ≤ (0.20 : ℝ) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · rw [coeffW0_0_eq]; norm_num
  · obtain ⟨h1, h2⟩ := coeffW0_ge1_bounds hl
    rw [abs_le]; constructor <;> linarith

/-! ## 第三部分：`rep 1 '' upper H` 的归一化参数化与导数 -/

def gam (p : Plan) (g : ℝ) : P :=
  (p.k / p.m) • conjY (p.s.rail 1 g - p.s.rail 1 p.H)

def sLen (p : Plan) (g : ℝ) : ℝ :=
  (p.k / p.m) * (p.u g - p.u p.H)

def spd (p : Plan) (g : ℝ) : ℝ :=
  (p.k / p.m) * p.s.speed 1 g

def tauR (p : Plan) (g : ℝ) : P := conjY (p.s.tangent 1 g)
def nuR (p : Plan) (g : ℝ) : P := conjY (p.s.normal 1 g)
def dW0 : P := unitVec (-0.054)
def normP (p : Plan) (z : P) : P := (p.m)⁻¹ • (z - p.W)

lemma km_pos (p : Plan) : 0 < p.k / p.m :=
  div_pos p.ideal.k.1 (plan_m_pos p)

lemma km_eq_inv_dTptH (p : Plan) : p.k / p.m = (dist p.T (p.s.rail 1 p.H))⁻¹ := by
  have hm : p.m = p.k * dist p.T (p.s.rail 1 p.H) :=
    (DT.Lean20D.ideal_glue_and_width_eq p.ideal).2.2.2
  have hk : p.k ≠ 0 := p.ideal.k.1.ne'
  rw [hm]; field_simp [hk]

lemma rep1_pt_sub_W (p : Plan) (z : P) :
    p.pt 1 z - p.W = p.k • conjY (z - p.s.rail 1 p.H) := by
  have hW : simIter p.E p.k 1 (p.s.rail 1 p.H) = p.W :=
    (DT.Lean20D.ideal_glue_and_width_eq p.ideal).2.1
  change simIter p.E p.k 1 z - p.W = _
  rw [← hW]
  unfold simIter simStep
  simp only [Function.iterate_one]
  rw [show p.E + p.k • conjY (z - p.E) - (p.E + p.k • conjY (p.s.rail 1 p.H - p.E)) =
        p.k • (conjY (z - p.E) - conjY (p.s.rail 1 p.H - p.E)) by module]
  rw [← conjY_sub, show (z - p.E) - (p.s.rail 1 p.H - p.E) = z - p.s.rail 1 p.H by module]

lemma normP_rep1_rail1 (p : Plan) (g : ℝ) :
    normP p (p.pt 1 (p.s.rail 1 g)) = gam p g := by
  unfold normP gam
  rw [rep1_pt_sub_W, smul_smul, show (p.m)⁻¹ * p.k = p.k / p.m by ring]

lemma normP_guardW0 (p : Plan) (l : ℕ) :
    normP p (Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 =
      (0.381308 * ((1.18 : ℝ) ^ l)⁻¹) • dW0 := by
  have hm : p.m ≠ 0 := (plan_m_pos p).ne'
  unfold normP Layer20.guard guardRayPt Plan.exitSite dW0
  simp only [add_sub_cancel_left, smul_smul]
  congr 1; field_simp [hm]

lemma normP_extra (p : Plan) (i : Fin 6) :
    normP p (p.extra i).1 = extraZ i := by
  have hm : p.m ≠ 0 := (plan_m_pos p).ne'
  unfold normP Plan.extra
  simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hm, one_smul]

lemma normH_rep1_u (p : Plan) (g : ℝ) :
    (labelIter p.L p.k 1 (p.u g) - p.hw) / p.m = sLen p g := by
  have heq : p.rep 1 (p.s.rail 1 p.H, p.u p.H) = p.exitSite :=
    rep_one_upperH_eq_exitSite p
  have hhw : labelIter p.L p.k 1 (p.u p.H) = p.hw := congrArg Prod.snd heq
  unfold sLen
  rw [← hhw, labelIter_one_eq, labelIter_one_eq]
  ring

lemma rep1_upper_eq_normSite (p : Plan) (g : ℝ) :
    p.rep 1 (p.s.rail 1 g, p.u g) = normSite p (gam p g) (sLen p g) := by
  rw [site_eq_normSite p (p.rep 1 (p.s.rail 1 g, p.u g))]
  congr 1
  · exact normP_rep1_rail1 p g
  · exact normH_rep1_u p g

lemma guardW0_eq_normSite (p : Plan) (l : ℕ) :
    Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l =
      normSite p ((0.381308 * ((1.18 : ℝ) ^ l)⁻¹) • dW0)
        (0.381308 * ((1.18 : ℝ) ^ l)⁻¹ * coeffW0 l) := by
  have h := normSite_guard_eq p 0 0 (-0.054) 0.381308 coeffW0 l
  have hz : normSite p 0 0 = p.exitSite := by
    unfold normSite Plan.exitSite; simp
  rw [hz, zero_add, zero_add] at h
  exact h

lemma gam_H (p : Plan) : gam p p.H = 0 := by
  unfold gam; rw [sub_self]
  apply PiLp.ext; intro i; fin_cases i <;> simp [conjY]

lemma sLen_H (p : Plan) : sLen p p.H = 0 := by
  unfold sLen; ring

lemma short_subset_strip (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    g ∈ Ioo p.s.lo p.s.hi :=
  valid (first_subset_times p (short_subset_first p hg))

lemma range_subset_times (p : Plan) {g : ℝ} (hg : g ∈ Icc (-0.39900 : ℝ) (-0.28390)) :
    g ∈ times p.X := by
  have hXt := (DT.Anchored19.dottie_X_tight p.ideal.sel.a.hx p.ideal.sel.a.eq).1
  have hXlo : (0.739 : ℝ) ≤ p.X :=
    (by norm_num [XLoZ, SR, S] : (0.739 : ℝ) ≤ (XLoZ : ℝ) / SR).trans hXt
  exact ⟨by linarith [hg.1], by linarith [hg.2]⟩

lemma spd_pos (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) : 0 < spd p g :=
  mul_pos (km_pos p) (p.s.speed_pos (by norm_num) (Ioo_subset_Icc_self (short_subset_strip p hg)))

lemma hasDerivAt_gam (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    HasDerivAt (gam p) (spd p g • tauR p g) g := by
  have h1 := (upper_unit_speed_and_label p (short_subset_strip p hg)).1
  have h2 := hasDerivAt_conjY (h1.sub_const (p.s.rail 1 p.H))
  exact (h2.const_smul (p.k / p.m)).congr_deriv (by unfold spd tauR; rw [conjY_smul, smul_smul])

lemma hasDerivAt_sLen (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    HasDerivAt (sLen p) (spd p g) g := by
  have h1 := (upper_unit_speed_and_label p (short_subset_strip p hg)).2
  exact ((h1.sub_const (p.u p.H)).const_mul (p.k / p.m)).congr_deriv (by unfold spd; ring)

lemma sLen_strictMono (p : Plan) : StrictMonoOn (sLen p) (Icc p.H p.G) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun g hg => (hasDerivAt_sLen p hg).continuousAt.continuousWithinAt) ?_
  intro g hg
  have hg' := interior_subset hg
  rw [(hasDerivAt_sLen p hg').deriv]
  exact spd_pos p hg'

lemma sLen_nonneg (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) : 0 ≤ sLen p g := by
  rw [← sLen_H p]
  exact (sLen_strictMono p).monotoneOn ⟨le_rfl, p.pars.hHG⟩ hg hg.1

lemma nuR_coords (p : Plan) (g : ℝ) :
    nuR p g 0 = cos (p.s.normalAngle 1 g) ∧ nuR p g 1 = -sin (p.s.normalAngle 1 g) := by
  unfold nuR StripData.normal
  rw [conjY_apply_zero, conjY_apply_one, eVec_zero, eVec_one]
  exact ⟨rfl, rfl⟩

lemma tauR_coords (p : Plan) (g : ℝ) :
    tauR p g 0 = sin (p.s.normalAngle 1 g) ∧ tauR p g 1 = cos (p.s.normalAngle 1 g) := by
  have ht : p.s.tangent 1 g = -rot90 (p.s.normal 1 g) := by
    unfold StripData.tangent railTangent StripData.normal StripData.normalAngle StripData.angle
    simp [rot90]
  unfold tauR
  rw [ht, conjY_apply_zero, conjY_apply_one]
  simp only [PiLp.neg_apply, rot90_zero, rot90_one, StripData.normal, eVec_zero, eVec_one]
  exact ⟨by ring, by ring⟩

lemma nuR_coords_explicit (p : Plan) {g : ℝ} (hg : g ∈ times p.X) :
    nuR p g 0 = cos g * p.s.c g - sin g * p.s.x g ∧
    nuR p g 1 = -(sin g * p.s.c g + cos g * p.s.x g) := by
  have hm := Ioo_subset_Icc_self (valid hg)
  obtain ⟨h0, h1⟩ := nuR_coords p g
  rw [h0, h1]
  unfold StripData.normalAngle
  rw [one_mul, cos_add, sin_add, p.s.cos_angle hm, p.s.sin_angle hm]
  exact ⟨rfl, rfl⟩

lemma norm_nuR (p : Plan) (g : ℝ) : ‖nuR p g‖ = 1 := by
  obtain ⟨h0, h1⟩ := nuR_coords p g
  have hsq : ‖nuR p g‖ ^ 2 = 1 := by
    rw [norm_sq_eq, h0, h1]; nlinarith [cos_sq_add_sin_sq (p.s.normalAngle 1 g)]
  nlinarith [norm_nonneg (nuR p g)]

lemma norm_tauR (p : Plan) (g : ℝ) : ‖tauR p g‖ = 1 := by
  obtain ⟨h0, h1⟩ := tauR_coords p g
  have hsq : ‖tauR p g‖ ^ 2 = 1 := by
    rw [norm_sq_eq, h0, h1]; nlinarith [cos_sq_add_sin_sq (p.s.normalAngle 1 g)]
  nlinarith [norm_nonneg (tauR p g)]

lemma inner_nuR_tauR (p : Plan) (g₁ g₂ : ℝ) :
    ⟪nuR p g₁, tauR p g₂⟫ = sin (p.s.normalAngle 1 g₂ - p.s.normalAngle 1 g₁) := by
  obtain ⟨n0, n1⟩ := nuR_coords p g₁
  obtain ⟨t0, t1⟩ := tauR_coords p g₂
  rw [dot2, n0, n1, t0, t1, sin_sub]; ring

lemma inner_tauR_tauR (p : Plan) (g₁ g₂ : ℝ) :
    ⟪tauR p g₁, tauR p g₂⟫ = cos (p.s.normalAngle 1 g₁ - p.s.normalAngle 1 g₂) := by
  obtain ⟨a0, a1⟩ := tauR_coords p g₁
  obtain ⟨b0, b1⟩ := tauR_coords p g₂
  rw [dot2, a0, a1, b0, b1, cos_sub]; ring

lemma inner_nuR_dW0 (p : Plan) (g : ℝ) :
    ⟪nuR p g, dW0⟫ = cos (p.s.normalAngle 1 g - 0.054) := by
  obtain ⟨n0, n1⟩ := nuR_coords p g
  rw [dot2, n0, n1]
  change cos (p.s.normalAngle 1 g) * cos (-0.054) + (-sin (p.s.normalAngle 1 g)) * sin (-0.054) = _
  rw [cos_neg, sin_neg, cos_sub]; ring

lemma inner_tauR_dW0 (p : Plan) (g : ℝ) :
    ⟪tauR p g, dW0⟫ = sin (p.s.normalAngle 1 g - 0.054) := by
  obtain ⟨t0, t1⟩ := tauR_coords p g
  rw [dot2, t0, t1]
  change sin (p.s.normalAngle 1 g) * cos (-0.054) + cos (p.s.normalAngle 1 g) * sin (-0.054) = _
  rw [cos_neg, sin_neg, sin_sub]; ring

private lemma inner_gam_diff_bounds (p : Plan) (u : P) {g₁ g₂ lo hi : ℝ}
    (h₁ : g₁ ∈ Icc p.H p.G) (h₂ : g₂ ∈ Icc p.H p.G) (hle : g₁ ≤ g₂)
    (hlo : ∀ g ∈ Icc g₁ g₂, lo ≤ ⟪u, tauR p g⟫)
    (hhi : ∀ g ∈ Icc g₁ g₂, ⟪u, tauR p g⟫ ≤ hi) :
    lo * (sLen p g₂ - sLen p g₁) ≤ ⟪u, gam p g₂ - gam p g₁⟫ ∧
    ⟪u, gam p g₂ - gam p g₁⟫ ≤ hi * (sLen p g₂ - sLen p g₁) := by
  have hsub : Icc g₁ g₂ ⊆ Icc p.H p.G := Icc_subset_Icc h₁.1 h₂.2
  have hd_gam : ∀ g ∈ Icc g₁ g₂, HasDerivAt (fun t => ⟪u, gam p t⟫) (spd p g * ⟪u, tauR p g⟫) g := by
    intro g hg
    have := (hasDerivAt_const g u).inner ℝ (hasDerivAt_gam p (hsub hg))
    exact this.congr_deriv (by rw [inner_zero_left, add_zero, real_inner_smul_right])
  have hmono_lo : MonotoneOn (fun t => ⟪u, gam p t⟫ - lo * sLen p t) (Icc g₁ g₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun g hg => ((hd_gam g hg).sub ((hasDerivAt_sLen p (hsub hg)).const_mul lo)).continuousAt.continuousWithinAt)
      (fun g hg => ((hd_gam g (interior_subset hg)).sub ((hasDerivAt_sLen p (hsub (interior_subset hg))).const_mul lo)).differentiableAt.differentiableWithinAt) ?_
    intro g hg
    have hg' := interior_subset hg
    have hd := (hd_gam g hg').sub ((hasDerivAt_sLen p (hsub hg')).const_mul lo)
    change 0 ≤ deriv (fun t => ⟪u, gam p t⟫ - lo * sLen p t) g
    rw [show deriv (fun t => ⟪u, gam p t⟫ - lo * sLen p t) g = spd p g * ⟪u, tauR p g⟫ - lo * spd p g from hd.deriv]
    have hsp := (spd_pos p (hsub hg')).le
    nlinarith [hlo g hg']
  have hmono_hi : MonotoneOn (fun t => hi * sLen p t - ⟪u, gam p t⟫) (Icc g₁ g₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun g hg => (((hasDerivAt_sLen p (hsub hg)).const_mul hi).sub (hd_gam g hg)).continuousAt.continuousWithinAt)
      (fun g hg => (((hasDerivAt_sLen p (hsub (interior_subset hg))).const_mul hi).sub (hd_gam g (interior_subset hg))).differentiableAt.differentiableWithinAt) ?_
    intro g hg
    have hg' := interior_subset hg
    have hd := ((hasDerivAt_sLen p (hsub hg')).const_mul hi).sub (hd_gam g hg')
    change 0 ≤ deriv (fun t => hi * sLen p t - ⟪u, gam p t⟫) g
    rw [show deriv (fun t => hi * sLen p t - ⟪u, gam p t⟫) g = hi * spd p g - spd p g * ⟪u, tauR p g⟫ from hd.deriv]
    have hsp := (spd_pos p (hsub hg')).le
    nlinarith [hhi g hg']
  have e1 := hmono_lo ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  have e2 := hmono_hi ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  rw [inner_sub_right]
  exact ⟨by linarith, by linarith⟩

lemma chord_dist_le_sLen_diff (p : Plan) {g₁ g₂ : ℝ}
    (h₁ : g₁ ∈ Icc p.H p.G) (h₂ : g₂ ∈ Icc p.H p.G) (hle : g₁ ≤ g₂) :
    dist (gam p g₁) (gam p g₂) ≤ sLen p g₂ - sLen p g₁ := by
  by_cases heq : gam p g₂ = gam p g₁
  · rw [heq, dist_self]; linarith [(sLen_strictMono p).monotoneOn h₁ h₂ hle]
  · set w := gam p g₂ - gam p g₁
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    let u := (‖w‖)⁻¹ • w
    have hun : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwn), inv_mul_cancel₀ hwn.ne']
    have hb := (inner_gam_diff_bounds p u h₁ h₂ hle (lo := -1) (hi := 1)
      (fun g _ => by
        have := abs_le.mp (abs_real_inner_le_norm u (tauR p g))
        rw [hun, norm_tauR, mul_one] at this; exact this.1)
      (fun g _ => by
        have := abs_le.mp (abs_real_inner_le_norm u (tauR p g))
        rw [hun, norm_tauR, mul_one] at this; exact this.2)).2
    have hval : ⟪u, w⟫ = ‖w‖ := by
      dsimp only [u]; rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two]
      field_simp [hwn.ne']
    rw [dist_comm, dist_eq_norm]; linarith

/-! ## 第四部分：`θ₁ = p.s.normalAngle 1` 严格单调与紧界（覆盖 `[-0.39900, -0.28390]`） -/

private lemma checkOdeLowerSeg_sound (p : Plan) {s : OdeLowerSeg}
    (hs : checkOdeLowerSeg s = true) {g : ℝ}
    (hg_t : g ∈ times p.X) (hgab : g ∈ Icc ((s.aZ : ℝ) / SR) ((s.bZ : ℝ) / SR)) :
    0 < p.s.c g + p.s.x' g := by
  simp only [checkOdeLowerSeg, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, hlt⟩, haX⟩, hbEnd⟩, hloSeg⟩, hhiSeg⟩, hcNN⟩, hcSq⟩, hdenNeg⟩, hfNeg⟩ := hs
  set sc := readSeg s.idx
  have hsc : segs[s.idx]? = some sc := readSeg_some hi
  have ha_le_b : (s.aZ : ℝ) / SR ≤ (s.bZ : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) SR_pos.le
  have ha_lo : ((sc.m - segWZ : ℤ) : ℝ) / SR ≤ (s.aZ : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hloSeg) SR_pos.le
  have hb_hi : (s.bZ : ℝ) / SR ≤ ((sc.m + segWZ : ℤ) : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hhiSeg) SR_pos.le
  have hXt := DT.Anchored19.dottie_X_tight p.ideal.sel.a.hx p.ideal.sel.a.eq
  have ha_ge_lo : (-0.39900 : ℝ) ≤ (s.aZ : ℝ) / SR :=
    (by norm_num [SR, S] : (-0.39900 : ℝ) ≤ (-39900000000000000000 : ℝ) / SR).trans
      (div_le_div_of_nonneg_right (show (-39900000000000000000 : ℝ) ≤ (s.aZ : ℝ) by exact_mod_cast haX) SR_pos.le)
  have ha_ge_X : -p.X ≤ (s.aZ : ℝ) / SR := by
    have hXlo : (0.739 : ℝ) ≤ p.X :=
      (by norm_num [XLoZ, SR, S] : (0.739 : ℝ) ≤ (XLoZ : ℝ) / SR).trans hXt.1
    linarith
  have hb_le_end : (s.bZ : ℝ) / SR ≤ -0.283 :=
    (div_le_div_of_nonneg_right (show (s.bZ : ℝ) ≤ (-28390000000000000000 : ℝ) by exact_mod_cast hbEnd) SR_pos.le).trans (by norm_num [SR, S])
  have ha_t : (s.aZ : ℝ) / SR ∈ times p.X := ⟨ha_ge_X, ha_le_b.trans hb_le_end⟩
  have hb_t : (s.bZ : ℝ) / SR ∈ times p.X := ⟨ha_ge_X.trans ha_le_b, hb_le_end⟩
  have ha_x := DT.Lean21A.ideal_seg_x_bounds p.ideal s.idx hi sc hsc ha_lo (ha_le_b.trans hb_hi) ha_t.1 ha_t.2
  have hb_x := DT.Lean21A.ideal_seg_x_bounds p.ideal s.idx hi sc hsc (ha_lo.trans ha_le_b) hb_hi hb_t.1 hb_t.2
  have hua := Iv.mem_sub (Iv.mem_ofIntScaled s.aZ) (Iv.mem_ofIntScaled sc.m)
  have hub := Iv.mem_sub (Iv.mem_ofIntScaled s.bZ) (Iv.mem_ofIntScaled sc.m)
  set xIv : Iv := ⟨(evalZIv sc.pLo ((Iv.ofIntScaled s.bZ).sub (Iv.ofIntScaled sc.m))).lo,
                   (evalZIv sc.pHi ((Iv.ofIntScaled s.aZ).sub (Iv.ofIntScaled sc.m))).hi⟩
  have hanti := plan_x_antitone_times p
  have hx_mem : xIv.mem (p.s.x g) :=
    ⟨((mem_evalZIv sc.pLo _ hub).1.trans hb_x.2.1).trans (hanti hg_t hb_t hgab.2),
     (hanti ha_t hg_t hgab.1).trans (ha_x.2.2.trans (mem_evalZIv sc.pHi _ hua).2)⟩
  have ha_neg : (s.aZ : ℝ) / SR ≤ 0 := by linarith [ha_t.2]
  have hb_neg : (s.bZ : ℝ) / SR ≤ 0 := by linarith [hb_t.2]
  have hXhi : p.X ≤ (0.74 : ℝ) := hXt.2.trans (by unfold XIv; norm_num [XHiZ, SR, S])
  have hcos_mem : (⟨(Iv.cosMac (Iv.ofIntScaled s.aZ)).lo,
                    (Iv.cosMac (Iv.ofIntScaled s.bZ)).hi⟩ : Iv).mem (cos g) := by
    have hca := Iv.mem_cosMac (Iv.mem_ofIntScaled s.aZ)
    have hcb := Iv.mem_cosMac (Iv.mem_ofIntScaled s.bZ)
    have h1 : cos ((s.aZ : ℝ) / SR) ≤ cos g := by
      have hsub : cos (-((s.aZ : ℝ) / SR)) ≤ cos (-g) := by
        exact Real.cos_le_cos_of_nonneg_of_le_pi (x := -g) (y := -((s.aZ : ℝ) / SR))
          (by linarith [hg_t.2])
          (by linarith [ha_t.1, hXhi, Real.pi_gt_three])
          (by linarith [hgab.1])
      rwa [cos_neg, cos_neg] at hsub
    have h2 : cos g ≤ cos ((s.bZ : ℝ) / SR) := by
      have hsub : cos (-g) ≤ cos (-((s.bZ : ℝ) / SR)) := by
        exact Real.cos_le_cos_of_nonneg_of_le_pi (x := -((s.bZ : ℝ) / SR)) (y := -g)
          (by linarith [hb_neg])
          (by linarith [ha_t.1, hXhi, hgab.1, Real.pi_gt_three])
          (by linarith [hgab.2])
      rwa [cos_neg, cos_neg] at hsub
    exact ⟨hca.1.trans h1, h2.trans hcb.2⟩
  have hsin_mem : (⟨(Iv.sinMacNeg (Iv.ofIntScaled s.aZ)).lo,
                    (Iv.sinMacNeg (Iv.ofIntScaled s.bZ)).hi⟩ : Iv).mem (sin g) := by
    have hsa := Iv.mem_sinMacNeg ha_neg (Iv.mem_ofIntScaled s.aZ)
    have hsb := Iv.mem_sinMacNeg hb_neg (Iv.mem_ofIntScaled s.bZ)
    have h1 : sin ((s.aZ : ℝ) / SR) ≤ sin g :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ha_t.1, hXhi, Real.pi_gt_three])
        (by linarith [hg_t.2, Real.pi_gt_three]) hgab.1
    have h2 : sin g ≤ sin ((s.bZ : ℝ) / SR) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [ha_t.1, hXhi, hgab.1, Real.pi_gt_three])
        (by linarith [hb_neg, Real.pi_gt_three]) hgab.2
    exact ⟨hsa.1.trans h1, h2.trans hsb.2⟩
  have hcos_eq : cos g ∈ Icc ((Iv.cosMac (Iv.ofIntScaled s.aZ)).lo / SR) ((Iv.cosMac (Iv.ofIntScaled s.bZ)).hi / SR) := hcos_mem
  have hsin_eq : sin g ∈ Icc ((Iv.sinMacNeg (Iv.ofIntScaled s.aZ)).lo / SR) ((Iv.sinMacNeg (Iv.ofIntScaled s.bZ)).hi / SR) := hsin_mem
  have hU_mem : (⟨159340000000000000000, 159360000000000000000⟩ : Iv).mem p.U := by
    have hU := p.pars.hU_wide
    constructor
    · exact (by norm_num [SR, S] : (159340000000000000000 : ℝ) / SR ≤ 1.5934).trans hU.1
    · exact hU.2.trans (by norm_num [SR, S])
  clear hcos_eq hsin_eq
  have h1x_mem := Iv.mem_sub oneIv_mem (Iv.mem_sq hx_mem)
  have hnum_mem := Iv.mem_mul h1x_mem
    (Iv.mem_sub oneIv_mem (Iv.mem_mul hU_mem (Iv.mem_add (Iv.mem_mul hx_mem hcos_mem) hsin_mem)))
  have hden_mem := Iv.mem_sub (Iv.mem_add oneIv_mem (Iv.mem_add (Iv.mem_sq hx_mem) (Iv.mem_sq hx_mem)))
    (Iv.mem_mul hU_mem
      (Iv.mem_add (Iv.mem_add (Iv.mem_mul hx_mem hcos_mem)
        (Iv.mem_add (Iv.mem_mul hx_mem hcos_mem) (Iv.mem_mul hx_mem hcos_mem)))
        (Iv.mem_mul h1x_mem hsin_mem)))
  have hc_mem := Iv.mem_ofIntScaled s.cLoZ
  have hf_mem := Iv.mem_add hnum_mem (Iv.mem_mul hc_mem hden_mem)
  have hden_neg : DT.odeDen p.U g (p.s.x g) < 0 := by
    let denIv : Iv := (oneIv.add (xIv.sq.add xIv.sq)).sub
      ((⟨159340000000000000000, 159360000000000000000⟩ : Iv).mul
        (((xIv.mul ⟨(Iv.cosMac (Iv.ofIntScaled s.aZ)).lo, (Iv.cosMac (Iv.ofIntScaled s.bZ)).hi⟩).add
          ((xIv.mul ⟨(Iv.cosMac (Iv.ofIntScaled s.aZ)).lo, (Iv.cosMac (Iv.ofIntScaled s.bZ)).hi⟩).add
           (xIv.mul ⟨(Iv.cosMac (Iv.ofIntScaled s.aZ)).lo, (Iv.cosMac (Iv.ofIntScaled s.bZ)).hi⟩))).add
         ((oneIv.sub xIv.sq).mul ⟨(Iv.sinMacNeg (Iv.ofIntScaled s.aZ)).lo, (Iv.sinMacNeg (Iv.ofIntScaled s.bZ)).hi⟩)))
    have hhi : (denIv.hi : ℝ) / SR < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hdenNeg) SR_pos
    have hden_eq : DT.odeDen p.U g (p.s.x g) =
        (1 + (p.s.x g ^ 2 + p.s.x g ^ 2)) -
        p.U * ((p.s.x g * cos g + (p.s.x g * cos g + p.s.x g * cos g)) + (1 - p.s.x g ^ 2) * sin g) := by
      unfold DT.odeDen; ring
    rw [hden_eq]; exact hden_mem.2.trans_lt hhi
  have hf_neg : DT.odeNum p.U g (p.s.x g) + ((s.cLoZ : ℝ) / SR) * DT.odeDen p.U g (p.s.x g) < 0 := by
    let cosG : Iv := ⟨(Iv.cosMac (Iv.ofIntScaled s.aZ)).lo, (Iv.cosMac (Iv.ofIntScaled s.bZ)).hi⟩
    let sinG : Iv := ⟨(Iv.sinMacNeg (Iv.ofIntScaled s.aZ)).lo, (Iv.sinMacNeg (Iv.ofIntScaled s.bZ)).hi⟩
    let uIv : Iv := ⟨159340000000000000000, 159360000000000000000⟩
    let oneX2 : Iv := oneIv.sub xIv.sq
    let numIv : Iv := oneX2.mul (oneIv.sub (uIv.mul ((xIv.mul cosG).add sinG)))
    let denIv : Iv := (oneIv.add (xIv.sq.add xIv.sq)).sub
      (uIv.mul (((xIv.mul cosG).add ((xIv.mul cosG).add (xIv.mul cosG))).add (oneX2.mul sinG)))
    let fIv : Iv := numIv.add ((Iv.ofIntScaled s.cLoZ).mul denIv)
    have hhi : (fIv.hi : ℝ) / SR < 0 := div_neg_of_neg_of_pos (by exact_mod_cast hfNeg) SR_pos
    have heq : DT.odeNum p.U g (p.s.x g) + ((s.cLoZ : ℝ) / SR) * DT.odeDen p.U g (p.s.x g) =
        (1 - p.s.x g ^ 2) * (1 - p.U * (p.s.x g * cos g + sin g)) +
        ((s.cLoZ : ℝ) / SR) * ((1 + (p.s.x g ^ 2 + p.s.x g ^ 2)) -
          p.U * ((p.s.x g * cos g + (p.s.x g * cos g + p.s.x g * cos g)) + (1 - p.s.x g ^ 2) * sin g)) := by
      unfold DT.odeNum DT.odeDen; ring
    rw [heq]; exact hf_mem.2.trans_lt hhi
  have hst := Ioo_subset_Icc_self (valid hg_t)
  have hc_le : (s.cLoZ : ℝ) / SR ≤ p.s.c g := by
    have h1 : ((s.cLoZ : ℝ) / SR) ^ 2 ≤ ((oneIv.sub xIv.sq).lo : ℝ) / SR := by
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos SR_pos) SR_pos]
      have hcast : (s.cLoZ : ℝ) ^ 2 ≤ ((oneIv.sub xIv.sq).lo : ℝ) * SR := by
        rw [sq]; unfold SR; exact_mod_cast hcSq
      nlinarith [SR_pos]
    have h2 : ((s.cLoZ : ℝ) / SR) ^ 2 ≤ 1 - p.s.x g ^ 2 := h1.trans h1x_mem.1
    have hcsq : p.s.c g ^ 2 = 1 - p.s.x g ^ 2 := p.s.c_sq hst
    have hc_pos := p.s.c_pos hst
    have hcl_nn : 0 ≤ (s.cLoZ : ℝ) / SR := div_nonneg (by exact_mod_cast hcNN) SR_pos.le
    nlinarith
  have hxp_gt : -((s.cLoZ : ℝ) / SR) < p.s.x' g := by
    rw [p.ideal.ode g hst]; unfold DT.odeR
    exact (lt_div_iff_of_neg hden_neg).mpr (by linarith)
  linarith

lemma H_bounds (p : Plan) : (-0.39900 : ℝ) ≤ p.H ∧ p.H ≤ (-0.39897 : ℝ) := by
  have h := (goodH p).2.2
  have h1 : (-39900000000000000000 : ℝ) / SR ≤ (intervalH.lo : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast check_H_range.1) SR_pos.le
  have h2 : (intervalH.hi : ℝ) / SR ≤ (-39897000000000000000 : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast check_H_range.2) SR_pos.le
  have l1 : (-0.39900 : ℝ) = (-39900000000000000000 : ℝ) / SR := by norm_num [SR, S]
  have l2 : (-0.39897 : ℝ) = (-39897000000000000000 : ℝ) / SR := by norm_num [SR, S]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma G_bounds (p : Plan) : (-0.28392 : ℝ) ≤ p.G ∧ p.G ≤ (-0.28390 : ℝ) := by
  have h := (goodG p).2.2
  have h1 : (-28392000000000000000 : ℝ) / SR ≤ (intervalG.lo : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast check_G_range.1) SR_pos.le
  have h2 : (intervalG.hi : ℝ) / SR ≤ (-28390000000000000000 : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast check_G_range.2) SR_pos.le
  have l1 : (-0.28392 : ℝ) = (-28392000000000000000 : ℝ) / SR := by norm_num [SR, S]
  have l2 : (-0.28390 : ℝ) = (-28390000000000000000 : ℝ) / SR := by norm_num [SR, S]
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

lemma theta1_strictMono_range (p : Plan) :
    StrictMonoOn (p.s.normalAngle 1) (Icc (-0.39900 : ℝ) (-0.28390)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun g hg => (p.s.hasDerivAt_normalAngle (σ := 1) (Ioo_subset_Icc_self (valid (range_subset_times p hg)))).continuousAt.continuousWithinAt) ?_
  intro g hg
  have hg' := interior_subset hg
  have hgt := range_subset_times p hg'
  have hst := Ioo_subset_Icc_self (valid hgt)
  rw [(p.s.hasDerivAt_normalAngle (σ := 1) hst).deriv, one_mul]
  have hc_pos := p.s.c_pos hst
  have hsum : 0 < p.s.c g + p.s.x' g := by
    have hcov : ∃ s ∈ odeLowerSegs, g ∈ Icc ((s.aZ : ℝ) / SR) ((s.bZ : ℝ) / SR) := by
      by_cases c1 : g ≤ -0.39698
      · exact ⟨odeLowerSegs[0]'(by decide), by simp [odeLowerSegs], by constructor <;> (norm_num [odeLowerSegs, SR, S]; linarith [hg'.1, c1])⟩
      by_cases c2 : g ≤ -0.38272
      · exact ⟨odeLowerSegs[1]'(by decide), by simp [odeLowerSegs], by constructor <;> (norm_num [odeLowerSegs, SR, S]; linarith)⟩
      by_cases c3 : g ≤ -0.36847
      · exact ⟨odeLowerSegs[2]'(by decide), by simp [odeLowerSegs], by constructor <;> (norm_num [odeLowerSegs, SR, S]; linarith)⟩
      by_cases c4 : g ≤ -0.354215
      · exact ⟨odeLowerSegs[3]'(by decide), by simp [odeLowerSegs], by constructor <;> (norm_num [odeLowerSegs, SR, S]; linarith)⟩
      by_cases c5 : g ≤ -0.33996
      · exact ⟨odeLowerSegs[4]'(by decide), by simp [odeLowerSegs], by constructor <;> (norm_num [odeLowerSegs, SR, S]; linarith)⟩
      by_cases c6 : g ≤ -0.325705
      · exact ⟨odeLowerSegs[5]'(by decide), by simp [odeLowerSegs], by constructor <;> (norm_num [odeLowerSegs, SR, S]; linarith)⟩
      by_cases c7 : g ≤ -0.31145
      · exact ⟨odeLowerSegs[6]'(by decide), by simp [odeLowerSegs], by constructor <;> (norm_num [odeLowerSegs, SR, S]; linarith)⟩
      · exact ⟨odeLowerSegs[7]'(by decide), by simp [odeLowerSegs], by constructor <;> (norm_num [odeLowerSegs, SR, S]; linarith [hg'.2])⟩
    obtain ⟨s, hsm, hgab⟩ := hcov
    exact checkOdeLowerSeg_sound p ((List.all_eq_true.mp check_odeLower_all) s hsm) hgt hgab
  have : 1 + p.s.x' g / p.s.c g = (p.s.c g + p.s.x' g) / p.s.c g := by field_simp [hc_pos.ne']
  rw [this]; exact div_pos hsum hc_pos

lemma theta1_strictMono_short (p : Plan) : StrictMonoOn (p.s.normalAngle 1) (Icc p.H p.G) :=
  (theta1_strictMono_range p).mono (Icc_subset_Icc (H_bounds p).1 (G_bounds p).2)

lemma theta1_bounds_range (p : Plan) {g : ℝ} (hg : g ∈ Icc (-0.39900 : ℝ) (-0.28390)) :
    (0.287 : ℝ) < p.s.normalAngle 1 g ∧ p.s.normalAngle 1 g < (0.315 : ℝ) := by
  have hmono := (theta1_strictMono_range p).monotoneOn
  have hlo : p.s.normalAngle 1 (-0.39900) ≤ p.s.normalAngle 1 g :=
    hmono ⟨le_rfl, by norm_num⟩ hg hg.1
  have hhi : p.s.normalAngle 1 g ≤ p.s.normalAngle 1 (-0.28390) :=
    hmono hg ⟨by norm_num, le_rfl⟩ hg.2
  have ha_t := range_subset_times p ⟨le_rfl, by norm_num⟩
  have hb_t := range_subset_times p ⟨by norm_num, le_rfl⟩
  have hxA_lo : (0.634 : ℝ) ≤ p.s.x (-0.39900) := by
    have hsc : segs[11]? = some (readSeg 11) := readSeg_some (by decide)
    have hbt : (-0.39897 : ℝ) ∈ times p.X := range_subset_times p ⟨by norm_num, by norm_num⟩
    have h11_lo : (((readSeg 11).m - segWZ : ℤ) : ℝ) / SR ≤ -0.39897 := by
      have hZ : (readSeg 11).m - segWZ ≤ -39897000000000000000 := by decide
      have hR : (((readSeg 11).m - segWZ : ℤ) : ℝ) ≤ (-39897000000000000000 : ℝ) := by exact_mod_cast hZ
      exact (div_le_div_of_nonneg_right hR SR_pos.le).trans (by norm_num [SR, S])
    have h11_hi : (-0.39897 : ℝ) ≤ (((readSeg 11).m + segWZ : ℤ) : ℝ) / SR := by
      have hZ : -39897000000000000000 ≤ (readSeg 11).m + segWZ := by decide
      have hR : (-39897000000000000000 : ℝ) ≤ (((readSeg 11).m + segWZ : ℤ) : ℝ) := by exact_mod_cast hZ
      exact (by norm_num [SR, S] : (-0.39897 : ℝ) ≤ (-39897000000000000000 : ℝ) / SR).trans
        (div_le_div_of_nonneg_right hR SR_pos.le)
    have hb_x := DT.Lean21A.ideal_seg_x_bounds p.ideal 11 (by decide) (readSeg 11) hsc
      h11_lo h11_hi hbt.1 hbt.2
    have hub := Iv.mem_sub (Iv.mem_ofIntScaled (-39897000000000000000)) (Iv.mem_ofIntScaled (readSeg 11).m)
    have heval := (mem_evalZIv (readSeg 11).pLo _ hub).1
    rw [show ((-39897000000000000000 : ℤ) : ℝ) / SR = (-0.39897 : ℝ) by norm_num [SR, S]] at heval
    have h1 : (0.634 : ℝ) ≤ (xHIv.lo : ℝ) / SR := by
      have hR : (63400000000000000000 : ℝ) ≤ (xHIv.lo : ℝ) := by exact_mod_cast check_xH_lo
      exact (by norm_num [SR, S] : (0.634 : ℝ) ≤ (63400000000000000000 : ℝ) / SR).trans
        (div_le_div_of_nonneg_right hR SR_pos.le)
    exact h1.trans ((heval.trans hb_x.2.1).trans (plan_x_antitone_times p ha_t hbt (by norm_num)))
  have hxB_hi : p.s.x (-0.28390) ≤ (0.562 : ℝ) := by
    have hsc : segs[15]? = some (readSeg 15) := readSeg_some (by decide)
    have hat : (-0.28392 : ℝ) ∈ times p.X := range_subset_times p ⟨by norm_num, by norm_num⟩
    have h15_lo : (((readSeg 15).m - segWZ : ℤ) : ℝ) / SR ≤ -0.28392 := by
      have hZ : (readSeg 15).m - segWZ ≤ -28392000000000000000 := by decide
      have hR : (((readSeg 15).m - segWZ : ℤ) : ℝ) ≤ (-28392000000000000000 : ℝ) := by exact_mod_cast hZ
      exact (div_le_div_of_nonneg_right hR SR_pos.le).trans (by norm_num [SR, S])
    have h15_hi : (-0.28392 : ℝ) ≤ (((readSeg 15).m + segWZ : ℤ) : ℝ) / SR := by
      have hZ : -28392000000000000000 ≤ (readSeg 15).m + segWZ := by decide
      have hR : (-28392000000000000000 : ℝ) ≤ (((readSeg 15).m + segWZ : ℤ) : ℝ) := by exact_mod_cast hZ
      exact (by norm_num [SR, S] : (-0.28392 : ℝ) ≤ (-28392000000000000000 : ℝ) / SR).trans
        (div_le_div_of_nonneg_right hR SR_pos.le)
    have ha_x := DT.Lean21A.ideal_seg_x_bounds p.ideal 15 (by decide) (readSeg 15) hsc
      h15_lo h15_hi hat.1 hat.2
    have hua := Iv.mem_sub (Iv.mem_ofIntScaled (-28392000000000000000)) (Iv.mem_ofIntScaled (readSeg 15).m)
    have heval := (mem_evalZIv (readSeg 15).pHi _ hua).2
    rw [show ((-28392000000000000000 : ℤ) : ℝ) / SR = (-0.28392 : ℝ) by norm_num [SR, S]] at heval
    have h2 : (xGIv.hi : ℝ) / SR ≤ (0.562 : ℝ) := by
      have hR : (xGIv.hi : ℝ) ≤ (56200000000000000000 : ℝ) := by exact_mod_cast check_xG_hi
      exact (div_le_div_of_nonneg_right hR SR_pos.le).trans (by norm_num [SR, S])
    exact ((plan_x_antitone_times p hat hb_t (by norm_num)).trans (ha_x.2.2.trans heval)).trans h2
  have hθA : (0.287 : ℝ) < p.s.normalAngle 1 (-0.39900) := by
    unfold StripData.normalAngle StripData.angle; rw [one_mul]
    have hs : sin (0.686 : ℝ) < 0.634 := by
      have := sin_le_taylor5 (by norm_num : (0 : ℝ) ≤ 0.686); norm_num at this; linarith
    have ha : (0.686 : ℝ) < arcsin (p.s.x (-0.39900)) := by
      have hsin_eq : (0.686 : ℝ) = arcsin (sin (0.686 : ℝ)) :=
        (Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])).symm
      rw [hsin_eq]
      exact Real.arcsin_lt_arcsin (Real.neg_one_le_sin _) (by linarith)
        (by linarith [p.s.hx_hi (-0.39900) (Ioo_subset_Icc_self (valid ha_t))])
    linarith
  have hθB : p.s.normalAngle 1 (-0.28390) < (0.315 : ℝ) := by
    unfold StripData.normalAngle StripData.angle; rw [one_mul]
    have hs : (0.562 : ℝ) < sin (0.598 : ℝ) := by
      have := sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 0.598); norm_num at this; linarith
    have ha : arcsin (p.s.x (-0.28390)) < (0.598 : ℝ) := by
      have hsin_eq : (0.598 : ℝ) = arcsin (sin (0.598 : ℝ)) :=
        (Real.arcsin_sin (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])).symm
      rw [hsin_eq]
      exact Real.arcsin_lt_arcsin
        (by linarith [p.s.hx_lo (-0.28390) (Ioo_subset_Icc_self (valid hb_t))]) (by linarith) (Real.sin_le_one _)
    linarith
  exact ⟨lt_of_lt_of_le hθA hlo, lt_of_le_of_lt hhi hθB⟩

lemma theta1_bounds_short (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    (0.287 : ℝ) < p.s.normalAngle 1 g ∧ p.s.normalAngle 1 g < (0.315 : ℝ) :=
  theta1_bounds_range p ⟨(H_bounds p).1.trans hg.1, hg.2.trans (G_bounds p).2⟩

/-! ## 第五部分：短轨曲线几何界与无支撑阻挡 -/

lemma alpha_bounds (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    0 ≤ ⟪nuR p g, -gam p g⟫ ∧ ⟪nuR p g, -gam p g⟫ ≤ (0.028 : ℝ) * sLen p g := by
  have hb := inner_gam_diff_bounds p (nuR p g) ⟨le_rfl, p.pars.hHG⟩ hg hg.1
    (lo := -0.028) (hi := 0)
    (fun u hu => by
      rw [inner_nuR_tauR]
      have hθu := theta1_bounds_short p ⟨hu.1, hu.2.trans hg.2⟩
      have hθg := theta1_bounds_short p hg
      have hle := (theta1_strictMono_short p).monotoneOn ⟨hu.1, hu.2.trans hg.2⟩ hg hu.2
      rw [show p.s.normalAngle 1 u - p.s.normalAngle 1 g = -(p.s.normalAngle 1 g - p.s.normalAngle 1 u) by ring, sin_neg]
      linarith [Real.sin_le (by linarith : 0 ≤ p.s.normalAngle 1 g - p.s.normalAngle 1 u)])
    (fun u hu => by
      rw [inner_nuR_tauR]
      have hθu := theta1_bounds_short p ⟨hu.1, hu.2.trans hg.2⟩
      have hθg := theta1_bounds_short p hg
      have hle := (theta1_strictMono_short p).monotoneOn ⟨hu.1, hu.2.trans hg.2⟩ hg hu.2
      rw [show p.s.normalAngle 1 u - p.s.normalAngle 1 g = -(p.s.normalAngle 1 g - p.s.normalAngle 1 u) by ring, sin_neg]
      linarith [Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ p.s.normalAngle 1 g - p.s.normalAngle 1 u)
        (by linarith [Real.pi_gt_three])])
  rw [gam_H, sLen_H, sub_zero, sub_zero] at hb
  rw [inner_neg_right]
  exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

lemma gamma_tang_bounds (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    (0.999 : ℝ) * sLen p g ≤ ⟪tauR p g, gam p g⟫ ∧ ⟪tauR p g, gam p g⟫ ≤ sLen p g := by
  have hb := inner_gam_diff_bounds p (tauR p g) ⟨le_rfl, p.pars.hHG⟩ hg hg.1
    (lo := 0.999) (hi := 1)
    (fun u hu => by
      rw [inner_tauR_tauR]
      have hθu := theta1_bounds_short p ⟨hu.1, hu.2.trans hg.2⟩
      have hθg := theta1_bounds_short p hg
      have hsq : (p.s.normalAngle 1 g - p.s.normalAngle 1 u) ^ 2 ≤ (0.028 : ℝ) ^ 2 := by nlinarith
      linarith [one_sub_sq_div_two_le_cos (p.s.normalAngle 1 g - p.s.normalAngle 1 u)])
    (fun u _ => by rw [inner_tauR_tauR]; exact Real.cos_le_one _)
  rw [gam_H, sLen_H, sub_zero, sub_zero, one_mul] at hb
  exact hb

lemma chord_norm_sq_bounds (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    ((0.999 : ℝ) * sLen p g) ^ 2 ≤ ‖gam p g‖ ^ 2 ∧ ‖gam p g‖ ^ 2 ≤ sLen p g ^ 2 := by
  constructor
  · have h1 := (gamma_tang_bounds p hg).1
    have h2 : ⟪tauR p g, gam p g⟫ ≤ ‖tauR p g‖ * ‖gam p g‖ := real_inner_le_norm _ _
    rw [norm_tauR, one_mul] at h2
    have hsn := sLen_nonneg p hg
    nlinarith [norm_nonneg (gam p g)]
  · have h := chord_dist_le_sLen_diff p ⟨le_rfl, p.pars.hHG⟩ hg hg.1
    rw [gam_H, sLen_H, sub_zero, dist_zero_left] at h
    nlinarith [norm_nonneg (gam p g), sLen_nonneg p hg]

lemma chord_dot_dW0_bounds (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    0 ≤ ⟪gam p g, dW0⟫ ∧ ⟪gam p g, dW0⟫ ≤ (0.261 : ℝ) * sLen p g := by
  have hb := inner_gam_diff_bounds p dW0 ⟨le_rfl, p.pars.hHG⟩ hg hg.1
    (lo := 0) (hi := 0.261)
    (fun u hu => by
      rw [real_inner_comm, inner_tauR_dW0]
      have hθ := theta1_bounds_short p ⟨hu.1, hu.2.trans hg.2⟩
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three]))
    (fun u hu => by
      rw [real_inner_comm, inner_tauR_dW0]
      have hθ := theta1_bounds_short p ⟨hu.1, hu.2.trans hg.2⟩
      exact (Real.sin_le (by linarith)).trans (by linarith))
  rw [gam_H, sLen_H, sub_zero, sub_zero, zero_mul] at hb
  rw [real_inner_comm]; exact hb

lemma beta_bounds (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    (0.965 : ℝ) < ⟪nuR p g, dW0⟫ ∧ ⟪nuR p g, dW0⟫ < (0.974 : ℝ) := by
  rw [inner_nuR_dW0]
  have hθ := theta1_bounds_short p hg
  constructor
  · have h1 := one_sub_sq_div_two_le_cos (p.s.normalAngle 1 g - 0.054)
    have hsq : (p.s.normalAngle 1 g - 0.054) ^ 2 ≤ (0.261 : ℝ) ^ 2 := by nlinarith
    linarith
  · have h4 : cos (p.s.normalAngle 1 g - 0.054) ≤ cos (0.233 : ℝ) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith [Real.pi_gt_three]) (by linarith)
    have hc4 := cos_le_taylor4 (by norm_num : (0 : ℝ) ≤ 0.233)
    norm_num at hc4; linarith

lemma inner_nuR_q_pos (p : Plan) {g t : ℝ} (hg : g ∈ Icc p.H p.G) (ht : 0 < t) :
    0 < ⟪nuR p g, t • dW0 - gam p g⟫ := by
  rw [show t • dW0 - gam p g = (-gam p g) + t • dW0 by module,
      inner_add_right, real_inner_smul_right]
  nlinarith [(alpha_bounds p hg).1, (beta_bounds p hg).1]

theorem no_support_rep1_upper_of_blockDet_neg (p : Plan) {g : ℝ} {q z : P} {a : ℝ} {v : P}
    (hg : g ∈ Ioo p.H p.G) (hz : z ∈ p.pool) (hne : p.pt 1 (p.s.rail 1 g) ≠ q)
    (hpos : 0 < ⟪nuR p g, normP p q - gam p g⟫)
    (hdet : blockDet (nuR p g) (gam p g) (normP p q) (normP p z) < 0)
    (hsup : Support p.pool (p.pt 1 (p.s.rail 1 g)) q a v) : False := by
  have hg_icc : g ∈ Icc p.H p.G := Ioo_subset_Icc_self hg
  have hcurv : ∀ u ∈ Ioo p.H p.G, p.pt 1 (p.s.rail 1 u) ∈ p.pool :=
    fun u hu => rep1_upper_fst_mem_pool p (Ioo_subset_Icc_self hu)
  have hd_pt : HasDerivAt (fun u => p.pt 1 (p.s.rail 1 u)) ((p.k * p.s.speed 1 g) • tauR p g) g := by
    have h1 := hasDerivAt_gam p hg_icc
    have h2 := (h1.const_smul p.m).const_add p.W
    have hm : p.m ≠ 0 := (plan_m_pos p).ne'
    have hfn : (fun x => p.W + (p.m • gam p) x) = (fun u => p.pt 1 (p.s.rail 1 u)) := by
      funext u
      change p.W + p.m • gam p u = p.pt 1 (p.s.rail 1 u)
      rw [← normP_rep1_rail1 p u, normP, smul_smul, mul_inv_cancel₀ hm, one_smul, add_sub_cancel]
    rw [hfn] at h2
    exact h2.congr_deriv (by unfold spd; rw [smul_smul]; congr 1; field_simp [hm])
  have hperp : ⟪v - a • p.pt 1 (p.s.rail 1 g), tauR p g⟫ = 0 := by
    have hmem : ∀ᶠ u in 𝓝 g, p.pt 1 (p.s.rail 1 u) ∈ p.pool :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hg) hcurv
    have h := @support_normal_perp_tangent p.pool (fun u => p.pt 1 (p.s.rail 1 u)) q
      ((p.k * p.s.speed 1 g) • tauR p g) a g v hsup hd_pt hmem
    have hsp : p.k * p.s.speed 1 g ≠ 0 :=
      (mul_pos p.ideal.k.1 (p.s.speed_pos (by norm_num) (Ioo_subset_Icc_self (short_subset_strip p hg_icc)))).ne'
    rw [real_inner_smul_right] at h
    exact (mul_eq_zero.mp h).resolve_left hsp
  have hντ : ⟪nuR p g, tauR p g⟫ = 0 := by rw [inner_nuR_tauR, sub_self, sin_zero]
  set c := ⟪v - a • p.pt 1 (p.s.rail 1 g), nuR p g⟫
  have hc_eq : v - a • p.pt 1 (p.s.rail 1 g) = c • nuR p g :=
    eq_smul_of_perp_unit (norm_nuR p g) (norm_tauR p g) hντ hperp
  have hm : 0 < p.m := plan_m_pos p
  have hsub_eq : ∀ w : P, normP p w - gam p g = (p.m)⁻¹ • (w - p.pt 1 (p.s.rail 1 g)) := by
    intro w; rw [← normP_rep1_rail1 p g]; unfold normP; module
  have hpos' : 0 < ⟪nuR p g, q - p.pt 1 (p.s.rail 1 g)⟫ := by
    rw [hsub_eq, real_inner_smul_right] at hpos
    exact pos_of_mul_pos_right hpos (inv_pos.mpr hm).le
  have hdet' : blockDet (nuR p g) (p.pt 1 (p.s.rail 1 g)) q z < 0 := by
    unfold blockDet at hdet ⊢
    have hd_s : ∀ w : P, dist (normP p w) (gam p g) ^ 2 = (p.m)⁻¹ ^ 2 * dist w (p.pt 1 (p.s.rail 1 g)) ^ 2 := by
      intro w; rw [dist_eq_norm, dist_eq_norm, hsub_eq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hm), mul_pow]
    rw [hd_s z, hd_s q, hsub_eq q, hsub_eq z, real_inner_smul_right, real_inner_smul_right] at hdet
    have hfac : (p.m)⁻¹ ^ 2 * (p.m)⁻¹ *
        (dist z (p.pt 1 (p.s.rail 1 g)) ^ 2 * ⟪nuR p g, q - p.pt 1 (p.s.rail 1 g)⟫ -
         dist q (p.pt 1 (p.s.rail 1 g)) ^ 2 * ⟪nuR p g, z - p.pt 1 (p.s.rail 1 g)⟫) < 0 := by linarith
    exact neg_of_mul_neg_right hfac (by positivity)
  rcases le_or_gt 0 c with hc_nn | hc_neg
  · exact no_support_of_blocker_det hsup hz hne hc_eq hc_nn hpos' hdet'
  · have : v - a • p.pt 1 (p.s.rail 1 g) = (-c) • (-nuR p g) := by rw [hc_eq]; module
    exact no_support_of_normal_neg hsup hne this (by linarith) (by rw [inner_neg_left]; linarith)

/-! ## 第六部分：归一化盒辅助、`l ≥ 1` 与根点 `p.exitSite` 闭合 -/

private lemma gam_mem_normGammaBox (p : Plan) {idx : ℕ} {gZ : ℤ}
    (hi : idx < 16) (hg_t : (gZ : ℝ) / SR ∈ times p.X)
    (hw : DT.Radial21.Window idx ((gZ : ℝ) / SR)) :
    (normGammaBox idx (Iv.ofIntScaled gZ)).mem (gam p ((gZ : ℝ) / SR)) := by
  have hu := upperIv_mem hi hg_t hw (Iv.mem_ofIntScaled gZ)
  obtain ⟨hH0, hH1⟩ := topH_mem p
  have hpos_d : 0 < dTptHIv.lo := by decide
  unfold gam normGammaBox
  rw [km_eq_inv_dTptH p]
  refine ⟨?_, ?_⟩
  · change (((upperIv idx (Iv.ofIntScaled gZ)).1.sub topH0Iv).div dTptHIv).mem
      ((dist p.T (p.s.rail 1 p.H))⁻¹ * (p.s.rail 1 ((gZ : ℝ) / SR) 0 - p.s.rail 1 p.H 0))
    rw [inv_mul_eq_div]
    exact Iv.mem_div_of_pos hpos_d (Iv.mem_sub hu.1 hH0) (dTptH_mem p)
  · change ((topH1Iv.sub (upperIv idx (Iv.ofIntScaled gZ)).2.1).div dTptHIv).mem
      ((dist p.T (p.s.rail 1 p.H))⁻¹ * (-(p.s.rail 1 ((gZ : ℝ) / SR) 1 - p.s.rail 1 p.H 1)))
    rw [inv_mul_eq_div, show -(p.s.rail 1 ((gZ : ℝ) / SR) 1 - p.s.rail 1 p.H 1) =
        p.s.rail 1 p.H 1 - p.s.rail 1 ((gZ : ℝ) / SR) 1 by ring]
    exact Iv.mem_div_of_pos hpos_d (Iv.mem_sub hH1 hu.2.1) (dTptH_mem p)

lemma zMid_mem_zMidNBox (p : Plan) :
    zMidNBox.mem (normP p (p.pt 1 (p.s.rail 1 ((gMidZ : ℝ) / SR)))) := by
  rw [normP_rep1_rail1 p]
  have hlo : (readSeg 13).m - segWZ ≤ gMidZ := by decide
  have hhi : gMidZ ≤ (readSeg 13).m + segWZ := by decide
  exact gam_mem_normGammaBox p (by decide)
    (range_subset_times p (by norm_num [gMidZ, SR, S]))
    (window_of_seg_bounds (by decide)
      (div_le_div_of_nonneg_right (by exact_mod_cast hlo) SR_pos.le)
      (div_le_div_of_nonneg_right (by exact_mod_cast hhi) SR_pos.le))

lemma zMid_fst_mem_pool (p : Plan) : p.pt 1 (p.s.rail 1 ((gMidZ : ℝ) / SR)) ∈ p.pool := by
  have hH := H_bounds p; have hG := G_bounds p
  exact rep1_upper_fst_mem_pool p ⟨by norm_num [gMidZ, SR, S]; linarith [hH.2],
                                   by norm_num [gMidZ, SR, S]; linarith [hG.1]⟩

lemma q0_mem_q0NBox (_p : Plan) :
    q0NBox.mem ((0.381308 * ((1.18 : ℝ) ^ 0)⁻¹) • dW0,
                0.381308 * ((1.18 : ℝ) ^ 0)⁻¹ * coeffW0 0) := by
  have hstep := Iv.mem_mul (inv118_mem 0) wW0_mem
  have hsig : (ivScaled17 (-19917340968779884)).mem (coeffW0 0) :=
    mem_ivScaled17 (by rw [coeffW0_0_eq]; norm_num)
  have h := shiftBox_mem zero_mem_zeroBox cosW0_mem sinW0_mem hstep hsig
  rw [zero_add, zero_add] at h
  have h1 : ((1.18 : ℝ) ^ (0 : Fin 5).val)⁻¹ * 0.381308 = 0.381308 * ((1.18 : ℝ) ^ 0)⁻¹ := by norm_num
  rw [h1] at h
  exact h

lemma rep1_upper_interior_vs_rw0_ge1 (p : Plan) {l : ℕ} (hl : 1 ≤ l)
    {g : ℝ} (hg : g ∈ Ioo p.H p.G) :
    Agrees p.built p.pool (p.rep 1 (p.s.rail 1 g, p.u g))
      (Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l) := by
  have hg_icc : g ∈ Icc p.H p.G := Ioo_subset_Icc_self hg
  set t := 0.381308 * ((1.18 : ℝ) ^ l)⁻¹
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  set s := sLen p g
  have hs_nn : 0 ≤ s := sLen_nonneg p hg_icc
  set σ := coeffW0 l
  have ⟨hσ_lo, hσ_hi⟩ := coeffW0_ge1_bounds hl
  rw [rep1_upper_eq_normSite p g, guardW0_eq_normSite p l]
  by_cases hsplit : s ≤ 1.25 * t
  · have hm := plan_m_pos p
    apply agrees_of_dist_ge
    have hnorm_sq := (chord_norm_sq_bounds p hg_icc).1
    have hdot_hi := (chord_dot_dW0_bounds p hg_icc).2
    have hdist_sq : dist (gam p g) (t • dW0) ^ 2 = ‖gam p g‖ ^ 2 - 2 * t * ⟪gam p g, dW0⟫ + t ^ 2 := by
      rw [dist_eq_norm, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
        dW0, norm_unitVec, mul_one, real_inner_smul_right]; ring
    have hgap : (s - t * σ) ^ 2 ≤ dist (gam p g) (t • dW0) ^ 2 := by
      rw [hdist_sq]
      change (0.999 * s) ^ 2 ≤ ‖gam p g‖ ^ 2 at hnorm_sq
      change ⟪gam p g, dW0⟫ ≤ 0.261 * s at hdot_hi
      have hst : s * t ≤ 1.25 * t ^ 2 := by nlinarith
      have hs2 : s ^ 2 ≤ 1.5625 * t ^ 2 := by nlinarith
      have hσ2 : σ ^ 2 ≤ (0.056 : ℝ) ^ 2 := by nlinarith
      nlinarith
    have hle : |t * σ - s| ≤ dist (gam p g) (t • dW0) := by
      have : |t * σ - s| ^ 2 ≤ dist (gam p g) (t • dW0) ^ 2 := by rw [sq_abs]; linarith
      nlinarith [abs_nonneg (t * σ - s), dist_nonneg (x := gam p g) (y := t • dW0)]
    have h1 : dist (p.W + p.m • gam p g) (p.W + p.m • (t • dW0)) = p.m * dist (gam p g) (t • dW0) := by
      rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hm, ← dist_eq_norm]
    have h2 : |(p.hw + p.m * (t * σ)) - (p.hw + p.m * s)| = p.m * |t * σ - s| := by
      rw [show (p.hw + p.m * (t * σ)) - (p.hw + p.m * s) = p.m * (t * σ - s) by ring, abs_mul, abs_of_pos hm]
    change |(p.hw + p.m * (t * σ)) - (p.hw + p.m * s)| ≤ dist (p.W + p.m • gam p g) (p.W + p.m • (t • dW0))
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left hle hm.le
  · push Not at hsplit
    rw [← rep1_upper_eq_normSite p g, ← guardW0_eq_normSite p l]
    intro a v hsup _
    exfalso
    set q := (Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1
    set z := (Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 (l - 1)).1
    have hq_norm : normP p q = t • dW0 := normP_guardW0 p l
    have hz_norm : normP p z = (1.18 * t) • dW0 := by
      rw [normP_guardW0 p (l - 1)]
      congr 1
      have hpow : (1.18 : ℝ) ^ l = 1.18 * (1.18 : ℝ) ^ (l - 1) := by
        cases l with | zero => omega | succ k => simp [pow_succ, mul_comm]
      dsimp only [t]; rw [hpow]; field_simp
    have hpos : 0 < ⟪nuR p g, normP p q - gam p g⟫ := by
      rw [hq_norm]; exact inner_nuR_q_pos p hg_icc ht_pos
    have hne : p.pt 1 (p.s.rail 1 g) ≠ q := by
      intro heq
      have : normP p q - gam p g = 0 := by rw [← heq, normP_rep1_rail1 p g, sub_self]
      rw [this, inner_zero_right] at hpos; linarith
    have hdet : blockDet (nuR p g) (gam p g) (normP p q) (normP p z) < 0 := by
      rw [hq_norm, hz_norm]
      have hid := blockDet_ray_eq (nuR p g) (gam p g) 0 dW0 (norm_unitVec (-0.054)) t 1.18
      simp only [zero_add, zero_sub] at hid
      rw [hid]
      have hneg_dot : ⟪-gam p g, dW0⟫ ≤ 0 := by rw [inner_neg_left]; linarith [(chord_dot_dW0_bounds p hg_icc).1]
      have ⟨ha_lo, ha_hi⟩ := alpha_bounds p hg_icc
      have ⟨hb_lo, hb_hi⟩ := beta_bounds p hg_icc
      have hnorm_lo := (chord_norm_sq_bounds p hg_icc).1
      have hnorm_eq : dist (0 : P) (gam p g) ^ 2 = ‖gam p g‖ ^ 2 := by rw [dist_zero_left]
      rw [hnorm_eq]
      have hterm1 : 2 * ⟪-gam p g, dW0⟫ * ⟪nuR p g, -gam p g⟫ ≤ 0 := by nlinarith
      have hinner_neg : -(0.999 : ℝ) ^ 2 * 0.965 * s ^ 2 + 2.18 * 0.028 * s * t + 1.18 * 0.974 * t ^ 2 < 0 := by
        nlinarith [sq_nonneg s, sq_nonneg t]
      have hfac_neg : 2 * ⟪-gam p g, dW0⟫ * ⟪nuR p g, -gam p g⟫ - ‖gam p g‖ ^ 2 * ⟪nuR p g, dW0⟫ +
          (1.18 + 1) * t * ⟪nuR p g, -gam p g⟫ + 1.18 * t ^ 2 * ⟪nuR p g, dW0⟫ < 0 := by nlinarith
      nlinarith
    exact no_support_rep1_upper_of_blockDet_neg p hg (rw0_guard_fst_mem_pool p (l - 1)) hne hpos hdet hsup

theorem Y_vs_rw0_ge1 (p : Plan) {l : ℕ} (hl : 1 ≤ l) :
    Agrees p.built p.pool (p.rep 1 p.topSite)
      (Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l) := by
  set t := 0.381308 * ((1.18 : ℝ) ^ l)⁻¹
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have ht_hi : t ≤ 0.3232 := by
    have h1 := inv_pow_118_antitone hl
    dsimp only [t]; norm_num at h1; linarith
  have htMax_mem : (⟨0, 32320000000000000000⟩ : Iv).mem t := by
    simp only [Iv.mem, SR, S]; constructor <;> linarith
  set y := normP p (p.rep 1 p.topSite).1
  set zm := normP p (p.pt 1 (p.s.rail 1 ((gMidZ : ℝ) / SR)))
  set d := dW0
  have hym : YnPBox.mem y := ⟨(Yn_mem p).1, (Yn_mem p).2.1⟩
  have hzm : zMidNBox.mem zm := zMid_mem_zMidNBox p
  have hdm : dW0PBox.mem d := ⟨cosW0_mem, sinW0_mem⟩
  have hqp_mem := Iv.mem_sub (Iv.mem_mul hdm.1 hym.2) (Iv.mem_mul hdm.2 hym.1)
  have ht1 : 0 < turn y (t • d) ((1.18 * t) • d) := by
    have hlo : 0 < (((dW0PBox.1.mul YnPBox.2).sub (dW0PBox.2.mul YnPBox.1)).lo : ℝ) / SR :=
      div_pos (by exact_mod_cast of_decide_eq_true check_Y_cross_d_pos) SR_pos
    have hpos_c : 0 < d 0 * y 1 - d 1 * y 0 := hlo.trans_le hqp_mem.1
    have heq : turn y (t • d) ((1.18 * t) • d) = 0.18 * t * (d 0 * y 1 - d 1 * y 0) := by
      unfold turn; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rw [heq]; positivity
  have ht0_mem := Iv.mem_sub (Iv.mem_mul hym.2 hzm.1) (Iv.mem_mul hym.1 hzm.2)
  have ht1_mem := Iv.mem_sub (Iv.mem_mul hdm.1 (Iv.mem_sub hzm.2 hym.2))
                             (Iv.mem_mul hdm.2 (Iv.mem_sub hzm.1 hym.1))
  have ht2 : turn y (t • d) zm < 0 := by
    have hchk : decide (((YnPBox.2.mul zMidNBox.1).sub (YnPBox.1.mul zMidNBox.2)).hi < 0) = true ∧
                decide ((((YnPBox.2.mul zMidNBox.1).sub (YnPBox.1.mul zMidNBox.2)).add
                  ((⟨0, 32320000000000000000⟩ : Iv).mul
                    ((dW0PBox.1.mul (zMidNBox.2.sub YnPBox.2)).sub (dW0PBox.2.mul (zMidNBox.1.sub YnPBox.1))))).hi < 0) = true :=
      Bool.and_eq_true_iff.mp check_Y_turn_zMid
    have hu_mem := Iv.mem_add ht0_mem (Iv.mem_mul htMax_mem ht1_mem)
    have hu_neg : (y 1 * zm 0 - y 0 * zm 1) + t * (d 0 * (zm 1 - y 1) - d 1 * (zm 0 - y 0)) < 0 :=
      hu_mem.2.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast of_decide_eq_true hchk.2) SR_pos)
    have heq : turn y (t • d) zm = (y 1 * zm 0 - y 0 * zm 1) + t * (d 0 * (zm 1 - y 1) - d 1 * (zm 0 - y 0)) := by
      unfold turn; simp only [PiLp.smul_apply, smul_eq_mul]; ring
    rwa [heq]
  have hinc : inc y (t • d) ((1.18 * t) • d) zm < 0 := by
    have hlam_mem : (⟨118000000000000000000, 118000000000000000000⟩ : Iv).mem (1.18 : ℝ) := by
      simp only [Iv.mem, SR, S]; norm_num
    have hdyx := Iv.mem_sub hym.1 hzm.1
    have hdyy := Iv.mem_sub hym.2 hzm.2
    have hcpm0 := Iv.mem_add (Iv.mem_mul hdyx (Iv.mem_neg hzm.1)) (Iv.mem_mul hdyy (Iv.mem_neg hzm.2))
    have hcpm1 := Iv.mem_add (Iv.mem_mul hdyx hdm.1) (Iv.mem_mul hdyy hdm.2)
    have hyd := Iv.mem_add (Iv.mem_mul hdm.1 hym.1) (Iv.mem_mul hdm.2 hym.2)
    have hv_mem := Iv.mem_sub
      (Iv.mem_mul hqp_mem (Iv.mem_add hcpm0 (Iv.mem_mul htMax_mem hcpm1)))
      (Iv.mem_mul (Iv.mem_add ht0_mem (Iv.mem_mul htMax_mem ht1_mem))
        (Iv.mem_add (Iv.mem_neg hyd) (Iv.mem_mul hlam_mem htMax_mem)))
    have hneg_inner := hv_mem.2.trans_lt
      (div_neg_of_neg_of_pos (by exact_mod_cast of_decide_eq_true check_Y_inc_iv) SR_pos)
    have hd1 : d 0 ^ 2 + d 1 ^ 2 = 1 := by
      have : ‖d‖ ^ 2 = 1 := by dsimp only [d, dW0]; rw [norm_unitVec]; norm_num
      rwa [norm_sq_eq] at this
    have hinc_eq : inc y (t • d) ((1.18 * t) • d) zm =
        0.18 * t * ((d 0 * y 1 - d 1 * y 0) * ((y 0 - zm 0) * (-zm 0) + (y 1 - zm 1) * (-zm 1) +
          t * ((y 0 - zm 0) * d 0 + (y 1 - zm 1) * d 1)) -
          ((y 1 * zm 0 - y 0 * zm 1) + t * (d 0 * (zm 1 - y 1) - d 1 * (zm 0 - y 0))) *
          (-(d 0 * y 0 + d 1 * y 1) + 1.18 * t)) := by
      rw [inc_by_dot_local]; unfold turn
      simp only [PiLp.smul_apply, smul_eq_mul]
      linear_combination -(0.18 * 1.18 * t ^ 2 *
        (y 1 * zm 0 - y 0 * zm 1 + t * (d 0 * (zm 1 - y 1) - d 1 * (zm 0 - y 0)))) * hd1
    rw [hinc_eq]; exact mul_neg_of_pos_of_neg (by positivity) hneg_inner
  have hm := plan_m_pos p
  have hprev : normP p (Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 (l - 1)).1 = (1.18 * t) • d := by
    rw [normP_guardW0 p (l - 1)]; congr 1
    have hpow : (1.18 : ℝ) ^ l = 1.18 * (1.18 : ℝ) ^ (l - 1) := by
      cases l with | zero => omega | succ k => simp [pow_succ, mul_comm]
    dsimp only [t]; rw [hpow]; field_simp
  have hcur := normP_guardW0 p l
  have hf := four_translate_scale (K := p.pool) (a := (1.18 * t) • d) (b := zm) (p := y) (q := t • d)
    hm
    (by rw [← hprev, normP, smul_smul, mul_inv_cancel₀ hm.ne', one_smul, add_sub_cancel]; exact rw0_guard_fst_mem_pool p (l - 1))
    (by change p.W + p.m • normP p _ ∈ p.pool; unfold normP; rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul, add_sub_cancel]; exact zMid_fst_mem_pool p)
    ht1 ht2 hinc
  apply agrees_of_four
  have hy_eq : p.W + p.m • y = (p.rep 1 p.topSite).1 := by
    change p.W + p.m • normP p _ = _; unfold normP; rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul, add_sub_cancel]
  have hq_eq : p.W + p.m • (t • d) = (Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 := by
    rw [← hcur, normP, smul_smul, mul_inv_cancel₀ hm.ne', one_smul, add_sub_cancel]
  rwa [hy_eq, hq_eq] at hf

/-! ## 第七部分：`l = 0` 与根点 `p.exitSite` 闭合 -/

private lemma checkSqrtCBounds_sound {xIv : Iv} {cLoZ cHiZ : ℤ} {x : ℝ}
    (hc : checkSqrtCBounds xIv cLoZ cHiZ = true) (hx : xIv.mem x) (hx_lt : x ^ 2 < 1) :
    (⟨cLoZ, cHiZ⟩ : Iv).mem (sqrt (1 - x ^ 2)) := by
  simp only [checkSqrtCBounds, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hlo_nn, hlo_hi⟩, hsq_lo⟩, hsq_hi⟩ := hc
  have h1x := Iv.mem_sub oneIv_mem (Iv.mem_sq hx)
  have hsr_nn : 0 ≤ sqrt (1 - x ^ 2) := sqrt_nonneg _
  have hsr_sq : sqrt (1 - x ^ 2) ^ 2 = 1 - x ^ 2 := sq_sqrt (by linarith)
  refine ⟨?_, ?_⟩
  · have h1 : ((cLoZ : ℝ) / SR) ^ 2 ≤ 1 - x ^ 2 := by
      have hc1 : (cLoZ : ℝ) ^ 2 ≤ ((oneIv.sub xIv.sq).lo : ℝ) * SR := by
        rw [sq]; unfold SR; exact_mod_cast hsq_lo
      have : ((cLoZ : ℝ) / SR) ^ 2 ≤ ((oneIv.sub xIv.sq).lo : ℝ) / SR := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos SR_pos) SR_pos]; nlinarith [SR_pos]
      exact this.trans h1x.1
    have hnn : 0 ≤ (cLoZ : ℝ) / SR := div_nonneg (by exact_mod_cast hlo_nn) SR_pos.le
    nlinarith
  · have h2 : 1 - x ^ 2 ≤ ((cHiZ : ℝ) / SR) ^ 2 := by
      have hc1 : ((oneIv.sub xIv.sq).hi : ℝ) * SR ≤ (cHiZ : ℝ) ^ 2 := by
        rw [sq]; unfold SR; exact_mod_cast hsq_hi
      have : ((oneIv.sub xIv.sq).hi : ℝ) / SR ≤ ((cHiZ : ℝ) / SR) ^ 2 := by
        rw [div_pow, div_le_div_iff₀ SR_pos (sq_pos_of_pos SR_pos)]; nlinarith [SR_pos]
      exact h1x.2.trans this
    have hnn : 0 ≤ (cHiZ : ℝ) / SR := div_nonneg (by exact_mod_cast (hlo_nn.trans hlo_hi)) SR_pos.le
    nlinarith

private lemma checkBlockDetNegZ_sound {bnu bp bq bz : PBox} {nu pt q z : P}
    (hc : checkBlockDetNegZ bnu bp bq bz = true)
    (hn : bnu.mem nu) (hp : bp.mem pt) (hq : bq.mem q) (hz : bz.mem z) :
    blockDet nu pt q z < 0 := by
  unfold checkBlockDetNegZ at hc
  have dqx := (ZIv.mem_ofIv hq.1).sub (ZIv.mem_ofIv hp.1)
  have dqy := (ZIv.mem_ofIv hq.2).sub (ZIv.mem_ofIv hp.2)
  have dzx := (ZIv.mem_ofIv hz.1).sub (ZIv.mem_ofIv hp.1)
  have dzy := (ZIv.mem_ofIv hz.2).sub (ZIv.mem_ofIv hp.2)
  have nux := ZIv.mem_ofIv hn.1
  have nuy := ZIv.mem_ofIv hn.2
  have iq := (nux.mul dqx).add (nuy.mul dqy)
  have iz := (nux.mul dzx).add (nuy.mul dzy)
  have lq := dqx.sq.add dqy.sq
  have lz := dzx.sq.add dzy.sq
  have hneg := ((lz.mul iq).sub (lq.mul iz)).negB hc
  unfold blockDet
  rw [dist_sq_eq z pt, dist_sq_eq q pt, dot2, dot2]
  simp only [PiLp.sub_apply]
  apply neg_of_mul_neg_right _ (show (0 : ℝ) ≤ SR ^ 4 by positivity)
  linarith

private lemma nuAtBox_sound (p : Plan) {gZ : ℤ} {xIv cIv : Iv}
    (hg_t : (gZ : ℝ) / SR ∈ times p.X)
    (hx : xIv.mem (p.s.x ((gZ : ℝ) / SR)))
    (hc : cIv.mem (p.s.c ((gZ : ℝ) / SR))) :
    (nuAtBox gZ xIv cIv).mem (nuR p ((gZ : ℝ) / SR)) := by
  have hg_np : (gZ : ℝ) / SR ≤ 0 := by linarith [hg_t.2]
  have hcg := Iv.mem_cosMac (Iv.mem_ofIntScaled gZ)
  have hsg := Iv.mem_sinMacNeg hg_np (Iv.mem_ofIntScaled gZ)
  obtain ⟨e0, e1⟩ := nuR_coords_explicit p hg_t
  unfold nuAtBox
  refine ⟨?_, ?_⟩
  · rw [e0]; exact Iv.mem_sub (Iv.mem_mul hcg hc) (Iv.mem_mul hsg hx)
  · rw [e1]; exact Iv.mem_neg (Iv.mem_add (Iv.mem_mul hsg hc) (Iv.mem_mul hcg hx))

private lemma checkEx4CertSeg_sound (p : Plan) {s : Ex4CertSeg}
    (hs : checkEx4CertSeg s = true) {g : ℝ}
    (hg : g ∈ Ioo p.H p.G) (hgab : g ∈ Icc ((s.aZ : ℝ) / SR) ((s.bZ : ℝ) / SR)) :
    Agrees p.built p.pool (p.rep 1 (p.s.rail 1 g, p.u g))
      (Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0) := by
  simp only [checkEx4CertSeg, Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hi, hlt⟩, haX⟩, hbEnd⟩, hloSeg⟩, hhiSeg⟩, hca⟩, hcb⟩, hdetZ⟩ := hs
  have hg_icc : g ∈ Icc p.H p.G := Ioo_subset_Icc_self hg
  set sc := readSeg s.idx
  have hsc : segs[s.idx]? = some sc := readSeg_some hi
  have ha_le_b : (s.aZ : ℝ) / SR ≤ (s.bZ : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlt.le) SR_pos.le
  have ha_lo : ((sc.m - segWZ : ℤ) : ℝ) / SR ≤ (s.aZ : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hloSeg) SR_pos.le
  have hb_hi : (s.bZ : ℝ) / SR ≤ ((sc.m + segWZ : ℤ) : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hhiSeg) SR_pos.le
  have hXt := DT.Anchored19.dottie_X_tight p.ideal.sel.a.hx p.ideal.sel.a.eq
  have ha_ge_lo : (-0.39900 : ℝ) ≤ (s.aZ : ℝ) / SR :=
    (by norm_num [SR, S] : (-0.39900 : ℝ) ≤ (-39900000000000000000 : ℝ) / SR).trans
      (div_le_div_of_nonneg_right (show (-39900000000000000000 : ℝ) ≤ (s.aZ : ℝ) by exact_mod_cast haX) SR_pos.le)
  have ha_ge_X : -p.X ≤ (s.aZ : ℝ) / SR := by
    have hXlo : (0.739 : ℝ) ≤ p.X :=
      (by norm_num [XLoZ, SR, S] : (0.739 : ℝ) ≤ (XLoZ : ℝ) / SR).trans hXt.1
    linarith
  have hb_le_top : (s.bZ : ℝ) / SR ≤ -0.28390 :=
    (div_le_div_of_nonneg_right (show (s.bZ : ℝ) ≤ (-28390000000000000000 : ℝ) by exact_mod_cast hbEnd) SR_pos.le).trans (by norm_num [SR, S])
  have hb_le_end : (s.bZ : ℝ) / SR ≤ -0.283 := by linarith
  have ha_t : (s.aZ : ℝ) / SR ∈ times p.X := ⟨ha_ge_X, ha_le_b.trans hb_le_end⟩
  have hb_t : (s.bZ : ℝ) / SR ∈ times p.X := ⟨ha_ge_X.trans ha_le_b, hb_le_end⟩
  have hg_t : g ∈ times p.X := first_subset_times p (short_subset_first p hg_icc)
  have hwa := window_of_seg_bounds hi ha_lo (ha_le_b.trans hb_hi)
  have hwb := window_of_seg_bounds hi (ha_lo.trans ha_le_b) hb_hi
  have ha_x := DT.Lean21A.ideal_seg_x_bounds p.ideal s.idx hi sc hsc ha_lo (ha_le_b.trans hb_hi) ha_t.1 ha_t.2
  have hb_x := DT.Lean21A.ideal_seg_x_bounds p.ideal s.idx hi sc hsc (ha_lo.trans ha_le_b) hb_hi hb_t.1 hb_t.2
  have hua := Iv.mem_sub (Iv.mem_ofIntScaled s.aZ) (Iv.mem_ofIntScaled sc.m)
  have hub := Iv.mem_sub (Iv.mem_ofIntScaled s.bZ) (Iv.mem_ofIntScaled sc.m)
  set xaIv : Iv := ⟨(evalZIv sc.pLo ((Iv.ofIntScaled s.aZ).sub (Iv.ofIntScaled sc.m))).lo,
                    (evalZIv sc.pHi ((Iv.ofIntScaled s.aZ).sub (Iv.ofIntScaled sc.m))).hi⟩
  set xbIv : Iv := ⟨(evalZIv sc.pLo ((Iv.ofIntScaled s.bZ).sub (Iv.ofIntScaled sc.m))).lo,
                    (evalZIv sc.pHi ((Iv.ofIntScaled s.bZ).sub (Iv.ofIntScaled sc.m))).hi⟩
  have hxa_mem : xaIv.mem (p.s.x ((s.aZ : ℝ) / SR)) :=
    ⟨(mem_evalZIv sc.pLo _ hua).1.trans ha_x.2.1, ha_x.2.2.trans (mem_evalZIv sc.pHi _ hua).2⟩
  have hxb_mem : xbIv.mem (p.s.x ((s.bZ : ℝ) / SR)) :=
    ⟨(mem_evalZIv sc.pLo _ hub).1.trans hb_x.2.1, hb_x.2.2.trans (mem_evalZIv sc.pHi _ hub).2⟩
  have hca_mem := checkSqrtCBounds_sound hca hxa_mem (by
    have := p.s.one_sub_x_sq_pos (Ioo_subset_Icc_self (valid ha_t)); linarith)
  have hcb_mem := checkSqrtCBounds_sound hcb hxb_mem (by
    have := p.s.one_sub_x_sq_pos (Ioo_subset_Icc_self (valid hb_t)); linarith)
  have hnua := nuAtBox_sound p ha_t hxa_mem hca_mem
  have hnub := nuAtBox_sound p hb_t hxb_mem hcb_mem
  have ha_rng : (s.aZ : ℝ) / SR ∈ Icc (-0.39900 : ℝ) (-0.28390) :=
    ⟨ha_ge_lo, ha_le_b.trans hb_le_top⟩
  have hb_rng : (s.bZ : ℝ) / SR ∈ Icc (-0.39900 : ℝ) (-0.28390) :=
    ⟨ha_rng.1.trans ha_le_b, hb_le_top⟩
  have hg_rng : g ∈ Icc (-0.39900 : ℝ) (-0.28390) := ⟨ha_rng.1.trans hgab.1, hgab.2.trans hb_rng.2⟩
  have hθ_mono := (theta1_strictMono_range p).monotoneOn
  have hθa_le : p.s.normalAngle 1 ((s.aZ : ℝ) / SR) ≤ p.s.normalAngle 1 g := hθ_mono ha_rng hg_rng hgab.1
  have hθ_le_b : p.s.normalAngle 1 g ≤ p.s.normalAngle 1 ((s.bZ : ℝ) / SR) := hθ_mono hg_rng hb_rng hgab.2
  have hθa_b := theta1_bounds_range p ha_rng
  have hθb_b := theta1_bounds_range p hb_rng
  let nuRng : PBox := (⟨(nuAtBox s.bZ xbIv ⟨s.cbLoZ, s.cbHiZ⟩).1.lo,
                        (nuAtBox s.aZ xaIv ⟨s.caLoZ, s.caHiZ⟩).1.hi⟩,
                       ⟨(nuAtBox s.bZ xbIv ⟨s.cbLoZ, s.cbHiZ⟩).2.lo,
                        (nuAtBox s.aZ xaIv ⟨s.caLoZ, s.caHiZ⟩).2.hi⟩)
  have hnu_rng : nuRng.mem (nuR p g) := by
    obtain ⟨n0a, n1a⟩ := nuR_coords p ((s.aZ : ℝ) / SR)
    obtain ⟨n0b, n1b⟩ := nuR_coords p ((s.bZ : ℝ) / SR)
    obtain ⟨n0g, n1g⟩ := nuR_coords p g
    have hc1 : cos (p.s.normalAngle 1 ((s.bZ : ℝ) / SR)) ≤ cos (p.s.normalAngle 1 g) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three]) hθ_le_b
    have hc2 : cos (p.s.normalAngle 1 g) ≤ cos (p.s.normalAngle 1 ((s.aZ : ℝ) / SR)) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three]) hθa_le
    have hs1 : sin (p.s.normalAngle 1 g) ≤ sin (p.s.normalAngle 1 ((s.bZ : ℝ) / SR)) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]) hθ_le_b
    have hs2 : sin (p.s.normalAngle 1 ((s.aZ : ℝ) / SR)) ≤ sin (p.s.normalAngle 1 g) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]) hθa_le
    have h0lo : (nuAtBox s.bZ xbIv ⟨s.cbLoZ, s.cbHiZ⟩).1.lo / SR ≤ nuR p g 0 :=
      hnub.1.1.trans (by rw [n0b, n0g]; exact hc1)
    have h0hi : nuR p g 0 ≤ (nuAtBox s.aZ xaIv ⟨s.caLoZ, s.caHiZ⟩).1.hi / SR :=
      le_trans (by rw [n0g, n0a]; exact hc2) hnua.1.2
    have h1lo : (nuAtBox s.bZ xbIv ⟨s.cbLoZ, s.cbHiZ⟩).2.lo / SR ≤ nuR p g 1 :=
      hnub.2.1.trans (by rw [n1b, n1g]; linarith)
    have h1hi : nuR p g 1 ≤ (nuAtBox s.aZ xaIv ⟨s.caLoZ, s.caHiZ⟩).2.hi / SR :=
      le_trans (by rw [n1g, n1a]; linarith) hnua.2.2
    exact ⟨⟨h0lo, h0hi⟩, ⟨h1lo, h1hi⟩⟩
  have hga := gam_mem_normGammaBox p hi ha_t hwa
  have hgb := gam_mem_normGammaBox p hi hb_t hwb
  have hxm := (plan_upper_x_strictMono_times p).monotoneOn
  have hym := (plan_upper_y_strictAnti_times p).antitoneOn
  have hkm := km_pos p
  have hgam_rng : (normGammaRangeBox s.idx (Iv.ofIntScaled s.aZ) (Iv.ofIntScaled s.bZ)).mem (gam p g) := by
    have gx_lo : gam p ((s.aZ : ℝ) / SR) 0 ≤ gam p g 0 := by
      unfold gam; simp only [PiLp.smul_apply, smul_eq_mul, conjY_apply_zero, PiLp.sub_apply]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hxm ha_t hg_t hgab.1) _) hkm.le
    have gx_hi : gam p g 0 ≤ gam p ((s.bZ : ℝ) / SR) 0 := by
      unfold gam; simp only [PiLp.smul_apply, smul_eq_mul, conjY_apply_zero, PiLp.sub_apply]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hxm hg_t hb_t hgab.2) _) hkm.le
    have gy_lo : gam p ((s.aZ : ℝ) / SR) 1 ≤ gam p g 1 := by
      unfold gam; simp only [PiLp.smul_apply, smul_eq_mul, conjY_apply_one, PiLp.sub_apply]
      exact mul_le_mul_of_nonneg_left (by linarith [hym ha_t hg_t hgab.1]) hkm.le
    have gy_hi : gam p g 1 ≤ gam p ((s.bZ : ℝ) / SR) 1 := by
      unfold gam; simp only [PiLp.smul_apply, smul_eq_mul, conjY_apply_one, PiLp.sub_apply]
      exact mul_le_mul_of_nonneg_left (by linarith [hym hg_t hb_t hgab.2]) hkm.le
    exact ⟨⟨hga.1.1.trans gx_lo, gx_hi.trans hgb.1.2⟩,
           ⟨hga.2.1.trans gy_lo, gy_hi.trans hgb.2.2⟩⟩
  have hq0_mem : q0PBox.mem (normP p (Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0).1) := by
    rw [normP_guardW0 p 0]; exact ⟨(q0_mem_q0NBox p).1, (q0_mem_q0NBox p).2.1⟩
  have hex4_mem : ex4PBox.mem (normP p (p.extra 4).1) := by
    rw [normP_extra p 4]; exact ⟨(extra_mem_extraBox 4).1, (extra_mem_extraBox 4).2.1⟩
  have hdet := checkBlockDetNegZ_sound hdetZ hnu_rng hgam_rng hq0_mem hex4_mem
  have hpos : 0 < ⟪nuR p g, normP p (Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0).1 - gam p g⟫ := by
    rw [normP_guardW0 p 0]; exact inner_nuR_q_pos p hg_icc (by positivity)
  have hne : p.pt 1 (p.s.rail 1 g) ≠ (Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0).1 := by
    intro heq
    have : normP p (Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0).1 - gam p g = 0 := by
      rw [← heq, normP_rep1_rail1 p g, sub_self]
    rw [this, inner_zero_right] at hpos; linarith
  intro a v hsup _
  exact (no_support_rep1_upper_of_blockDet_neg p hg (extra_fst_mem_pool p 4) hne hpos hdet hsup).elim

theorem rw0_guard0_tiles_rep1_upper_interior (p : Plan) {g : ℝ} (hg : g ∈ Ioo p.H p.G) :
    Agrees p.built p.pool (p.rep 1 (p.s.rail 1 g, p.u g))
      (Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0) := by
  have hg_icc : g ∈ Icc p.H p.G := Ioo_subset_Icc_self hg
  have hH := H_bounds p; have hG := G_bounds p
  by_cases hsp : g ≤ (gSplitZ : ℝ) / SR
  · have hsp_short : (gSplitZ : ℝ) / SR ∈ Icc p.H p.G :=
      ⟨by norm_num [gSplitZ, SR, S]; linarith [hH.2], by norm_num [gSplitZ, SR, S]; linarith [hG.1]⟩
    have hsp_t := first_subset_times p (short_subset_first p hsp_short)
    have hslo : (readSeg 13).m - segWZ ≤ gSplitZ := by decide
    have hshi : gSplitZ ≤ (readSeg 13).m + segWZ := by decide
    have hws : DT.Radial21.Window 13 ((gSplitZ : ℝ) / SR) :=
      window_of_seg_bounds (by decide)
        (div_le_div_of_nonneg_right (by exact_mod_cast hslo) SR_pos.le)
        (div_le_div_of_nonneg_right (by exact_mod_cast hshi) SR_pos.le)
    have hu := upperIv_mem (by decide) hsp_t hws (Iv.mem_ofIntScaled gSplitZ)
    obtain ⟨hH0, hH1⟩ := topH_mem p
    have htopHL : (lHTightIv.add rhoHTightIv).mem (p.u p.H) := by
      have hlabel : p.u p.H = Ht p p.H + rho p p.H := (labels (goodH p).1).1
      rw [hlabel]; exact Iv.mem_add (lH_tight_mem p) (rhoH_tight_mem p)
    have hpos_d : 0 < dTptHIv.lo := by decide
    have hsm : sSplitNBox.mem (gam p ((gSplitZ : ℝ) / SR), sLen p ((gSplitZ : ℝ) / SR)) := by
      unfold sSplitNBox
      refine ⟨?_, ?_, ?_⟩
      · change (((upperIv 13 (Iv.ofIntScaled gSplitZ)).1.sub topH0Iv).div dTptHIv).mem (gam p ((gSplitZ : ℝ) / SR) 0)
        unfold gam; rw [km_eq_inv_dTptH p]
        simp only [PiLp.smul_apply, smul_eq_mul, conjY_apply_zero, PiLp.sub_apply, inv_mul_eq_div]
        exact Iv.mem_div_of_pos hpos_d (Iv.mem_sub hu.1 hH0) (dTptH_mem p)
      · change ((topH1Iv.sub (upperIv 13 (Iv.ofIntScaled gSplitZ)).2.1).div dTptHIv).mem (gam p ((gSplitZ : ℝ) / SR) 1)
        unfold gam; rw [km_eq_inv_dTptH p]
        simp only [PiLp.smul_apply, smul_eq_mul, conjY_apply_one, PiLp.sub_apply, inv_mul_eq_div]
        rw [show -(p.s.rail 1 ((gSplitZ : ℝ) / SR) 1 - p.s.rail 1 p.H 1) =
            p.s.rail 1 p.H 1 - p.s.rail 1 ((gSplitZ : ℝ) / SR) 1 by ring]
        exact Iv.mem_div_of_pos hpos_d (Iv.mem_sub hH1 hu.2.1) (dTptH_mem p)
      · change (((upperIv 13 (Iv.ofIntScaled gSplitZ)).2.2.sub (lHTightIv.add rhoHTightIv)).div dTptHIv).mem (sLen p ((gSplitZ : ℝ) / SR))
        unfold sLen; rw [km_eq_inv_dTptH p, inv_mul_eq_div]
        exact Iv.mem_div_of_pos hpos_d (Iv.mem_sub hu.2.2 htopHL) (dTptH_mem p)
    set q0n := (0.381308 * ((1.18 : ℝ) ^ 0)⁻¹) • dW0
    set hq0n := 0.381308 * ((1.18 : ℝ) ^ 0)⁻¹ * coeffW0 0
    have hd_sp : |hq0n - sLen p ((gSplitZ : ℝ) / SR)| ≤ dist (gam p ((gSplitZ : ℝ) / SR)) q0n :=
      @checkDistZ_sound sSplitNBox q0NBox (gam p ((gSplitZ : ℝ) / SR), sLen p ((gSplitZ : ℝ) / SR))
        (q0n, hq0n) check_dist_split_q0 hsm (q0_mem_q0NBox p)
    have hq0_neg : hq0n < 0 := by dsimp only [hq0n]; rw [coeffW0_0_eq]; norm_num
    have hs_sp_nn := sLen_nonneg p hsp_short
    have hdiff_sp : sLen p ((gSplitZ : ℝ) / SR) - hq0n ≤ dist (gam p ((gSplitZ : ℝ) / SR)) q0n := by
      rwa [abs_of_neg (by linarith : hq0n - sLen p ((gSplitZ : ℝ) / SR) < 0), neg_sub] at hd_sp
    have htri := dist_triangle (gam p ((gSplitZ : ℝ) / SR)) (gam p g) q0n
    have hch := chord_dist_le_sLen_diff p hg_icc hsp_short hsp
    rw [dist_comm (gam p ((gSplitZ : ℝ) / SR)) (gam p g)] at htri
    have hle_g : |hq0n - sLen p g| ≤ dist (gam p g) q0n := by
      have hs_g_nn := sLen_nonneg p hg_icc
      rw [abs_of_neg (by linarith : hq0n - sLen p g < 0), neg_sub]
      linarith
    rw [rep1_upper_eq_normSite p g, guardW0_eq_normSite p 0]
    have hm := plan_m_pos p
    apply agrees_of_dist_ge
    have h1 : dist (p.W + p.m • gam p g) (p.W + p.m • q0n) = p.m * dist (gam p g) q0n := by
      rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hm, ← dist_eq_norm]
    have h2 : |(p.hw + p.m * hq0n) - (p.hw + p.m * sLen p g)| = p.m * |hq0n - sLen p g| := by
      rw [show (p.hw + p.m * hq0n) - (p.hw + p.m * sLen p g) = p.m * (hq0n - sLen p g) by ring, abs_mul, abs_of_pos hm]
    change |(p.hw + p.m * hq0n) - (p.hw + p.m * sLen p g)| ≤ dist (p.W + p.m • gam p g) (p.W + p.m • q0n)
    rw [h1, h2]; exact mul_le_mul_of_nonneg_left hle_g hm.le
  · push Not at hsp
    have hcov : ∃ s ∈ ex4CertSegs, g ∈ Icc ((s.aZ : ℝ) / SR) ((s.bZ : ℝ) / SR) := by
      by_cases c1 : g ≤ -0.35620
      · exact ⟨ex4CertSegs[0]'(by decide), by simp [ex4CertSegs], by constructor <;> (norm_num [ex4CertSegs, gSplitZ, SR, S] at hsp ⊢; linarith)⟩
      by_cases c2 : g ≤ -0.35550
      · exact ⟨ex4CertSegs[1]'(by decide), by simp [ex4CertSegs], by constructor <;> (norm_num [ex4CertSegs, SR, S]; linarith)⟩
      by_cases c3 : g ≤ -0.354215
      · exact ⟨ex4CertSegs[2]'(by decide), by simp [ex4CertSegs], by constructor <;> (norm_num [ex4CertSegs, SR, S]; linarith)⟩
      by_cases c4 : g ≤ -0.35200
      · exact ⟨ex4CertSegs[3]'(by decide), by simp [ex4CertSegs], by constructor <;> (norm_num [ex4CertSegs, SR, S]; linarith)⟩
      by_cases c5 : g ≤ -0.34800
      · exact ⟨ex4CertSegs[4]'(by decide), by simp [ex4CertSegs], by constructor <;> (norm_num [ex4CertSegs, SR, S]; linarith)⟩
      by_cases c6 : g ≤ -0.33996
      · exact ⟨ex4CertSegs[5]'(by decide), by simp [ex4CertSegs], by constructor <;> (norm_num [ex4CertSegs, SR, S]; linarith)⟩
      by_cases c7 : g ≤ -0.32600
      · exact ⟨ex4CertSegs[6]'(by decide), by simp [ex4CertSegs], by constructor <;> (norm_num [ex4CertSegs, SR, S]; linarith)⟩
      by_cases c8 : g ≤ -0.31145
      · exact ⟨ex4CertSegs[7]'(by decide), by simp [ex4CertSegs], by constructor <;> (norm_num [ex4CertSegs, SR, S]; linarith)⟩
      · exact ⟨ex4CertSegs[8]'(by decide), by simp [ex4CertSegs], by constructor <;> (norm_num [ex4CertSegs, SR, S]; linarith [hg.2, hG.2])⟩
    obtain ⟨s, hsm, hgab⟩ := hcov
    exact checkEx4CertSeg_sound p ((List.all_eq_true.mp check_ex4_all) s hsm) hg hgab

theorem Y_vs_rw0_zero (p : Plan) :
    Agrees p.built p.pool (p.rep 1 p.topSite)
      (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0) := by
  have hm := plan_m_pos p
  have hy_eq : p.W + p.m • normP p (p.rep 1 p.topSite).1 = (p.rep 1 p.topSite).1 := by
    unfold normP; rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul, add_sub_cancel]
  have hq_eq : p.W + p.m • ((0.381308 * ((1.18 : ℝ) ^ 0)⁻¹) • dW0) =
      (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0).1 := by
    rw [← normP_guardW0 p 0]; unfold normP; rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul, add_sub_cancel]
  have hf := agrees_norm_of_checkFourZ p (W := p.pool)
    (hx := ((p.rep 1 p.topSite).2 - p.hw) / p.m)
    (hy := 0.381308 * ((1.18 : ℝ) ^ 0)⁻¹ * coeffW0 0)
    check_four_Y_q0
    ⟨(Yn_mem p).1, (Yn_mem p).2.1⟩
    ⟨(q0_mem_q0NBox p).1, (q0_mem_q0NBox p).2.1⟩
    ⟨(extra_mem_extraBox 4).1, (extra_mem_extraBox 4).2.1⟩
    (zMid_mem_zMidNBox p)
    (by rw [← normP_extra p 4]; unfold normP; rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul, add_sub_cancel]; exact extra_fst_mem_pool p 4)
    (by unfold normP; rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul, add_sub_cancel]; exact zMid_fst_mem_pool p)
  have hs1 : normSite p (normP p (p.rep 1 p.topSite).1) (((p.rep 1 p.topSite).2 - p.hw) / p.m) = p.rep 1 p.topSite :=
    (site_eq_normSite p (p.rep 1 p.topSite)).symm
  have hs2 : normSite p ((0.381308 * ((1.18 : ℝ) ^ 0)⁻¹) • dW0) (0.381308 * ((1.18 : ℝ) ^ 0)⁻¹ * coeffW0 0) =
      Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0 := (guardW0_eq_normSite p 0).symm
  dsimp only [normP] at hs1
  rwa [hs1, hs2] at hf

theorem Y_vs_exitSite (p : Plan) :
    Agrees p.built p.pool (p.rep 1 p.topSite) p.exitSite := by
  have hm := plan_m_pos p
  have hf := agrees_norm_of_checkFourZ p (W := p.pool)
    (hx := ((p.rep 1 p.topSite).2 - p.hw) / p.m) (hy := 0)
    check_four_Y_W
    ⟨(Yn_mem p).1, (Yn_mem p).2.1⟩
    ⟨zero_mem_zeroBox.1, zero_mem_zeroBox.2.1⟩
    ⟨(q0_mem_q0NBox p).1, (q0_mem_q0NBox p).2.1⟩
    (zMid_mem_zMidNBox p)
    (by rw [← normP_guardW0 p 0]; unfold normP; rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul, add_sub_cancel]; exact rw0_guard_fst_mem_pool p 0)
    (by unfold normP; rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul, add_sub_cancel]; exact zMid_fst_mem_pool p)
  have hs1 : normSite p (normP p (p.rep 1 p.topSite).1) (((p.rep 1 p.topSite).2 - p.hw) / p.m) = p.rep 1 p.topSite :=
    (site_eq_normSite p (p.rep 1 p.topSite)).symm
  have hs2 : normSite p 0 0 = p.exitSite := by unfold normSite Plan.exitSite; simp
  dsimp only [normP] at hs1
  rwa [hs1, hs2] at hf

theorem rw0_guard_vs_exitSite (p : Plan) (l : ℕ) :
    Agrees p.built p.pool (Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l) p.exitSite := by
  apply agrees_of_dist_ge
  have ht : 0 ≤ 0.381308 * p.m * ((1.18 : ℝ) ^ l)⁻¹ := by have := plan_m_pos p; positivity
  have hd : dist (Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).1 p.exitSite.1 =
      0.381308 * p.m * ((1.18 : ℝ) ^ l)⁻¹ := by
    unfold Layer20.guard guardRayPt Plan.exitSite
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_of_nonneg ht]
  have hh : |p.exitSite.2 - (Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l).2| =
      0.381308 * p.m * ((1.18 : ℝ) ^ l)⁻¹ * |coeffW0 l| := by
    unfold Layer20.guard Plan.exitSite
    rw [show p.hw - (p.hw + 0.381308 * p.m * ((1.18 : ℝ) ^ l)⁻¹ * coeffW0 l) =
        -(0.381308 * p.m * ((1.18 : ℝ) ^ l)⁻¹ * coeffW0 l) by ring, abs_neg, abs_mul, abs_of_nonneg ht]
  rw [hd, hh]; nlinarith [coeffW0_all_abs_le l]

theorem rw0_root_tiles_rep1_upper (p : Plan) :
    Tiles p.built p.pool {p.exitSite} (p.rep 1 '' p.upper p.H) := by
  rintro x hx y ⟨_, ⟨g, hg, rfl⟩, rfl⟩
  rw [mem_singleton_iff.mp hx]
  rcases eq_or_lt_of_le hg.1 with rfl | hgt
  · rw [rep_one_upperH_eq_exitSite p]; exact agrees_of_dist_ge (by simp)
  · rcases eq_or_lt_of_le hg.2 with rfl | hlt
    · intro s v hsup hdl
      change Support p.pool p.exitSite.1 (p.rep 1 p.topSite).1 s v at hsup
      change dist p.exitSite.1 (p.rep 1 p.topSite).1 < |(p.rep 1 p.topSite).2 - p.exitSite.2| at hdl
      have hsym : Support p.pool (p.rep 1 p.topSite).1 p.exitSite.1 s v :=
        ⟨hsup.1, hsup.2.1, hsup.2.2.1.symm, fun w hw => by rw [← hsup.2.2.1]; exact hsup.2.2.2 w hw⟩
      have hdl' : dist (p.rep 1 p.topSite).1 p.exitSite.1 < |p.exitSite.2 - (p.rep 1 p.topSite).2| := by
        rw [dist_comm, abs_sub_comm]; exact hdl
      have ⟨hne, hrt⟩ := Y_vs_exitSite p s v hsym hdl'
      exact ⟨hne.symm, rightTag_symm p.built _ _ hrt⟩
    · intro s v hsup _
      exfalso
      have hW : p.exitSite.1 = p.pt 1 (p.s.rail 1 p.H) :=
        congrArg Prod.fst (rep_one_upperH_eq_exitSite p).symm
      rw [hW] at hsup
      exact plan_copy_upper_stop_pool p 0 ⟨le_rfl, p.pars.hHG⟩ hg (ne_of_lt hgt) (Or.inr ⟨hgt, hlt⟩) hsup

/-! ## 第八部分：总定理 -/

/-- **Lean25R 总定理**：对任意 `p : Plan`（无任何 `p.Bounds` 或额外假设），
    `Tiles p.built p.pool p.rw0 (p.rep 1 '' p.upper p.H)` 完整闭合。 -/
theorem tiles_rw0_rep1_upper (p : Plan) :
    Tiles p.built p.pool p.rw0 (p.rep 1 '' p.upper p.H) := by
  intro q hq y hy
  have hq' : q = p.exitSite ∨ ∃ l : ℕ, Layer20.guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l = q := hq
  obtain ⟨_, ⟨g, hg, rfl⟩, rfl⟩ := hy
  rcases hq' with rfl | ⟨l, rfl⟩
  · exact rw0_root_tiles_rep1_upper p p.exitSite (mem_singleton _) (p.rep 1 (p.s.rail 1 g, p.u g))
      ⟨(p.s.rail 1 g, p.u g), ⟨g, hg, rfl⟩, rfl⟩
  · rcases eq_or_lt_of_le hg.1 with rfl | hgt
    · rw [rep_one_upperH_eq_exitSite p]; exact rw0_guard_vs_exitSite p l
    · have hflip : ∀ {a b : Site}, Agrees p.built p.pool b a → Agrees p.built p.pool a b := by
        intro a b hab s v hsup hdl
        have hsym : Support p.pool b.1 a.1 s v :=
          ⟨hsup.1, hsup.2.1, hsup.2.2.1.symm, fun w hw => by rw [← hsup.2.2.1]; exact hsup.2.2.2 w hw⟩
        have hdl' : dist b.1 a.1 < |a.2 - b.2| := by rw [dist_comm, abs_sub_comm]; exact hdl
        have ⟨hne, hrt⟩ := hab s v hsym hdl'
        exact ⟨hne.symm, rightTag_symm p.built _ _ hrt⟩
      apply hflip
      rcases eq_or_lt_of_le hg.2 with rfl | hlt
      · rcases Nat.eq_zero_or_pos l with rfl | hl
        · exact Y_vs_rw0_zero p
        · exact Y_vs_rw0_ge1 p hl
      · rcases Nat.eq_zero_or_pos l with rfl | hl
        · exact rw0_guard0_tiles_rep1_upper_interior p ⟨hgt, hlt⟩
        · exact rep1_upper_interior_vs_rw0_ge1 p hl ⟨hgt, hlt⟩

#print axioms theta1_strictMono_range
#print axioms theta1_bounds_short
#print axioms no_support_rep1_upper_of_blockDet_neg
#print axioms rep1_upper_interior_vs_rw0_ge1
#print axioms Y_vs_rw0_ge1
#print axioms Y_vs_rw0_zero
#print axioms Y_vs_exitSite
#print axioms rw0_guard_vs_exitSite
#print axioms rw0_root_tiles_rep1_upper
#print axioms rw0_guard0_tiles_rep1_upper_interior
#print axioms tiles_rw0_rep1_upper

end
end DT.Lean25R
