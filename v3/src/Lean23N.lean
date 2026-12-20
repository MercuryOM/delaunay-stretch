import Mixed22
import Boxes22
import DiscreteWitness

/-!
# Lean23N：一般包围盒挡点检查器与 `Agrees p.built W x y` Soundness

命名空间：`DT.Lean23N`
依赖：`import Mixed22`、`import Boxes22`、`import DiscreteWitness`

本模块提供基于 `Iv`（`DT.Anchored19.Iv`, 尺度 `S = 10²⁰`）、`DT.I22.B` 与无舍入精确整数区间
`ZIv` 的一般包围盒挡点（Four）与标签距离检查器，直接衔接旧 `Four.lean` 与
`DiscreteWitness.lean`，并产出 `DT.Layer20.Agrees p.built W x y`：

1. **包围盒定义**：`PBox := Iv × Iv`（仅坐标，供挡点使用），`Box := Iv × Iv × Iv`（横纵坐标与标签）。
2. **足够条件与 `s = 0` 支持直线排斥**：
   - `excludes_zero_support`：单独证明 `0 < turn p q a ∧ turn p q b < 0` 排斥一切 `s = 0` 支持直线（即使 `inc = 0` 亦然）。
   - `agrees_of_fourWitness` / `agrees_of_fourWitness_swap` / `agrees_of_dist_sq_ge`：直接桥接 `Four.excludes_four` 与 `DiscreteWitness.FourWitness`，涵盖 `s = 0` 与 `s > 0` 全部情形。
3. **平移不变 `inc` 恒等式**：`inc p q a b = incRel (q - p) (a - p) (b - p)`，消除远点平方相消，使 `inc` 对位移 `(q - p, a - p, b - p)` 成为 4 次齐次多项式。
4. **`DT.I22.B` 检查器**：`checkDistB`、`checkFourB`、`checkAgreesB`、`checkAgreesBoxesB` 及其 soundness 定理。
5. **精确无除法整数区间 `ZIv` 高速检查器**：`checkDistZ`、`checkZeroSupportZ`、`checkFourZ`、`checkAgreesZ`、`checkAgreesBoxesZ`、`checkAgreesAnyZ`，零 `fdiv`/`cdiv` 舍入损失，在极小尺度（如 `10⁻¹⁵`）下仍保持完整符号精度。
6. **中点 + Lipschitz 显式半径检查器**：`checkFourLipschitzZ`、`checkAgreesLipschitzZ`，以纯整数不等式直接调用 `DiscreteWitness.fourWitness_explicit_radius`，消除 `inc` 多项式的区间依赖过估计。
7. **内核 `by decide` 自检**：涵盖微观距离差、正反两种定向、共圆 `s = 0` 阻挡、非阻挡反例、`I22.B`（及 `Iv`）与 Lipschitz 检查器。

零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open scoped RealInnerProductSpace Classical

namespace DT.Lean23N

/-! ## 1. 包围盒定义与 `DT.I22.B` 衔接 -/

/-- 仅含二维坐标的包围盒，供挡点 `a, b` 使用。 -/
abbrev PBox := Iv × Iv

/-- 含横纵坐标与标签的三维包围盒：`Iv × Iv × Iv`（`(xIv, yIv, hIv)`）。 -/
abbrev Box := Iv × Iv × Iv

namespace PBox

/-- 点 `z : P` 落在坐标盒 `b` 内。 -/
def mem (b : PBox) (z : P) : Prop :=
  b.1.mem (z 0) ∧ b.2.mem (z 1)

/-- 从缩放整数上下界构造坐标盒（对应 `[xl/S, xh/S] × [yl/S, yh/S]`）。 -/
def ofScaled (xl xh yl yh : ℤ) : PBox :=
  (⟨xl, xh⟩, ⟨yl, yh⟩)

/-- 单点缩放整数坐标盒。 -/
def point (x y : ℤ) : PBox :=
  (Iv.ofIntScaled x, Iv.ofIntScaled y)

/-- 转为 `DT.I22.B` 坐标对。 -/
def toB (b : PBox) : I22.B × I22.B :=
  (I22.B.raw b.1, I22.B.raw b.2)

lemma mem_toB_fst {b : PBox} {z : P} (h : b.mem z) : b.toB.1.Mem (z 0) :=
  I22.B.of_raw h.1

lemma mem_toB_snd {b : PBox} {z : P} (h : b.mem z) : b.toB.2.Mem (z 1) :=
  I22.B.of_raw h.2

end PBox

namespace Box

/-- `Site`（`P × ℝ`）落在包围盒 `b` 内。 -/
def mem (b : Box) (s : Site) : Prop :=
  b.1.mem (s.1 0) ∧ b.2.1.mem (s.1 1) ∧ b.2.2.mem s.2

/-- 投影到二维坐标包围盒。 -/
def xy (b : Box) : PBox := (b.1, b.2.1)

/-- 从缩放整数上下界构造 site 包围盒。 -/
def ofScaled (xl xh yl yh hl hh : ℤ) : Box :=
  (⟨xl, xh⟩, ⟨yl, yh⟩, ⟨hl, hh⟩)

/-- 转为 `DT.I22.B` 三元组。 -/
def toB (b : Box) : I22.B × I22.B × I22.B :=
  (I22.B.raw b.1, I22.B.raw b.2.1, I22.B.raw b.2.2)

lemma mem.xy {b : Box} {s : Site} (h : b.mem s) : b.xy.mem s.1 :=
  ⟨h.1, h.2.1⟩

lemma mem.label {b : Box} {s : Site} (h : b.mem s) : b.2.2.mem s.2 :=
  h.2.2

lemma mem_toB_x {b : Box} {s : Site} (h : b.mem s) : b.toB.1.Mem (s.1 0) :=
  I22.B.of_raw h.1

lemma mem_toB_y {b : Box} {s : Site} (h : b.mem s) : b.toB.2.1.Mem (s.1 1) :=
  I22.B.of_raw h.2.1

lemma mem_toB_h {b : Box} {s : Site} (h : b.mem s) : b.toB.2.2.Mem s.2 :=
  I22.B.of_raw h.2.2

end Box

/-! ## 2. 几何足够条件、`s = 0` 支持直线排斥与 `Four` / `DiscreteWitness` 衔接 -/

/-- `s = 0` 支持直线排斥：只要 `a, b ∈ K` 严格位于直线 `pq` 两侧（`0 < turn p q a` 且 `turn p q b < 0`），
    无需 `inc p q a b < 0`，也不存在任何 `s = 0` 的支持直线 `Support K p q 0 v`。 -/
theorem excludes_zero_support {K : Set P} {p q a b v : P}
    (ha : a ∈ K) (hb : b ∈ K)
    (ta : 0 < DT.turn p q a) (tb : DT.turn p q b < 0)
    (supp : Support K p q 0 v) : False := by
  have A : 0 ≤ val 0 v a - val 0 v p := sub_nonneg.mpr (supp.2.2.2 a ha)
  have B : 0 ≤ val 0 v b - val 0 v p := sub_nonneg.mpr (supp.2.2.2 b hb)
  have pos : 0 ≤ DT.turn p q a * (val 0 v b - val 0 v p) := mul_nonneg ta.le B
  have neg : DT.turn p q b * (val 0 v a - val 0 v p) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg tb.le A
  have eq := four_identity p q a b v 0
  rw [← supp.2.2.1, sub_self, mul_zero, add_zero, zero_mul] at eq
  have tie : val 0 v a = val 0 v p := by
    by_contra ne
    have strict : DT.turn p q b * (val 0 v a - val 0 v p) < 0 :=
      mul_neg_of_neg_of_pos tb (lt_of_le_of_ne A (Ne.symm (sub_ne_zero.mpr ne)))
    linarith
  have zero : v = 0 := by
    have qp := supp.2.2.1
    unfold val at qp tie
    exact unique_normal ta (by linarith) (by linarith)
  have norm := supp.2.1
  simp [zero] at norm

/-- 若 `a, b ∈ K` 严格在直线 `pq` 两侧（任意次序），则排斥一切 `s = 0` 支持直线。 -/
theorem excludes_zero_support_either {K : Set P} {p q a b v : P}
    (ha : a ∈ K) (hb : b ∈ K)
    (hopp : (0 < DT.turn p q a ∧ DT.turn p q b < 0) ∨ (0 < DT.turn p q b ∧ DT.turn p q a < 0))
    (supp : Support K p q 0 v) : False := by
  rcases hopp with ⟨ta, tb⟩ | ⟨tb, ta⟩
  · exact excludes_zero_support ha hb ta tb supp
  · exact excludes_zero_support hb ha tb ta supp

/-- 距离平方 ≥ 标签差平方 ⇒ 距离 ≥ |标签差|。 -/
lemma abs_sub_le_dist_of_sq {x y : Site}
    (h : (y.2 - x.2) ^ 2 ≤ (x.1 0 - y.1 0) ^ 2 + (x.1 1 - y.1 1) ^ 2) :
    |y.2 - x.2| ≤ dist x.1 y.1 := by
  have hdsq : dist x.1 y.1 ^ 2 = (x.1 0 - y.1 0) ^ 2 + (x.1 1 - y.1 1) ^ 2 := by
    rw [dist_eq_norm, norm2]
    simp only [PiLp.sub_apply]
    ring
  have habs : |y.2 - x.2| ^ 2 ≤ dist x.1 y.1 ^ 2 := by
    rw [sq_abs, hdsq]
    exact h
  nlinarith [abs_nonneg (y.2 - x.2), dist_nonneg (x := x.1) (y := y.1)]

/-- 若 `|y.2 - x.2| ≤ dist x.1 y.1`，则对任意 `D, W` 均成立 `Agrees D W x y`。 -/
theorem agrees_of_dist_ge {D : RealConfigJointData} {W : Set P} {x y : Site}
    (h : |y.2 - x.2| ≤ dist x.1 y.1) : Agrees D W x y := by
  intro _ _ _ hlt
  exact (not_lt_of_ge h hlt).elim

/-- 若 `(y.2 - x.2)^2 ≤ (x.1 0 - y.1 0)^2 + (x.1 1 - y.1 1)^2`，则成立 `Agrees D W x y`。 -/
theorem agrees_of_dist_sq_ge {D : RealConfigJointData} {W : Set P} {x y : Site}
    (h : (y.2 - x.2) ^ 2 ≤ (x.1 0 - y.1 0) ^ 2 + (x.1 1 - y.1 1) ^ 2) :
    Agrees D W x y :=
  agrees_of_dist_ge (abs_sub_le_dist_of_sq h)

/-- `Four W x.1 y.1` ⇒ `Agrees D W x y`（通过 `DT.excludes_four` 同时覆盖 `s = 0` 与 `s > 0`）。 -/
theorem agrees_of_four {D : RealConfigJointData} {W : Set P} {x y : Site}
    (h : Four W x.1 y.1) : Agrees D W x y := by
  intro s v supp _
  exact (excludes_four supp h).elim

/-- `FourWitness x.1 y.1 a b` + 挡点归属 `a, b ∈ W` ⇒ `Agrees D W x y`。 -/
theorem agrees_of_fourWitness {D : RealConfigJointData} {W : Set P} {x y : Site} {a b : P}
    (ha : a ∈ W) (hb : b ∈ W) (hw : FourWitness x.1 y.1 a b) :
    Agrees D W x y :=
  agrees_of_four (hw.toFour ha hb)

/-- 交换两挡点次序：`FourWitness x.1 y.1 b a` + `a, b ∈ W` ⇒ `Agrees D W x y`。 -/
theorem agrees_of_fourWitness_swap {D : RealConfigJointData} {W : Set P} {x y : Site} {a b : P}
    (ha : a ∈ W) (hb : b ∈ W) (hw : FourWitness x.1 y.1 b a) :
    Agrees D W x y :=
  agrees_of_four (hw.toFour hb ha)

/-- 任意一侧定向的 `FourWitness`（`FourWitness p q a b ∨ FourWitness p q b a`）⇒ `Agrees D W x y`。 -/
theorem agrees_of_fourWitness_either {D : RealConfigJointData} {W : Set P} {x y : Site} {a b : P}
    (ha : a ∈ W) (hb : b ∈ W) (hw : FourWitness x.1 y.1 a b ∨ FourWitness x.1 y.1 b a) :
    Agrees D W x y := by
  rcases hw with h | h
  · exact agrees_of_fourWitness ha hb h
  · exact agrees_of_fourWitness_swap ha hb h

/-- 交换两挡点时 `inc` 反号。 -/
lemma inc_swap_ab (p q a b : P) : DT.inc p q b a = -DT.inc p q a b := by
  unfold DT.inc DT.turn
  ring

/-- 结合 `turn` 与 `inc` 的对称判据：两种定向之一成立即得 `FourWitness p q a b ∨ FourWitness p q b a`。 -/
lemma fourWitness_either_of_signs {p q a b : P}
    (h : (0 < DT.turn p q a ∧ DT.turn p q b < 0 ∧ DT.inc p q a b < 0) ∨
         (0 < DT.turn p q b ∧ DT.turn p q a < 0 ∧ 0 < DT.inc p q a b)) :
    FourWitness p q a b ∨ FourWitness p q b a := by
  rcases h with ⟨ta, tb, det⟩ | ⟨tb, ta, det⟩
  · exact Or.inl ⟨ta, tb, det⟩
  · refine Or.inr ⟨tb, ta, ?_⟩
    rw [inc_swap_ab]
    linarith

/-! ## 3. 平移不变 `turn` 与 `inc` 恒等式（4 次齐次，消除远点相消） -/

/-- 平移后（以 `p` 为原点）的 `turn` 多项式。 -/
def turnRel (qx qy ax ay : ℝ) : ℝ :=
  qx * ay - qy * ax

/-- 平移后（以 `p` 为原点）的 `inc` 多项式，对 `(qx, qy, ax, ay, bx, by)` 4 次齐次。 -/
def incRel (qx qy ax ay bx by2 : ℝ) : ℝ :=
  (qx * ay - qy * ax) * (bx ^ 2 + by2 ^ 2) -
  (qx * by2 - qy * bx) * (ax ^ 2 + ay ^ 2) +
  (ax * by2 - ay * bx) * (qx ^ 2 + qy ^ 2)

lemma turn_eq_turnRel (p q a : P) :
    DT.turn p q a = turnRel (q 0 - p 0) (q 1 - p 1) (a 0 - p 0) (a 1 - p 1) := by
  unfold DT.turn turnRel
  ring

lemma inc_eq_incRel (p q a b : P) :
    DT.inc p q a b =
      incRel (q 0 - p 0) (q 1 - p 1) (a 0 - p 0) (a 1 - p 1) (b 0 - p 0) (b 1 - p 1) := by
  unfold DT.inc DT.turn incRel
  rw [norm2, norm2, norm2, norm2]
  ring

lemma turnRel_scale (c qx qy ax ay : ℝ) :
    turnRel (c * qx) (c * qy) (c * ax) (c * ay) = c ^ 2 * turnRel qx qy ax ay := by
  unfold turnRel
  ring

lemma incRel_scale (c qx qy ax ay bx by2 : ℝ) :
    incRel (c * qx) (c * qy) (c * ax) (c * ay) (c * bx) (c * by2) =
      c ^ 4 * incRel qx qy ax ay bx by2 := by
  unfold incRel
  ring

/-! ## 4. 基于 `DT.I22.B` 的包围盒挡点检查器 -/

/-- `dist^2 - (y.2 - x.2)^2` 的 `I22.B` 区间包围。 -/
def distGapB (bx bY : Box) : I22.B :=
  let dx := bx.toB.1 - bY.toB.1
  let dy := bx.toB.2.1 - bY.toB.2.1
  let dh := bY.toB.2.2 - bx.toB.2.2
  dx.sq + dy.sq - dh.sq

/-- `turn p q a` 的 `I22.B` 区间包围。 -/
def turnB (bp bq ba : PBox) : I22.B :=
  let qx := bq.toB.1 - bp.toB.1
  let qy := bq.toB.2 - bp.toB.2
  let ax := ba.toB.1 - bp.toB.1
  let ay := ba.toB.2 - bp.toB.2
  qx * ay - qy * ax

/-- 平移不变 `inc p q a b` 的 `I22.B` 区间包围。 -/
def incB (bp bq ba bb : PBox) : I22.B :=
  let qx := bq.toB.1 - bp.toB.1
  let qy := bq.toB.2 - bp.toB.2
  let ax := ba.toB.1 - bp.toB.1
  let ay := ba.toB.2 - bp.toB.2
  let bx := bb.toB.1 - bp.toB.1
  let b2y := bb.toB.2 - bp.toB.2
  (qx * ay - qy * ax) * (bx.sq + b2y.sq) -
  (qx * b2y - qy * bx) * (ax.sq + ay.sq) +
  (ax * b2y - ay * bx) * (qx.sq + qy.sq)

/-- `I22.B` 距离检查器：测试 `0 ≤ dist^2 - (y.2 - x.2)^2`。 -/
def checkDistB (bx bY : Box) : Bool :=
  (-distGapB bx bY).nonpos

/-- `I22.B` 四点阻挡检查器（同时检查正反两种定向）。 -/
def checkFourB (bp bq ba bb : PBox) : Bool :=
  let ta := turnB bp bq ba
  let tb := turnB bp bq bb
  let det := incB bp bq ba bb
  (ta.pos && (-tb).pos && (-det).pos) || (tb.pos && (-ta).pos && det.pos)

/-- `I22.B` 综合检查器：距离够大或两挡点构成严格 Four。 -/
def checkAgreesB (bx bY : Box) (ba bb : PBox) : Bool :=
  checkDistB bx bY || checkFourB bx.xy bY.xy ba bb

/-- 四个 `Box` 版本的 `I22.B` 综合检查器（自动忽略挡点标签）。 -/
def checkAgreesBoxesB (bx bY ba bb : Box) : Bool :=
  checkAgreesB bx bY ba.xy bb.xy

lemma distGapB_mem {bx bY : Box} {x y : Site} (hx : bx.mem x) (hy : bY.mem y) :
    (distGapB bx bY).Mem ((x.1 0 - y.1 0) ^ 2 + (x.1 1 - y.1 1) ^ 2 - (y.2 - x.2) ^ 2) := by
  unfold distGapB
  exact ((bx.mem_toB_x hx).sub (bY.mem_toB_x hy)).sq.add
    ((bx.mem_toB_y hx).sub (bY.mem_toB_y hy)).sq |>.sub
    ((bY.mem_toB_h hy).sub (bx.mem_toB_h hx)).sq

lemma turnB_mem {bp bq ba : PBox} {p q a : P}
    (hp : bp.mem p) (hq : bq.mem q) (ha : ba.mem a) :
    (turnB bp bq ba).Mem (DT.turn p q a) := by
  rw [turn_eq_turnRel]
  unfold turnB turnRel
  have qx := (bq.mem_toB_fst hq).sub (bp.mem_toB_fst hp)
  have qy := (bq.mem_toB_snd hq).sub (bp.mem_toB_snd hp)
  have ax := (ba.mem_toB_fst ha).sub (bp.mem_toB_fst hp)
  have ay := (ba.mem_toB_snd ha).sub (bp.mem_toB_snd hp)
  exact (qx.mul ay).sub (qy.mul ax)

lemma incB_mem {bp bq ba bb : PBox} {p q a b : P}
    (hp : bp.mem p) (hq : bq.mem q) (ha : ba.mem a) (hb : bb.mem b) :
    (incB bp bq ba bb).Mem (DT.inc p q a b) := by
  rw [inc_eq_incRel]
  unfold incB incRel
  have qx := (bq.mem_toB_fst hq).sub (bp.mem_toB_fst hp)
  have qy := (bq.mem_toB_snd hq).sub (bp.mem_toB_snd hp)
  have ax := (ba.mem_toB_fst ha).sub (bp.mem_toB_fst hp)
  have ay := (ba.mem_toB_snd ha).sub (bp.mem_toB_snd hp)
  have bx := (bb.mem_toB_fst hb).sub (bp.mem_toB_fst hp)
  have b2y := (bb.mem_toB_snd hb).sub (bp.mem_toB_snd hp)
  exact (((qx.mul ay).sub (qy.mul ax)).mul (bx.sq.add b2y.sq)).sub
    (((qx.mul b2y).sub (qy.mul bx)).mul (ax.sq.add ay.sq)) |>.add
    (((ax.mul b2y).sub (ay.mul bx)).mul (qx.sq.add qy.sq))

theorem checkDistB_sound {bx bY : Box} {x y : Site}
    (hc : checkDistB bx bY = true) (hx : bx.mem x) (hy : bY.mem y) :
    |y.2 - x.2| ≤ dist x.1 y.1 := by
  have hn := (distGapB_mem hx hy).neg.nonpos hc
  exact abs_sub_le_dist_of_sq (by linarith)

theorem checkFourB_sound {bp bq ba bb : PBox} {p q a b : P}
    (hc : checkFourB bp bq ba bb = true)
    (hp : bp.mem p) (hq : bq.mem q) (ha : ba.mem a) (hb : bb.mem b) :
    FourWitness p q a b ∨ FourWitness p q b a := by
  unfold checkFourB at hc
  have mta := turnB_mem hp hq ha
  have mtb := turnB_mem hp hq hb
  have mdet := incB_mem hp hq ha hb
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
  apply fourWitness_either_of_signs
  rcases hc with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · left
    exact ⟨mta.pos h1, by linarith [mtb.neg.pos h2], by linarith [mdet.neg.pos h3]⟩
  · right
    exact ⟨mtb.pos h1, by linarith [mta.neg.pos h2], mdet.pos h3⟩

theorem checkAgreesB_sound {D : RealConfigJointData} {W : Set P}
    {bx bY : Box} {ba bb : PBox} {x y : Site} {a b : P}
    (hc : checkAgreesB bx bY ba bb = true)
    (hx : bx.mem x) (hy : bY.mem y) (ha : ba.mem a) (hb : bb.mem b)
    (haW : a ∈ W) (hbW : b ∈ W) : Agrees D W x y := by
  unfold checkAgreesB at hc
  simp only [Bool.or_eq_true] at hc
  rcases hc with hd | hf
  · exact agrees_of_dist_ge (checkDistB_sound hd hx hy)
  · exact agrees_of_fourWitness_either haW hbW (checkFourB_sound hf hx.xy hy.xy ha hb)

theorem checkAgreesB_built_sound (p : Plan) {W : Set P}
    {bx bY : Box} {ba bb : PBox} {x y : Site} {a b : P}
    (hc : checkAgreesB bx bY ba bb = true)
    (hx : bx.mem x) (hy : bY.mem y) (ha : ba.mem a) (hb : bb.mem b)
    (haW : a ∈ W) (hbW : b ∈ W) : Agrees p.built W x y :=
  checkAgreesB_sound hc hx hy ha hb haW hbW

theorem checkAgreesBoxesB_built_sound (p : Plan) {W : Set P}
    {bx bY ba bb : Box} {x y a b : Site}
    (hc : checkAgreesBoxesB bx bY ba bb = true)
    (hx : bx.mem x) (hy : bY.mem y) (ha : ba.mem a) (hb : bb.mem b)
    (haW : a.1 ∈ W) (hbW : b.1 ∈ W) : Agrees p.built W x y :=
  checkAgreesB_built_sound p hc hx hy ha.xy hb.xy haW hbW

/-! ## 5. 精确无除法整数区间 `ZIv` 与高速挡点检查器 -/

/-- 无缩放、无除法的闭整数区间 `[lo, hi]`。在 `S = 10²⁰` 尺度下不执行任何 `fdiv`/`cdiv`
    舍入，避免极近点平方距离与 4 次行列式的精度损失。 -/
structure ZIv where
  lo : ℤ
  hi : ℤ
deriving Repr, DecidableEq

namespace ZIv

def mem (I : ZIv) (x : ℝ) : Prop :=
  (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

def ofIv (I : Iv) : ZIv := ⟨I.lo, I.hi⟩

def add (I J : ZIv) : ZIv := ⟨I.lo + J.lo, I.hi + J.hi⟩
def sub (I J : ZIv) : ZIv := ⟨I.lo - J.hi, I.hi - J.lo⟩
def neg (I : ZIv) : ZIv := ⟨-I.hi, -I.lo⟩

def mul (I J : ZIv) : ZIv :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4)⟩

def sq (I : ZIv) : ZIv :=
  if 0 ≤ I.lo then ⟨I.lo * I.lo, I.hi * I.hi⟩
  else if I.hi ≤ 0 then ⟨I.hi * I.hi, I.lo * I.lo⟩
  else ⟨0, max (I.lo * I.lo) (I.hi * I.hi)⟩

def pos (I : ZIv) : Bool := decide (0 < I.lo)
def negB (I : ZIv) : Bool := decide (I.hi < 0)
def nonneg (I : ZIv) : Bool := decide (0 ≤ I.lo)

lemma mem_ofIv {I : Iv} {x : ℝ} (h : I.mem x) : (ofIv I).mem (x * SR) := by
  constructor
  · have := mul_le_mul_of_nonneg_right h.1 SR_pos.le
    rwa [div_mul_cancel₀ _ SR_ne] at this
  · have := mul_le_mul_of_nonneg_right h.2 SR_pos.le
    rwa [div_mul_cancel₀ _ SR_ne] at this

lemma mem.add {I J : ZIv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.add J).mem (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp only [ZIv.add, Int.cast_add] <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma mem.sub {I J : ZIv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.sub J).mem (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp only [ZIv.sub, Int.cast_sub] <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma mem.mul {I J : ZIv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (I.mul J).mem (x * y) := by
  have a := hx.1; have b := hx.2; have c := hy.1; have d := hy.2
  constructor
  · change (((min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ)) ≤ x * y
    push_cast
    by_cases hy0 : 0 ≤ y
    · have h1 : (I.lo : ℝ) * y ≤ x * y := mul_le_mul_of_nonneg_right a hy0
      have h2 : min ((I.lo : ℝ) * J.lo) ((I.lo : ℝ) * J.hi) ≤ (I.lo : ℝ) * y := by
        by_cases ha : 0 ≤ (I.lo : ℝ)
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left c ha)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left d (le_of_not_ge ha))
      exact (min_le_left _ _).trans (h2.trans h1)
    · have hyn : y ≤ 0 := le_of_not_ge hy0
      have h1 : (I.hi : ℝ) * y ≤ x * y := mul_le_mul_of_nonpos_right b hyn
      have h2 : min ((I.hi : ℝ) * J.lo) ((I.hi : ℝ) * J.hi) ≤ (I.hi : ℝ) * y := by
        by_cases hb : 0 ≤ (I.hi : ℝ)
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left c hb)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left d (le_of_not_ge hb))
      exact (min_le_right _ _).trans (h2.trans h1)
  · change x * y ≤ (((max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi)) : ℤ) : ℝ))
    push_cast
    by_cases hy0 : 0 ≤ y
    · have h1 : x * y ≤ (I.hi : ℝ) * y := mul_le_mul_of_nonneg_right b hy0
      have h2 : (I.hi : ℝ) * y ≤ max ((I.hi : ℝ) * J.lo) ((I.hi : ℝ) * J.hi) := by
        by_cases hb : 0 ≤ (I.hi : ℝ)
        · exact (mul_le_mul_of_nonneg_left d hb).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_left c (le_of_not_ge hb)).trans (le_max_left _ _)
      exact (h1.trans h2).trans (le_max_right _ _)
    · have hyn : y ≤ 0 := le_of_not_ge hy0
      have h1 : x * y ≤ (I.lo : ℝ) * y := mul_le_mul_of_nonpos_right a hyn
      have h2 : (I.lo : ℝ) * y ≤ max ((I.lo : ℝ) * J.lo) ((I.lo : ℝ) * J.hi) := by
        by_cases ha : 0 ≤ (I.lo : ℝ)
        · exact (mul_le_mul_of_nonneg_left d ha).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_left c (le_of_not_ge ha)).trans (le_max_left _ _)
      exact (h1.trans h2).trans (le_max_left _ _)

lemma mem.sq {I : ZIv} {x : ℝ} (hx : I.mem x) : I.sq.mem (x ^ 2) := by
  have a := hx.1; have b := hx.2
  unfold ZIv.sq
  split_ifs with h1 h2
  · have h1r : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast h1
    exact ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩
  · have h2r : (I.hi : ℝ) ≤ 0 := by exact_mod_cast h2
    exact ⟨by push_cast; nlinarith, by push_cast; nlinarith⟩
  · refine ⟨by simp only [Int.cast_zero]; exact sq_nonneg x, ?_⟩
    push_cast
    by_cases hx0 : 0 ≤ x
    · exact (by nlinarith : x ^ 2 ≤ (I.hi : ℝ) * (I.hi : ℝ)).trans (le_max_right _ _)
    · exact (by nlinarith : x ^ 2 ≤ (I.lo : ℝ) * (I.lo : ℝ)).trans (le_max_left _ _)

lemma mem.pos {I : ZIv} {x : ℝ} (hx : I.mem x) (h : I.pos = true) : 0 < x := by
  have hz : 0 < I.lo := of_decide_eq_true h
  exact (show (0 : ℝ) < (I.lo : ℝ) by exact_mod_cast hz).trans_le hx.1

lemma mem.negB {I : ZIv} {x : ℝ} (hx : I.mem x) (h : I.negB = true) : x < 0 := by
  have hz : I.hi < 0 := of_decide_eq_true h
  exact hx.2.trans_lt (show (I.hi : ℝ) < 0 by exact_mod_cast hz)

lemma mem.nonneg {I : ZIv} {x : ℝ} (hx : I.mem x) (h : I.nonneg = true) : 0 ≤ x := by
  have hz : 0 ≤ I.lo := of_decide_eq_true h
  exact (show (0 : ℝ) ≤ (I.lo : ℝ) by exact_mod_cast hz).trans hx.1

end ZIv

/-- `SR² * (dist² - (y.2 - x.2)²)` 的精确整数区间包围。 -/
def distGapZ (bx bY : Box) : ZIv :=
  let dx := (ZIv.ofIv bx.1).sub (ZIv.ofIv bY.1)
  let dy := (ZIv.ofIv bx.2.1).sub (ZIv.ofIv bY.2.1)
  let dh := (ZIv.ofIv bY.2.2).sub (ZIv.ofIv bx.2.2)
  (dx.sq.add dy.sq).sub dh.sq

/-- `SR² * turn p q a` 的精确整数区间包围。 -/
def turnZ (bp bq ba : PBox) : ZIv :=
  let qx := (ZIv.ofIv bq.1).sub (ZIv.ofIv bp.1)
  let qy := (ZIv.ofIv bq.2).sub (ZIv.ofIv bp.2)
  let ax := (ZIv.ofIv ba.1).sub (ZIv.ofIv bp.1)
  let ay := (ZIv.ofIv ba.2).sub (ZIv.ofIv bp.2)
  (qx.mul ay).sub (qy.mul ax)

/-- 精确整数 `Four` 三元组 `(ta, tb, det)`，复用 `tab = ax*b2y - ay*bx`。 -/
def fourTriplesZ (bp bq ba bb : PBox) : ZIv × ZIv × ZIv :=
  let qx := (ZIv.ofIv bq.1).sub (ZIv.ofIv bp.1)
  let qy := (ZIv.ofIv bq.2).sub (ZIv.ofIv bp.2)
  let ax := (ZIv.ofIv ba.1).sub (ZIv.ofIv bp.1)
  let ay := (ZIv.ofIv ba.2).sub (ZIv.ofIv bp.2)
  let bx := (ZIv.ofIv bb.1).sub (ZIv.ofIv bp.1)
  let b2y := (ZIv.ofIv bb.2).sub (ZIv.ofIv bp.2)
  let ta := (qx.mul ay).sub (qy.mul ax)
  let tb := (qx.mul b2y).sub (qy.mul bx)
  let tab := (ax.mul b2y).sub (ay.mul bx)
  let det := ((ta.mul (bx.sq.add b2y.sq)).sub (tb.mul (ax.sq.add ay.sq))).add
    (tab.mul (qx.sq.add qy.sq))
  (ta, tb, det)

/-- 无舍入高速距离检查器。 -/
def checkDistZ (bx bY : Box) : Bool :=
  (distGapZ bx bY).nonneg

/-- 无舍入 `s = 0` 支持直线排斥检查器（仅需两挡点严格位于直线 `pq` 两侧）。 -/
def checkZeroSupportZ (bp bq ba bb : PBox) : Bool :=
  let ta := turnZ bp bq ba
  let tb := turnZ bp bq bb
  (ta.pos && tb.negB) || (tb.pos && ta.negB)

/-- 无舍入高速 Four 挡点检查器（同时检查正反两种定向）。 -/
def checkFourZ (bp bq ba bb : PBox) : Bool :=
  let (ta, tb, det) := fourTriplesZ bp bq ba bb
  (ta.pos && tb.negB && det.negB) || (tb.pos && ta.negB && det.pos)

/-- 无舍入综合检查器：距离平方 ≥ 标签差平方，或两挡点构成严格 Four。 -/
def checkAgreesZ (bx bY : Box) (ba bb : PBox) : Bool :=
  checkDistZ bx bY || checkFourZ bx.xy bY.xy ba bb

/-- 四个 `Box` 版本的无舍入综合检查器。 -/
def checkAgreesBoxesZ (bx bY ba bb : Box) : Bool :=
  checkAgreesZ bx bY ba.xy bb.xy

/-- 在候选挡点盒列表中查找一对满足 `checkFourZ` 的挡点。 -/
def checkFourAnyZ (bp bq : PBox) (cands : List PBox) : Bool :=
  cands.any fun ba => cands.any fun bb => checkFourZ bp bq ba bb

/-- 综合检查器：距离通过，或候选挡点盒列表中存在一对阻挡。 -/
def checkAgreesAnyZ (bx bY : Box) (cands : List PBox) : Bool :=
  checkDistZ bx bY || checkFourAnyZ bx.xy bY.xy cands

lemma distGapZ_mem {bx bY : Box} {x y : Site} (hx : bx.mem x) (hy : bY.mem y) :
    (distGapZ bx bY).mem
      (SR ^ 2 * ((x.1 0 - y.1 0) ^ 2 + (x.1 1 - y.1 1) ^ 2 - (y.2 - x.2) ^ 2)) := by
  have dx := (ZIv.mem_ofIv hx.1).sub (ZIv.mem_ofIv hy.1)
  have dy := (ZIv.mem_ofIv hx.2.1).sub (ZIv.mem_ofIv hy.2.1)
  have dh := (ZIv.mem_ofIv hy.2.2).sub (ZIv.mem_ofIv hx.2.2)
  have h := (dx.sq.add dy.sq).sub dh.sq
  have eq : (x.1 0 * SR - y.1 0 * SR) ^ 2 + (x.1 1 * SR - y.1 1 * SR) ^ 2 -
      (y.2 * SR - x.2 * SR) ^ 2 =
      SR ^ 2 * ((x.1 0 - y.1 0) ^ 2 + (x.1 1 - y.1 1) ^ 2 - (y.2 - x.2) ^ 2) := by ring
  rw [eq] at h
  exact h

lemma turnZ_mem {bp bq ba : PBox} {p q a : P}
    (hp : bp.mem p) (hq : bq.mem q) (ha : ba.mem a) :
    (turnZ bp bq ba).mem (SR ^ 2 * DT.turn p q a) := by
  rw [turn_eq_turnRel, ← turnRel_scale SR]
  have qx := (ZIv.mem_ofIv hq.1).sub (ZIv.mem_ofIv hp.1)
  have qy := (ZIv.mem_ofIv hq.2).sub (ZIv.mem_ofIv hp.2)
  have ax := (ZIv.mem_ofIv ha.1).sub (ZIv.mem_ofIv hp.1)
  have ay := (ZIv.mem_ofIv ha.2).sub (ZIv.mem_ofIv hp.2)
  have h := (qx.mul ay).sub (qy.mul ax)
  have eq : (q 0 * SR - p 0 * SR) * (a 1 * SR - p 1 * SR) -
      (q 1 * SR - p 1 * SR) * (a 0 * SR - p 0 * SR) =
      turnRel (SR * (q 0 - p 0)) (SR * (q 1 - p 1)) (SR * (a 0 - p 0)) (SR * (a 1 - p 1)) := by
    unfold turnRel; ring
  rw [eq] at h
  exact h

lemma fourTriplesZ_mem {bp bq ba bb : PBox} {p q a b : P}
    (hp : bp.mem p) (hq : bq.mem q) (ha : ba.mem a) (hb : bb.mem b) :
    let t := fourTriplesZ bp bq ba bb
    t.1.mem (SR ^ 2 * DT.turn p q a) ∧
    t.2.1.mem (SR ^ 2 * DT.turn p q b) ∧
    t.2.2.mem (SR ^ 4 * DT.inc p q a b) := by
  have qx := (ZIv.mem_ofIv hq.1).sub (ZIv.mem_ofIv hp.1)
  have qy := (ZIv.mem_ofIv hq.2).sub (ZIv.mem_ofIv hp.2)
  have ax := (ZIv.mem_ofIv ha.1).sub (ZIv.mem_ofIv hp.1)
  have ay := (ZIv.mem_ofIv ha.2).sub (ZIv.mem_ofIv hp.2)
  have bx := (ZIv.mem_ofIv hb.1).sub (ZIv.mem_ofIv hp.1)
  have b2y := (ZIv.mem_ofIv hb.2).sub (ZIv.mem_ofIv hp.2)
  have ta := (qx.mul ay).sub (qy.mul ax)
  have tb := (qx.mul b2y).sub (qy.mul bx)
  have tab := (ax.mul b2y).sub (ay.mul bx)
  have det := ((ta.mul (bx.sq.add b2y.sq)).sub (tb.mul (ax.sq.add ay.sq))).add
    (tab.mul (qx.sq.add qy.sq))
  refine ⟨?_, ?_, ?_⟩
  · have eq : (q 0 * SR - p 0 * SR) * (a 1 * SR - p 1 * SR) -
        (q 1 * SR - p 1 * SR) * (a 0 * SR - p 0 * SR) = SR ^ 2 * DT.turn p q a := by
      unfold DT.turn; ring
    rw [eq] at ta; exact ta
  · have eq : (q 0 * SR - p 0 * SR) * (b 1 * SR - p 1 * SR) -
        (q 1 * SR - p 1 * SR) * (b 0 * SR - p 0 * SR) = SR ^ 2 * DT.turn p q b := by
      unfold DT.turn; ring
    rw [eq] at tb; exact tb
  · have eq :
        ((q 0 * SR - p 0 * SR) * (a 1 * SR - p 1 * SR) -
          (q 1 * SR - p 1 * SR) * (a 0 * SR - p 0 * SR)) *
          ((b 0 * SR - p 0 * SR) ^ 2 + (b 1 * SR - p 1 * SR) ^ 2) -
        ((q 0 * SR - p 0 * SR) * (b 1 * SR - p 1 * SR) -
          (q 1 * SR - p 1 * SR) * (b 0 * SR - p 0 * SR)) *
          ((a 0 * SR - p 0 * SR) ^ 2 + (a 1 * SR - p 1 * SR) ^ 2) +
        ((a 0 * SR - p 0 * SR) * (b 1 * SR - p 1 * SR) -
          (a 1 * SR - p 1 * SR) * (b 0 * SR - p 0 * SR)) *
          ((q 0 * SR - p 0 * SR) ^ 2 + (q 1 * SR - p 1 * SR) ^ 2) =
        SR ^ 4 * DT.inc p q a b := by
      rw [inc_eq_incRel]; unfold incRel; ring
    rw [eq] at det; exact det

theorem checkDistZ_sound {bx bY : Box} {x y : Site}
    (hc : checkDistZ bx bY = true) (hx : bx.mem x) (hy : bY.mem y) :
    |y.2 - x.2| ≤ dist x.1 y.1 := by
  have hn : 0 ≤ SR ^ 2 * ((x.1 0 - y.1 0) ^ 2 + (x.1 1 - y.1 1) ^ 2 - (y.2 - x.2) ^ 2) :=
    (distGapZ_mem hx hy).nonneg hc
  have hsq : 0 ≤ (x.1 0 - y.1 0) ^ 2 + (x.1 1 - y.1 1) ^ 2 - (y.2 - x.2) ^ 2 :=
    nonneg_of_mul_nonneg_right hn (pow_pos SR_pos 2)
  exact abs_sub_le_dist_of_sq (by linarith)

theorem checkZeroSupportZ_sound {W : Set P} {bp bq ba bb : PBox} {p q a b v : P}
    (hc : checkZeroSupportZ bp bq ba bb = true)
    (hp : bp.mem p) (hq : bq.mem q) (ha : ba.mem a) (hb : bb.mem b)
    (haW : a ∈ W) (hbW : b ∈ W) (supp : Support W p q 0 v) : False := by
  unfold checkZeroSupportZ at hc
  have mta := turnZ_mem hp hq ha
  have mtb := turnZ_mem hp hq hb
  have s2 : 0 < SR ^ 2 := pow_pos SR_pos 2
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
  apply excludes_zero_support_either haW hbW _ supp
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact ⟨pos_of_mul_pos_right (mta.pos h1) s2.le,
           neg_of_mul_neg_right (mtb.negB h2) s2.le⟩
  · right
    exact ⟨pos_of_mul_pos_right (mtb.pos h1) s2.le,
           neg_of_mul_neg_right (mta.negB h2) s2.le⟩

theorem checkFourZ_sound {bp bq ba bb : PBox} {p q a b : P}
    (hc : checkFourZ bp bq ba bb = true)
    (hp : bp.mem p) (hq : bq.mem q) (ha : ba.mem a) (hb : bb.mem b) :
    FourWitness p q a b ∨ FourWitness p q b a := by
  unfold checkFourZ at hc
  obtain ⟨mta, mtb, mdet⟩ := fourTriplesZ_mem hp hq ha hb
  have s2 : 0 < SR ^ 2 := pow_pos SR_pos 2
  have s4 : 0 < SR ^ 4 := pow_pos SR_pos 4
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
  apply fourWitness_either_of_signs
  rcases hc with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · left
    exact ⟨pos_of_mul_pos_right (mta.pos h1) s2.le,
           neg_of_mul_neg_right (mtb.negB h2) s2.le,
           neg_of_mul_neg_right (mdet.negB h3) s4.le⟩
  · right
    exact ⟨pos_of_mul_pos_right (mtb.pos h1) s2.le,
           neg_of_mul_neg_right (mta.negB h2) s2.le,
           pos_of_mul_pos_right (mdet.pos h3) s4.le⟩

theorem checkFourZ_to_four {W : Set P} {bp bq ba bb : PBox} {p q a b : P}
    (hc : checkFourZ bp bq ba bb = true)
    (hp : bp.mem p) (hq : bq.mem q) (ha : ba.mem a) (hb : bb.mem b)
    (haW : a ∈ W) (hbW : b ∈ W) : Four W p q := by
  rcases checkFourZ_sound hc hp hq ha hb with h | h
  · exact h.toFour haW hbW
  · exact h.toFour hbW haW

theorem checkAgreesZ_sound {D : RealConfigJointData} {W : Set P}
    {bx bY : Box} {ba bb : PBox} {x y : Site} {a b : P}
    (hc : checkAgreesZ bx bY ba bb = true)
    (hx : bx.mem x) (hy : bY.mem y) (ha : ba.mem a) (hb : bb.mem b)
    (haW : a ∈ W) (hbW : b ∈ W) : Agrees D W x y := by
  unfold checkAgreesZ at hc
  simp only [Bool.or_eq_true] at hc
  rcases hc with hd | hf
  · exact agrees_of_dist_ge (checkDistZ_sound hd hx hy)
  · exact agrees_of_four (checkFourZ_to_four hf hx.xy hy.xy ha hb haW hbW)

theorem checkAgreesZ_built_sound (p : Plan) {W : Set P}
    {bx bY : Box} {ba bb : PBox} {x y : Site} {a b : P}
    (hc : checkAgreesZ bx bY ba bb = true)
    (hx : bx.mem x) (hy : bY.mem y) (ha : ba.mem a) (hb : bb.mem b)
    (haW : a ∈ W) (hbW : b ∈ W) : Agrees p.built W x y :=
  checkAgreesZ_sound hc hx hy ha hb haW hbW

theorem checkAgreesBoxesZ_built_sound (p : Plan) {W : Set P}
    {bx bY ba bb : Box} {x y a b : Site}
    (hc : checkAgreesBoxesZ bx bY ba bb = true)
    (hx : bx.mem x) (hy : bY.mem y) (ha : ba.mem a) (hb : bb.mem b)
    (haW : a.1 ∈ W) (hbW : b.1 ∈ W) : Agrees p.built W x y :=
  checkAgreesZ_built_sound p hc hx hy ha.xy hb.xy haW hbW

theorem checkFourAnyZ_sound {W : Set P} {bp bq : PBox} {cands : List PBox} {p q : P}
    (hc : checkFourAnyZ bp bq cands = true)
    (hp : bp.mem p) (hq : bq.mem q)
    (hW : ∀ bc ∈ cands, ∃ z ∈ W, bc.mem z) : Four W p q := by
  unfold checkFourAnyZ at hc
  rw [List.any_eq_true] at hc
  obtain ⟨ba, hba, hc'⟩ := hc
  rw [List.any_eq_true] at hc'
  obtain ⟨bb, hbb, hfour⟩ := hc'
  obtain ⟨a, haW, ha⟩ := hW ba hba
  obtain ⟨b, hbW, hb⟩ := hW bb hbb
  exact checkFourZ_to_four hfour hp hq ha hb haW hbW

theorem checkAgreesAnyZ_built_sound (p : Plan) {W : Set P}
    {bx bY : Box} {cands : List PBox} {x y : Site}
    (hc : checkAgreesAnyZ bx bY cands = true)
    (hx : bx.mem x) (hy : bY.mem y)
    (hW : ∀ bc ∈ cands, ∃ z ∈ W, bc.mem z) : Agrees p.built W x y := by
  unfold checkAgreesAnyZ at hc
  simp only [Bool.or_eq_true] at hc
  rcases hc with hd | hf
  · exact agrees_of_dist_ge (checkDistZ_sound hd hx hy)
  · exact agrees_of_four (checkFourAnyZ_sound hf hx.xy hy.xy hW)

/-! ## 6. 高速中点 + Lipschitz 显式半径检查器（桥接 `fourWitness_explicit_radius`） -/

/-- `PBox` 缩放 `2*S` 下的精确整数中点 `(lo + hi)`。 -/
def mid2 (b : PBox) : ℤ × ℤ :=
  (b.1.lo + b.1.hi, b.2.lo + b.2.hi)

/-- `PBox` 缩放 `2*S` 下的曼哈顿半径上界 `(hi_x - lo_x) + (hi_y - lo_y)`。 -/
def rad2 (b : PBox) : ℤ :=
  max 0 (b.1.hi - b.1.lo) + max 0 (b.2.hi - b.2.lo)

/-- 整数二维点的 1-范数（上界 Euclidean 2-范数）。 -/
def norm1Z (u : ℤ × ℤ) : ℤ :=
  (u.1.natAbs : ℤ) + (u.2.natAbs : ℤ)

/-- 精确整数点 `turn`（平移不变）。 -/
def turnPtZ (p q a : ℤ × ℤ) : ℤ :=
  (q.1 - p.1) * (a.2 - p.2) - (q.2 - p.2) * (a.1 - p.1)

/-- 精确整数点 `inc`（平移不变）。 -/
def incPtZ (p q a b : ℤ × ℤ) : ℤ :=
  let qx := q.1 - p.1; let qy := q.2 - p.2
  let ax := a.1 - p.1; let ay := a.2 - p.2
  let bx := b.1 - p.1; let b2y := b.2 - p.2
  (qx * ay - qy * ax) * (bx * bx + b2y * b2y) -
  (qx * b2y - qy * bx) * (ax * ax + ay * ay) +
  (ax * b2y - ay * bx) * (qx * qx + qy * qy)

/-- 定向中点 + Lipschitz 显式半径检查（仅单向 `a` 左 `b` 右）。 -/
def checkFourLipschitzDirZ (bp bq ba bb : PBox) : Bool :=
  let C : ℤ := 2 * S
  let pm := mid2 bp; let qm := mid2 bq; let am := mid2 ba; let bm := mid2 bb
  let RZ : ℤ := max (norm1Z pm) (max (norm1Z qm) (max (norm1Z am) (norm1Z bm)))
  let δZ : ℤ := max (rad2 bp) (max (rad2 bq) (max (rad2 ba) (rad2 bb)))
  let ta := turnPtZ pm qm am
  let tb := turnPtZ pm qm bm
  let det := incPtZ pm qm am bm
  let lhs := 145 * (RZ + C) ^ 3 * δZ
  decide (0 < ta) && decide (tb < 0) && decide (det < 0) &&
  decide (δZ ≤ C) &&
  decide (lhs ≤ ta * C ^ 2) &&
  decide (lhs ≤ (-tb) * C ^ 2) &&
  decide (lhs ≤ -det)

/-- 双向中点 + Lipschitz 显式半径检查器。 -/
def checkFourLipschitzZ (bp bq ba bb : PBox) : Bool :=
  checkFourLipschitzDirZ bp bq ba bb || checkFourLipschitzDirZ bp bq bb ba

/-- 综合高速检查器：距离平方 ≥ 标签差平方，或中点 + Lipschitz 严格 Four。 -/
def checkAgreesLipschitzZ (bx bY : Box) (ba bb : PBox) : Bool :=
  checkDistZ bx bY || checkFourLipschitzZ bx.xy bY.xy ba bb

/-- 缩放 `2*SR` 的中点实数坐标。 -/
private noncomputable def toMidP (u : ℤ × ℤ) : P :=
  vec2 ((u.1 : ℝ) / (2 * SR)) ((u.2 : ℝ) / (2 * SR))

private lemma toMidP_zero (u : ℤ × ℤ) : toMidP u 0 = (u.1 : ℝ) / (2 * SR) := by
  simp [toMidP, vec2]

private lemma toMidP_one (u : ℤ × ℤ) : toMidP u 1 = (u.2 : ℝ) / (2 * SR) := by
  simp [toMidP, vec2]

private lemma norm1Z_cast (u : ℤ × ℤ) : (norm1Z u : ℝ) = |(u.1 : ℝ)| + |(u.2 : ℝ)| := by
  unfold norm1Z
  have h1 : ((u.1.natAbs : ℤ) : ℝ) = |(u.1 : ℝ)| := by
    rw [Int.cast_natCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have h2 : ((u.2.natAbs : ℤ) : ℝ) = |(u.2 : ℝ)| := by
    rw [Int.cast_natCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [Int.cast_add, h1, h2]

private lemma norm_toMidP_le (u : ℤ × ℤ) : ‖toMidP u‖ ≤ (norm1Z u : ℝ) / (2 * SR) := by
  have h2S : (0 : ℝ) < 2 * SR := by linarith [SR_pos]
  have hsq : ‖toMidP u‖ ^ 2 ≤ ((norm1Z u : ℝ) / (2 * SR)) ^ 2 := by
    rw [norm2, toMidP_zero, toMidP_one, div_pow, norm1Z_cast]
    have hnn : 0 ≤ |(u.1 : ℝ)| * |(u.2 : ℝ)| := by positivity
    have h1 : (u.1 : ℝ) * (u.1 : ℝ) = |(u.1 : ℝ)| ^ 2 := by rw [← sq, sq_abs]
    have h2 : (u.2 : ℝ) * (u.2 : ℝ) = |(u.2 : ℝ)| ^ 2 := by rw [← sq, sq_abs]
    rw [div_mul_div_comm, div_mul_div_comm, ← add_div, h1, h2, ← sq]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hnn : 0 ≤ (norm1Z u : ℝ) / (2 * SR) := by
    rw [norm1Z_cast]; positivity
  nlinarith [norm_nonneg (toMidP u)]

private lemma dist_toMidP_le {b : PBox} {z : P} (hz : b.mem z) :
    dist z (toMidP (mid2 b)) ≤ (rad2 b : ℝ) / (2 * SR) := by
  have h2S : (0 : ℝ) < 2 * SR := by linarith [SR_pos]
  have hx1 : (b.1.lo : ℝ) ≤ z 0 * SR := by
    have := mul_le_mul_of_nonneg_right hz.1.1 SR_pos.le
    rwa [div_mul_cancel₀ _ SR_ne] at this
  have hx2 : z 0 * SR ≤ (b.1.hi : ℝ) := by
    have := mul_le_mul_of_nonneg_right hz.1.2 SR_pos.le
    rwa [div_mul_cancel₀ _ SR_ne] at this
  have hy1 : (b.2.lo : ℝ) ≤ z 1 * SR := by
    have := mul_le_mul_of_nonneg_right hz.2.1 SR_pos.le
    rwa [div_mul_cancel₀ _ SR_ne] at this
  have hy2 : z 1 * SR ≤ (b.2.hi : ℝ) := by
    have := mul_le_mul_of_nonneg_right hz.2.2 SR_pos.le
    rwa [div_mul_cancel₀ _ SR_ne] at this
  have hdx : |z 0 - ((mid2 b).1 : ℝ) / (2 * SR)| ≤ ((b.1.hi - b.1.lo : ℤ) : ℝ) / (2 * SR) := by
    rw [abs_le]
    unfold mid2
    push_cast
    constructor
    · rw [← neg_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ h2S]; linarith
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2S]; linarith
  have hdy : |z 1 - ((mid2 b).2 : ℝ) / (2 * SR)| ≤ ((b.2.hi - b.2.lo : ℤ) : ℝ) / (2 * SR) := by
    rw [abs_le]
    unfold mid2
    push_cast
    constructor
    · rw [← neg_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ h2S]; linarith
    · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ h2S]; linarith
  have hrx_nn : (0 : ℝ) ≤ (b.1.hi - b.1.lo : ℤ) := by
    have : (b.1.lo : ℝ) ≤ (b.1.hi : ℝ) := hx1.trans hx2
    push_cast; linarith
  have hry_nn : (0 : ℝ) ≤ (b.2.hi - b.2.lo : ℤ) := by
    have : (b.2.lo : ℝ) ≤ (b.2.hi : ℝ) := hy1.trans hy2
    push_cast; linarith
  have hrad : (rad2 b : ℝ) = ((b.1.hi - b.1.lo : ℤ) : ℝ) + ((b.2.hi - b.2.lo : ℤ) : ℝ) := by
    unfold rad2
    have h1 : max (0 : ℤ) (b.1.hi - b.1.lo) = b.1.hi - b.1.lo :=
      max_eq_right (by exact_mod_cast hrx_nn)
    have h2 : max (0 : ℤ) (b.2.hi - b.2.lo) = b.2.hi - b.2.lo :=
      max_eq_right (by exact_mod_cast hry_nn)
    rw [h1, h2]; push_cast; ring
  have hsq : dist z (toMidP (mid2 b)) ^ 2 ≤ ((rad2 b : ℝ) / (2 * SR)) ^ 2 := by
    rw [dist_eq_norm, norm2]
    simp only [PiLp.sub_apply, toMidP_zero, toMidP_one]
    rw [hrad, add_div]
    have h1 : (z 0 - ((mid2 b).1 : ℝ) / (2 * SR)) ^ 2 ≤
        (((b.1.hi - b.1.lo : ℤ) : ℝ) / (2 * SR)) ^ 2 := by
      have := sq_le_sq.mpr (hdx.trans_eq (abs_of_nonneg (div_nonneg hrx_nn h2S.le)).symm)
      simpa using this
    have h2 : (z 1 - ((mid2 b).2 : ℝ) / (2 * SR)) ^ 2 ≤
        (((b.2.hi - b.2.lo : ℤ) : ℝ) / (2 * SR)) ^ 2 := by
      have := sq_le_sq.mpr (hdy.trans_eq (abs_of_nonneg (div_nonneg hry_nn h2S.le)).symm)
      simpa using this
    have hcross : 0 ≤ (((b.1.hi - b.1.lo : ℤ) : ℝ) / (2 * SR)) *
        (((b.2.hi - b.2.lo : ℤ) : ℝ) / (2 * SR)) := by positivity
    nlinarith
  have hr_nn : 0 ≤ (rad2 b : ℝ) / (2 * SR) := by rw [hrad]; positivity
  nlinarith [dist_nonneg (x := z) (y := toMidP (mid2 b))]

private lemma turn_toMidP (p q a : ℤ × ℤ) :
    DT.turn (toMidP p) (toMidP q) (toMidP a) = (turnPtZ p q a : ℝ) / (2 * SR) ^ 2 := by
  have h2S : (2 * SR : ℝ) ≠ 0 := by linarith [SR_pos]
  unfold DT.turn turnPtZ
  simp only [toMidP_zero, toMidP_one]
  push_cast
  field_simp [h2S]

private lemma inc_toMidP (p q a b : ℤ × ℤ) :
    DT.inc (toMidP p) (toMidP q) (toMidP a) (toMidP b) =
      (incPtZ p q a b : ℝ) / (2 * SR) ^ 4 := by
  have h2S : (2 * SR : ℝ) ≠ 0 := by linarith [SR_pos]
  rw [inc_eq_incRel]
  unfold incRel incPtZ
  simp only [toMidP_zero, toMidP_one]
  push_cast
  field_simp [h2S]

theorem checkFourLipschitzDirZ_sound {bp bq ba bb : PBox} {p q a b : P}
    (hc : checkFourLipschitzDirZ bp bq ba bb = true)
    (hp : bp.mem p) (hq : bq.mem q) (ha : ba.mem a) (hb : bb.mem b) :
    FourWitness p q a b := by
  unfold checkFourLipschitzDirZ at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨hta, htb⟩, hdet⟩, hδC⟩, hlta⟩, hltb⟩, hldet⟩ := hc
  set C : ℝ := 2 * SR
  have hC : 0 < C := by unfold C; linarith [SR_pos]
  have hCZ : ((2 * S : ℤ) : ℝ) = C := by unfold C SR; push_cast; rfl
  set pm := mid2 bp; set qm := mid2 bq; set am := mid2 ba; set bm := mid2 bb
  set RZ : ℤ := max (norm1Z pm) (max (norm1Z qm) (max (norm1Z am) (norm1Z bm)))
  set δZ : ℤ := max (rad2 bp) (max (rad2 bq) (max (rad2 ba) (rad2 bb)))
  set R : ℝ := (RZ : ℝ) / C
  set δ : ℝ := (δZ : ℝ) / C
  have hnp : ‖toMidP pm‖ ≤ R := (norm_toMidP_le pm).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left (norm1Z pm) _) hC.le)
  have hnq : ‖toMidP qm‖ ≤ R := (norm_toMidP_le qm).trans
    (div_le_div_of_nonneg_right (by
      exact_mod_cast (le_max_left (norm1Z qm) _).trans (le_max_right _ _)) hC.le)
  have hna : ‖toMidP am‖ ≤ R := (norm_toMidP_le am).trans
    (div_le_div_of_nonneg_right (by
      exact_mod_cast ((le_max_left (norm1Z am) _).trans (le_max_right _ _)).trans (le_max_right _ _)) hC.le)
  have hnb : ‖toMidP bm‖ ≤ R := (norm_toMidP_le bm).trans
    (div_le_div_of_nonneg_right (by
      exact_mod_cast ((le_max_right (norm1Z am) _).trans (le_max_right _ _)).trans (le_max_right _ _)) hC.le)
  have hdp : dist p (toMidP pm) ≤ δ := (dist_toMidP_le hp).trans
    (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left (rad2 bp) _) hC.le)
  have hdq : dist q (toMidP qm) ≤ δ := (dist_toMidP_le hq).trans
    (div_le_div_of_nonneg_right (by
      exact_mod_cast (le_max_left (rad2 bq) _).trans (le_max_right _ _)) hC.le)
  have hda : dist a (toMidP am) ≤ δ := (dist_toMidP_le ha).trans
    (div_le_div_of_nonneg_right (by
      exact_mod_cast ((le_max_left (rad2 ba) _).trans (le_max_right _ _)).trans (le_max_right _ _)) hC.le)
  have hdb : dist b (toMidP bm) ≤ δ := (dist_toMidP_le hb).trans
    (div_le_div_of_nonneg_right (by
      exact_mod_cast ((le_max_right (rad2 ba) _).trans (le_max_right _ _)).trans (le_max_right _ _)) hC.le)
  have hw_mid : FourWitness (toMidP pm) (toMidP qm) (toMidP am) (toMidP bm) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [turn_toMidP]; exact div_pos (by exact_mod_cast hta) (by positivity)
    · rw [turn_toMidP]; exact div_neg_of_neg_of_pos (by exact_mod_cast htb) (by positivity)
    · rw [inc_toMidP]; exact div_neg_of_neg_of_pos (by exact_mod_cast hdet) (by positivity)
  have hstab := (fourWitness_explicit_radius hnp hnq hna hnb hw_mid).2
  have hR_nn : 0 ≤ R := (norm_nonneg _).trans hnp
  have hden : 0 < 145 * (R + 1) ^ 3 := by positivity
  have hlhs_eq : 145 * (R + 1) ^ 3 * δ =
      ((145 * (RZ + 2 * S) ^ 3 * δZ : ℤ) : ℝ) / C ^ 4 := by
    have h1 : ((145 * (RZ + 2 * S) ^ 3 * δZ : ℤ) : ℝ) = 145 * ((RZ : ℝ) + C) ^ 3 * (δZ : ℝ) := by
      push_cast
      rw [show (2 : ℝ) * (S : ℝ) = C by unfold C SR; rfl]
    rw [h1]
    unfold R δ
    field_simp [hC.ne']
  have hδ_le_1 : δ ≤ 1 := by
    unfold δ
    rw [div_le_one hC, ← hCZ]
    exact_mod_cast hδC
  have hδ_le_margin : δ ≤ fourMargin (toMidP pm) (toMidP qm) (toMidP am) (toMidP bm) /
      (145 * (R + 1) ^ 3) := by
    rw [le_div_iff₀ hden, mul_comm, hlhs_eq]
    unfold fourMargin
    simp only [le_min_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [turn_toMidP]
      have h1 : ((145 * (RZ + 2 * S) ^ 3 * δZ : ℤ) : ℝ) ≤
          ((turnPtZ pm qm am * (2 * S) ^ 2 : ℤ) : ℝ) := by exact_mod_cast hlta
      have h2 : ((turnPtZ pm qm am * (2 * S) ^ 2 : ℤ) : ℝ) / C ^ 4 =
          (turnPtZ pm qm am : ℝ) / C ^ 2 := by
        rw [Int.cast_mul, Int.cast_pow, hCZ]; field_simp [hC.ne']
      exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq h2
    · rw [turn_toMidP, ← neg_div]
      have h1 : ((145 * (RZ + 2 * S) ^ 3 * δZ : ℤ) : ℝ) ≤
          ((-turnPtZ pm qm bm * (2 * S) ^ 2 : ℤ) : ℝ) := by exact_mod_cast hltb
      have h2 : ((-turnPtZ pm qm bm * (2 * S) ^ 2 : ℤ) : ℝ) / C ^ 4 =
          (-turnPtZ pm qm bm : ℝ) / C ^ 2 := by
        rw [Int.cast_mul, Int.cast_neg, Int.cast_pow, hCZ]; field_simp [hC.ne']
      exact (div_le_div_of_nonneg_right h1 (by positivity)).trans_eq h2
    · rw [inc_toMidP, ← neg_div]
      have h1 : ((145 * (RZ + 2 * S) ^ 3 * δZ : ℤ) : ℝ) ≤
          ((-incPtZ pm qm am bm : ℤ) : ℝ) := by exact_mod_cast hldet
      exact div_le_div_of_nonneg_right h1 (by positivity)
  have hδ_le_min : δ ≤ min 1 (fourMargin (toMidP pm) (toMidP qm) (toMidP am) (toMidP bm) /
      (145 * (R + 1) ^ 3)) := le_min hδ_le_1 hδ_le_margin
  exact hstab p q a b (hdp.trans hδ_le_min) (hdq.trans hδ_le_min)
    (hda.trans hδ_le_min) (hdb.trans hδ_le_min)

theorem checkFourLipschitzZ_sound {bp bq ba bb : PBox} {p q a b : P}
    (hc : checkFourLipschitzZ bp bq ba bb = true)
    (hp : bp.mem p) (hq : bq.mem q) (ha : ba.mem a) (hb : bb.mem b) :
    FourWitness p q a b ∨ FourWitness p q b a := by
  unfold checkFourLipschitzZ at hc
  simp only [Bool.or_eq_true] at hc
  rcases hc with h | h
  · exact Or.inl (checkFourLipschitzDirZ_sound h hp hq ha hb)
  · exact Or.inr (checkFourLipschitzDirZ_sound h hp hq hb ha)

theorem checkAgreesLipschitzZ_built_sound (p : Plan) {W : Set P}
    {bx bY : Box} {ba bb : PBox} {x y : Site} {a b : P}
    (hc : checkAgreesLipschitzZ bx bY ba bb = true)
    (hx : bx.mem x) (hy : bY.mem y) (ha : ba.mem a) (hb : bb.mem b)
    (haW : a ∈ W) (hbW : b ∈ W) : Agrees p.built W x y := by
  unfold checkAgreesLipschitzZ at hc
  simp only [Bool.or_eq_true] at hc
  rcases hc with hd | hf
  · exact agrees_of_dist_ge (checkDistZ_sound hd hx hy)
  · exact agrees_of_fourWitness_either haW hbW (checkFourLipschitzZ_sound hf hx.xy hy.xy ha hb)

/-! ## 7. 内核 `by decide` 自检（无 `native_decide`） -/

-- 自检 1：微观尺度（约 10⁻¹⁵ 间距）的距离平方测试，ZIv 无舍入直接通过
private def sampleMicroX : Box := Box.ofScaled 100000000000000000000 100000000000000000001
  0 1 0 1
private def sampleMicroY : Box := Box.ofScaled 100000000000000100000 100000000000000100001
  0 1 50000 50001

example : checkDistZ sampleMicroX sampleMicroY = true := by decide

-- 自检 2：严格 Four 四元组：p=(0,0), q=(1,0), a=(0.5, 0.2), b=(0.5, -0.2)
-- （a, b 严格位于以 pq 为直径的圆内部，使 inc < 0）
private def boxP : PBox := PBox.ofScaled 0 10000000000000 0 10000000000000
private def boxQ : PBox := PBox.ofScaled 99999999999990000000 100000000000000000000 0 10000000000000
private def boxA : PBox := PBox.ofScaled 50000000000000000000 50000000000001000000 20000000000000000000 20000000000001000000
private def boxB : PBox := PBox.ofScaled 50000000000000000000 50000000000001000000 (-20000000000001000000) (-20000000000000000000)

example : checkFourZ boxP boxQ boxA boxB = true := by decide
example : checkFourZ boxP boxQ boxB boxA = true := by decide
example : checkFourLipschitzZ boxP boxQ boxA boxB = true := by decide
example : checkFourLipschitzZ boxP boxQ boxB boxA = true := by decide

-- 自检 3：共圆四点 (0,0), (1,0), (0.5, 0.5), (0.5, -0.5) —— inc = 0，checkFourZ 必须为 false，
-- 但 checkZeroSupportZ 必须为 true（严格排斥 s = 0 支持直线！）
private def boxA_c : PBox := PBox.point 50000000000000000000 50000000000000000000
private def boxB_c : PBox := PBox.point 50000000000000000000 (-50000000000000000000)
private def boxP_c : PBox := PBox.point 0 0
private def boxQ_c : PBox := PBox.point 100000000000000000000 0

example : checkFourZ boxP_c boxQ_c boxA_c boxB_c = false := by decide
example : checkZeroSupportZ boxP_c boxQ_c boxA_c boxB_c = true := by decide

-- 自检 4：圆外两挡点 (0.5, 2) 与 (0.5, -2) —— 非阻挡反例，checkFourZ 必须为 false
private def boxA_out : PBox := PBox.point 50000000000000000000 200000000000000000000
private def boxB_out : PBox := PBox.point 50000000000000000000 (-200000000000000000000)

example : checkFourZ boxP_c boxQ_c boxA_out boxB_out = false := by decide

-- 自检 5：综合检查器与候选列表检查器
private def sampleSX : Box := (boxP.1, boxP.2, ⟨0, 10000000000000⟩)
private def sampleSY : Box := (boxQ.1, boxQ.2, ⟨150000000000000000000, 150000000000010000000⟩)

example : checkDistZ sampleSX sampleSY = false := by decide
example : checkAgreesZ sampleSX sampleSY boxA boxB = true := by decide
example : checkAgreesLipschitzZ sampleSX sampleSY boxA boxB = true := by decide
example : checkAgreesAnyZ sampleSX sampleSY [boxA_out, boxA, boxB] = true := by decide

-- 自检 6：直接通过 `checkAgreesZ_built_sound` 构造 `Agrees p.built W x y` 的端到端示例
example (p : Plan) {W : Set P} {x y : Site} {a b : P}
    (hx : sampleSX.mem x) (hy : sampleSY.mem y) (ha : boxA.mem a) (hb : boxB.mem b)
    (haW : a ∈ W) (hbW : b ∈ W) : Agrees p.built W x y :=
  checkAgreesZ_built_sound p (by decide) hx hy ha hb haW hbW

/-! ## 8. 公理检查 -/

#print axioms excludes_zero_support
#print axioms agrees_of_fourWitness
#print axioms checkDistB_sound
#print axioms checkFourB_sound
#print axioms checkAgreesB_built_sound
#print axioms checkDistZ_sound
#print axioms checkZeroSupportZ_sound
#print axioms checkFourZ_sound
#print axioms checkAgreesZ_built_sound
#print axioms checkAgreesAnyZ_built_sound
#print axioms checkFourLipschitzDirZ_sound
#print axioms checkAgreesLipschitzZ_built_sound

end DT.Lean23N
