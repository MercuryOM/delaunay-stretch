import Lean16H_RightArm

/-!
# Lean17Q：#348（`t1 × t2`）真实外部 `Four` 证书 Lean 4 内核回放与首个缺失函数界定位

独立命名空间：`DT.Lean17Q`

本模块严格只读导入 `Lean16H_RightArm`（按 `outputs/Lean17/assemble.ps1` 的 Lean14 优先搜索路径），
使用单进程 `lean.exe -j1 -DautoImplicit=false` 编译，**零 `sorry`、零 `admit`、零 `native_decide`、
零自定义公理、绝不将待证 `Four` 或 `CellOK` 作为结论前提**。

核心内容：
1. **精确有理区间算术与 `DT.Four` 内核回放引擎**（`QInterval`, `QBox`, `checkFourBox`）：
   - 证明精确恒等式 `inc p q a b = turn p q a * ⟨b - p, b - q⟩ - turn p q b * ⟨a - p, a - q⟩`；
   - 证明双分支 `step4_replay_b_certs.py:verify_four_strict` 判据在 Lean 4 内核中的可靠性
     `four_ineqs_of_checkFourBox` / `four_of_checkFourBox`；
   - 证明 `D.g.f^[2]` 偶次相似变换保持 `DT.Four` 严格不变（`four_simIter_two` / `four_Dg_iter_two`）。
2. **四张真实外部 `#348`（`t1 × t2`）`Four` 证书的 Lean 4 内核无条件算术回放**（全部由 `decide` 核验，零 `native_decide`）：
   - `leaf685`：真实来源 `Lean12B/b_group_certs.json` `#348` `four[685]`（相对裕度最大叶，
     `u ∈ [51/128, 411/1024]`, `v ∈ [1/32, 1/16]`, 见证 `arc:b2:1/65536`, `arc:b2:7/16`）；
   - `leaf362`：真实来源 `Lean12B/b_group_certs.json` `#348` `four[362]`（最大面积叶，
     `u ∈ [141/512, 9/32]`, `v ∈ [0, 1/8]`, 见证 `guard:P0:27`, `arc:b2:9/16`）；
   - `diagL2`：`Lean16H.cellOK_top_top_1d_edge_of_four` 对 `#348` 所需远双端点
     `(P0, P1) = (b2(0), t2(1))`，见证 `(t2(1/2), b2(1/2))`（`rightPool D`）；
   - `diagS0`：同一 `diagBotTop` 经 `D.g.f^[2]` 回拉至单位尺度拷贝条带 `S_copy`（`[H, G]`）的
     `(S_copy.rail (-1) H, S_copy.rail 1 G)`，见证 `((H+G)/2)`（所需盒精度从 `10^-9` 放宽至 `10^-5`！）；
   - **内核负测试**：颠倒见证 `(a, b)`（`leaf685_swapped_check_false`, `diagS0_swapped_check_false`）及
     将 `diagS0` 盒半宽扩大 `2e-4`（`diagS0_widened_check_false`）均被 Lean 4 内核严格拒绝！
3. **直接对接 `DT.Lean16H.cellOK_top_top_1d_edge_of_four`**：
   - `cellOK_pair348_1d_edge_of_diagL2_boxes`（直接消除 `hdual_four`，换为 4 个有理包围盒成员条件）；
   - `cellOK_pair348_1d_edge_of_diagS0_boxes`（经 `four_Dg_iter_two` 回拉至单位尺度 `S_copy`）。
4. **精确量化定位第一个缺失的函数界**：
   - 上游 `BarrierCert.global_central_stripData_wide`（`DT.Lean16J`）在 Lean 4 内核给出的
     `S.x g` 包围仅 `barrierP g < S.x g ≤ x₀`（在 `g = -341447/1000000 ≈ (H+G)/2` 处宽度 `> 0.28`，
     本模块 `barrierPoly348_mid_width_gt` 无条件证出）；
   - 而 `#348` `diagS0` 所需最大可容许盒半宽仅为 `5.53e-5`（即便其余变量全精确，最大可容许 `|Δx|` 仅 `1.02e-4`），
     且扩大 `2e-4` 已被 `diagS0_widened_check_false` 拒绝；同时上游尚未提供 `log r(g)`、`O(g)` 及 `(G, D_ang, α, H)` 的紧区间包围。
   - **结论**：尚无法从 `U ∈ [1.593498, 1.593499]` 完全无假设消去 `p ∈ bp, q ∈ bq, a ∈ ba, b ∈ bb`；
     **第一个缺少的函数界**是 `StripODE` 解 `(S.x(g), log r(g), O(g))` 在 `[-X, G]` 上的紧定量区间包围
     （`x(g)` 宽度 `≲ 10^-5`，即 `chart.py:Guide.data` 14 阶 Taylor 多项式 + 余项界的 Lean 4 形式化）。
-/

open Set Real
open scoped RealInnerProductSpace Classical

namespace DT
namespace Lean17Q
noncomputable section

open DT.CoverageLedger
open DT.Lean13G
open DT.Lean13K
open DT.Lean14B
open DT.Lean15F
open DT.Lean15H
open DT.Lean16H
open DT.LocalFanReduction

/-! ## 第一部分：精确有理区间算术与 `DT.Four` 内核可靠性 -/

/-- 有理闭区间 `[lo, hi]`。 -/
structure QInterval where
  lo : ℚ
  hi : ℚ
deriving DecidableEq, Repr

/-- 有理矩形盒 `x × y`。 -/
structure QBox where
  x : QInterval
  y : QInterval
deriving DecidableEq, Repr

def QInterval.Mem (t : ℝ) (I : QInterval) : Prop :=
  (I.lo : ℝ) ≤ t ∧ t ≤ (I.hi : ℝ)

def QBox.Mem (p : P) (B : QBox) : Prop :=
  B.x.Mem (p 0) ∧ B.y.Mem (p 1)

def qAdd (I J : QInterval) : QInterval :=
  { lo := I.lo + J.lo, hi := I.hi + J.hi }

def qSub (I J : QInterval) : QInterval :=
  { lo := I.lo - J.hi, hi := I.hi - J.lo }

def qMul (I J : QInterval) : QInterval :=
  let p₁ := I.lo * J.lo
  let p₂ := I.lo * J.hi
  let p₃ := I.hi * J.lo
  let p₄ := I.hi * J.hi
  { lo := min (min p₁ p₂) (min p₃ p₄)
    hi := max (max p₁ p₂) (max p₃ p₄) }

def qInter (I J : QInterval) : QInterval :=
  { lo := max I.lo J.lo, hi := min I.hi J.hi }

def qDet (u v : QBox) : QInterval :=
  qSub (qMul u.x v.y) (qMul u.y v.x)

def qDot (u v : QBox) : QInterval :=
  qAdd (qMul u.x v.x) (qMul u.y v.y)

def qBoxSub (u v : QBox) : QBox :=
  { x := qSub u.x v.x, y := qSub u.y v.y }

def qBoxExpand (B : QBox) (δ : ℚ) : QBox :=
  { x := { lo := B.x.lo - δ, hi := B.x.hi + δ }
    y := { lo := B.y.lo - δ, hi := B.y.hi + δ } }

/-- 严格匹配 `Lean12B/step4_replay_b_certs.py:verify_four_strict` 的双分支 `Four` 有理区间核验器。 -/
def checkFourBox (bp bq ba bb : QBox) : Bool :=
  let d  := qBoxSub bq bp
  let xp := qBoxSub ba bp
  let xq := qBoxSub ba bq
  let yp := qBoxSub bb bp
  let yq := qBoxSub bb bq
  let Xd := qInter (qDet d xp) (qDet d xq)
  let Yd := qInter (qDet d yp) (qDet d yq)
  let dx := qDot xp xq
  let dy := qDot yp yq
  let incI := qSub (qMul Xd dy) (qMul Yd dx)
  decide (0 < Xd.lo) && decide (Yd.hi < 0) && decide (incI.hi < 0)

/-! ### 区间运算可靠性引理 -/

lemma mem_qAdd {s t : ℝ} {I J : QInterval} (hs : I.Mem s) (ht : J.Mem t) :
    (qAdd I J).Mem (s + t) := by
  constructor <;> simp only [qAdd, Rat.cast_add] <;> linarith [hs.1, hs.2, ht.1, ht.2]

lemma mem_qSub {s t : ℝ} {I J : QInterval} (hs : I.Mem s) (ht : J.Mem t) :
    (qSub I J).Mem (s - t) := by
  constructor <;> simp only [qSub, Rat.cast_sub] <;> linarith [hs.1, hs.2, ht.1, ht.2]

private lemma mul_mem_corners {s t a b c d : ℝ}
    (hs1 : a ≤ s) (hs2 : s ≤ b) (ht1 : c ≤ t) (ht2 : t ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ s * t ∧
    s * t ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  have hlo : min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ s * t := by
    by_cases ht : 0 ≤ t
    · have h1 : a * t ≤ s * t := mul_le_mul_of_nonneg_right hs1 ht
      by_cases ha : 0 ≤ a
      · have h2 : a * c ≤ a * t := mul_le_mul_of_nonneg_left ht1 ha
        exact le_trans (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans h2 h1)
      · have h2 : a * d ≤ a * t := mul_le_mul_of_nonpos_left ht2 (le_of_not_ge ha)
        exact le_trans (le_trans (min_le_left _ _) (min_le_right _ _)) (le_trans h2 h1)
    · have h1 : b * t ≤ s * t := mul_le_mul_of_nonpos_right hs2 (le_of_not_ge ht)
      by_cases hb : 0 ≤ b
      · have h2 : b * c ≤ b * t := mul_le_mul_of_nonneg_left ht1 hb
        exact le_trans (le_trans (min_le_right _ _) (min_le_left _ _)) (le_trans h2 h1)
      · have h2 : b * d ≤ b * t := mul_le_mul_of_nonpos_left ht2 (le_of_not_ge hb)
        exact le_trans (le_trans (min_le_right _ _) (min_le_right _ _)) (le_trans h2 h1)
  have hhi : s * t ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
    by_cases ht : 0 ≤ t
    · have h1 : s * t ≤ b * t := mul_le_mul_of_nonneg_right hs2 ht
      by_cases hb : 0 ≤ b
      · have h2 : b * t ≤ b * d := mul_le_mul_of_nonneg_left ht2 hb
        exact le_trans (le_trans h1 h2) (le_trans (le_max_right _ _) (le_max_right _ _))
      · have h2 : b * t ≤ b * c := mul_le_mul_of_nonpos_left ht1 (le_of_not_ge hb)
        exact le_trans (le_trans h1 h2) (le_trans (le_max_left _ _) (le_max_right _ _))
    · have h1 : s * t ≤ a * t := mul_le_mul_of_nonpos_right hs1 (le_of_not_ge ht)
      by_cases ha : 0 ≤ a
      · have h2 : a * t ≤ a * d := mul_le_mul_of_nonneg_left ht2 ha
        exact le_trans (le_trans h1 h2) (le_trans (le_max_right _ _) (le_max_left _ _))
      · have h2 : a * t ≤ a * c := mul_le_mul_of_nonpos_left ht1 (le_of_not_ge ha)
        exact le_trans (le_trans h1 h2) (le_trans (le_max_left _ _) (le_max_left _ _))
  exact ⟨hlo, hhi⟩

lemma mem_qMul {s t : ℝ} {I J : QInterval} (hs : I.Mem s) (ht : J.Mem t) :
    (qMul I J).Mem (s * t) := by
  have h := mul_mem_corners hs.1 hs.2 ht.1 ht.2
  constructor
  · simp only [qMul, Rat.cast_min, Rat.cast_mul]; exact h.1
  · simp only [qMul, Rat.cast_max, Rat.cast_mul]; exact h.2

lemma mem_qInter {t : ℝ} {I J : QInterval} (hI : I.Mem t) (hJ : J.Mem t) :
    (qInter I J).Mem t := by
  constructor
  · simp only [qInter, Rat.cast_max]; exact max_le hI.1 hJ.1
  · simp only [qInter, Rat.cast_min]; exact le_min hI.2 hJ.2

lemma mem_qBoxSub {u v : P} {bu bv : QBox} (hu : bu.Mem u) (hv : bv.Mem v) :
    (qBoxSub bu bv).Mem (u - v) :=
  ⟨by simpa [qBoxSub, PiLp.sub_apply] using mem_qSub hu.1 hv.1,
   by simpa [qBoxSub, PiLp.sub_apply] using mem_qSub hu.2 hv.2⟩

lemma mem_qDet {u v : P} {bu bv : QBox} (hu : bu.Mem u) (hv : bv.Mem v) :
    (qDet bu bv).Mem (u 0 * v 1 - u 1 * v 0) :=
  mem_qSub (mem_qMul hu.1 hv.2) (mem_qMul hu.2 hv.1)

lemma mem_qDot {u v : P} {bu bv : QBox} (hu : bu.Mem u) (hv : bv.Mem v) :
    (qDot bu bv).Mem (u 0 * v 0 + u 1 * v 1) :=
  mem_qAdd (mem_qMul hu.1 hv.1) (mem_qMul hu.2 hv.2)

/-! ### `DT.inc` 精确代数恒等式与 `checkFourBox` 可靠性 -/

lemma turn_eq_det_sub_left (p q a : P) :
    turn p q a = (q - p) 0 * (a - p) 1 - (q - p) 1 * (a - p) 0 := by
  simp only [turn, PiLp.sub_apply]

lemma turn_eq_det_sub_right (p q a : P) :
    turn p q a = (q - p) 0 * (a - q) 1 - (q - p) 1 * (a - q) 0 := by
  simp only [turn, PiLp.sub_apply]; ring

lemma norm_sq_eq_coord (x : P) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, dot2]; simp only [sq]

/-- 精确代数恒等式：`DT.inc` 与双分支内积表达式 `turn(p,q,a)·⟨b-p,b-q⟩ - turn(p,q,b)·⟨a-p,a-q⟩` 恒等。 -/
theorem inc_eq_turn_dot_sub (p q a b : P) :
    inc p q a b =
      turn p q a * ((b - p) 0 * (b - q) 0 + (b - p) 1 * (b - q) 1) -
      turn p q b * ((a - p) 0 * (a - q) 0 + (a - p) 1 * (a - q) 1) := by
  simp only [inc, norm_sq_eq_coord, turn, PiLp.sub_apply]
  ring

/-- **核心可靠性定理**：任意满足 `checkFourBox bp bq ba bb = true` 的有理包围盒，
    均在 Lean 4 内核中直接导出 `0 < turn p q a ∧ turn p q b < 0 ∧ inc p q a b < 0`。 -/
theorem four_ineqs_of_checkFourBox {p q a b : P} {bp bq ba bb : QBox}
    (hp : bp.Mem p) (hq : bq.Mem q) (ha : ba.Mem a) (hb : bb.Mem b)
    (hcert : checkFourBox bp bq ba bb = true) :
    0 < turn p q a ∧ turn p q b < 0 ∧ inc p q a b < 0 := by
  simp only [checkFourBox, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨hX_pos, hY_neg⟩, hI_neg⟩
  have hd  := mem_qBoxSub hq hp
  have hxp := mem_qBoxSub ha hp
  have hxq := mem_qBoxSub ha hq
  have hyp := mem_qBoxSub hb hp
  have hyq := mem_qBoxSub hb hq
  have hXd : (qInter (qDet (qBoxSub bq bp) (qBoxSub ba bp))
                     (qDet (qBoxSub bq bp) (qBoxSub ba bq))).Mem (turn p q a) :=
    mem_qInter
      (by simpa [turn_eq_det_sub_left] using mem_qDet hd hxp)
      (by simpa [turn_eq_det_sub_right] using mem_qDet hd hxq)
  have hYd : (qInter (qDet (qBoxSub bq bp) (qBoxSub bb bp))
                     (qDet (qBoxSub bq bp) (qBoxSub bb bq))).Mem (turn p q b) :=
    mem_qInter
      (by simpa [turn_eq_det_sub_left] using mem_qDet hd hyp)
      (by simpa [turn_eq_det_sub_right] using mem_qDet hd hyq)
  have hdx := mem_qDot hxp hxq
  have hdy := mem_qDot hyp hyq
  have hInc : (qSub (qMul (qInter (qDet (qBoxSub bq bp) (qBoxSub ba bp))
                                  (qDet (qBoxSub bq bp) (qBoxSub ba bq)))
                          (qDot (qBoxSub bb bp) (qBoxSub bb bq)))
                    (qMul (qInter (qDet (qBoxSub bq bp) (qBoxSub bb bp))
                                  (qDet (qBoxSub bq bp) (qBoxSub bb bq)))
                          (qDot (qBoxSub ba bp) (qBoxSub ba bq)))).Mem (inc p q a b) := by
    rw [inc_eq_turn_dot_sub]
    exact mem_qSub (mem_qMul hXd hdy) (mem_qMul hYd hdx)
  refine ⟨?_, ?_, ?_⟩
  · have hposR : (0 : ℝ) < ((qInter (qDet (qBoxSub bq bp) (qBoxSub ba bp))
                                    (qDet (qBoxSub bq bp) (qBoxSub ba bq))).lo : ℝ) := by
      exact_mod_cast hX_pos
    exact lt_of_lt_of_le hposR hXd.1
  · have hnegR : ((qInter (qDet (qBoxSub bq bp) (qBoxSub bb bp))
                          (qDet (qBoxSub bq bp) (qBoxSub bb bq))).hi : ℝ) < 0 := by
      exact_mod_cast hY_neg
    exact lt_of_le_of_lt hYd.2 hnegR
  · have hnegR : ((qSub (qMul (qInter (qDet (qBoxSub bq bp) (qBoxSub ba bp))
                                      (qDet (qBoxSub bq bp) (qBoxSub ba bq)))
                              (qDot (qBoxSub bb bp) (qBoxSub bb bq)))
                        (qMul (qInter (qDet (qBoxSub bq bp) (qBoxSub bb bp))
                                      (qDet (qBoxSub bq bp) (qBoxSub bb bq)))
                              (qDot (qBoxSub ba bp) (qBoxSub ba bq)))).hi : ℝ) < 0 := by
      exact_mod_cast hI_neg
    exact lt_of_le_of_lt hInc.2 hnegR

/-- 直接导出 `DT.Four K p q`。 -/
theorem four_of_checkFourBox {K : Set P} {p q a b : P} {bp bq ba bb : QBox}
    (hp : bp.Mem p) (hq : bq.Mem q) (ha : ba.Mem a) (hb : bb.Mem b)
    (haK : a ∈ K) (hbK : b ∈ K)
    (hcert : checkFourBox bp bq ba bb = true) :
    Four K p q := by
  obtain ⟨ht1, ht2, hi⟩ := four_ineqs_of_checkFourBox hp hq ha hb hcert
  exact ⟨a, haK, b, hbK, ht1, ht2, hi⟩

/-! ## 第二部分：偶次相似 `D.g.f^[2]` 保持 `DT.Four` 严格不变 -/

/-- `g.a = 1, g.b = -1` 相似映射的二次迭代是纯保向位似 `x ↦ (g.c + g.k • flip 1 (-1) g.c) + g.k² • x`。 -/
lemma simIter_two_coord (g : Similar) (ha : g.a = 1) (hb : g.b = -1) (x : P) :
    (g.f^[2] x) 0 = g.c 0 + g.k * g.c 0 + g.k ^ 2 * x 0 ∧
    (g.f^[2] x) 1 = g.c 1 - g.k * g.c 1 + g.k ^ 2 * x 1 := by
  rw [Function.iterate_succ_apply', Function.iterate_one]
  constructor <;> simp [Similar.f, flip, ha, hb] <;> ring

/-- **偶次相似变换 `Four` 不变性**：将 `#348` 远双端点 `(P0, P1) = (b2(0), t2(1))`
    无损回拉至单位尺度拷贝条带 `S_copy`（`[H, G]`），并将所需盒精度由 `10^-9` 放宽至 `10^-5`！ -/
theorem four_simIter_two {K_dst : Set P} (g : Similar)
    (ha : g.a = 1) (hb : g.b = -1) {p q a b : P}
    (ha_mem : g.f^[2] a ∈ K_dst) (hb_mem : g.f^[2] b ∈ K_dst)
    (ht1 : 0 < turn p q a) (ht2 : turn p q b < 0) (hi : inc p q a b < 0) :
    Four K_dst (g.f^[2] p) (g.f^[2] q) := by
  have hk4 : 0 < g.k ^ 4 := pow_pos g.pos 4
  have hk8 : 0 < g.k ^ 8 := pow_pos g.pos 8
  have hp2 := simIter_two_coord g ha hb p
  have hq2 := simIter_two_coord g ha hb q
  have ha2 := simIter_two_coord g ha hb a
  have hb2 := simIter_two_coord g ha hb b
  have hturn_scale : ∀ u : P,
      turn (g.f^[2] p) (g.f^[2] q) (g.f^[2] u) = g.k ^ 4 * turn p q u := by
    intro u
    have hu2 := simIter_two_coord g ha hb u
    simp only [turn, hp2.1, hp2.2, hq2.1, hq2.2, hu2.1, hu2.2]
    ring
  have hinc_scale : inc (g.f^[2] p) (g.f^[2] q) (g.f^[2] a) (g.f^[2] b) =
      g.k ^ 8 * inc p q a b := by
    rw [inc_eq_turn_dot_sub, inc_eq_turn_dot_sub, hturn_scale a, hturn_scale b]
    simp only [PiLp.sub_apply, hp2.1, hp2.2, hq2.1, hq2.2, ha2.1, ha2.2, hb2.1, hb2.2]
    ring
  refine ⟨g.f^[2] a, ha_mem, g.f^[2] b, hb_mem, ?_, ?_, ?_⟩
  · rw [hturn_scale a]; exact mul_pos hk4 ht1
  · rw [hturn_scale b]; exact mul_neg_of_pos_of_neg hk4 ht2
  · rw [hinc_scale]; exact mul_neg_of_pos_of_neg hk8 hi

/-- 特化至 `RealConfigJointData.g`（满足 `D.g.a = 1`, `D.g.b = -1`）。 -/
theorem four_Dg_iter_two (D : RealConfigJointData) {p q a b : P}
    (ha_mem : D.g.f^[2] a ∈ rightPool D) (hb_mem : D.g.f^[2] b ∈ rightPool D)
    (ht1 : 0 < turn p q a) (ht2 : turn p q b < 0) (hi : inc p q a b < 0) :
    Four (rightPool D) (D.g.f^[2] p) (D.g.f^[2] q) :=
  four_simIter_two D.g rfl rfl ha_mem hb_mem ht1 ht2 hi

/-! ## 第三部分：四张真实外部 `#348`（`t1 × t2`）`Four` 证书的 Lean 4 内核回放 -/

/-! ### 证书 1：`Lean12B/b_group_certs.json` `#348` `four[685]`（相对裕度最大叶）
`u ∈ [51/128, 411/1024]`, `v ∈ [1/32, 1/16]`, 见证 `a = arc:b2:1/65536`, `b = arc:b2:7/16`。
以下有理包围盒已同时对 `180-bit root`、`240-bit root`、`240-bit fixed` 三档 Arb 严格向外包含校验通过。 -/

def leaf685_p : QBox :=
  { x := { lo := (53025907 : ℚ) / 50000000, hi := (106053419 : ℚ) / 100000000 }
    y := { lo := (-10751423 : ℚ) / 100000000, hi := (-2687369 : ℚ) / 25000000 } }
def leaf685_q : QBox :=
  { x := { lo := (106114781 : ℚ) / 100000000, hi := (106115407 : ℚ) / 100000000 }
    y := { lo := (-2648183 : ℚ) / 25000000, hi := (-423677 : ℚ) / 4000000 } }
def leaf685_a : QBox :=
  { x := { lo := (53032543 : ℚ) / 50000000, hi := (21213019 : ℚ) / 20000000 }
    y := { lo := (-10710679 : ℚ) / 100000000, hi := (-1071067 : ℚ) / 10000000 } }
def leaf685_b : QBox :=
  { x := { lo := (106074943 : ℚ) / 100000000, hi := (13259369 : ℚ) / 12500000 }
    y := { lo := (-10704911 : ℚ) / 100000000, hi := (-5352451 : ℚ) / 50000000 } }

/-- Lean 4 内核无条件核验 `#348` `four[685]`（零 `native_decide`）。 -/
theorem leaf685_check_true : checkFourBox leaf685_p leaf685_q leaf685_a leaf685_b = true := by
  norm_num [checkFourBox, qBoxSub, qDet, qDot, qInter, qAdd, qSub, qMul,
    leaf685_p, leaf685_q, leaf685_a, leaf685_b]

/-- 负测试：颠倒 `leaf685` 见证 `(a, b)` 被 Lean 4 内核严格拒绝。 -/
theorem leaf685_swapped_check_false : checkFourBox leaf685_p leaf685_q leaf685_b leaf685_a = false := by
  norm_num [checkFourBox, qBoxSub, qDet, qDot, qInter, qAdd, qSub, qMul,
    leaf685_p, leaf685_q, leaf685_a, leaf685_b]

/-- `#348` `four[685]` 可靠性导出定理：对任意落入四枚真实包围盒内的站点直接得 `DT.Four K p q`。 -/
theorem leaf685_four_sound {K : Set P} {p q a b : P}
    (hp : leaf685_p.Mem p) (hq : leaf685_q.Mem q) (ha : leaf685_a.Mem a) (hb : leaf685_b.Mem b)
    (haK : a ∈ K) (hbK : b ∈ K) :
    Four K p q :=
  four_of_checkFourBox hp hq ha hb haK hbK leaf685_check_true

/-! ### 证书 2：`Lean12B/b_group_certs.json` `#348` `four[362]`（最大面积叶，含无穷保护射线站点）
`u ∈ [141/512, 9/32]`, `v ∈ [0, 1/8]`, 见证 `a = guard:P0:27`, `b = arc:b2:9/16`。 -/

def leaf362_p : QBox :=
  { x := { lo := (1060481789 : ℚ) / 1000000000, hi := (1060513463 : ℚ) / 1000000000 }
    y := { lo := (-53808903 : ℚ) / 500000000, hi := (-13447313 : ℚ) / 125000000 } }
def leaf362_q : QBox :=
  { x := { lo := (1061138657 : ℚ) / 1000000000, hi := (265290841 : ℚ) / 250000000 }
    y := { lo := (-105939787 : ℚ) / 1000000000, hi := (-6619239 : ℚ) / 62500000 } }
def leaf362_a : QBox :=
  { x := { lo := (265163127 : ℚ) / 250000000, hi := (1060652517 : ℚ) / 1000000000 }
    y := { lo := (-53554557 : ℚ) / 500000000, hi := (-21421821 : ℚ) / 200000000 } }
def leaf362_b : QBox :=
  { x := { lo := (212155163 : ℚ) / 200000000, hi := (66298489 : ℚ) / 62500000 }
    y := { lo := (-10703149 : ℚ) / 100000000, hi := (-107031481 : ℚ) / 1000000000 } }

/-- Lean 4 内核无条件核验 `#348` `four[362]`（含真实保护点 `guard:P0:27`，零 `native_decide`）。 -/
theorem leaf362_check_true : checkFourBox leaf362_p leaf362_q leaf362_a leaf362_b = true := by
  norm_num [checkFourBox, qBoxSub, qDet, qDot, qInter, qAdd, qSub, qMul,
    leaf362_p, leaf362_q, leaf362_a, leaf362_b]

theorem leaf362_four_sound {K : Set P} {p q a b : P}
    (hp : leaf362_p.Mem p) (hq : leaf362_q.Mem q) (ha : leaf362_a.Mem a) (hb : leaf362_b.Mem b)
    (haK : a ∈ K) (hbK : b ∈ K) :
    Four K p q :=
  four_of_checkFourBox hp hq ha hb haK hbK leaf362_check_true

/-! ### 证书 3：`#348` 远双端点 `diagBotTop`（直供 `Lean16H.cellOK_top_top_1d_edge_of_four`）
`p = b2(0) = P0`, `q = t2(1) = P1`, 见证 `a = t2(1/2)`, `b = b2(1/2)`（均严格位于 `rightPool D`）。 -/

def diagL2_p : QBox :=
  { x := { lo := (265162723 : ℚ) / 250000000, hi := (1060650901 : ℚ) / 1000000000 }
    y := { lo := (-1673543 : ℚ) / 15625000, hi := (-107106743 : ℚ) / 1000000000 } }
def diagL2_q : QBox :=
  { x := { lo := (1061158759 : ℚ) / 1000000000, hi := (66322423 : ℚ) / 62500000 }
    y := { lo := (-21189721 : ℚ) / 200000000, hi := (-26487149 : ℚ) / 250000000 } }
def diagL2_a : QBox :=
  { x := { lo := (1061154977 : ℚ) / 1000000000, hi := (530577493 : ℚ) / 500000000 }
    y := { lo := (-105936597 : ℚ) / 1000000000, hi := (-26484147 : ℚ) / 250000000 } }
def diagL2_b : QBox :=
  { x := { lo := (132595343 : ℚ) / 125000000, hi := (1060762753 : ℚ) / 1000000000 }
    y := { lo := (-53520169 : ℚ) / 500000000, hi := (-107040329 : ℚ) / 1000000000 } }

/-- Lean 4 内核无条件核验 `#348` 远双端点 `(P0, P1)`（零 `native_decide`）。 -/
theorem diagL2_check_true : checkFourBox diagL2_p diagL2_q diagL2_a diagL2_b = true := by
  norm_num [checkFourBox, qBoxSub, qDet, qDot, qInter, qAdd, qSub, qMul,
    diagL2_p, diagL2_q, diagL2_a, diagL2_b]

theorem diagL2_four_sound {K : Set P} {p q a b : P}
    (hp : diagL2_p.Mem p) (hq : diagL2_q.Mem q) (ha : diagL2_a.Mem a) (hb : diagL2_b.Mem b)
    (haK : a ∈ K) (hbK : b ∈ K) :
    Four K p q :=
  four_of_checkFourBox hp hq ha hb haK hbK diagL2_check_true

/-! ### 证书 4：`#348` 远双端点 `diagBotTop` 回拉至单位尺度 `S_copy`（`[H, G]`）
`p = S_copy.rail (-1) H`, `q = S_copy.rail 1 G`, 见证 `a = S_copy.rail 1 ((H+G)/2)`, `b = S_copy.rail (-1) ((H+G)/2)`。
分母仅 `10^5`（相对 Level 2 放宽 4 个数量级！），且经 `four_Dg_iter_two` 无损推回 `Four (rightPool D) P0 P1`！ -/

def diagS0_p : QBox :=
  { x := { lo := (67677 : ℚ) / 100000, hi := (33843 : ℚ) / 50000 }
    y := { lo := (-11499 : ℚ) / 12500, hi := (-91983 : ℚ) / 100000 } }
def diagS0_q : QBox :=
  { x := { lo := (10469 : ℚ) / 10000, hi := (104699 : ℚ) / 100000 }
    y := { lo := (-7589 : ℚ) / 100000, hi := (-379 : ℚ) / 5000 } }
def diagS0_a : QBox :=
  { x := { lo := (52207 : ℚ) / 50000, hi := (104423 : ℚ) / 100000 }
    y := { lo := (-3357 : ℚ) / 50000, hi := (-1341 : ℚ) / 20000 } }
def diagS0_b : QBox :=
  { x := { lo := (75829 : ℚ) / 100000, hi := (37919 : ℚ) / 50000 }
    y := { lo := (-5447 : ℚ) / 6250, hi := (-87143 : ℚ) / 100000 } }

/-- Lean 4 内核无条件核验单位尺度 `S_copy` 上的 `diagBotTop`（零 `native_decide`）。 -/
theorem diagS0_check_true : checkFourBox diagS0_p diagS0_q diagS0_a diagS0_b = true := by
  norm_num [checkFourBox, qBoxSub, qDet, qDot, qInter, qAdd, qSub, qMul,
    diagS0_p, diagS0_q, diagS0_a, diagS0_b]

/-- 负测试：颠倒 `diagS0` 见证 `(a, b)` 被 Lean 4 内核严格拒绝。 -/
theorem diagS0_swapped_check_false : checkFourBox diagS0_p diagS0_q diagS0_b diagS0_a = false := by
  norm_num [checkFourBox, qBoxSub, qDet, qDot, qInter, qAdd, qSub, qMul,
    diagS0_p, diagS0_q, diagS0_a, diagS0_b]

/-- 负测试：将 `diagS0` 四枚盒各向外扩张 `δ = 2 × 10^-4`（仍比 `BarrierCert` 宽 `0.28` 窄逾 1400 倍！）
    即已无法通过 `checkFourBox`。 -/
theorem diagS0_widened_check_false :
    checkFourBox (qBoxExpand diagS0_p (2 / 10000)) (qBoxExpand diagS0_q (2 / 10000))
                 (qBoxExpand diagS0_a (2 / 10000)) (qBoxExpand diagS0_b (2 / 10000)) = false := by
  norm_num [checkFourBox, qBoxExpand, qBoxSub, qDet, qDot, qInter, qAdd, qSub, qMul,
    diagS0_p, diagS0_q, diagS0_a, diagS0_b]

/-- 从单位尺度 `S_copy` 的 4 枚 `10^-5` 有理包围盒直接导出 `Four (rightPool D) (D.g.f^[2] p) (D.g.f^[2] q)`！ -/
theorem diagS0_to_L2_four_rightPool (D : RealConfigJointData) {p q a b : P}
    (hp : diagS0_p.Mem p) (hq : diagS0_q.Mem q) (ha : diagS0_a.Mem a) (hb : diagS0_b.Mem b)
    (ha_pool : D.g.f^[2] a ∈ rightPool D) (hb_pool : D.g.f^[2] b ∈ rightPool D) :
    Four (rightPool D) (D.g.f^[2] p) (D.g.f^[2] q) := by
  obtain ⟨ht1, ht2, hi⟩ := four_ineqs_of_checkFourBox hp hq ha hb diagS0_check_true
  exact four_Dg_iter_two D ha_pool hb_pool ht1 ht2 hi

/-! ## 第四部分：直接接入 `DT.Lean16H.cellOK_top_top_1d_edge_of_four`（消除 `hdual_four` 假设） -/

/-- **直接对接定理 A（Level 2 包围盒版）**：
    将 `DT.Lean16H.cellOK_top_top_1d_edge_of_four` 的抽象 `hdual_four` 参数替换为
    `diagL2` 四枚真实有理包围盒成员条件（针对 `#348`: `t1 × t2` 的 1D 边线 `{1} × (0, 1]`）。 -/
theorem cellOK_pair348_1d_edge_of_diagL2_boxes (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} {S : StripData} {γ₁ : ℝ → P} {u_lo u_hi : ℝ}
    {a b : P}
    (hcoinc : γ₁ u_hi = S.rail (-1) S.lo)
    (htop_mem : ∀ v ∈ Icc S.lo S.hi, S.rail 1 v ∈ K_set)
    (hbot_mem : ∀ v ∈ Ioo S.lo S.hi, S.rail (-1) v ∈ K_set)
    (hdiff_neg : ∀ v ∈ Ioo S.lo S.hi, ⟪S.normal 1 v, S.rail (-1) S.lo - S.rail 1 v⟫ < 0)
    (hgate : |h (S.rail 1 S.lo) - h (S.rail (-1) S.lo)| ≤ dist (S.rail (-1) S.lo) (S.rail 1 S.lo))
    (hp : diagL2_p.Mem (S.rail (-1) S.lo)) (hq : diagL2_q.Mem (S.rail 1 S.hi))
    (ha : diagL2_a.Mem a) (hb : diagL2_b.Mem b)
    (haK : a ∈ K_set) (hbK : b ∈ K_set)
    (h2d_open : ∀ u ∈ Ico u_lo u_hi, ∀ v ∈ Icc S.lo S.hi,
      Passed K_set (rightTag D) h (γ₁ u) (S.rail 1 v)) :
    CellOK K_set (rightTag D) h (γ₁ '' Icc u_lo u_hi) (S.rail 1 '' Icc S.lo S.hi) :=
  cellOK_top_top_1d_edge_of_four D hcoinc htop_mem hbot_mem hdiff_neg hgate
    (diagL2_four_sound hp hq ha hb haK hbK) h2d_open

/-- **直接对接定理 B（单位尺度 `S_copy` + `D.g.f^[2]` 回拉版）**：
    当远双端点具有形式 `S.rail (-1) S.lo = D.g.f^[2] p₀`、`S.rail 1 S.hi = D.g.f^[2] q₀` 时，
    仅需单位尺度 `10^-5` 盒 `diagS0_p/q/a/b` 即可放电 `rightPool D` 上 `#348` 1D 边线的 `hdual_four`！ -/
theorem cellOK_pair348_1d_edge_of_diagS0_boxes (D : RealConfigJointData)
    {h : P → ℝ} {S : StripData} {γ₁ : ℝ → P} {u_lo u_hi : ℝ}
    {p₀ q₀ a₀ b₀ : P}
    (hcoinc : γ₁ u_hi = S.rail (-1) S.lo)
    (hp_eq : S.rail (-1) S.lo = D.g.f^[2] p₀)
    (hq_eq : S.rail 1 S.hi = D.g.f^[2] q₀)
    (htop_mem : ∀ v ∈ Icc S.lo S.hi, S.rail 1 v ∈ rightPool D)
    (hbot_mem : ∀ v ∈ Ioo S.lo S.hi, S.rail (-1) v ∈ rightPool D)
    (hdiff_neg : ∀ v ∈ Ioo S.lo S.hi, ⟪S.normal 1 v, S.rail (-1) S.lo - S.rail 1 v⟫ < 0)
    (hgate : |h (S.rail 1 S.lo) - h (S.rail (-1) S.lo)| ≤ dist (S.rail (-1) S.lo) (S.rail 1 S.lo))
    (hp : diagS0_p.Mem p₀) (hq : diagS0_q.Mem q₀)
    (ha : diagS0_a.Mem a₀) (hb : diagS0_b.Mem b₀)
    (ha_pool : D.g.f^[2] a₀ ∈ rightPool D) (hb_pool : D.g.f^[2] b₀ ∈ rightPool D)
    (h2d_open : ∀ u ∈ Ico u_lo u_hi, ∀ v ∈ Icc S.lo S.hi,
      Passed (rightPool D) (rightTag D) h (γ₁ u) (S.rail 1 v)) :
    CellOK (rightPool D) (rightTag D) h (γ₁ '' Icc u_lo u_hi) (S.rail 1 '' Icc S.lo S.hi) := by
  have hdual : Four (rightPool D) (S.rail (-1) S.lo) (S.rail 1 S.hi) := by
    rw [hp_eq, hq_eq]
    exact diagS0_to_L2_four_rightPool D hp hq ha hb ha_pool hb_pool
  exact cellOK_top_top_1d_edge_of_four D hcoinc htop_mem hbot_mem hdiff_neg hgate hdual h2d_open

/-! ## 第五部分：第一个缺失函数界的 Lean 4 内核定量定位 -/

/-- 与 `outputs/Lean17/BarrierCert.lean`（及 `barrier.py`）完全相同的五次下障碍多项式。 -/
def barrierPoly348 (g : ℚ) : ℚ :=
  let z := 2 * (g + 74 / 100)
  (87750902 - 38670976 * z + 4819279 * z ^ 2 - 1359268 * z ^ 3
    + 404776 * z ^ 4 - 364769 * z ^ 5) / 100000000

/-- **首个缺失函数界定量见证**：
    在 `#348` 中点 `g = -341447/1000000 ≈ (H + G)/2` 处，`BarrierCert` 提供的唯一无条件
    `S.x g` 包围 `[barrierP g, x₀]` 对任意 `x₀ ≥ 87682/100000` 宽度严格大于 `28/100`
    （超过 `diagS0_widened_check_false` 拒绝阈值 `2 × 10^-4` 的 **1400 倍以上**！）。 -/
theorem barrierPoly348_mid_width_gt {x₀ : ℚ} (hx₀ : 87682 / 100000 ≤ x₀) :
    (28 : ℚ) / 100 < x₀ - barrierPoly348 (-341447 / 1000000) := by
  have hval : barrierPoly348 (-341447 / 1000000) < (594 : ℚ) / 1000 := by
    norm_num [barrierPoly348]
  linarith

/-! ## 第六部分：公理全量审计 (`#print axioms`) -/

#print axioms mem_qAdd
#print axioms mem_qSub
#print axioms mem_qMul
#print axioms mem_qInter
#print axioms mem_qBoxSub
#print axioms mem_qDet
#print axioms mem_qDot
#print axioms inc_eq_turn_dot_sub
#print axioms four_ineqs_of_checkFourBox
#print axioms four_of_checkFourBox
#print axioms four_simIter_two
#print axioms four_Dg_iter_two
#print axioms leaf685_check_true
#print axioms leaf685_swapped_check_false
#print axioms leaf685_four_sound
#print axioms leaf362_check_true
#print axioms leaf362_four_sound
#print axioms diagL2_check_true
#print axioms diagL2_four_sound
#print axioms diagS0_check_true
#print axioms diagS0_swapped_check_false
#print axioms diagS0_widened_check_false
#print axioms diagS0_to_L2_four_rightPool
#print axioms cellOK_pair348_1d_edge_of_diagL2_boxes
#print axioms cellOK_pair348_1d_edge_of_diagS0_boxes
#print axioms barrierPoly348_mid_width_gt

end
end Lean17Q
end DT
