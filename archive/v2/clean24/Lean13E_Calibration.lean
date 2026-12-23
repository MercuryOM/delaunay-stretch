import StripODE
import GlobalEmptyCircle

/-!
# Lean13E (Part 1): $U$-等式精确 ODE 条件、势能不变量与两端校准推演

本模块放于独立命名空间 `DT.Lean13E`，严格结合 `GateGlue`、`StripGateBridge`、`StripODE` 与
`GlobalEmptyCircle`，**不直接假设任何校准等式**，完全在 Lean 4 内核内形式化证明：

1. **相似变换桥接**：证明 `GateGlue.glueSimilar` 与 `GlobalEmptyCircle.simStep` / `simIter`
   逐点恒等，并给出实部（横坐标）仿射收缩律与 `dist (mirrorX E) E = 2 * E 0`。
2. **中点导数与原文笔误精确核查**：对任意 `S : StripData`，证明物理门中点
   `M(g) = (p_t(g) + p_b(g)) / 2 = O(g) + r(g) c(g) e(g)` 的精确导数为
   `M'(g) = (r x / c) • unitVec g + (r c) • normalVec g`（对应 `r (x/c + i c) e(g)`，
   核实 `Delaunay.tex` §6.2 印刷体 `r(x/c + i)e(g)` 漏印了虚部因子 `c`），实部导数为
   `r (x/c cos g - c sin g)`。
3. **势能全微分与 ODE 残差精确充要恒等式**：
   - 证出 `odeK0 U g (x g)` 的全微分与 `Delaunay.tex` §2 恒等式
     `K_0 - x K_0' = (1 - U x cos g)/c + U c sin g`。
   - 对条带不变量 `I(g) = μ(g) - U (M(g))_0 + r(g) x(g) K_0(U, g, x(g))`，证出精确充要导数公式：
     `I'(g) = -(r x² / c⁵) * (odeDen U g (x g) * x'(g) - odeNum U g (x g))`。
     由此严格证明：`I'(g) = 0 ↔ odeDen U g (x g) * x'(g) = odeNum U g (x g)`。
4. **初值、换向跃迁与收缩一步精确总分解公式（无校准假设）**：
   - 中央初值：`I(-X) = X * (odeK0 U (-X) (x(-X)) - (U sin X - 1))`；
   - 换向跃迁：`I_out - I(G) = -r_* * M_U(G, D)`，其中 `M_U(G, D) = F_0(D, G) - F_0(α, H)`；
   - 收缩一步恒等式：`I_out - k * I(H) = (1 - k) * (P_* - U * E 0)`；
   - 总分解公式：
     `(1 - k) * (P_* - U * E 0) = (I(G) - I(H)) + (1 - k) * I(H) - r_* * M_U(G, D)`。
5. **从有限片段 ODE 与收缩关系推出精确校准（一步代数版 + `m → ∞` 极限版）**：
   - 仅从条带 $U$-ODE、中央初值 `K_0(-X) = U sin X - 1`、换向零接触 `M_U(G, D) = 0` 与 `0 < k < 1`，
     推出 `P_* = U * E 0` 以及 `P_* - (-P_*) = U * dist (mirrorX E) E`。
   - 同时按原文迭代极限证明 `I_m → P_* - U * E 0` 且 `I_m = 0`，双路印证。
6. **三条 ODE/边界条件的缺一不可性（反例与非零偏差定理）**：
   - 缺初值条件 `K_0(-X) ≠ U sin X - 1` ⇒ `P_* ≠ U * E 0`；
   - 缺切换零接触 `M_U(G, D) ≠ 0` ⇒ `P_* ≠ U * E 0`；
   - 缺条带 $U$-ODE：构造具体满足 `StripData` 与全部 `GateGlue` 门恒等式的常值轨 `x(g) ≡ x₀`
     （无外部解假设，仅用中央盒），证出 `I'(g) > 0` 严格递增、`I` 严格不守恒。
-/

open Set Real Filter Topology Metric
open scoped RealInnerProductSpace

namespace DT
namespace Lean13E
noncomputable section

/-! ## 第一部分：`GateGlue` 相似映射与 `GlobalEmptyCircle.simStep` / `mirrorX` 的精确桥接 -/

/-- `GateGlue` 的 `flip 1 (-1)` 与 `GlobalEmptyCircle.conjY` 逐点相等。 -/
theorem flip_conj_eq_conjY (z : P) : flip 1 (-1) z = conjY z := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [flip, conjY]

/-- `GateGlue.glueSimilar`（当 `0 < k < 1` 且 `E = glueFixedPoint T pbH k`）
    与 `GlobalEmptyCircle.simStep E k` 逐点恒等。 -/
theorem glueSimilar_f_eq_simStep {T pbH : P} {k : ℝ} (hk : 0 < k) (hk1 : k < 1) (z : P) :
    (glueSimilar T pbH k hk).f z = simStep (glueFixedPoint T pbH k) k z := by
  rw [glueSimilar_centered hk hk1, flip_conj_eq_conjY]
  rfl

/-- 迭代版本：`(glueSimilar T pbH k hk).f^[m] z = simIter (glueFixedPoint T pbH k) k m z`。 -/
theorem glueSimilar_iterate_eq_simIter {T pbH : P} {k : ℝ} (hk : 0 < k) (hk1 : k < 1)
    (m : ℕ) (z : P) :
    (glueSimilar T pbH k hk).f^[m] z = simIter (glueFixedPoint T pbH k) k m z := by
  induction m with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', simIter_succ, ih, glueSimilar_f_eq_simStep hk hk1]

/-- `simStep E k` 对第 0 坐标（实部）的精确仿射作用：`(S z) 0 = E 0 + k * (z 0 - E 0)`。 -/
theorem simStep_apply_zero (E : P) (k : ℝ) (z : P) :
    simStep E k z 0 = E 0 + k * (z 0 - E 0) := by
  simp [simStep, conjY]

/-- `simIter E k m` 对第 0 坐标（实部）的精确迭代公式：`(S^m z) 0 = E 0 + k^m * (z 0 - E 0)`。 -/
theorem simIter_apply_zero (E : P) (k : ℝ) (m : ℕ) (z : P) :
    simIter E k m z 0 = E 0 + k ^ m * (z 0 - E 0) := by
  induction m with
  | zero => simp [simIter_zero]
  | succ n ih =>
    rw [simIter_succ, simStep_apply_zero, ih, pow_succ']
    ring

/-- 当 `0 ≤ E 0` 时，左右端点距离精确等于 `2 * E 0`。 -/
theorem dist_mirrorX_self {E : P} (hE0 : 0 ≤ E 0) :
    dist (mirrorX E) E = 2 * E 0 := by
  have hsq : dist (mirrorX E) E ^ 2 = (2 * E 0) ^ 2 := by
    rw [dist_eq_norm, norm2]
    simp only [PiLp.sub_apply, mirrorX_apply_zero, mirrorX_apply_one]
    ring
  nlinarith [dist_nonneg (x := mirrorX E) (y := E)]

/-- 当 `0 < E 0` 时，`mirrorX E ≠ E`。 -/
theorem mirrorX_ne_self_of_pos {E : P} (hE0 : 0 < E 0) : mirrorX E ≠ E := by
  intro heq
  have h0 : mirrorX E 0 = E 0 := congrArg (fun p : P => p 0) heq
  rw [mirrorX_apply_zero] at h0
  linarith

/-! ## 第二部分：物理门中点、平均标签、势能 `F₀` 与条带不变量 `I_strip` -/

/-- 物理门中点 `M(g) = O(g) + r(g) √(1 - x(g)²) • e(g)`。 -/
def stripMid (O : ℝ → P) (r x : ℝ → ℝ) (g : ℝ) : P :=
  O g + (r g * Real.sqrt (1 - x g ^ 2)) • unitVec g

/-- 平均门标签 `μ(g) = (h_t(g) + h_b(g)) / 2`。 -/
def stripMean (X : ℝ) (u v : ℝ → ℝ) (g : ℝ) : ℝ :=
  (labelTop X u g + labelBot v g) / 2

/-- 势能函数 `F_0(U, x, g, a) = -a - U cos a cos g + sin a · K_0(U, g, x)`
    （对应 `Delaunay.tex` §2 第 59 行）。 -/
def stripF0 (U x g a : ℝ) : ℝ :=
  -a - U * Real.cos a * Real.cos g + Real.sin a * odeK0 U g x

/-- 换向接触判别函数 `M_U(G, D) = F_0(D, G) - F_0(α, H)`（对应 `Delaunay.tex` §2 第 67 行）。 -/
def switchM (U G D α H xG xH : ℝ) : ℝ :=
  stripF0 U xG G D - stripF0 U xH H α

/-- 条带不变量 `I(g) = μ(g) - U · M(g)_0 + r(g) x(g) K_0(U, g, x(g))`
    （对应 `Delaunay.tex` §6.2 Lemma `\ref{cal}` 第二表达式）。 -/
def stripInvariant (U X : ℝ) (O : ℝ → P) (r x u v : ℝ → ℝ) (g : ℝ) : ℝ :=
  stripMean X u v g - U * (stripMid O r x g 0) + r g * x g * odeK0 U g (x g)

/-- 验证 `stripMid` 精确等于上下轨端点 `(p_t(g) + p_b(g)) / 2` 的几何中点。 -/
theorem stripMid_eq_avg {O : ℝ → P} {r x : ℝ → ℝ} {g : ℝ}
    (hx : x g ∈ Icc (-1 : ℝ) 1) :
    stripMid O r x g = (1 / 2 : ℝ) • (stripTop O r x g + stripBot O r x g) := by
  rw [stripTop_gate_form hx, stripBot_gate_form hx]
  unfold stripMid
  apply PiLp.ext
  intro i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- `stripMid` 与 `StripData.rail` 形式的中点完全一致。 -/
theorem stripMid_eq_rail_avg (S : StripData) {g : ℝ} (hg : g ∈ Icc S.lo S.hi) :
    stripMid S.O S.r S.x g = (1 / 2 : ℝ) • (S.rail 1 g + S.rail (-1) g) := by
  rw [S.rail_top_eq_stripTop, S.rail_bot_eq_stripBot]
  exact stripMid_eq_avg ⟨by linarith [S.hx_lo g hg], by linarith [S.hx_hi g hg]⟩

/-- 证明 `stripInvariant` 精确等价于 `Delaunay.tex` §6.2 Lemma `\ref{cal}` 的第一表达式
    `μ + r (a + F_0(a, g)) - U O_0`（其中 `a = arcsin(x(g))`）。 -/
theorem stripInvariant_eq_F0_form {U X : ℝ} {O : ℝ → P} {r x u v : ℝ → ℝ} {g : ℝ}
    (hx : x g ∈ Icc (-1 : ℝ) 1) :
    stripInvariant U X O r x u v g =
      stripMean X u v g +
        r g * (Real.arcsin (x g) + stripF0 U (x g) g (Real.arcsin (x g))) -
        U * (O g 0) := by
  unfold stripInvariant stripMid stripF0
  rw [Real.cos_arcsin, Real.sin_arcsin hx.1 hx.2]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_zero]
  ring

/-! ## 第三部分：中点精确导数、`odeK0` 全微分与不变量导数精确充要残差公式 -/

/-- `unitVec` 的导数为 `normalVec`。 -/
theorem hasDerivAt_unitVec (g : ℝ) : HasDerivAt unitVec (normalVec g) g := by
  have h := hasDerivAt_eVec g
  rw [rot90_eVec_eq_normalVec] at h
  have heq : eVec = unitVec := funext eVec_eq_unitVec
  rw [heq] at h
  exact h

/-- `StripData.c` 的精确导数：`c'(g) = -x(g) x'(g) / c(g)`。 -/
theorem hasDerivAt_strip_c (S : StripData) {g : ℝ} (hg : g ∈ Icc S.lo S.hi) :
    HasDerivAt S.c (-(S.x g * S.x' g) / S.c g) g := by
  have h1x : 0 < 1 - S.x g ^ 2 := S.one_sub_x_sq_pos hg
  have hd_inner : HasDerivAt (fun t => 1 - S.x t ^ 2) (-2 * S.x g * S.x' g) g := by
    have hpow := (S.hd_x g hg).pow 2
    convert (hasDerivAt_const g (1 : ℝ)).sub hpow using 1
    ring
  have hsq := hd_inner.sqrt h1x.ne'
  have hc_ne : S.c g ≠ 0 := (S.c_pos hg).ne'
  refine hsq.congr_deriv ?_
  change -2 * S.x g * S.x' g / (2 * Real.sqrt (1 - S.x g ^ 2)) =
    -(S.x g * S.x' g) / Real.sqrt (1 - S.x g ^ 2)
  have hsq_ne : Real.sqrt (1 - S.x g ^ 2) ≠ 0 := hc_ne
  field_simp [hsq_ne]

/-- **物理门中点精确导数（并核实原文印刷笔误）**：
    对任意 `S : StripData`，有
    `M'(g) = (r(g) x(g) / c(g)) • unitVec g + (r(g) c(g)) • normalVec g`
    （即复数形式 `r (x/c + i c) e(g)`；`Delaunay.tex` §6.2 印刷体 `r(x/c + i)e(g)`
    漏印了虚部因子 `c`，正确实部导数为 `r (x/c cos g - c sin g)`）。 -/
theorem hasDerivAt_stripMid (S : StripData) {g : ℝ} (hg : g ∈ Icc S.lo S.hi) :
    HasDerivAt (stripMid S.O S.r S.x)
      ((S.r g * S.x g / S.c g) • unitVec g + (S.r g * S.c g) • normalVec g) g := by
  have hx_ne : S.x g ≠ 0 := (S.x_pos hg).ne'
  have hc_ne : S.c g ≠ 0 := (S.c_pos hg).ne'
  have hc_sq : S.c g ^ 2 = 1 - S.x g ^ 2 := S.c_sq hg
  have hd_rc : HasDerivAt (fun t => S.r t * S.c t)
      (-(S.r g * (1 + S.x' g) / S.x g) * S.c g + S.r g * (-(S.x g * S.x' g) / S.c g)) g :=
    (S.hd_r g hg).mul (hasDerivAt_strip_c S hg)
  have hd_vec : HasDerivAt (fun t => (S.r t * S.c t) • unitVec t)
      ((S.r g * S.c g) • normalVec g +
        (-(S.r g * (1 + S.x' g) / S.x g) * S.c g + S.r g * (-(S.x g * S.x' g) / S.c g)) •
        unitVec g) g :=
    hd_rc.smul (hasDerivAt_unitVec g)
  have hd_O : HasDerivAt S.O ((S.r g * (1 + S.x' g) / (S.x g * S.c g)) • unitVec g) g := by
    have h := S.hd_O g hg
    rw [eVec_eq_unitVec] at h
    exact h
  have hsum : HasDerivAt (stripMid S.O S.r S.x)
      ((S.r g * (1 + S.x' g) / (S.x g * S.c g)) • unitVec g +
        ((S.r g * S.c g) • normalVec g +
          (-(S.r g * (1 + S.x' g) / S.x g) * S.c g + S.r g * (-(S.x g * S.x' g) / S.c g)) •
          unitVec g)) g :=
    hd_O.add hd_vec
  refine hsum.congr_deriv ?_
  have hcoef :
      S.r g * (1 + S.x' g) / (S.x g * S.c g) +
        (-(S.r g * (1 + S.x' g) / S.x g) * S.c g + S.r g * (-(S.x g * S.x' g) / S.c g)) =
      S.r g * S.x g / S.c g := by
    field_simp [hx_ne, hc_ne]
    rw [hc_sq]
    ring
  rw [← hcoef]
  module

/-- 物理门中点第 0 坐标（实部）的精确导数：`r (x/c cos g - c sin g)`。 -/
theorem hasDerivAt_stripMid_zero (S : StripData) {g : ℝ} (hg : g ∈ Icc S.lo S.hi) :
    HasDerivAt (fun t => stripMid S.O S.r S.x t 0)
      (S.r g * (S.x g / S.c g * Real.cos g - S.c g * Real.sin g)) g := by
  have hproj : HasDerivAt (fun t => ⟪stripMid S.O S.r S.x t, e0⟫)
      ⟪(S.r g * S.x g / S.c g) • unitVec g + (S.r g * S.c g) • normalVec g, e0⟫ g := by
    have h := (hasDerivAt_stripMid S hg).inner ℝ (hasDerivAt_const g e0)
    simpa [inner_zero_right, add_zero] using h
  have hfun : (fun t => ⟪stripMid S.O S.r S.x t, e0⟫) = (fun t => stripMid S.O S.r S.x t 0) := by
    funext t
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, e0]
  have hval :
      ⟪(S.r g * S.x g / S.c g) • unitVec g + (S.r g * S.c g) • normalVec g, e0⟫ =
      S.r g * (S.x g / S.c g * Real.cos g - S.c g * Real.sin g) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, e0, unitVec, normalVec]
    ring
  rw [hfun, hval] at hproj
  exact hproj

/-- 平均标签 `μ(g) = (labelTop X u g + labelBot v g) / 2` 的导数为 `r(g) / c(g)`。 -/
theorem hasDerivAt_stripMean (S : StripData) {u v : ℝ → ℝ} {X g : ℝ}
    (hu : HasDerivAt u (S.speed 1 g) g)
    (hv : HasDerivAt v (S.speed (-1) g) g) :
    HasDerivAt (stripMean X u v) (S.r g / S.c g) g := by
  have htop : HasDerivAt (labelTop X u) (S.speed 1 g) g := hu.const_add (2 * X)
  have hsum : HasDerivAt (fun t => (labelTop X u t + labelBot v t) / 2)
      ((S.speed 1 g + S.speed (-1) g) / 2) g := (htop.add hv).div_const 2
  have hval : (S.speed 1 g + S.speed (-1) g) / 2 = S.r g / S.c g := by
    unfold StripData.speed
    ring
  rw [hval] at hsum
  exact hsum

/-- `odeK0 U t (x t)` 沿任意可微函数 `x` 的全微分与 ODE 残差精确展开：
    `d/dg [K_0(U, g, x(g))] = [U(cos g + x c² sin g) - x]/c³ - x(D·x' - N)/c⁵`。 -/
theorem hasDerivAt_odeK0_comp {U g dx : ℝ} {x : ℝ → ℝ}
    (hx : 0 < 1 - x g ^ 2)
    (hxd : HasDerivAt x dx g) :
    let c := Real.sqrt (1 - x g ^ 2)
    HasDerivAt (fun t => odeK0 U t (x t))
      ((U * (Real.cos g + x g * (1 - x g ^ 2) * Real.sin g) - x g) / c ^ 3 -
        x g * (odeDen U g (x g) * dx - odeNum U g (x g)) / ((1 - x g ^ 2) ^ 2 * c)) g := by
  intro c
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hx
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hc_sq : c ^ 2 = 1 - x g ^ 2 := Real.sq_sqrt hx.le
  have h1x_ne : 1 - x g ^ 2 ≠ 0 := hx.ne'
  -- 分子导数
  have hd_x2 : HasDerivAt (fun t => x t ^ 2) (2 * x g * dx) g := by
    have h := hxd.pow 2
    change HasDerivAt (fun t => x t ^ 2) (2 * x g ^ (2 - 1) * dx) g at h
    exact h.congr_deriv (by ring)
  have hd_x3 : HasDerivAt (fun t => x t ^ 3) (3 * x g ^ 2 * dx) g := by
    have h := hxd.pow 3
    change HasDerivAt (fun t => x t ^ 3) (3 * x g ^ (3 - 1) * dx) g at h
    exact h.congr_deriv (by ring)
  have hd_1x2 : HasDerivAt (fun t => 1 - x t ^ 2) (-2 * x g * dx) g := by
    convert (hasDerivAt_const g (1 : ℝ)).sub hd_x2 using 1; ring
  have hd_t1 : HasDerivAt (fun t => x t ^ 3 * Real.cos t)
      (3 * x g ^ 2 * dx * Real.cos g + x g ^ 3 * (-Real.sin g)) g :=
    hd_x3.mul (Real.hasDerivAt_cos g)
  have hd_t2 : HasDerivAt (fun t => (1 - x t ^ 2) * Real.sin t)
      ((-2 * x g * dx) * Real.sin g + (1 - x g ^ 2) * Real.cos g) g :=
    hd_1x2.mul (Real.hasDerivAt_sin g)
  have hd_num : HasDerivAt
      (fun t => 1 - 2 * x t ^ 2 + U * (x t ^ 3 * Real.cos t + (1 - x t ^ 2) * Real.sin t))
      (-4 * x g * dx + U * ((3 * x g ^ 2 * dx * Real.cos g + x g ^ 3 * (-Real.sin g)) +
        ((-2 * x g * dx) * Real.sin g + (1 - x g ^ 2) * Real.cos g))) g := by
    have ha : HasDerivAt (fun t => 1 - 2 * x t ^ 2) (-4 * x g * dx) g := by
      convert (hasDerivAt_const g (1 : ℝ)).sub (hd_x2.const_mul 2) using 1; ring
    exact ha.add ((hd_t1.add hd_t2).const_mul U)
  -- 分母 c^3 的导数
  have hd_c : HasDerivAt (fun t => Real.sqrt (1 - x t ^ 2)) ((-2 * x g * dx) / (2 * c)) g :=
    hd_1x2.sqrt hx.ne'
  have hd_c3 : HasDerivAt (fun t => Real.sqrt (1 - x t ^ 2) ^ 3)
      (3 * c ^ 2 * ((-2 * x g * dx) / (2 * c))) g := by
    have h := hd_c.pow 3
    change HasDerivAt (fun t => Real.sqrt (1 - x t ^ 2) ^ 3)
      (3 * c ^ (3 - 1) * (-2 * x g * dx / (2 * c))) g at h
    convert h using 1
  have hd_div := hd_num.div hd_c3 (pow_ne_zero 3 hc_ne)
  have hval :
      ((-4 * x g * dx + U * ((3 * x g ^ 2 * dx * Real.cos g + x g ^ 3 * (-Real.sin g)) +
          ((-2 * x g * dx) * Real.sin g + (1 - x g ^ 2) * Real.cos g))) * c ^ 3 -
        (1 - 2 * x g ^ 2 + U * (x g ^ 3 * Real.cos g + (1 - x g ^ 2) * Real.sin g)) *
          (3 * c ^ 2 * (-2 * x g * dx / (2 * c)))) / (c ^ 3) ^ 2 =
      (U * (Real.cos g + x g * (1 - x g ^ 2) * Real.sin g) - x g) / c ^ 3 -
        x g * (odeDen U g (x g) * dx - odeNum U g (x g)) / ((1 - x g ^ 2) ^ 2 * c) := by
    unfold odeDen odeNum
    have hc3 : c ^ 3 = (1 - x g ^ 2) * c := by
      calc c ^ 3 = c ^ 2 * c := by ring
      _ = (1 - x g ^ 2) * c := by rw [hc_sq]
    have hc6 : (c ^ 3) ^ 2 = (1 - x g ^ 2) ^ 3 := by
      calc (c ^ 3) ^ 2 = (c ^ 2) ^ 3 := by ring
      _ = (1 - x g ^ 2) ^ 3 := by rw [hc_sq]
    rw [hc6, hc3, hc_sq]
    field_simp [hc_ne, h1x_ne]
    rw [hc_sq]
    ring
  rw [hval] at hd_div
  exact hd_div

/-- **核心充要微分恒等式（不假设 `x' = odeR`）**：
    对任意 `S : StripData` 与满足 `u' = speed 1`、`v' = speed (-1)` 的标签函数，
    条带不变量 `I(g)` 的精确导数为
    `I'(g) = -(r(g) x(g)² / c(g)⁵) * (odeDen U g (x g) * x'(g) - odeNum U g (x g))`。 -/
theorem hasDerivAt_stripInvariant (S : StripData) {u v : ℝ → ℝ} {U X g : ℝ}
    (hg : g ∈ Icc S.lo S.hi)
    (hu : HasDerivAt u (S.speed 1 g) g)
    (hv : HasDerivAt v (S.speed (-1) g) g) :
    HasDerivAt (stripInvariant U X S.O S.r S.x u v)
      (-(S.r g * S.x g ^ 2 / (S.c g ^ 5)) *
        (odeDen U g (S.x g) * S.x' g - odeNum U g (S.x g))) g := by
  have hx_pos : 0 < S.x g := S.x_pos hg
  have hc_pos : 0 < S.c g := S.c_pos hg
  have hc_ne : S.c g ≠ 0 := hc_pos.ne'
  have hc_sq : S.c g ^ 2 = 1 - S.x g ^ 2 := S.c_sq hg
  have h1x_pos : 0 < 1 - S.x g ^ 2 := S.one_sub_x_sq_pos hg
  have h1x_ne : 1 - S.x g ^ 2 ≠ 0 := h1x_pos.ne'
  -- (1) μ'
  have hd_mu := hasDerivAt_stripMean (X := X) S hu hv
  -- (2) (U * M_0)'
  have hd_M0 := (hasDerivAt_stripMid_zero S hg).const_mul U
  -- (3) (r * x)' = -r
  have hd_rx : HasDerivAt (fun t => S.r t * S.x t) (-S.r g) g := by
    have h2 := S.hasDerivAt_two_r_x hg
    have hdiv := h2.div_const 2
    have hfun : (fun t => 2 * S.r t * S.x t / 2) = (fun t => S.r t * S.x t) := by
      funext t; ring
    have hval : -2 * S.r g / 2 = -S.r g := by ring
    rw [hfun, hval] at hdiv
    exact hdiv
  -- (4) (K_0(U, g, x g))'
  have hd_K0 := hasDerivAt_odeK0_comp (U := U) h1x_pos (S.hd_x g hg)
  -- (5) (r x K_0)'
  have hd_rxK0 := hd_rx.mul hd_K0
  -- 合并三项
  have hd_I := (hd_mu.sub hd_M0).add hd_rxK0
  have hval :
      S.r g / S.c g - U * (S.r g * (S.x g / S.c g * Real.cos g - S.c g * Real.sin g)) +
        (-S.r g * odeK0 U g (S.x g) +
          S.r g * S.x g *
            ((U * (Real.cos g + S.x g * (1 - S.x g ^ 2) * Real.sin g) - S.x g) / S.c g ^ 3 -
              S.x g * (odeDen U g (S.x g) * S.x' g - odeNum U g (S.x g)) /
                ((1 - S.x g ^ 2) ^ 2 * S.c g))) =
      -(S.r g * S.x g ^ 2 / (S.c g ^ 5)) *
        (odeDen U g (S.x g) * S.x' g - odeNum U g (S.x g)) := by
    unfold odeK0
    change S.r g / S.c g - U * (S.r g * (S.x g / S.c g * Real.cos g - S.c g * Real.sin g)) +
        (-S.r g *
            ((1 - 2 * S.x g ^ 2 + U * (S.x g ^ 3 * Real.cos g + (1 - S.x g ^ 2) * Real.sin g)) /
              S.c g ^ 3) +
          S.r g * S.x g *
            ((U * (Real.cos g + S.x g * (1 - S.x g ^ 2) * Real.sin g) - S.x g) / S.c g ^ 3 -
              S.x g * (odeDen U g (S.x g) * S.x' g - odeNum U g (S.x g)) /
                ((1 - S.x g ^ 2) ^ 2 * S.c g))) =
      -(S.r g * S.x g ^ 2 / (S.c g ^ 5)) *
        (odeDen U g (S.x g) * S.x' g - odeNum U g (S.x g))
    have hc3 : S.c g ^ 3 = (1 - S.x g ^ 2) * S.c g := by
      calc S.c g ^ 3 = S.c g ^ 2 * S.c g := by ring
      _ = (1 - S.x g ^ 2) * S.c g := by rw [hc_sq]
    have hc5 : S.c g ^ 5 = (1 - S.x g ^ 2) ^ 2 * S.c g := by
      calc S.c g ^ 5 = (S.c g ^ 2) ^ 2 * S.c g := by ring
      _ = (1 - S.x g ^ 2) ^ 2 * S.c g := by rw [hc_sq]
    rw [hc3, hc5]
    field_simp [hc_ne, h1x_ne]
    rw [hc_sq]
    ring
  exact hd_I.congr_deriv hval

/-- **精确充要判据**：在条带 `S` 的任一点 `g ∈ [S.lo, S.hi]` 处，
    不变量导数为零 **当且仅当** `x` 满足原文 $U$-ODE `odeDen U g (S.x g) * S.x' g = odeNum U g (S.x g)`！ -/
theorem stripInvariant_deriv_eq_zero_iff (S : StripData) {u v : ℝ → ℝ} {U X g : ℝ}
    (hg : g ∈ Icc S.lo S.hi)
    (hu : HasDerivAt u (S.speed 1 g) g)
    (hv : HasDerivAt v (S.speed (-1) g) g) :
    deriv (stripInvariant U X S.O S.r S.x u v) g = 0 ↔
      odeDen U g (S.x g) * S.x' g = odeNum U g (S.x g) := by
  rw [(hasDerivAt_stripInvariant S hg hu hv).deriv]
  have hcoef_pos : 0 < S.r g * S.x g ^ 2 / (S.c g ^ 5) := by
    have hr := S.hr_pos g hg
    have hx := S.x_pos hg
    have hc := S.c_pos hg
    positivity
  constructor
  · intro h
    have hsub : odeDen U g (S.x g) * S.x' g - odeNum U g (S.x g) = 0 := by
      nlinarith
    linarith
  · intro h
    rw [h, sub_self, mul_zero]

/-- 当 `S` 在 `[a, b] ⊆ [S.lo, S.hi]` 上满足原文 $U$-ODE 时，
    条带不变量 `stripInvariant` 在 `[a, b]` 上恒为常数。 -/
theorem stripInvariant_const_of_ode (S : StripData) {u v : ℝ → ℝ} {U X a b : ℝ}
    (hsub : Icc a b ⊆ Icc S.lo S.hi)
    (hu : ∀ g ∈ Icc a b, HasDerivAt u (S.speed 1 g) g)
    (hv : ∀ g ∈ Icc a b, HasDerivAt v (S.speed (-1) g) g)
    (hode : ∀ g ∈ Icc a b, odeDen U g (S.x g) * S.x' g = odeNum U g (S.x g)) :
    ∀ g₁ ∈ Icc a b, ∀ g₂ ∈ Icc a b,
      stripInvariant U X S.O S.r S.x u v g₁ = stripInvariant U X S.O S.r S.x u v g₂ := by
  let f := stripInvariant U X S.O S.r S.x u v
  have hf_deriv : ∀ g ∈ Icc a b, HasDerivAt f 0 g := by
    intro g hg
    have hd := hasDerivAt_stripInvariant (U := U) (X := X) S (hsub hg) (hu g hg) (hv g hg)
    rw [hode g hg, sub_self, mul_zero] at hd
    exact hd
  have hcont : ContinuousOn f (Icc a b) :=
    fun g hg => (hf_deriv g hg).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Icc a b)) := by
    rw [interior_Icc]
    exact fun g hg => (hf_deriv g (Ioo_subset_Icc_self hg)).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hcont hdiff (by
      rw [interior_Icc]
      intro g hg
      rw [(hf_deriv g (Ioo_subset_Icc_self hg)).deriv])
  have hanti : AntitoneOn f (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hcont hdiff (by
      rw [interior_Icc]
      intro g hg
      rw [(hf_deriv g (Ioo_subset_Icc_self hg)).deriv])
  intro g₁ hg₁ g₂ hg₂
  rcases le_total g₁ g₂ with hle | hle
  · exact le_antisymm (hmono hg₁ hg₂ hle) (hanti hg₁ hg₂ hle)
  · exact le_antisymm (hanti hg₂ hg₁ hle) (hmono hg₂ hg₁ hle)

/-! ## 第四部分：中央初值、换向跃迁与收缩一步总分解公式（零校准假设） -/

/-- **中央初值精确公式**：在 `g = -X` 处（含 `cos X = X`、中央初值 `r(-X) = X/x(-X)`、
    `O(-X) = (cos(π/2 - X) - r(-X) c(-X)) e(-X)`、`u(-X) = v(-X) = 0`），
    `I(-X) = X * (odeK0 U (-X) (x(-X)) - (U sin X - 1))`。 -/
theorem stripInvariant_at_central (S : StripData) {u v : ℝ → ℝ} {U X : ℝ}
    (hX_mem : -X ∈ Icc S.lo S.hi)
    (hcosX : Real.cos X = X)
    (hr0 : S.r (-X) = X / S.x (-X))
    (hO0 : S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X))
    (hu0 : u (-X) = 0) (hv0 : v (-X) = 0) :
    stripInvariant U X S.O S.r S.x u v (-X) =
      X * (odeK0 U (-X) (S.x (-X)) - (U * Real.sin X - 1)) := by
  have hx_ne : S.x (-X) ≠ 0 := (S.x_pos hX_mem).ne'
  have hrx : S.r (-X) * S.x (-X) = X := by
    rw [hr0, div_mul_cancel₀ _ hx_ne]
  have hM0 : stripMid S.O S.r S.x (-X) 0 = X * Real.sin X := by
    unfold stripMid
    rw [hO0, eVec_eq_unitVec]
    simp only [StripData.c, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_zero,
      Real.cos_pi_div_two_sub, Real.cos_neg, hcosX]
    ring
  unfold stripInvariant stripMean labelTop labelBot
  rw [hu0, hv0, hM0, hrx]
  ring

/-- 换向圆出口门中点 `M_out = (W + T) / 2 = O_* + r_* cos α · e(-H)`。 -/
def switchExitMid (O_star : P) (r_star H α : ℝ) : P :=
  O_star + (r_star * Real.cos α) • unitVec (-H)

/-- 换向圆出口门平均标签 `μ_out = (h_W + h_T) / 2`。 -/
def switchExitMean (hT hB r_star D α : ℝ) : ℝ :=
  (switchExitLabel hB r_star D α + hT) / 2

/-- 换向圆出口门不变量 `I_out = μ_out - U · (M_out)_0 + r_* sin α · K_0(U, H, x(H))`。 -/
def switchExitInvariant (U : ℝ) (O_star : P) (r_star D α H xH hT hB : ℝ) : ℝ :=
  switchExitMean hT hB r_star D α - U * (switchExitMid O_star r_star H α 0) +
    r_star * Real.sin α * odeK0 U H xH

private theorem avg_circle_chord (O : P) (r G D : ℝ) :
    (1 / 2 : ℝ) • ((O + r • unitVec (G + D)) + (O + r • unitVec (G - D))) =
      O + (r * Real.cos D) • unitVec G := by
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [unitVec, Real.cos_add, Real.cos_sub]
    ring
  · simp [unitVec, Real.sin_add, Real.sin_sub]
    ring

/-- 验证换向圆入口物理门中点等于 `O_* + r_* cos D · e(G)`。 -/
theorem stripMid_G_eq_switchEntryMid (S : StripData) {G D : ℝ}
    (hG : G ∈ Icc S.lo S.hi) (hsinD : Real.sin D ≠ 0) :
    let T := S.rail 1 G
    let r_star := switchRadius (S.r G) (S.x G) D
    let O_star := switchCenter T r_star G D
    stripMid S.O S.r S.x G = O_star + (r_star * Real.cos D) • unitVec G := by
  intro T r_star O_star
  have hξG : S.x G ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [S.hx_lo G hG], by linarith [S.hx_hi G hG]⟩
  have hB : O_star + r_star • unitVec (G - D) = S.rail (-1) G := by
    dsimp [O_star, T]
    rw [S.rail_top_eq_stripTop, S.rail_bot_eq_stripBot]
    exact switch_entry_B_eq hsinD hξG
  have hT : O_star + r_star • unitVec (G + D) = T := by
    dsimp [O_star, switchCenter]
    abel
  calc
    stripMid S.O S.r S.x G
        = (1 / 2 : ℝ) • (S.rail 1 G + S.rail (-1) G) := stripMid_eq_rail_avg S hG
    _ = (1 / 2 : ℝ) • ((O_star + r_star • unitVec (G + D)) + (O_star + r_star • unitVec (G - D))) := by
          congr 1
          exact congrArg₂ (· + ·) hT.symm hB.symm
    _ = O_star + (r_star * Real.cos D) • unitVec G := avg_circle_chord O_star r_star G D

/-- 验证换向圆出口门中点精确等于 `(W + T) / 2`。 -/
theorem switchExitMid_eq_avg {T : P} {r_star G D α H : ℝ}
    (hH : H = -G - D + α) :
    let O_star := switchCenter T r_star G D
    let W := switchExit O_star r_star H α
    switchExitMid O_star r_star H α = (1 / 2 : ℝ) • (W + T) := by
  intro O_star W
  have hGD : G + D = -H + α := by linarith
  have hT : T = O_star + r_star • unitVec (-H + α) := by
    dsimp [O_star, switchCenter]
    rw [hGD]
    abel
  unfold switchExitMid
  dsimp only [W, switchExit]
  rw [hT]
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [unitVec, Real.cos_add, Real.cos_sub]
    ring
  · simp [unitVec, Real.sin_add, Real.sin_sub]
    ring

/-- **换向圆跃迁精确恒等式**：
    `I_out - I(G) = -r_* * M_U(G, D)`，完全无需校准假设，也不假设 `M_U = 0`！ -/
theorem switchInvariant_jump (S : StripData) {u v : ℝ → ℝ} {U X G D α H : ℝ}
    (hG : G ∈ Icc S.lo S.hi) (hsinD : Real.sin D ≠ 0) :
    let T := S.rail 1 G
    let r_star := switchRadius (S.r G) (S.x G) D
    let O_star := switchCenter T r_star G D
    switchExitInvariant U O_star r_star D α H (S.x H) (labelTop X u G) (labelBot v G) -
      stripInvariant U X S.O S.r S.x u v G =
    -(r_star * switchM U G D α H (S.x G) (S.x H)) := by
  intro T r_star O_star
  have hM_in : stripMid S.O S.r S.x G 0 = O_star 0 + r_star * Real.cos D * Real.cos G := by
    have h := congrArg (fun p : P => p 0) (stripMid_G_eq_switchEntryMid S hG hsinD)
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_zero, mul_assoc] using h
  have hM_out : switchExitMid O_star r_star H α 0 = O_star 0 + r_star * Real.cos α * Real.cos H := by
    simp [switchExitMid, Real.cos_neg, mul_assoc]
  have hrD : r_star * Real.sin D = S.r G * S.x G := by
    dsimp [r_star, switchRadius]
    exact div_mul_cancel₀ _ hsinD
  unfold switchExitInvariant switchExitMean switchExitLabel stripInvariant stripMean switchM stripF0
  rw [hM_in, hM_out, ← hrD]
  ring

/-- **收缩一步精确恒等式（零校准假设）**：
    由首次相似粘合 `S(p_b(H)) = T`、`S(p_t(H)) = W`、`V(h_b(H)) = h_T`、`V(h_t(H)) = h_W`
    及 `0 < k < 1`，严格推出：
    `I_out = (1 - k) * (P_* - U * E 0) + k * I(H)`。 -/
theorem switchExitInvariant_eq_affine_step (S : StripData) {u v : ℝ → ℝ} {U X G D α H : ℝ}
    (hG : G ∈ Icc S.lo S.hi) (hH_mem : H ∈ Icc S.lo S.hi)
    (hH : H = -G - D + α)
    (hswitch : α + Real.sin α = D - Real.sin D)
    (hsinD : 0 < Real.sin D) (hsinα : 0 < Real.sin α)
    (hgateG : labelTop X u G - labelBot v G = 2 * S.r G * S.x G)
    (hgateH : labelTop X u H - labelBot v H = 2 * S.r H * S.x H)
    (hk1 : glueScale (switchRadius (S.r G) (S.x G) D) α (S.r H) (S.x H) < 1) :
    let T := S.rail 1 G
    let r_star := switchRadius (S.r G) (S.x G) D
    let O_star := switchCenter T r_star G D
    let k := glueScale r_star α (S.r H) (S.x H)
    let E := glueFixedPoint T (S.rail (-1) H) k
    let P_star := glueFixedLabel (labelTop X u G) (labelBot v H) k
    switchExitInvariant U O_star r_star D α H (S.x H) (labelTop X u G) (labelBot v G) =
      (1 - k) * (P_star - U * E 0) + k * stripInvariant U X S.O S.r S.x u v H := by
  intro T r_star O_star k E P_star
  have hrG_pos : 0 < S.r G := S.hr_pos G hG
  have hxG_pos : 0 < S.x G := S.x_pos hG
  have hrH_pos : 0 < S.r H := S.hr_pos H hH_mem
  have hxH_pos : 0 < S.x H := S.x_pos hH_mem
  have hr_star_pos : 0 < r_star := by dsimp [r_star, switchRadius]; positivity
  have hk0 : 0 < k := glueScale_pos hr_star_pos hsinα hrH_pos hxH_pos
  have hk_ne1 : k ≠ 1 := hk1.ne
  -- 1. 首次粘合几何与标签
  have hξH : S.x H ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [S.hx_lo H hH_mem], by linarith [S.hx_hi H hH_mem]⟩
  have hS_bot : simStep E k (S.rail (-1) H) = T := by
    rw [← glueSimilar_f_eq_simStep hk0 hk1]
    exact first_copy_glueSimilar_bot T (S.rail (-1) H) k hk0
  have hS_top : simStep E k (S.rail 1 H) = switchExit O_star r_star H α := by
    rw [← glueSimilar_f_eq_simStep hk0 hk1, S.rail_top_eq_stripTop, S.rail_bot_eq_stripBot]
    exact first_copy_glueSimilar_top (O := S.O) (r := S.r) (ξ := S.x)
      hH hξH hrH_pos.ne' hxH_pos.ne' hk0
  have hW_diff : switchExitLabel (labelBot v G) r_star D α - labelTop X u G = 2 * r_star * Real.sin α :=
    (switch_exit_gate_identity (T := T) hH hswitch hsinD.ne' hr_star_pos.le hsinα.le hgateG).2.2.1
  have hV_glue := first_copy_glue_labels hrH_pos.ne' hxH_pos.ne' hgateH hW_diff
  have hV_bot : glueLabel (labelTop X u G) (labelBot v H) k (labelBot v H) = labelTop X u G :=
    hV_glue.1
  have hV_top : glueLabel (labelTop X u G) (labelBot v H) k (labelTop X u H) =
      switchExitLabel (labelBot v G) r_star D α := hV_glue.2
  -- 2. 出口门中点横坐标 = E 0 + k * (M(H) 0 - E 0)
  have hMout_zero : switchExitMid O_star r_star H α 0 = E 0 + k * (stripMid S.O S.r S.x H 0 - E 0) := by
    have h1 := congrArg (fun p : P => p 0) (switchExitMid_eq_avg (T := T) (r_star := r_star) hH)
    have h2 := congrArg (fun p : P => p 0) (stripMid_eq_rail_avg S hH_mem)
    have hS0_top : (switchExit O_star r_star H α) 0 = E 0 + k * (S.rail 1 H 0 - E 0) := by
      rw [← hS_top, simStep_apply_zero]
    have hS0_bot : T 0 = E 0 + k * (S.rail (-1) H 0 - E 0) := by
      rw [← hS_bot, simStep_apply_zero]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul] at h1 h2
    rw [h1, h2, hS0_top, hS0_bot]
    ring
  -- 3. 出口门平均标签 = P_* + k * (μ(H) - P_*)
  have hV_step : ∀ l : ℝ, glueLabel (labelTop X u G) (labelBot v H) k l = P_star + k * (l - P_star) := by
    intro l
    have hfix := glueLabel_fixed_point (hT := labelTop X u G) (vH := labelBot v H) hk_ne1
    have hsub := glueLabel_sub (labelTop X u G) (labelBot v H) k P_star l
    dsimp [P_star] at *
    linarith
  have hμout : switchExitMean (labelTop X u G) (labelBot v G) r_star D α =
      P_star + k * (stripMean X u v H - P_star) := by
    unfold switchExitMean stripMean
    have h1 : switchExitLabel (labelBot v G) r_star D α = P_star + k * (labelTop X u H - P_star) := by
      rw [← hV_top, hV_step]
    have h2 : labelTop X u G = P_star + k * (labelBot v H - P_star) := by
      rw [← hV_bot, hV_step]
    rw [h1, h2]
    ring
  -- 4. 门半长伸缩 r_* sin α = k * r(H) x(H)
  have hlen : r_star * Real.sin α = k * (S.r H * S.x H) := by
    dsimp [k, glueScale]
    have hprod_ne : S.r H * S.x H ≠ 0 := mul_ne_zero hrH_pos.ne' hxH_pos.ne'
    exact (div_mul_cancel₀ _ hprod_ne).symm
  -- 5. 代入并化简
  unfold switchExitInvariant stripInvariant
  rw [hMout_zero, hμout, hlen]
  ring

/-- **总分解恒等式（零校准假设、完全量化三项 ODE/边界残差）**：
    `(1 - k) * (P_* - U * E 0) = (I(G) - I(H)) + (1 - k) * I(H) - r_* * M_U(G, D)`。 -/
theorem calibration_residual_identity (S : StripData) {u v : ℝ → ℝ} {U X G D α H : ℝ}
    (hG : G ∈ Icc S.lo S.hi) (hH_mem : H ∈ Icc S.lo S.hi)
    (hH : H = -G - D + α)
    (hswitch : α + Real.sin α = D - Real.sin D)
    (hsinD : 0 < Real.sin D) (hsinα : 0 < Real.sin α)
    (hgateG : labelTop X u G - labelBot v G = 2 * S.r G * S.x G)
    (hgateH : labelTop X u H - labelBot v H = 2 * S.r H * S.x H)
    (hk1 : glueScale (switchRadius (S.r G) (S.x G) D) α (S.r H) (S.x H) < 1) :
    let T := S.rail 1 G
    let r_star := switchRadius (S.r G) (S.x G) D
    let k := glueScale r_star α (S.r H) (S.x H)
    let E := glueFixedPoint T (S.rail (-1) H) k
    let P_star := glueFixedLabel (labelTop X u G) (labelBot v H) k
    (1 - k) * (P_star - U * E 0) =
      (stripInvariant U X S.O S.r S.x u v G - stripInvariant U X S.O S.r S.x u v H) +
      (1 - k) * stripInvariant U X S.O S.r S.x u v H -
      r_star * switchM U G D α H (S.x G) (S.x H) := by
  intro T r_star k E P_star
  have hjump := switchInvariant_jump (u := u) (v := v) (U := U) (X := X) (α := α) (H := H)
    S hG hsinD.ne'
  have hstep := switchExitInvariant_eq_affine_step (u := u) (v := v) (U := U) (X := X)
    S hG hH_mem hH hswitch hsinD hsinα hgateG hgateH hk1
  linarith

/-! ## 第五部分：从有限片段 ODE 与收缩关系推出精确校准（一步代数版 + `m → ∞` 极限版） -/

/-- **核心主定理（一步代数版，零校准假设）**：
    从 `StripData`（满足 `[-X, G]` 上的原文 $U$-ODE `odeDen * x' = odeNum`）、
    中央初值 `K_0(-X) = U sin X - 1`、换向零接触 `M_U(G, D) = 0` 与收缩 `k < 1`，
    无需任何校准假设，直接推出：
    1. `P_* = U * E 0`（`Delaunay.tex` Lemma `\ref{cal}`）；
    2. 若 `0 ≤ E 0`，则两端差 `P_* - (-P_*) = U * dist (mirrorX E) E`；
    3. 沿整段 `[-X, G]` 有 `I(g) = 0` 且换向出口 `I_out = 0`。 -/
theorem exact_calibration_of_stripODE (S : StripData) {U X G D α H : ℝ}
    (hlo : S.lo < -X) (hhi : G < S.hi)
    (hcosX : Real.cos X = X)
    (hXH : -X ≤ H) (hHG : H ≤ G)
    (hH : H = -G - D + α)
    (hswitch : α + Real.sin α = D - Real.sin D)
    (hsinD : 0 < Real.sin D) (hsinα : 0 < Real.sin α)
    (hr0 : S.r (-X) = X / S.x (-X))
    (hO0 : S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X))
    (hinit_K0 : odeK0 U (-X) (S.x (-X)) = U * Real.sin X - 1)
    (hode : ∀ g ∈ Icc (-X) G, odeDen U g (S.x g) * S.x' g = odeNum U g (S.x g))
    (hswitchM : switchM U G D α H (S.x G) (S.x H) = 0)
    (hk1 : glueScale (switchRadius (S.r G) (S.x G) D) α (S.r H) (S.x H) < 1) :
    let u := S.arcLen 1 (-X)
    let v := S.arcLen (-1) (-X)
    let T := S.rail 1 G
    let r_star := switchRadius (S.r G) (S.x G) D
    let O_star := switchCenter T r_star G D
    let k := glueScale r_star α (S.r H) (S.x H)
    let E := glueFixedPoint T (S.rail (-1) H) k
    let P_star := glueFixedLabel (labelTop X u G) (labelBot v H) k
    (∀ g ∈ Icc (-X) G, stripInvariant U X S.O S.r S.x u v g = 0) ∧
    switchExitInvariant U O_star r_star D α H (S.x H) (labelTop X u G) (labelBot v G) = 0 ∧
    P_star = U * E 0 ∧
    (0 ≤ E 0 → P_star - (-P_star) = U * dist (mirrorX E) E) := by
  intro u v T r_star O_star k E P_star
  have hXG : -X ≤ G := hXH.trans hHG
  have hsub : Icc (-X) G ⊆ Icc S.lo S.hi := fun g hg => ⟨hlo.le.trans hg.1, hg.2.trans hhi.le⟩
  have hX_mem : -X ∈ Icc S.lo S.hi := hsub ⟨le_rfl, hXG⟩
  have hG_mem : G ∈ Icc S.lo S.hi := hsub ⟨hXG, le_rfl⟩
  have hH_mem : H ∈ Icc S.lo S.hi := hsub ⟨hXH, hHG⟩
  have hu : ∀ g ∈ Icc (-X) G, HasDerivAt u (S.speed 1 g) g := fun g hg =>
    S.hasDerivAt_arcLen hX_mem ⟨lt_of_lt_of_le hlo hg.1, lt_of_le_of_lt hg.2 hhi⟩
  have hv : ∀ g ∈ Icc (-X) G, HasDerivAt v (S.speed (-1) g) g := fun g hg =>
    S.hasDerivAt_arcLen hX_mem ⟨lt_of_lt_of_le hlo hg.1, lt_of_le_of_lt hg.2 hhi⟩
  have hgate := S.strip_gate_identity_from_speed hlo.le hhi.le hXG hr0
    (S.arcLen_self 1 (-X)) (S.arcLen_self (-1) (-X)) hu hv
  have hgateG : labelTop X u G - labelBot v G = 2 * S.r G * S.x G := (hgate G ⟨hXG, le_rfl⟩).1
  have hgateH : labelTop X u H - labelBot v H = 2 * S.r H * S.x H := (hgate H ⟨hXH, hHG⟩).1
  have hI_const := stripInvariant_const_of_ode (U := U) (X := X) S hsub hu hv hode
  have hI_init : stripInvariant U X S.O S.r S.x u v (-X) = 0 := by
    rw [stripInvariant_at_central S hX_mem hcosX hr0 hO0 (S.arcLen_self 1 (-X)) (S.arcLen_self (-1) (-X)),
      hinit_K0, sub_self, mul_zero]
  have hI_zero : ∀ g ∈ Icc (-X) G, stripInvariant U X S.O S.r S.x u v g = 0 := fun g hg =>
    (hI_const g hg (-X) ⟨le_rfl, hXG⟩).trans hI_init
  have hI_G : stripInvariant U X S.O S.r S.x u v G = 0 := hI_zero G ⟨hXG, le_rfl⟩
  have hI_H : stripInvariant U X S.O S.r S.x u v H = 0 := hI_zero H ⟨hXH, hHG⟩
  have hI_out : switchExitInvariant U O_star r_star D α H (S.x H) (labelTop X u G) (labelBot v G) = 0 := by
    have hjump := switchInvariant_jump (u := u) (v := v) (U := U) (X := X) (α := α) (H := H)
      S hG_mem hsinD.ne'
    rw [hI_G, hswitchM] at hjump
    linarith
  have hres := calibration_residual_identity (u := u) (v := v) (U := U) (X := X)
    S hG_mem hH_mem hH hswitch hsinD hsinα hgateG hgateH hk1
  have hP_eq : P_star = U * E 0 := by
    rw [hI_G, hI_H, hswitchM] at hres
    have h1k : 0 < 1 - k := sub_pos.mpr hk1
    have hprod : (1 - k) * (P_star - U * E 0) = 0 := by linarith
    have hdiff : P_star - U * E 0 = 0 := (mul_eq_zero.mp hprod).resolve_left h1k.ne'
    linarith
  refine ⟨hI_zero, hI_out, hP_eq, ?_⟩
  intro hE0
  rw [dist_mirrorX_self hE0, hP_eq]
  ring

/-- 迭代第 `m` 层不变量 `I_m = V^m(μ(H)) - U · (S^m(M(H)))_0 + k^m r(H) x(H) K_0(H)`
    （严格对应 `Delaunay.tex` §6.2 Lemma `\ref{cal}` 的极限论证）。 -/
def iteratedInvariant (U : ℝ) (E : P) (k P_star μH M0H rxH K0H : ℝ) (m : ℕ) : ℝ :=
  (P_star + k ^ m * (μH - P_star)) - U * (E 0 + k ^ m * (M0H - E 0)) + k ^ m * rxH * K0H

/-- 原文极限论证版：对任意 `0 < k < 1`，`I_m → P_* - U * E 0`（当 `m → ∞`）；
    若 `I_0 = 0` 且每步守恒 `I_1 = I_0`，则 `I_m = 0` 恒成立，由极限唯一性立得 `P_* = U * E 0`！ -/
theorem iteratedInvariant_tendsto_and_calibration {U : ℝ} {E : P}
    {k P_star μH M0H rxH K0H : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    Tendsto (iteratedInvariant U E k P_star μH M0H rxH K0H) atTop (𝓝 (P_star - U * E 0)) ∧
    ((iteratedInvariant U E k P_star μH M0H rxH K0H 0 = 0 ∧
      iteratedInvariant U E k P_star μH M0H rxH K0H 1 = 0) →
      P_star = U * E 0) := by
  have hform : ∀ m : ℕ,
      iteratedInvariant U E k P_star μH M0H rxH K0H m =
        (P_star - U * E 0) + k ^ m * ((μH - P_star) - U * (M0H - E 0) + rxH * K0H) := by
    intro m; unfold iteratedInvariant; ring
  have hfun : iteratedInvariant U E k P_star μH M0H rxH K0H =
      fun m : ℕ => (P_star - U * E 0) + k ^ m * ((μH - P_star) - U * (M0H - E 0) + rxH * K0H) :=
    funext hform
  have hpow : Tendsto (fun m : ℕ => k ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hk0.le hk1
  have htend : Tendsto (iteratedInvariant U E k P_star μH M0H rxH K0H) atTop (𝓝 (P_star - U * E 0)) := by
    rw [hfun]
    have h := (tendsto_const_nhds (x := P_star - U * E 0)).add
      (hpow.mul_const ((μH - P_star) - U * (M0H - E 0) + rxH * K0H))
    simpa [zero_mul, add_zero] using h
  refine ⟨htend, ?_⟩
  rintro ⟨h0, h1⟩
  have h0' := h0
  have h1' := h1
  rw [hform 0] at h0'
  rw [hform 1] at h1'
  simp only [pow_zero, one_mul, pow_one] at h0' h1'
  have hconst_zero : iteratedInvariant U E k P_star μH M0H rxH K0H = fun _ => 0 := by
    funext m
    rw [hform m]
    have hc : (μH - P_star) - U * (M0H - E 0) + rxH * K0H = -(P_star - U * E 0) := by linarith
    rw [hc] at h1'
    have hdiff : (1 - k) * (P_star - U * E 0) = 0 := by linarith
    have hPE : P_star - U * E 0 = 0 := (mul_eq_zero.mp hdiff).resolve_left (sub_pos.mpr hk1).ne'
    rw [hc, hPE]; ring
  have htend0 : Tendsto (iteratedInvariant U E k P_star μH M0H rxH K0H) atTop (𝓝 0) := by
    rw [hconst_zero]
    exact tendsto_const_nhds
  have heq : P_star - U * E 0 = 0 := tendsto_nhds_unique htend htend0
  linarith

/-! ## 第六部分：三条 ODE/边界条件的缺一不可性（必要性与显式反例） -/

/-- **必要性 1（缺中央初值 `K_0(-X) = U sin X - 1` 时校准严格失败）**：
    即使满足全段 $U$-ODE 与换向零接触 `M_U(G, D) = 0`，只要 `X > 0` 且
    `odeK0 U (-X) (S.x (-X)) ≠ U * Real.sin X - 1`，就必有 `P_* ≠ U * E 0`
    （精确偏差 `P_* - U * E 0 = X * (K_0(-X) - (U sin X - 1)) ≠ 0`）。 -/
theorem calibration_fails_without_init_K0 (S : StripData) {U X G D α H : ℝ}
    (hlo : S.lo < -X) (hhi : G < S.hi)
    (hcosX : Real.cos X = X) (hX : 0 < X)
    (hXH : -X ≤ H) (hHG : H ≤ G)
    (hH : H = -G - D + α)
    (hswitch : α + Real.sin α = D - Real.sin D)
    (hsinD : 0 < Real.sin D) (hsinα : 0 < Real.sin α)
    (hr0 : S.r (-X) = X / S.x (-X))
    (hO0 : S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X))
    (hode : ∀ g ∈ Icc (-X) G, odeDen U g (S.x g) * S.x' g = odeNum U g (S.x g))
    (hswitchM : switchM U G D α H (S.x G) (S.x H) = 0)
    (hk1 : glueScale (switchRadius (S.r G) (S.x G) D) α (S.r H) (S.x H) < 1)
    (hinit_ne : odeK0 U (-X) (S.x (-X)) ≠ U * Real.sin X - 1) :
    let u := S.arcLen 1 (-X)
    let v := S.arcLen (-1) (-X)
    let T := S.rail 1 G
    let k := glueScale (switchRadius (S.r G) (S.x G) D) α (S.r H) (S.x H)
    let E := glueFixedPoint T (S.rail (-1) H) k
    let P_star := glueFixedLabel (labelTop X u G) (labelBot v H) k
    P_star - U * E 0 = X * (odeK0 U (-X) (S.x (-X)) - (U * Real.sin X - 1)) ∧
    P_star ≠ U * E 0 := by
  intro u v T k E P_star
  have hXG : -X ≤ G := hXH.trans hHG
  have hsub : Icc (-X) G ⊆ Icc S.lo S.hi := fun g hg => ⟨hlo.le.trans hg.1, hg.2.trans hhi.le⟩
  have hX_mem : -X ∈ Icc S.lo S.hi := hsub ⟨le_rfl, hXG⟩
  have hG_mem : G ∈ Icc S.lo S.hi := hsub ⟨hXG, le_rfl⟩
  have hH_mem : H ∈ Icc S.lo S.hi := hsub ⟨hXH, hHG⟩
  have hu : ∀ g ∈ Icc (-X) G, HasDerivAt u (S.speed 1 g) g := fun g hg =>
    S.hasDerivAt_arcLen hX_mem ⟨lt_of_lt_of_le hlo hg.1, lt_of_le_of_lt hg.2 hhi⟩
  have hv : ∀ g ∈ Icc (-X) G, HasDerivAt v (S.speed (-1) g) g := fun g hg =>
    S.hasDerivAt_arcLen hX_mem ⟨lt_of_lt_of_le hlo hg.1, lt_of_le_of_lt hg.2 hhi⟩
  have hgate := S.strip_gate_identity_from_speed hlo.le hhi.le hXG hr0
    (S.arcLen_self 1 (-X)) (S.arcLen_self (-1) (-X)) hu hv
  have hI_const := stripInvariant_const_of_ode (U := U) (X := X) S hsub hu hv hode
  have hIG_eq : stripInvariant U X S.O S.r S.x u v G = stripInvariant U X S.O S.r S.x u v (-X) :=
    hI_const G ⟨hXG, le_rfl⟩ (-X) ⟨le_rfl, hXG⟩
  have hIH_eq : stripInvariant U X S.O S.r S.x u v H = stripInvariant U X S.O S.r S.x u v (-X) :=
    hI_const H ⟨hXH, hHG⟩ (-X) ⟨le_rfl, hXG⟩
  have hres := calibration_residual_identity (u := u) (v := v) (U := U) (X := X)
    S hG_mem hH_mem hH hswitch hsinD hsinα (hgate G ⟨hXG, le_rfl⟩).1 (hgate H ⟨hXH, hHG⟩).1 hk1
  have hinit_val := stripInvariant_at_central (U := U) S hX_mem hcosX hr0 hO0
    (S.arcLen_self 1 (-X)) (S.arcLen_self (-1) (-X))
  rw [hIG_eq, hIH_eq, hinit_val, hswitchM] at hres
  have h1k : 1 - k ≠ 0 := (sub_pos.mpr hk1).ne'
  have hdiff : P_star - U * E 0 = X * (odeK0 U (-X) (S.x (-X)) - (U * Real.sin X - 1)) := by
    have hprod : (1 - k) * ((P_star - U * E 0) - X * (odeK0 U (-X) (S.x (-X)) - (U * Real.sin X - 1))) = 0 := by
      linarith
    have := (mul_eq_zero.mp hprod).resolve_left h1k
    linarith
  refine ⟨hdiff, ?_⟩
  intro heq
  have hmul : X * (odeK0 U (-X) (S.x (-X)) - (U * Real.sin X - 1)) = 0 := by linarith
  have hsub0 : odeK0 U (-X) (S.x (-X)) - (U * Real.sin X - 1) = 0 :=
    (mul_eq_zero.mp hmul).resolve_left hX.ne'
  exact hinit_ne (sub_eq_zero.mp hsub0)

/-- **必要性 2（缺换向零接触 `M_U(G, D) = 0` 时校准严格失败）**：
    即使满足全段 $U$-ODE 与中央初值 `K_0(-X) = U sin X - 1`，只要 `M_U(G, D) ≠ 0`，
    就必有 `P_* ≠ U * E 0`（精确偏差 `(1 - k)(P_* - U E_0) = -r_* M_U(G, D) ≠ 0`）。 -/
theorem calibration_fails_without_switchM_zero (S : StripData) {U X G D α H : ℝ}
    (hlo : S.lo < -X) (hhi : G < S.hi)
    (hcosX : Real.cos X = X)
    (hXH : -X ≤ H) (hHG : H ≤ G)
    (hH : H = -G - D + α)
    (hswitch : α + Real.sin α = D - Real.sin D)
    (hsinD : 0 < Real.sin D) (hsinα : 0 < Real.sin α)
    (hr0 : S.r (-X) = X / S.x (-X))
    (hO0 : S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X))
    (hinit_K0 : odeK0 U (-X) (S.x (-X)) = U * Real.sin X - 1)
    (hode : ∀ g ∈ Icc (-X) G, odeDen U g (S.x g) * S.x' g = odeNum U g (S.x g))
    (hk1 : glueScale (switchRadius (S.r G) (S.x G) D) α (S.r H) (S.x H) < 1)
    (hM_ne : switchM U G D α H (S.x G) (S.x H) ≠ 0) :
    let u := S.arcLen 1 (-X)
    let v := S.arcLen (-1) (-X)
    let T := S.rail 1 G
    let r_star := switchRadius (S.r G) (S.x G) D
    let k := glueScale r_star α (S.r H) (S.x H)
    let E := glueFixedPoint T (S.rail (-1) H) k
    let P_star := glueFixedLabel (labelTop X u G) (labelBot v H) k
    (1 - k) * (P_star - U * E 0) = -(r_star * switchM U G D α H (S.x G) (S.x H)) ∧
    P_star ≠ U * E 0 := by
  intro u v T r_star k E P_star
  have hXG : -X ≤ G := hXH.trans hHG
  have hsub : Icc (-X) G ⊆ Icc S.lo S.hi := fun g hg => ⟨hlo.le.trans hg.1, hg.2.trans hhi.le⟩
  have hX_mem : -X ∈ Icc S.lo S.hi := hsub ⟨le_rfl, hXG⟩
  have hG_mem : G ∈ Icc S.lo S.hi := hsub ⟨hXG, le_rfl⟩
  have hH_mem : H ∈ Icc S.lo S.hi := hsub ⟨hXH, hHG⟩
  have hu : ∀ g ∈ Icc (-X) G, HasDerivAt u (S.speed 1 g) g := fun g hg =>
    S.hasDerivAt_arcLen hX_mem ⟨lt_of_lt_of_le hlo hg.1, lt_of_le_of_lt hg.2 hhi⟩
  have hv : ∀ g ∈ Icc (-X) G, HasDerivAt v (S.speed (-1) g) g := fun g hg =>
    S.hasDerivAt_arcLen hX_mem ⟨lt_of_lt_of_le hlo hg.1, lt_of_le_of_lt hg.2 hhi⟩
  have hgate := S.strip_gate_identity_from_speed hlo.le hhi.le hXG hr0
    (S.arcLen_self 1 (-X)) (S.arcLen_self (-1) (-X)) hu hv
  have hI_const := stripInvariant_const_of_ode (U := U) (X := X) S hsub hu hv hode
  have hI_init : stripInvariant U X S.O S.r S.x u v (-X) = 0 := by
    rw [stripInvariant_at_central S hX_mem hcosX hr0 hO0 (S.arcLen_self 1 (-X)) (S.arcLen_self (-1) (-X)),
      hinit_K0, sub_self, mul_zero]
  have hIG : stripInvariant U X S.O S.r S.x u v G = 0 :=
    (hI_const G ⟨hXG, le_rfl⟩ (-X) ⟨le_rfl, hXG⟩).trans hI_init
  have hIH : stripInvariant U X S.O S.r S.x u v H = 0 :=
    (hI_const H ⟨hXH, hHG⟩ (-X) ⟨le_rfl, hXG⟩).trans hI_init
  have hres := calibration_residual_identity (u := u) (v := v) (U := U) (X := X)
    S hG_mem hH_mem hH hswitch hsinD hsinα (hgate G ⟨hXG, le_rfl⟩).1 (hgate H ⟨hXH, hHG⟩).1 hk1
  rw [hIG, hIH] at hres
  have hformula : (1 - k) * (P_star - U * E 0) = -(r_star * switchM U G D α H (S.x G) (S.x H)) := by
    linarith
  refine ⟨hformula, ?_⟩
  intro heq
  have hr_star_pos : 0 < r_star := by
    dsimp [r_star, switchRadius]
    exact div_pos (mul_pos (S.hr_pos G hG_mem) (S.x_pos hG_mem)) hsinD
  have hprod0 : r_star * switchM U G D α H (S.x G) (S.x H) = 0 := by
    rw [heq, sub_self, mul_zero] at hformula
    linarith
  exact hM_ne ((mul_eq_zero.mp hprod0).resolve_left hr_star_pos.ne')

/-- **显式反例（缺条带 $U$-ODE `x' = odeR` 时，即使全部 `StripData`、门恒等式与中央初值
    `K_0(-X) = U sin X - 1` 均成立，不变量 `I` 仍严格不守恒）**：
    在无外部解假设下，对任意 `U ∈ [1.5934, 1.5936]`，取常值 `x(g) ≡ x₀`
    （由 `StripODE.existsUnique_central_x0` 给出唯一中央初值），通过 `mkCentralStripDataOfX`
    构造合法 `StripData`，满足全段门标签差恒等式且 `I(-X) = 0`，但 `I'(g) > 0` 处处严格为正，
    故 `I(-X + 0.0005) > 0 = I(-X)`！这直接证明 `StripGateBridge`/`GateGlue` 的通用条带条件
    **绝不足以**推出 $U$-校准等式，必须额外要求原文 $U$-ODE。 -/
theorem const_x_strip_invariant_not_const_counterexample {U : ℝ}
    (hU : U ∈ Icc (1.5934 : ℝ) 1.5936) :
    ∃ (X x₀ : ℝ) (S : StripData),
      Real.cos X = X ∧
      odeK0 U (-X) x₀ = U * Real.sin X - 1 ∧
      (∀ g ∈ Icc (-X) (-X + 0.0005),
        labelTop X (S.arcLen 1 (-X)) g - labelBot (S.arcLen (-1) (-X)) g =
          dist (S.rail 1 g) (S.rail (-1) g)) ∧
      stripInvariant U X S.O S.r S.x (S.arcLen 1 (-X)) (S.arcLen (-1) (-X)) (-X) = 0 ∧
      0 < stripInvariant U X S.O S.r S.x (S.arcLen 1 (-X)) (S.arcLen (-1) (-X)) (-X + 0.0005) := by
  obtain ⟨X, ⟨hX_ioo, hcosX⟩, _⟩ := existsUnique_dottie_X
  have hXb : X ∈ Ioo (0.7390 : ℝ) 0.7395 := dottie_X_bounds hX_ioo hcosX
  obtain ⟨x₀, ⟨hx₀_ioo, hx₀_eq⟩, _⟩ := existsUnique_central_x0 hU hX_ioo hcosX
  have hsub : Icc (-X - 0.001) (-X + 0.001) ⊆ Ioo (-X - 0.002) (-X + 0.002) := fun g hg =>
    ⟨by linarith [hg.1], by linarith [hg.2]⟩
  have hX_in : -X ∈ Ioo (-X - 0.002) (-X + 0.002) := ⟨by norm_num, by norm_num⟩
  let S := mkCentralStripDataOfX (X := X)
    (lo' := -X - 0.002) (hi' := -X + 0.002) (lo := -X - 0.001) (hi := -X + 0.001)
    (x := fun _ => x₀) (x' := fun _ => 0)
    hX_ioo.1 hsub hX_in (by ring_nf; norm_num)
    (fun _ _ => by linarith [hx₀_ioo.1])
    (fun _ _ => by linarith [hx₀_ioo.2])
    (fun _ _ => by norm_num)
    (fun g _ => hasDerivAt_const g x₀)
    continuousOn_const
  have hX_in_S : -X ∈ Icc S.lo S.hi :=
    ⟨by change -X - 0.001 ≤ -X; linarith, by change -X ≤ -X + 0.001; linarith⟩
  have hsub_seg : Icc (-X) (-X + 0.0005) ⊆ Icc S.lo S.hi := fun g hg =>
    ⟨by change -X - 0.001 ≤ g; linarith [hg.1], by change g ≤ -X + 0.001; linarith [hg.2]⟩
  have hr0 : S.r (-X) = X / S.x (-X) := by
    simp [S, mkCentralStripDataOfX, mkStripDataOfX, centralR0]
  have hO0 : S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X) := by
    simp [S, mkCentralStripDataOfX, mkStripDataOfX, centralO0, centralR0, StripData.c]
  have hu : ∀ g ∈ Icc (-X) (-X + 0.0005), HasDerivAt (S.arcLen 1 (-X)) (S.speed 1 g) g := fun g hg =>
    S.hasDerivAt_arcLen hX_in_S
      ⟨by change -X - 0.001 < g; linarith [hg.1], by change g < -X + 0.001; linarith [hg.2]⟩
  have hv : ∀ g ∈ Icc (-X) (-X + 0.0005), HasDerivAt (S.arcLen (-1) (-X)) (S.speed (-1) g) g := fun g hg =>
    S.hasDerivAt_arcLen hX_in_S
      ⟨by change -X - 0.001 < g; linarith [hg.1], by change g < -X + 0.001; linarith [hg.2]⟩
  have hgate := S.strip_gate_identity_from_speed
    (u := S.arcLen 1 (-X)) (v := S.arcLen (-1) (-X)) (X := X) (G := -X + 0.0005)
    (by change -X - 0.001 ≤ -X; linarith) (by change -X + 0.0005 ≤ -X + 0.001; linarith)
    (by linarith) hr0 (S.arcLen_self 1 (-X)) (S.arcLen_self (-1) (-X)) hu hv
  have hI0 : stripInvariant U X S.O S.r S.x (S.arcLen 1 (-X)) (S.arcLen (-1) (-X)) (-X) = 0 := by
    rw [stripInvariant_at_central S hX_in_S hcosX hr0 hO0 (S.arcLen_self 1 (-X)) (S.arcLen_self (-1) (-X))]
    change X * (odeK0 U (-X) x₀ - (U * Real.sin X - 1)) = 0
    rw [hx₀_eq, sub_self, mul_zero]
  have hU_box : U ∈ Icc (1.593 : ℝ) 1.594 := ⟨by linarith [hU.1], by linarith [hU.2]⟩
  let f := stripInvariant U X S.O S.r S.x (S.arcLen 1 (-X)) (S.arcLen (-1) (-X))
  have hf_pos_deriv : ∀ g ∈ Icc (-X) (-X + 0.0005), ∃ d > 0, HasDerivAt f d g := by
    intro g hg
    have hd := hasDerivAt_stripInvariant (U := U) (X := X) S (hsub_seg hg) (hu g hg) (hv g hg)
    have hgb : g ∈ Icc (-0.742 : ℝ) (-0.736) :=
      ⟨by linarith [hg.1, hXb.2], by linarith [hg.2, hXb.1]⟩
    have hxb : x₀ ∈ Icc (0.869 : ℝ) 0.885 := ⟨by linarith [hx₀_ioo.1], by linarith [hx₀_ioo.2]⟩
    have hnum_pos : 0 < odeNum U g x₀ := (central_local_box_bounds hU_box hgb hxb).2.1
    have hx_eq : S.x g = x₀ := rfl
    have hxp_eq : S.x' g = 0 := rfl
    have hr_pos : 0 < S.r g := S.hr_pos g (hsub_seg hg)
    have hx_pos : 0 < S.x g := S.x_pos (hsub_seg hg)
    have hc_pos : 0 < S.c g := S.c_pos (hsub_seg hg)
    refine ⟨-(S.r g * S.x g ^ 2 / (S.c g ^ 5)) * (odeDen U g (S.x g) * S.x' g - odeNum U g (S.x g)), ?_, hd⟩
    have hval : -(S.r g * S.x g ^ 2 / (S.c g ^ 5)) * (odeDen U g (S.x g) * S.x' g - odeNum U g (S.x g)) =
        (S.r g * x₀ ^ 2 / (S.c g ^ 5)) * odeNum U g x₀ := by
      rw [hx_eq, hxp_eq]
      ring
    rw [hval]
    have hfrac_pos : 0 < S.r g * x₀ ^ 2 / (S.c g ^ 5) := by
      have hx0_pos : 0 < x₀ := by linarith [hx₀_ioo.1]
      positivity
    exact mul_pos hfrac_pos hnum_pos
  have hcont : ContinuousOn f (Icc (-X) (-X + 0.0005)) := fun g hg => by
    obtain ⟨_, _, hd⟩ := hf_pos_deriv g hg
    exact hd.continuousAt.continuousWithinAt
  have hstrict : StrictMonoOn f (Icc (-X) (-X + 0.0005)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-X) (-X + 0.0005)) hcont ?_
    rw [interior_Icc]
    intro g hg
    obtain ⟨d, hd_pos, hd⟩ := hf_pos_deriv g (Ioo_subset_Icc_self hg)
    rw [hd.deriv]
    exact hd_pos
  have hgt : f (-X) < f (-X + 0.0005) :=
    hstrict ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by linarith)
  refine ⟨X, x₀, S, hcosX, hx₀_eq, fun g hg => (hgate g hg).2.1, hI0, by linarith⟩

/-! ## 公理审计 -/

#print axioms flip_conj_eq_conjY
#print axioms glueSimilar_f_eq_simStep
#print axioms glueSimilar_iterate_eq_simIter
#print axioms simStep_apply_zero
#print axioms simIter_apply_zero
#print axioms dist_mirrorX_self
#print axioms mirrorX_ne_self_of_pos
#print axioms stripMid_eq_avg
#print axioms stripMid_eq_rail_avg
#print axioms stripInvariant_eq_F0_form
#print axioms hasDerivAt_unitVec
#print axioms hasDerivAt_strip_c
#print axioms hasDerivAt_stripMid
#print axioms hasDerivAt_stripMid_zero
#print axioms hasDerivAt_stripMean
#print axioms hasDerivAt_odeK0_comp
#print axioms hasDerivAt_stripInvariant
#print axioms stripInvariant_deriv_eq_zero_iff
#print axioms stripInvariant_const_of_ode
#print axioms stripInvariant_at_central
#print axioms stripMid_G_eq_switchEntryMid
#print axioms switchExitMid_eq_avg
#print axioms switchInvariant_jump
#print axioms switchExitInvariant_eq_affine_step
#print axioms calibration_residual_identity
#print axioms exact_calibration_of_stripODE
#print axioms iteratedInvariant_tendsto_and_calibration
#print axioms calibration_fails_without_init_K0
#print axioms calibration_fails_without_switchM_zero
#print axioms const_x_strip_invariant_not_const_counterexample

end
end Lean13E
end DT
