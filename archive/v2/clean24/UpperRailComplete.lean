import SameStrip
import StripGateBridge
import UpperRailAudit

/-!
# Lean11E: 上轨完整端到端形式化（合并 H 分段充分条件、E 闭端点延拓、G 弧长原函数与真实保护点 `hguard` 证明）

本模块在不重复上游定理、不假设 `hguard` / `hcurv` / `hcos` / `hL` 的前提下，
整合：
- **H（`UpperRailAudit.lean`）**：泰勒多项式界、`UpperRailSeg` 分段局部盒框架与 `r` 严格递减；
- **E（`SameStrip.lean`）**：闭区间端点弦界（`5/4 < 2`）与内点 `ArcData` 极限延拓（`25/16 < 2`），
  涵盖任意至少含一内点的相异点对（`any_interior`）并精确隔离双端点缺口（`NormalAt`）；
- **G（`StripGateBridge.lean`）**：由 `StripData.speed` 自动构造的弧长原函数 `S.arcLen`
  以及首次/迭代复制相似粘合 `S_glue = glueSimilar T (S.rail (-1) H) k hk`；
- **本轮核心新增（真实保护点逐段区间证明 `hguard`，严格区分首条带与缩放副本）**：
  1. 证明当上轨法线角 `θ₁(g) ∈ (0, π/2)` 时，上轨横坐标 `(S.rail 1 g) 0` 严格递增、
     纵坐标 `(S.rail 1 g) 1` 严格递减，从而任意分段上的轨道位置盒可仅由离散段端点值严格推出；
  2. 将上轨保护条件 `2 * ‖b - p‖² < ⟪n, b - p⟫` 精确等价转化为配圆盘不等式
     `((b 0 - p 0) - n 0 / 4)² + ((b 1 - p 1) - n 1 / 4)² < 1 / 16`，
     结合 `UpperRailAudit` 的 4/5/6/7 阶泰勒多项式自动推导法向量盒，导出零 `sqrt`/三角函数的纯有理盒判据；
  3. 对**首条带 `t0`（`[-X, G]`）**：由真实保护点 `guardT3 (S.rail 1 G)`（对应 `fans.py` 的 `T:3`）
     与 16 段有理证书 `realFirstStripGuardSegs16` 逐段证出 `hguard`、`hcurv` 与 `hcos`，直连 `strip_stop_upper_rail`；
  4. 对**缩放副本 `t1` 及全部更高副本 `t_{m+1}`（`[H, G]` 在 `S_glue^[m+1]` 下的像）**：
     证明 `Similar` 复合/迭代与保护不等式的精确尺度等价 `Similar.guard_iff`（对应 `strip.py` 第 33 行
     `2 * k * dot(n, w) > 4 * norm(w)`），证明真实保护点 `guardD04 W P`（对应 `D04` 及 `D(m)4`）在 `S_glue⁻¹`
     下的原像 `guardD04Pre (S.rail 1 H) (S.rail 1 G)` 消去一切尺度因子 `k`，由 10 段有理证书
     `realCopyStripGuardSegs10` 证出全段 `hguard` 并经 `strip_copy_stop` 排除全部 `m : ℕ` 次复制上轨支撑；
  5. 给出形式化反例 `counterexample_upper_rail_needs_hguard`，证明缺少 `hguard` 时即使满足曲率 `< 2`、
     `cos > 0.8`、`NormalAt` 与下侧对偶点，上轨仍存在合法外部支撑圆。
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace

namespace DT
noncomputable section

/-! ## 1. 条带区间限制 `StripData.restrict` 与上轨坐标严格单调性 -/

namespace StripData

/-- 将 `StripData` 限制到闭子区间 `[lo', hi'] ⊆ [S.lo, S.hi]`，
    保持 `O, r, x, x'` 及一切导出量（`rail`, `normal`, `curvature`, `speed`, `arcLen`）定义上完全一致。 -/
def restrict (S : StripData) (lo' hi' : ℝ)
    (hlo : S.lo ≤ lo') (hhi : hi' ≤ S.hi) : StripData where
  lo := lo'
  hi := hi'
  O := S.O
  r := S.r
  x := S.x
  x' := S.x'
  width_lt := by linarith [S.width_lt]
  hx_lo := fun g hg => S.hx_lo g ⟨hlo.trans hg.1, hg.2.trans hhi⟩
  hx_hi := fun g hg => S.hx_hi g ⟨hlo.trans hg.1, hg.2.trans hhi⟩
  hr_pos := fun g hg => S.hr_pos g ⟨hlo.trans hg.1, hg.2.trans hhi⟩
  hxp_pos := fun g hg => S.hxp_pos g ⟨hlo.trans hg.1, hg.2.trans hhi⟩
  hd_x := fun g hg => S.hd_x g ⟨hlo.trans hg.1, hg.2.trans hhi⟩
  hd_r := fun g hg => S.hd_r g ⟨hlo.trans hg.1, hg.2.trans hhi⟩
  hd_O := fun g hg => S.hd_O g ⟨hlo.trans hg.1, hg.2.trans hhi⟩

@[simp] theorem restrict_rail (S : StripData) {lo' hi' : ℝ}
    (hlo : S.lo ≤ lo') (hhi : hi' ≤ S.hi) (σ g : ℝ) :
    (S.restrict lo' hi' hlo hhi).rail σ g = S.rail σ g := rfl

@[simp] theorem restrict_normal (S : StripData) {lo' hi' : ℝ}
    (hlo : S.lo ≤ lo') (hhi : hi' ≤ S.hi) (σ g : ℝ) :
    (S.restrict lo' hi' hlo hhi).normal σ g = S.normal σ g := rfl

@[simp] theorem restrict_normalAngle (S : StripData) {lo' hi' : ℝ}
    (hlo : S.lo ≤ lo') (hhi : hi' ≤ S.hi) (σ g : ℝ) :
    (S.restrict lo' hi' hlo hhi).normalAngle σ g = S.normalAngle σ g := rfl

@[simp] theorem restrict_curvature (S : StripData) {lo' hi' : ℝ}
    (hlo : S.lo ≤ lo') (hhi : hi' ≤ S.hi) (σ g : ℝ) :
    (S.restrict lo' hi' hlo hhi).curvature σ g = S.curvature σ g := rfl

@[simp] theorem restrict_speed (S : StripData) {lo' hi' : ℝ}
    (hlo : S.lo ≤ lo') (hhi : hi' ≤ S.hi) (σ g : ℝ) :
    (S.restrict lo' hi' hlo hhi).speed σ g = S.speed σ g := rfl

variable (S : StripData)

private theorem inner_e0_eq (v : P) : ⟪v, e0⟫ = v 0 := by
  rw [dot2]
  simp [e0]

private theorem inner_e1_eq (v : P) : ⟪v, e1⟫ = v 1 := by
  rw [dot2]
  simp [e1]

/-- 上轨横坐标导数：`((S.rail 1 g) 0)' = S.speed 1 g * sin (S.normalAngle 1 g)`。 -/
theorem hasDerivAt_rail_upper_zero {g : ℝ} (hg : g ∈ Icc S.lo S.hi) :
    HasDerivAt (fun t => S.rail 1 t 0) (S.speed 1 g * Real.sin (S.normalAngle 1 g)) g := by
  have hfun : (fun t => S.rail 1 t 0) = fun t => ⟪S.rail 1 t, e0⟫ := by
    funext t; exact (inner_e0_eq _).symm
  rw [hfun]
  have hd := (S.hasDerivAt_rail (σ := 1) (by norm_num) hg).inner ℝ (hasDerivAt_const g e0)
  have hval : ⟪S.rail 1 g, (0 : P)⟫ + ⟪S.speed 1 g • S.tangent 1 g, e0⟫ =
      S.speed 1 g * Real.sin (S.normalAngle 1 g) := by
    rw [inner_zero_right, zero_add, real_inner_smul_left, inner_e0_eq]
    unfold tangent railTangent
    simp [normalAngle, angle]
  rw [hval] at hd
  exact hd

/-- 上轨纵坐标导数：`((S.rail 1 g) 1)' = -(S.speed 1 g * cos (S.normalAngle 1 g))`。 -/
theorem hasDerivAt_rail_upper_one {g : ℝ} (hg : g ∈ Icc S.lo S.hi) :
    HasDerivAt (fun t => S.rail 1 t 1) (-(S.speed 1 g * Real.cos (S.normalAngle 1 g))) g := by
  have hfun : (fun t => S.rail 1 t 1) = fun t => ⟪S.rail 1 t, e1⟫ := by
    funext t; exact (inner_e1_eq _).symm
  rw [hfun]
  have hd := (S.hasDerivAt_rail (σ := 1) (by norm_num) hg).inner ℝ (hasDerivAt_const g e1)
  have hval : ⟪S.rail 1 g, (0 : P)⟫ + ⟪S.speed 1 g • S.tangent 1 g, e1⟫ =
      -(S.speed 1 g * Real.cos (S.normalAngle 1 g)) := by
    rw [inner_zero_right, zero_add, real_inner_smul_left, inner_e1_eq]
    unfold tangent railTangent
    simp [normalAngle, angle]
  rw [hval] at hd
  exact hd

/-- 当开区间上法线角满足 `θ₁(g) ∈ (0, π/2)` 时，上轨横坐标在闭区间 `[lo, hi]` 上严格递增。 -/
theorem rail_upper_x_strictMonoOn
    (hθ : ∀ g ∈ Ioo S.lo S.hi, S.normalAngle 1 g ∈ Ioo 0 (π / 2)) :
    StrictMonoOn (fun t => S.rail 1 t 0) (Icc S.lo S.hi) := by
  have hcont : ContinuousOn (fun t => S.rail 1 t 0) (Icc S.lo S.hi) :=
    fun t ht => (S.hasDerivAt_rail_upper_zero ht).continuousAt.continuousWithinAt
  refine strictMonoOn_of_deriv_pos (convex_Icc S.lo S.hi) hcont ?_
  rw [interior_Icc]
  intro g hg
  have hg' := Ioo_subset_Icc_self hg
  rw [(S.hasDerivAt_rail_upper_zero hg').deriv]
  have hpi : 0 < π := Real.pi_pos
  have hsin : 0 < Real.sin (S.normalAngle 1 g) :=
    Real.sin_pos_of_pos_of_lt_pi (hθ g hg).1 (by linarith [(hθ g hg).2])
  exact mul_pos (S.speed_pos (by norm_num) hg') hsin

/-- 当开区间上法线角满足 `θ₁(g) ∈ (0, π/2)` 时，上轨纵坐标在闭区间 `[lo, hi]` 上严格递减。 -/
theorem rail_upper_y_strictAntiOn
    (hθ : ∀ g ∈ Ioo S.lo S.hi, S.normalAngle 1 g ∈ Ioo 0 (π / 2)) :
    StrictAntiOn (fun t => S.rail 1 t 1) (Icc S.lo S.hi) := by
  have hcont : ContinuousOn (fun t => S.rail 1 t 1) (Icc S.lo S.hi) :=
    fun t ht => (S.hasDerivAt_rail_upper_one ht).continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Icc S.lo S.hi) hcont ?_
  rw [interior_Icc]
  intro g hg
  have hg' := Ioo_subset_Icc_self hg
  rw [(S.hasDerivAt_rail_upper_one hg').deriv]
  have hcos : 0 < Real.cos (S.normalAngle 1 g) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [(hθ g hg).1, Real.pi_pos], (hθ g hg).2⟩
  have hpos : 0 < S.speed 1 g * Real.cos (S.normalAngle 1 g) :=
    mul_pos (S.speed_pos (by norm_num) hg') hcos
  linarith

/-- 若 `x' g ≤ 0` 在 `[lo, hi]` 处处成立，则 `x` 在 `[lo, hi]` 上单调非增。 -/
theorem x_antitoneOn_of_x'_nonpos (hxp : ∀ g ∈ Icc S.lo S.hi, S.x' g ≤ 0) :
    AntitoneOn S.x (Icc S.lo S.hi) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc S.lo S.hi)
    (fun g hg => (S.hd_x g hg).continuousAt.continuousWithinAt)
    (fun g hg => (S.hd_x g (Ioo_subset_Icc_self (by rwa [interior_Icc] at hg))).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Icc]
  intro g hg
  have hg' := Ioo_subset_Icc_self hg
  rw [(S.hd_x g hg').deriv]
  exact hxp g hg'

end StripData

/-! ## 2. 保护圆盘等价与纯代数泰勒盒判据（零 `sqrt` / 三角函数检验） -/

/-- 6 阶余弦多项式下界。 -/
def cosLoPoly (u : ℝ) : ℝ := 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720
/-- 4 阶余弦多项式上界。 -/
def cosHiPoly (u : ℝ) : ℝ := 1 - u ^ 2 / 2 + u ^ 4 / 24
/-- 7 阶正弦多项式下界。 -/
def sinLoPoly (u : ℝ) : ℝ := u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040
/-- 5 阶正弦多项式上界。 -/
def sinHiPoly (u : ℝ) : ℝ := u - u ^ 3 / 6 + u ^ 5 / 120

/-- 对角区间 `[θLo, θHi] ⊆ [0, 1.5]`，`cos` 由 `cosLoPoly θHi` 与 `cosHiPoly θLo` 严格夹住。 -/
theorem cos_mem_Icc_of_angle_Icc {θ θLo θHi : ℝ}
    (h0 : 0 ≤ θLo) (h1 : θHi ≤ 1.5) (hθ : θ ∈ Icc θLo θHi) :
    cosLoPoly θHi ≤ Real.cos θ ∧ Real.cos θ ≤ cosHiPoly θLo := by
  have hpi : (3 : ℝ) < π := three_lt_pi
  have hLo_mem : θLo ∈ Icc (0 : ℝ) π := ⟨h0, by linarith [hθ.1, hθ.2]⟩
  have hθ_mem : θ ∈ Icc (0 : ℝ) π := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hHi_mem : θHi ∈ Icc (0 : ℝ) π := ⟨by linarith [hθ.1, hθ.2], by linarith⟩
  have hcos_ge : Real.cos θHi ≤ Real.cos θ :=
    Real.strictAntiOn_cos.antitoneOn hθ_mem hHi_mem hθ.2
  have hcos_le : Real.cos θ ≤ Real.cos θLo :=
    Real.strictAntiOn_cos.antitoneOn hLo_mem hθ_mem hθ.1
  exact ⟨(taylor6_le_cos θHi).trans hcos_ge, hcos_le.trans (cos_le_taylor4 θLo)⟩

/-- 对角区间 `[θLo, θHi] ⊆ [0, 1.5]`，`sin` 由 `sinLoPoly θLo` 与 `sinHiPoly θHi` 严格夹住。 -/
theorem sin_mem_Icc_of_angle_Icc {θ θLo θHi : ℝ}
    (h0 : 0 ≤ θLo) (h1 : θHi ≤ 1.5) (hθ : θ ∈ Icc θLo θHi) :
    sinLoPoly θLo ≤ Real.sin θ ∧ Real.sin θ ≤ sinHiPoly θHi := by
  have hpi : (3 : ℝ) < π := three_lt_pi
  have hLo_mem : θLo ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith, by linarith [hθ.1, hθ.2]⟩
  have hθ_mem : θ ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hHi_mem : θHi ∈ Icc (-(π / 2)) (π / 2) := ⟨by linarith [hθ.1, hθ.2], by linarith⟩
  have hsin_ge : Real.sin θLo ≤ Real.sin θ :=
    Real.strictMonoOn_sin.monotoneOn hLo_mem hθ_mem hθ.1
  have hsin_le : Real.sin θ ≤ Real.sin θHi :=
    Real.strictMonoOn_sin.monotoneOn hθ_mem hHi_mem hθ.2
  exact ⟨(taylor7_le_sin h0).trans hsin_ge, hsin_le.trans (sin_le_taylor5 (by linarith [hθ.1, hθ.2]))⟩

/-- 闭区间上二次函数最大值在端点取得。 -/
theorem sq_le_max_sq_of_mem_Icc {t u v : ℝ} (ht : t ∈ Icc u v) :
    t ^ 2 ≤ max (u ^ 2) (v ^ 2) := by
  rcases le_total 0 t with h | h
  · exact le_trans (by nlinarith [ht.2]) (le_max_right _ _)
  · exact le_trans (by nlinarith [ht.1]) (le_max_left _ _)

/-- 精确圆盘配方恒等式：对任意单位法向量 `‖n‖ = 1`，
    `2 * ‖b - p‖² < ⟪n, b - p⟫ ↔ ((b 0 - p 0) - n 0 / 4)² + ((b 1 - p 1) - n 1 / 4)² < 1 / 16`。 -/
theorem guard_iff_disk {p b n : P} (hn : ‖n‖ = 1) :
    2 * ‖b - p‖ ^ 2 < ⟪n, b - p⟫ ↔
    ((b 0 - p 0) - n 0 / 4) ^ 2 + ((b 1 - p 1) - n 1 / 4) ^ 2 < (1 / 16 : ℝ) := by
  have hn_sq : n 0 ^ 2 + n 1 ^ 2 = 1 := by
    have h := norm2 n
    rw [hn, one_pow] at h
    nlinarith
  have hnorm : ‖b - p‖ ^ 2 = (b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2 := by
    rw [norm2]; simp; ring
  have hdot : ⟪n, b - p⟫ = n 0 * (b 0 - p 0) + n 1 * (b 1 - p 1) := by
    rw [dot2]; simp
  rw [hnorm, hdot]
  have hid :
      ((b 0 - p 0) - n 0 / 4) ^ 2 + ((b 1 - p 1) - n 1 / 4) ^ 2 - (1 / 16 : ℝ) =
      ((b 0 - p 0) ^ 2 + (b 1 - p 1) ^ 2) - (1 / 2 : ℝ) * (n 0 * (b 0 - p 0) + n 1 * (b 1 - p 1)) +
        (1 / 16 : ℝ) * (n 0 ^ 2 + n 1 ^ 2 - 1) := by
    ring
  rw [hn_sq] at hid
  constructor <;> intro h <;> linarith

/-- 纯代数盒判据推出保护点不等式：只需 `p`、`b` 与角 `θ ∈ [θLo, θHi] ⊆ [0, 1.5]` 的有理盒
    满足配圆盘多项式上界 `< 1 / 16`，即可严格证出 `2 * ‖b - p‖² < ⟪eVec θ, b - p⟫`。 -/
theorem guard_of_box {p b : P} {θ θLo θHi pxLo pxHi pyLo pyHi bxLo bxHi byLo byHi : ℝ}
    (h0 : 0 ≤ θLo) (h1 : θHi ≤ 1.5) (hθ : θ ∈ Icc θLo θHi)
    (hpx : p 0 ∈ Icc pxLo pxHi) (hpy : p 1 ∈ Icc pyLo pyHi)
    (hbx : b 0 ∈ Icc bxLo bxHi) (hby : b 1 ∈ Icc byLo byHi)
    (hdisk :
      max ((bxLo - pxHi - cosHiPoly θLo / 4) ^ 2) ((bxHi - pxLo - cosLoPoly θHi / 4) ^ 2) +
      max ((byLo - pyHi - sinHiPoly θHi / 4) ^ 2) ((byHi - pyLo - sinLoPoly θLo / 4) ^ 2) <
        (1 / 16 : ℝ)) :
    2 * ‖b - p‖ ^ 2 < ⟪eVec θ, b - p⟫ := by
  rw [guard_iff_disk (norm_eVec θ)]
  simp only [eVec_zero, eVec_one]
  obtain ⟨hcLo, hcHi⟩ := cos_mem_Icc_of_angle_Icc h0 h1 hθ
  obtain ⟨hsLo, hsHi⟩ := sin_mem_Icc_of_angle_Icc h0 h1 hθ
  have hux : (b 0 - p 0) - Real.cos θ / 4 ∈
      Icc (bxLo - pxHi - cosHiPoly θLo / 4) (bxHi - pxLo - cosLoPoly θHi / 4) :=
    ⟨by linarith [hbx.1, hpx.2], by linarith [hbx.2, hpx.1]⟩
  have huy : (b 1 - p 1) - Real.sin θ / 4 ∈
      Icc (byLo - pyHi - sinHiPoly θHi / 4) (byHi - pyLo - sinLoPoly θLo / 4) :=
    ⟨by linarith [hby.1, hpy.2], by linarith [hby.2, hpy.1]⟩
  have hxsq := sq_le_max_sq_of_mem_Icc hux
  have hysq := sq_le_max_sq_of_mem_Icc huy
  linarith

/-! ## 3. 统一分段保护盒框架 `UpperRailGuardSeg`（合并 H + E + G，彻底消除 `hguard` / `hcurv` / `hcos` / `hL`） -/

/-- 扩展自 `UpperRailSeg` 的上轨完整局部盒：在 `(a, b, xLo, xHi, xpHi, rLo, αLo, αHi)` 之上
    附加上轨位置盒 `[pxLo, pxHi] × [pyLo, pyHi]`。 -/
structure UpperRailGuardSeg where
  base : UpperRailSeg
  pxLo : ℝ
  pxHi : ℝ
  pyLo : ℝ
  pyHi : ℝ

/-- 纯有理代数合法性谓词：同时核验 `UpperRailSeg.Valid`（角包络 + 曲率 `< 2`）与对保护点盒
    `[bxLo, bxHi] × [byLo, byHi]` 的配圆盘保护判据 `< 1 / 16`。 -/
def UpperRailGuardSeg.Valid (ΘLo ΘHi bxLo bxHi byLo byHi : ℝ)
    (gseg : UpperRailGuardSeg) : Prop :=
  gseg.base.Valid ΘLo ΘHi ∧
  0 ≤ gseg.base.a + gseg.base.αLo ∧ gseg.base.b + gseg.base.αHi ≤ 1.5 ∧
  max ((bxLo - gseg.pxHi - cosHiPoly (gseg.base.a + gseg.base.αLo) / 4) ^ 2)
      ((bxHi - gseg.pxLo - cosLoPoly (gseg.base.b + gseg.base.αHi) / 4) ^ 2) +
  max ((byLo - gseg.pyHi - sinHiPoly (gseg.base.b + gseg.base.αHi) / 4) ^ 2)
      ((byHi - gseg.pyLo - sinLoPoly (gseg.base.a + gseg.base.αLo) / 4) ^ 2) <
    (1 / 16 : ℝ)

/-- 条带 `S` 在 `[lo, hi]` 上被有限分段保护盒 `gsegs` 覆盖。 -/
def StripData.CoveredByGuardSegs (S : StripData) (gsegs : List UpperRailGuardSeg) : Prop :=
  ∀ g ∈ Icc S.lo S.hi,
    ∃ gseg ∈ gsegs,
      g ∈ Icc gseg.base.a gseg.base.b ∧
      gseg.base.xLo ≤ S.x g ∧ S.x g ≤ gseg.base.xHi ∧
      S.x' g ≤ gseg.base.xpHi ∧ gseg.base.rLo ≤ S.r g ∧
      S.rail 1 g 0 ∈ Icc gseg.pxLo gseg.pxHi ∧
      S.rail 1 g 1 ∈ Icc gseg.pyLo gseg.pyHi

namespace StripData

variable {S : StripData}

/-- 从 `CoveredByGuardSegs` 自动提取底层 `CoveredBySegs`。 -/
theorem coveredBySegs_of_guardSegs {gsegs : List UpperRailGuardSeg}
    (hcov : S.CoveredByGuardSegs gsegs) :
    S.CoveredBySegs (gsegs.map UpperRailGuardSeg.base) := by
  intro g hg
  obtain ⟨gseg, hmem, hgab, hxlo, hxhi, hxphi, hrlo, _, _⟩ := hcov g hg
  exact ⟨gseg.base, List.mem_map_of_mem hmem, hgab, hxlo, hxhi, hxphi, hrlo⟩

/-- **离散端点归约定理（削减为最小数值输入）**：
    当所有分段 `xpHi ≤ 0` 且全局角包络满足 `0 < ΘLo`、`ΘHi ≤ 1.5` 时，
    仅凭 `x' ≤ xpHi` 与各段截断端点 `ga = max S.lo a, gb = min S.hi b` 处 `(x, r, rail 1)` 的离散有理盒，
    借助 `x` 非增、`r` 严格递减、上轨 `p_x` 严格递增、`p_y` 严格递减，
    自动推出全闭区间 `[S.lo, S.hi]` 上的 `CoveredByGuardSegs`！ -/
theorem coveredByGuardSegs_of_endpoint_bounds
    {ΘLo ΘHi loB hiB : ℝ} {gsegs : List UpperRailGuardSeg}
    (hchain : SegChain (gsegs.map UpperRailGuardSeg.base) loB hiB)
    (hlo : loB ≤ S.lo) (hhi : S.hi ≤ hiB)
    (hΘLo : 0 < ΘLo) (hΘHi : ΘHi ≤ 1.5)
    (hbase_valid : ∀ gseg ∈ gsegs, gseg.base.Valid ΘLo ΘHi)
    (hxp_nonpos_cert : ∀ gseg ∈ gsegs, gseg.base.xpHi ≤ 0)
    (hxp_seg : ∀ gseg ∈ gsegs, ∀ g ∈ Icc S.lo S.hi, g ∈ Icc gseg.base.a gseg.base.b →
      S.x' g ≤ gseg.base.xpHi)
    (hend : ∀ gseg ∈ gsegs,
      let ga := max S.lo gseg.base.a
      let gb := min S.hi gseg.base.b
      ga ≤ gb →
        gseg.base.xLo ≤ S.x gb ∧ S.x ga ≤ gseg.base.xHi ∧
        gseg.base.rLo ≤ S.r gb ∧
        gseg.pxLo ≤ S.rail 1 ga 0 ∧ S.rail 1 gb 0 ≤ gseg.pxHi ∧
        gseg.pyLo ≤ S.rail 1 gb 1 ∧ S.rail 1 ga 1 ≤ gseg.pyHi) :
    S.CoveredByGuardSegs gsegs := by
  -- 1. 先证每个点落入链表中某一段，从而全域 `x' g ≤ 0`
  have hmem_seg : ∀ g ∈ Icc S.lo S.hi, ∃ gseg ∈ gsegs, g ∈ Icc gseg.base.a gseg.base.b := by
    intro g hg
    obtain ⟨seg, hmem_map, hgab⟩ := mem_of_segChain hchain (hlo.trans hg.1) (hg.2.trans hhi)
    obtain ⟨gseg, hmem_g, rfl⟩ := List.mem_map.mp hmem_map
    exact ⟨gseg, hmem_g, hgab⟩
  have hxp_all : ∀ g ∈ Icc S.lo S.hi, S.x' g ≤ 0 := by
    intro g hg
    obtain ⟨gseg, hmem, hgab⟩ := hmem_seg g hg
    exact (hxp_seg gseg hmem g hg hgab).trans (hxp_nonpos_cert gseg hmem)
  -- 2. 由 `x` 非增与 `r` 严格递减，从端点推出 `CoveredBySegs`
  have hx_anti : AntitoneOn S.x (Icc S.lo S.hi) := S.x_antitoneOn_of_x'_nonpos hxp_all
  have hr_anti : AntitoneOn S.r (Icc S.lo S.hi) := S.r_strictAntiOn.antitoneOn
  have hcov_base : S.CoveredBySegs (gsegs.map UpperRailGuardSeg.base) := by
    intro g hg
    obtain ⟨gseg, hmem, hgab⟩ := hmem_seg g hg
    let ga := max S.lo gseg.base.a
    let gb := min S.hi gseg.base.b
    have hga_le : ga ≤ g := max_le hg.1 hgab.1
    have hgb_ge : g ≤ gb := le_min hg.2 hgab.2
    have hga_mem : ga ∈ Icc S.lo S.hi := ⟨le_max_left _ _, (hga_le.trans hg.2)⟩
    have hgb_mem : gb ∈ Icc S.lo S.hi := ⟨hg.1.trans hgb_ge, min_le_left _ _⟩
    obtain ⟨hxlo, hxhi, hrlo, _, _, _, _⟩ := hend gseg hmem (hga_le.trans hgb_ge)
    refine ⟨gseg.base, List.mem_map_of_mem hmem, hgab,
      hxlo.trans (hx_anti hg hgb_mem hgb_ge),
      (hx_anti hga_mem hg hga_le).trans hxhi,
      hxp_seg gseg hmem g hg hgab,
      hrlo.trans (hr_anti hg hgb_mem hgb_ge)⟩
  -- 3. 由 `CoveredBySegs` 得全域 `θ₁ ∈ [ΘLo, ΘHi] ⊂ (0, π/2)`，推出上轨坐标单调
  have hvalid_map : ∀ seg ∈ gsegs.map UpperRailGuardSeg.base, seg.Valid ΘLo ΘHi := by
    intro seg hs
    obtain ⟨gseg, hmem, rfl⟩ := List.mem_map.mp hs
    exact hbase_valid gseg hmem
  have hθ_all := (S.normalAngle_and_curvature_of_segs hvalid_map hcov_base).1
  have hpi : (3 : ℝ) < π := three_lt_pi
  have hθ_ioo : ∀ g ∈ Ioo S.lo S.hi, S.normalAngle 1 g ∈ Ioo 0 (π / 2) := by
    intro g hg
    have hmem := hθ_all g (Ioo_subset_Icc_self hg)
    exact ⟨lt_of_lt_of_le hΘLo hmem.1, lt_of_le_of_lt (hmem.2.trans hΘHi) (by linarith)⟩
  have hpx_mono : MonotoneOn (fun t => S.rail 1 t 0) (Icc S.lo S.hi) :=
    (S.rail_upper_x_strictMonoOn hθ_ioo).monotoneOn
  have hpy_anti : AntitoneOn (fun t => S.rail 1 t 1) (Icc S.lo S.hi) :=
    (S.rail_upper_y_strictAntiOn hθ_ioo).antitoneOn
  -- 4. 组装全段 `CoveredByGuardSegs`
  intro g hg
  obtain ⟨gseg, hmem, hgab⟩ := hmem_seg g hg
  let ga := max S.lo gseg.base.a
  let gb := min S.hi gseg.base.b
  have hga_le : ga ≤ g := max_le hg.1 hgab.1
  have hgb_ge : g ≤ gb := le_min hg.2 hgab.2
  have hga_mem : ga ∈ Icc S.lo S.hi := ⟨le_max_left _ _, hga_le.trans hg.2⟩
  have hgb_mem : gb ∈ Icc S.lo S.hi := ⟨hg.1.trans hgb_ge, min_le_left _ _⟩
  obtain ⟨hxlo, hxhi, hrlo, hpxlo, hpxhi, hpylo, hpyhi⟩ := hend gseg hmem (hga_le.trans hgb_ge)
  exact ⟨gseg, hmem, hgab,
    hxlo.trans (hx_anti hg hgb_mem hgb_ge),
    (hx_anti hga_mem hg hga_le).trans hxhi,
    hxp_seg gseg hmem g hg hgab,
    hrlo.trans (hr_anti hg hgb_mem hgb_ge),
    ⟨hpxlo.trans (hpx_mono hga_mem hg hga_le), (hpx_mono hg hgb_mem hgb_ge).trans hpxhi⟩,
    ⟨hpylo.trans (hpy_anti hg hgb_mem hgb_ge), (hpy_anti hga_mem hg hga_le).trans hpyhi⟩⟩

/-- 单段合法盒在其覆盖点 `g` 上同时证出角包络、曲率 `< 2` 与保护点不等式 `2 * ‖b - p₁(g)‖² < ⟪n₁(g), b - p₁(g)⟫`。 -/
theorem upperRailGuardSeg_point
    {ΘLo ΘHi bxLo bxHi byLo byHi g : ℝ} {b : P} {gseg : UpperRailGuardSeg}
    (hg : g ∈ Icc S.lo S.hi)
    (hvalid : gseg.Valid ΘLo ΘHi bxLo bxHi byLo byHi)
    (hb : b 0 ∈ Icc bxLo bxHi ∧ b 1 ∈ Icc byLo byHi)
    (hg_ab : g ∈ Icc gseg.base.a gseg.base.b)
    (hx_lo : gseg.base.xLo ≤ S.x g) (hx_hi : S.x g ≤ gseg.base.xHi)
    (hxp_hi : S.x' g ≤ gseg.base.xpHi) (hr_lo : gseg.base.rLo ≤ S.r g)
    (hpx : S.rail 1 g 0 ∈ Icc gseg.pxLo gseg.pxHi)
    (hpy : S.rail 1 g 1 ∈ Icc gseg.pyLo gseg.pyHi) :
    S.normalAngle 1 g ∈ Icc ΘLo ΘHi ∧
    S.curvature 1 g < 2 ∧
    2 * ‖b - S.rail 1 g‖ ^ 2 < ⟪S.normal 1 g, b - S.rail 1 g⟫ := by
  obtain ⟨hbase, hθ0, hθ1, hdisk⟩ := hvalid
  have hpt := S.upperRailSeg_point hg hbase hg_ab hx_lo hx_hi hxp_hi hr_lo
  -- 额外提取本段细角界 `θ₁(g) ∈ [a + αLo, b + αHi]`
  rcases hbase with ⟨_, hxHi_le, _, hαLo0, hαLo1, hpolyLo, hαHi0, hαHi1, hpolyHi, _, _, _, _⟩
  have hα_le : gseg.base.αLo ≤ S.angle g :=
    (le_arcsin_of_taylor5 hαLo0 hαLo1 (hx_lo.trans (hx_hi.trans hxHi_le)) hpolyLo).trans
      (Real.arcsin_le_arcsin hx_lo)
  have hα_ge : S.angle g ≤ gseg.base.αHi :=
    (Real.arcsin_le_arcsin hx_hi).trans (arcsin_le_of_taylor7 hαHi0 hαHi1 hpolyHi)
  have hθ_seg : S.normalAngle 1 g ∈ Icc (gseg.base.a + gseg.base.αLo) (gseg.base.b + gseg.base.αHi) := by
    unfold normalAngle
    exact ⟨by linarith [hg_ab.1], by linarith [hg_ab.2]⟩
  refine ⟨hpt.1, hpt.2, ?_⟩
  unfold normal
  exact guard_of_box hθ0 hθ1 hθ_seg hpx hpy hb.1 hb.2 hdisk

/-- **全域 `hguard` 证明定理（单保护点版，不假设 `hguard`）**：
    由 `UpperRailGuardSeg.Valid` 与 `CoveredByGuardSegs` 在全闭区间 `[S.lo, S.hi]` 上证出
    `2 * ‖b - S.rail 1 g‖² < ⟪S.normal 1 g, b - S.rail 1 g⟫`。 -/
theorem guard_of_guardSegs
    {ΘLo ΘHi bxLo bxHi byLo byHi : ℝ} {b : P} {gsegs : List UpperRailGuardSeg}
    (hvalid : ∀ gseg ∈ gsegs, gseg.Valid ΘLo ΘHi bxLo bxHi byLo byHi)
    (hcov : S.CoveredByGuardSegs gsegs)
    (hb : b 0 ∈ Icc bxLo bxHi ∧ b 1 ∈ Icc byLo byHi) :
    ∀ g ∈ Icc S.lo S.hi, 2 * ‖b - S.rail 1 g‖ ^ 2 < ⟪S.normal 1 g, b - S.rail 1 g⟫ := by
  intro g hg
  obtain ⟨gseg, hmem, hgab, hxlo, hxhi, hxphi, hrlo, hpx, hpy⟩ := hcov g hg
  exact (S.upperRailGuardSeg_point hg (hvalid gseg hmem) hb hgab hxlo hxhi hxphi hrlo hpx hpy).2.2

/-- **全域 `hguard` 证明定理（逐段多保护点池版）**：
    允许每个分段从点集 `K` 中独立选取属于自己的保护点 `b_seg ∈ K`（例如同时支持多保护点切换）。 -/
theorem guard_of_perSeg_guardSegs
    {K : Set P} {ΘLo ΘHi : ℝ} {gsegs : List UpperRailGuardSeg}
    (hvalid_per : ∀ gseg ∈ gsegs,
      ∃ (b : P) (bxLo bxHi byLo byHi : ℝ),
        b ∈ K ∧ b 0 ∈ Icc bxLo bxHi ∧ b 1 ∈ Icc byLo byHi ∧
        gseg.Valid ΘLo ΘHi bxLo bxHi byLo byHi)
    (hcov : S.CoveredByGuardSegs gsegs) :
    ∀ g ∈ Icc S.lo S.hi,
      ∃ b ∈ K, 2 * ‖b - S.rail 1 g‖ ^ 2 < ⟪S.normal 1 g, b - S.rail 1 g⟫ := by
  intro g hg
  obtain ⟨gseg, hmem, hgab, hxlo, hxhi, hxphi, hrlo, hpx, hpy⟩ := hcov g hg
  obtain ⟨b, bxLo, bxHi, byLo, byHi, hbK, hbx, hby, hval⟩ := hvalid_per gseg hmem
  exact ⟨b, hbK,
    (S.upperRailGuardSeg_point hg hval ⟨hbx, hby⟩ hgab hxlo hxhi hxphi hrlo hpx hpy).2.2⟩

/-- **合并 H 分段条件 + G 弧长原函数 `S.arcLen`**：
    无需外部假设弧长函数 `L` 与 `hL`，由 `UpperRailSeg` 直接证出内点 `ArcData p q n 1`。 -/
theorem strip_arcData_upper_of_segs_no_L
    {ΘLo ΘHi g_p g_q : ℝ} {segs : List UpperRailSeg}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Ioo S.lo S.hi) (hne : g_p ≠ g_q)
    (hvalid : ∀ seg ∈ segs, seg.Valid ΘLo ΘHi)
    (hcov : S.CoveredBySegs segs)
    (hspan : ΘHi - ΘLo ≤ 0.643) :
    ArcData (S.rail 1 g_p) (S.rail 1 g_q) (S.normal 1 g_p) 1 :=
  S.strip_arcData_upper_of_segs hp hq hne
    (fun _ hg => S.hasDerivAt_arcLen (Ioo_subset_Icc_self hp) hg)
    hvalid hcov hspan

/-- **合并 H 分段条件 + E 闭端点结论 + 逐段证明的 `hguard`（路线 A：直接接入 `strip_stop_upper_rail`）**：
    彻底消除 `hcurv`、`hcos`、`hL` 与 `hguard` 全部四项外部假设，且允许 `g_q ∈ [S.lo, S.hi]` 含闭端点！ -/
theorem strip_stop_upper_rail_of_guardSegs
    {K : Set P} {ΘLo ΘHi bxLo bxHi byLo byHi g_p g_q s : ℝ} {v b : P}
    {gsegs : List UpperRailGuardSeg}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hmem : ∀ᶠ g in 𝓝 g_p, S.rail 1 g ∈ K)
    (hmate : S.rail (-1) g_p ∈ K)
    (hbK : b ∈ K) (hb : b 0 ∈ Icc bxLo bxHi ∧ b 1 ∈ Icc byLo byHi)
    (hvalid : ∀ gseg ∈ gsegs, gseg.Valid ΘLo ΘHi bxLo bxHi byLo byHi)
    (hcov : S.CoveredByGuardSegs gsegs)
    (hspan : ΘHi - ΘLo ≤ 0.643)
    (hsupp : Support K (S.rail 1 g_p) (S.rail 1 g_q) s v) : False := by
  have hvalid_base : ∀ seg ∈ gsegs.map UpperRailGuardSeg.base, seg.Valid ΘLo ΘHi := by
    intro seg hs
    obtain ⟨gseg, hmem_g, rfl⟩ := List.mem_map.mp hs
    exact (hvalid gseg hmem_g).1
  have hcov_base := S.coveredBySegs_of_guardSegs hcov
  have hcurv_all := (S.normalAngle_and_curvature_of_segs hvalid_base hcov_base).2
  have hguard_all := S.guard_of_guardSegs hvalid hcov hb
  exact S.strip_stop_upper_rail hp hq hne hmem hmate
    (fun g hg => hcurv_all g (Ioo_subset_Icc_self hg))
    (fun g hg => S.cos_normalAngle_upper_gt_of_segs_tight hvalid_base hcov_base hspan
      (Ioo_subset_Icc_self hg) (Ioo_subset_Icc_self hp))
    ⟨b, hbK, hguard_all g_p (Ioo_subset_Icc_self hp)⟩ hsupp

/-- **合并 H + E + G 三路完整闭环（路线 B：经 G 的 `S.arcLen` → H 的 `strip_arcData_upper_of_segs` →
    E 的 `strip_stop_upper_rail_of_interior_arcData` 连续性与 `25/16 < 2` 严格余量延拓 + 证出的 `hguard`）**。 -/
theorem strip_stop_upper_rail_of_guardSegs_via_arcLen
    {K : Set P} {ΘLo ΘHi bxLo bxHi byLo byHi g_p g_q s : ℝ} {v b : P}
    {gsegs : List UpperRailGuardSeg}
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hmem : ∀ᶠ g in 𝓝 g_p, S.rail 1 g ∈ K)
    (hmate : S.rail (-1) g_p ∈ K)
    (hbK : b ∈ K) (hb : b 0 ∈ Icc bxLo bxHi ∧ b 1 ∈ Icc byLo byHi)
    (hvalid : ∀ gseg ∈ gsegs, gseg.Valid ΘLo ΘHi bxLo bxHi byLo byHi)
    (hcov : S.CoveredByGuardSegs gsegs)
    (hspan : ΘHi - ΘLo ≤ 0.643)
    (hsupp : Support K (S.rail 1 g_p) (S.rail 1 g_q) s v) : False := by
  have hvalid_base : ∀ seg ∈ gsegs.map UpperRailGuardSeg.base, seg.Valid ΘLo ΘHi := by
    intro seg hs
    obtain ⟨gseg, hmem_g, rfl⟩ := List.mem_map.mp hs
    exact (hvalid gseg hmem_g).1
  have hcov_base := S.coveredBySegs_of_guardSegs hcov
  have hguard_all := S.guard_of_guardSegs hvalid hcov hb
  exact S.strip_stop_upper_rail_of_interior_arcData hp hq hne hmem hmate
    (fun g hg hne' => S.strip_arcData_upper_of_segs_no_L hp hg hne'.symm hvalid_base hcov_base hspan)
    ⟨b, hbK, hguard_all g_p (Ioo_subset_Icc_self hp)⟩ hsupp

/-- **对称闭端点上轨排除（`any_interior`，合并 H + E + 证出 `hguard`）**：
    只要 `g_p, g_q ∈ [S.lo, S.hi]` 相异且至少一点为内点，即可直接排除支撑。 -/
theorem strip_stop_upper_rail_any_interior_of_guardSegs
    {K : Set P} {ΘLo ΘHi bxLo bxHi byLo byHi g_p g_q s : ℝ} {v b : P}
    {gsegs : List UpperRailGuardSeg}
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hint : g_p ∈ Ioo S.lo S.hi ∨ g_q ∈ Ioo S.lo S.hi)
    (hrail : ∀ g ∈ Icc S.lo S.hi, S.rail 1 g ∈ K)
    (hmates : ∀ g ∈ Ioo S.lo S.hi, S.rail (-1) g ∈ K)
    (hbK : b ∈ K) (hb : b 0 ∈ Icc bxLo bxHi ∧ b 1 ∈ Icc byLo byHi)
    (hvalid : ∀ gseg ∈ gsegs, gseg.Valid ΘLo ΘHi bxLo bxHi byLo byHi)
    (hcov : S.CoveredByGuardSegs gsegs)
    (hspan : ΘHi - ΘLo ≤ 0.643)
    (hsupp : Support K (S.rail 1 g_p) (S.rail 1 g_q) s v) : False := by
  have hvalid_base : ∀ seg ∈ gsegs.map UpperRailGuardSeg.base, seg.Valid ΘLo ΘHi := by
    intro seg hs
    obtain ⟨gseg, hmem_g, rfl⟩ := List.mem_map.mp hs
    exact (hvalid gseg hmem_g).1
  have hcov_base := S.coveredBySegs_of_guardSegs hcov
  have hcurv_all := (S.normalAngle_and_curvature_of_segs hvalid_base hcov_base).2
  have hguard_all := S.guard_of_guardSegs hvalid hcov hb
  exact S.strip_stop_upper_rail_any_interior hp hq hne hint hrail hmates
    (fun g hg => hcurv_all g (Ioo_subset_Icc_self hg))
    (fun g₁ hg₁ g₂ hg₂ => S.cos_normalAngle_upper_gt_of_segs_tight hvalid_base hcov_base hspan
      (Ioo_subset_Icc_self hg₁) (Ioo_subset_Icc_self hg₂))
    (fun g hg => ⟨b, hbK, hguard_all g (Ioo_subset_Icc_self hg)⟩)
    hsupp

/-- **多保护点池对称闭端点上轨排除**（允许不同分段使用 `K` 中不同保护点）。 -/
theorem strip_stop_upper_rail_any_interior_of_perSeg_guardSegs
    {K : Set P} {ΘLo ΘHi g_p g_q s : ℝ} {v : P}
    {gsegs : List UpperRailGuardSeg}
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hint : g_p ∈ Ioo S.lo S.hi ∨ g_q ∈ Ioo S.lo S.hi)
    (hrail : ∀ g ∈ Icc S.lo S.hi, S.rail 1 g ∈ K)
    (hmates : ∀ g ∈ Ioo S.lo S.hi, S.rail (-1) g ∈ K)
    (hvalid_per : ∀ gseg ∈ gsegs,
      ∃ (b : P) (bxLo bxHi byLo byHi : ℝ),
        b ∈ K ∧ b 0 ∈ Icc bxLo bxHi ∧ b 1 ∈ Icc byLo byHi ∧
        gseg.Valid ΘLo ΘHi bxLo bxHi byLo byHi)
    (hcov : S.CoveredByGuardSegs gsegs)
    (hspan : ΘHi - ΘLo ≤ 0.643)
    (hsupp : Support K (S.rail 1 g_p) (S.rail 1 g_q) s v) : False := by
  have hvalid_base : ∀ seg ∈ gsegs.map UpperRailGuardSeg.base, seg.Valid ΘLo ΘHi := by
    intro seg hs
    obtain ⟨gseg, hmem_g, rfl⟩ := List.mem_map.mp hs
    obtain ⟨_, _, _, _, _, _, _, _, hval⟩ := hvalid_per gseg hmem_g
    exact hval.1
  have hcov_base := S.coveredBySegs_of_guardSegs hcov
  have hcurv_all := (S.normalAngle_and_curvature_of_segs hvalid_base hcov_base).2
  have hguard_all := S.guard_of_perSeg_guardSegs hvalid_per hcov
  exact S.strip_stop_upper_rail_any_interior hp hq hne hint hrail hmates
    (fun g hg => hcurv_all g (Ioo_subset_Icc_self hg))
    (fun g₁ hg₁ g₂ hg₂ => S.cos_normalAngle_upper_gt_of_segs_tight hvalid_base hcov_base hspan
      (Ioo_subset_Icc_self hg₁) (Ioo_subset_Icc_self hg₂))
    (fun g hg => hguard_all g (Ioo_subset_Icc_self hg))
    hsupp

/-- **双端点条件上轨排除**：对任意 `g_p, g_q ∈ [S.lo, S.hi]`（含双端点），仅将 `NormalAt` 暴露为显式缺口，
    所有 `hcurv`、`hcos`、`hguard` 均已由分段保护盒证毕。 -/
theorem strip_stop_upper_rail_of_normalAt_guardSegs
    {K : Set P} {ΘLo ΘHi bxLo bxHi byLo byHi g_p g_q s : ℝ} {v b : P}
    {gsegs : List UpperRailGuardSeg}
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hnorm : NormalAt K (S.rail 1 g_p) (S.normal 1 g_p))
    (hmate : S.rail (-1) g_p ∈ K)
    (hbK : b ∈ K) (hb : b 0 ∈ Icc bxLo bxHi ∧ b 1 ∈ Icc byLo byHi)
    (hvalid : ∀ gseg ∈ gsegs, gseg.Valid ΘLo ΘHi bxLo bxHi byLo byHi)
    (hcov : S.CoveredByGuardSegs gsegs)
    (hspan : ΘHi - ΘLo ≤ 0.643)
    (hsupp : Support K (S.rail 1 g_p) (S.rail 1 g_q) s v) : False := by
  have hvalid_base : ∀ seg ∈ gsegs.map UpperRailGuardSeg.base, seg.Valid ΘLo ΘHi := by
    intro seg hs
    obtain ⟨gseg, hmem_g, rfl⟩ := List.mem_map.mp hs
    exact (hvalid gseg hmem_g).1
  have hcov_base := S.coveredBySegs_of_guardSegs hcov
  have hcurv_all := (S.normalAngle_and_curvature_of_segs hvalid_base hcov_base).2
  have hguard_all := S.guard_of_guardSegs hvalid hcov hb
  exact S.strip_stop_upper_rail_of_normalAt hp hq hne hnorm hmate
    (fun g hg => hcurv_all g (Ioo_subset_Icc_self hg))
    (fun g hg => S.cos_normalAngle_upper_gt_of_segs_tight hvalid_base hcov_base hspan
      (Ioo_subset_Icc_self hg) hp)
    ⟨b, hbK, hguard_all g_p hp⟩ hsupp

end StripData

/-! ## 4. `Similar` 复合、迭代、求逆与缩放副本保护不等式精确等价 -/

namespace Similar

/-- 恒等相似变换。 -/
def id : Similar where
  c := 0
  k := 1
  a := 1
  b := 1
  pos := by norm_num
  ax := by norm_num
  byy := by norm_num

@[simp] theorem id_f (x : P) : Similar.id.f x = x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Similar.id, Similar.f, flip]

/-- 两个相似变换的复合。 -/
def comp (g₁ g₂ : Similar) : Similar where
  c := g₁.c + g₁.k • flip g₁.a g₁.b g₂.c
  k := g₁.k * g₂.k
  a := g₁.a * g₂.a
  b := g₁.b * g₂.b
  pos := mul_pos g₁.pos g₂.pos
  ax := by rw [mul_pow, g₁.ax, g₂.ax, one_mul]
  byy := by rw [mul_pow, g₁.byy, g₂.byy, one_mul]

theorem comp_f (g₁ g₂ : Similar) (x : P) : (g₁.comp g₂).f x = g₁.f (g₂.f x) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [Similar.comp, Similar.f, flip] <;> ring

/-- 相似变换的 `m` 次迭代（依然是 `Similar`）。 -/
def iter (g : Similar) : ℕ → Similar
  | 0 => Similar.id
  | m + 1 => g.comp (g.iter m)

theorem iter_f (g : Similar) : ∀ (m : ℕ) (x : P), (g.iter m).f x = g.f^[m] x
  | 0, x => by simp [iter]
  | m + 1, x => by
      rw [iter, comp_f, iter_f g m x, Function.iterate_succ_apply']

theorem iter_k (g : Similar) : ∀ m : ℕ, (g.iter m).k = g.k ^ m
  | 0 => by simp [iter, Similar.id]
  | m + 1 => by simp [iter, comp, iter_k g m, pow_succ']

theorem iter_a (g : Similar) : ∀ m : ℕ, (g.iter m).a = g.a ^ m
  | 0 => by simp [iter, Similar.id]
  | m + 1 => by simp [iter, comp, iter_a g m, pow_succ']

theorem iter_b (g : Similar) : ∀ m : ℕ, (g.iter m).b = g.b ^ m
  | 0 => by simp [iter, Similar.id]
  | m + 1 => by simp [iter, comp, iter_b g m, pow_succ']

/-- 显式逆映射 `g.inv y = g.k⁻¹ • flip g.a g.b (y - g.c)`。 -/
def inv (g : Similar) (y : P) : P := g.k⁻¹ • flip g.a g.b (y - g.c)

theorem f_inv (g : Similar) (y : P) : g.f (g.inv y) = y := by
  unfold f inv
  rw [flip_smul, flip_involutive g.ax g.byy, smul_smul, mul_inv_cancel₀ g.pos.ne', one_smul]
  abel

theorem inv_f (g : Similar) (x : P) : g.inv (g.f x) = x := by
  unfold f inv
  rw [add_sub_cancel_left, flip_smul, flip_involutive g.ax g.byy, smul_smul,
    inv_mul_cancel₀ g.pos.ne', one_smul]

/-- **缩放副本保护不等式精确等价（严格对应 `Lean06/strip.py` 第 33 行 `2 * k * dot(n, w) > 4 * norm(w)`）**：
    原像上的无尺度保护不等式 `2 * ‖b - p‖² < ⟪n, b - p⟫`，
    当且仅当像点上的物理保护不等式 `2 * ‖g.f b - g.f p‖² < g.k * ⟪flip g.a g.b n, g.f b - g.f p⟫`。 -/
theorem guard_iff (g : Similar) (p b n : P) :
    2 * ‖b - p‖ ^ 2 < ⟪n, b - p⟫ ↔
    2 * ‖g.f b - g.f p‖ ^ 2 < g.k * ⟪flip g.a g.b n, g.f b - g.f p⟫ := by
  have hdiff : g.f b - g.f p = g.k • flip g.a g.b (b - p) := by
    unfold f
    rw [add_sub_add_left_eq_sub, ← smul_sub, flip_sub]
  have hnorm : ‖g.f b - g.f p‖ ^ 2 = g.k ^ 2 * ‖b - p‖ ^ 2 := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos g.pos, flip_norm g.ax g.byy, mul_pow]
  have hdot : ⟪flip g.a g.b n, g.f b - g.f p⟫ = g.k * ⟪n, b - p⟫ := by
    rw [hdiff, real_inner_smul_right, dot2, dot2]
    simp only [flip, PiLp.toLp_apply, ↓reduceIte, one_ne_zero]
    have ha2 : g.a * g.a = 1 := by nlinarith [g.ax]
    have hb2 : g.b * g.b = 1 := by nlinarith [g.byy]
    calc
      g.k * (g.a * n 0 * (g.a * (b - p) 0) + g.b * n 1 * (g.b * (b - p) 1))
          = g.k * ((g.a * g.a) * (n 0 * (b - p) 0) + (g.b * g.b) * (n 1 * (b - p) 1)) := by ring
      _ = g.k * (n 0 * (b - p) 0 + n 1 * (b - p) 1) := by rw [ha2, hb2]; ring
  rw [hnorm, hdot]
  have hk2 : 0 < g.k ^ 2 := sq_pos_of_pos g.pos
  constructor <;> intro h
  · have hmul := mul_lt_mul_of_pos_left h hk2
    linarith
  · have hmul : g.k ^ 2 * (2 * ‖b - p‖ ^ 2) < g.k ^ 2 * ⟪n, b - p⟫ := by linarith
    exact lt_of_mul_lt_mul_left hmul hk2.le

end Similar

/-- **缩放副本通用上轨排除定理（覆盖任意相似映射 `g` 及其任意 `m + 1` 次迭代 `g.f^[m+1]`）**：
    在原条带 `S` 上由分段保护盒与原像保护点 `b_pre` 构造无尺度 `Bracket A`，
    再由 `strip_copy_stop (g.iter (m + 1))` 直接排除物理构型 `K` 中第 `m + 1` 副本上轨的支撑！ -/
theorem StripData.strip_copy_stop_upper_rail_of_guardSegs
    {S : StripData} {K : Set P} (g_sim : Similar) (m : ℕ)
    {ΘLo ΘHi bxLo bxHi byLo byHi g_p g_q s : ℝ} {v b_pre : P}
    {gsegs : List UpperRailGuardSeg}
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hint : g_p ∈ Ioo S.lo S.hi ∨ g_q ∈ Ioo S.lo S.hi)
    (hrail_img : ∀ g ∈ Icc S.lo S.hi, g_sim.f^[m + 1] (S.rail 1 g) ∈ K)
    (hmate_img : ∀ g ∈ Ioo S.lo S.hi, g_sim.f^[m + 1] (S.rail (-1) g) ∈ K)
    (hb_img : g_sim.f^[m + 1] b_pre ∈ K)
    (hb : b_pre 0 ∈ Icc bxLo bxHi ∧ b_pre 1 ∈ Icc byLo byHi)
    (hvalid : ∀ gseg ∈ gsegs, gseg.Valid ΘLo ΘHi bxLo bxHi byLo byHi)
    (hcov : S.CoveredByGuardSegs gsegs)
    (hspan : ΘHi - ΘLo ≤ 0.643)
    (hsupp : Support K (g_sim.f^[m + 1] (S.rail 1 g_p)) (g_sim.f^[m + 1] (S.rail 1 g_q)) s v) :
    False := by
  let A : Set P :=
    (S.rail 1 '' Icc S.lo S.hi) ∪ (S.rail (-1) '' Ioo S.lo S.hi) ∪ {b_pre}
  have hsub : ∀ x ∈ A, (g_sim.iter (m + 1)).f x ∈ K := by
    intro x hx
    rw [g_sim.iter_f]
    rcases hx with (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩) | rfl
    · exact hrail_img g hg
    · exact hmate_img g hg
    · exact hb_img
  have hsupp' : Support K ((g_sim.iter (m + 1)).f (S.rail 1 g_p))
      ((g_sim.iter (m + 1)).f (S.rail 1 g_q)) s v := by
    simpa [g_sim.iter_f] using hsupp
  obtain ⟨sA, vA, hsuppA⟩ := pull (g_sim.iter (m + 1)) hsub hsupp'
  exact S.strip_stop_upper_rail_any_interior_of_guardSegs hp hq hne hint
    (fun g hg => Or.inl (Or.inl ⟨g, hg, rfl⟩))
    (fun g hg => Or.inl (Or.inr ⟨g, hg, rfl⟩))
    (Or.inr rfl) hb hvalid hcov hspan hsuppA

/-! ## 5. 真实保护点显式定义（`T:3`、`D04` 与原像 `D04Pre`）及自动盒推导 -/

/-- 首条带 `t0` 的真实保护点 `T:3 = T + (0.18 * 1.18^(-3)) * e(0.688)`（精确匹配 `fans.py` 第 25、41-44 行）。 -/
def guardT3 (T : P) : P :=
  T + ((18 / 100 : ℝ) * (100 / 118 : ℝ) ^ 3) • eVec (688 / 1000)

/-- 缩放副本 `t1` 的真实物理保护点 `D04 = W + dist(P, W) * (0.751379, 0.321784)`
    （精确匹配 `fans.py` 第 39 行与 `skeleton.py` 第 5 行 `extra[4]`）。 -/
def guardD04 (W P_pt : P) : P :=
  W + dist P_pt W • linVec2 (751379 / 1000000) (321784 / 1000000)

/-- `D04` 在 `S_glue⁻¹` 下的无尺度精确原像（所有缩放因子 `k` 精确相消）：
    `guardD04Pre pH pG = pH + dist(pG, pH) * (0.751379, -0.321784)`。 -/
def guardD04Pre (pH pG : P) : P :=
  pH + dist pG pH • linVec2 (751379 / 1000000) (-(321784 / 1000000))

/-- 精确等变性：对任意含水平反射的相似变换 `g`（`g.a = 1, g.b = -1`，特别地 `S_glue`），
    `g.f (guardD04Pre pH pG) = guardD04 (g.f pH) (g.f pG)`。 -/
theorem guardD04_eq_map_pre (g : Similar) (ha : g.a = 1) (hb : g.b = -1) (pH pG : P) :
    g.f (guardD04Pre pH pG) = guardD04 (g.f pH) (g.f pG) := by
  unfold guardD04Pre guardD04 Similar.f
  rw [flip_add, flip_smul, smul_add, smul_smul, ← add_assoc]
  have hdist : dist (g.c + g.k • flip g.a g.b pG) (g.c + g.k • flip g.a g.b pH) =
      g.k * dist pG pH := by
    simpa [Similar.f] using g.scale pG pH
  rw [hdist]
  have hflip_vec : flip g.a g.b (linVec2 (751379 / 1000000) (-(321784 / 1000000))) =
      linVec2 (751379 / 1000000) (321784 / 1000000) := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [flip, ha, hb]
  rw [hflip_vec]

/-- 迭代等变性：对任意 `m : ℕ`，`(g.iter (m + 1)).f (guardD04Pre pH pG) = g.f^[m] (guardD04 (g.f pH) (g.f pG))`
    （即 `m = 0` 为 `D04`，一般 `m` 为 `D(m)4`）。 -/
theorem guardD04_iter_eq_map_pre (g : Similar) (ha : g.a = 1) (hb : g.b = -1)
    (pH pG : P) (m : ℕ) :
    g.f^[m + 1] (guardD04Pre pH pG) = g.f^[m] (guardD04 (g.f pH) (g.f pG)) := by
  rw [Function.iterate_succ_apply, guardD04_eq_map_pre g ha hb pH pG]

/-- 仅由右端点 `T` 的紧有理盒与 4/5/6/7 阶泰勒多项式自动推出 `guardT3 T` 的有理盒（零额外数值假设）。 -/
theorem guardT3_box_of_T_box {T : P}
    (hTx : T 0 ∈ Icc (52347 / 50000 : ℝ) (20939 / 20000))
    (hTy : T 1 ∈ Icc (-1517 / 20000 : ℝ) (-237 / 3125)) :
    guardT3 T 0 ∈ Icc (113157 / 100000 : ℝ) (2829 / 2500) ∧
    guardT3 T 1 ∈ Icc (-629 / 100000 : ℝ) (-627 / 100000) := by
  have hc := cos_mem_Icc_of_angle_Icc (θ := 688 / 1000) (θLo := 688 / 1000) (θHi := 688 / 1000)
    (by norm_num) (by norm_num) ⟨le_rfl, le_rfl⟩
  have hs := sin_mem_Icc_of_angle_Icc (θ := 688 / 1000) (θLo := 688 / 1000) (θHi := 688 / 1000)
    (by norm_num) (by norm_num) ⟨le_rfl, le_rfl⟩
  have hcLo : cosLoPoly (688 / 1000) ≤ Real.cos (688 / 1000) := hc.1
  have hcHi : Real.cos (688 / 1000) ≤ cosHiPoly (688 / 1000) := hc.2
  have hsLo : sinLoPoly (688 / 1000) ≤ Real.sin (688 / 1000) := hs.1
  have hsHi : Real.sin (688 / 1000) ≤ sinHiPoly (688 / 1000) := hs.2
  unfold cosLoPoly at hcLo
  unfold cosHiPoly at hcHi
  unfold sinLoPoly at hsLo
  unfold sinHiPoly at hsHi
  have h0 : guardT3 T 0 = T 0 + ((18 / 100 : ℝ) * (100 / 118 : ℝ) ^ 3) * Real.cos (688 / 1000) := by
    simp [guardT3]
  have h1 : guardT3 T 1 = T 1 + ((18 / 100 : ℝ) * (100 / 118 : ℝ) ^ 3) * Real.sin (688 / 1000) := by
    simp [guardT3]
  constructor
  · rw [h0]; constructor <;> nlinarith [hTx.1, hTx.2]
  · rw [h1]; constructor <;> nlinarith [hTy.1, hTy.2]

/-- 仅由端点 `pH` 与 `pG` 的有理盒（纯多项式平方界，无 `sqrt` 假设）自动推出 `guardD04Pre pH pG` 的有理盒。 -/
theorem guardD04Pre_box_of_endpoint_boxes {pH pG : P}
    (hHx : pH 0 ∈ Icc (104091 / 100000 : ℝ) (26023 / 25000))
    (hHy : pH 1 ∈ Icc (-1407 / 25000 : ℝ) (-5627 / 100000))
    (hGx : pG 0 ∈ Icc (52347 / 50000 : ℝ) (20939 / 20000))
    (hGy : pG 1 ∈ Icc (-1517 / 20000 : ℝ) (-237 / 3125)) :
    guardD04Pre pH pG 0 ∈ Icc (26407 / 25000 : ℝ) (105633 / 100000) ∧
    guardD04Pre pH pG 1 ∈ Icc (-393 / 6250 : ℝ) (-1257 / 20000) := by
  have hdist_sq : dist pG pH ^ 2 = (pG 0 - pH 0) ^ 2 + (pG 1 - pH 1) ^ 2 := by
    rw [dist_eq_norm, norm2]; simp; ring
  have hdx_lo : (52347 / 50000 : ℝ) - 26023 / 25000 ≤ pG 0 - pH 0 := by linarith [hGx.1, hHx.2]
  have hdx_hi : pG 0 - pH 0 ≤ (20939 / 20000 : ℝ) - 104091 / 100000 := by linarith [hGx.2, hHx.1]
  have hdy_lo : (-1517 / 20000 : ℝ) - (-5627 / 100000) ≤ pG 1 - pH 1 := by linarith [hGy.1, hHy.2]
  have hdy_hi : pG 1 - pH 1 ≤ (-237 / 3125 : ℝ) - (-1407 / 25000) := by linarith [hGy.2, hHy.1]
  have hd_nn : 0 ≤ dist pG pH := dist_nonneg
  have hd_lo : (1023 / 50000 : ℝ) ≤ dist pG pH := by
    have hsq : (1023 / 50000 : ℝ) ^ 2 ≤ dist pG pH ^ 2 := by
      rw [hdist_sq]; nlinarith
    nlinarith
  have hd_hi : dist pG pH ≤ (41 / 2000 : ℝ) := by
    have hsq : dist pG pH ^ 2 ≤ (41 / 2000 : ℝ) ^ 2 := by
      rw [hdist_sq]; nlinarith
    nlinarith
  have h0 : guardD04Pre pH pG 0 = pH 0 + dist pG pH * (751379 / 1000000 : ℝ) := by
    simp [guardD04Pre]
  have h1 : guardD04Pre pH pG 1 = pH 1 + dist pG pH * (-(321784 / 1000000 : ℝ)) := by
    simp [guardD04Pre]
  constructor
  · rw [h0]; constructor <;> nlinarith [hHx.1, hHx.2]
  · rw [h1]; constructor <;> nlinarith [hHy.1, hHy.2]

/-! ## 6. 真实条带有理证书（首条带 16 段 `T:3` vs 缩放副本 10 段 `D04`）与端到端定理 -/

/-- **首条带 `t0` 完整 16 段保护盒证书**（覆盖 `[-739086/1000000, -283907/1000000] ⊇ [-X, G]`）：
    底层 16 段复用 `UpperRailAudit.realStripSegs16`，附加 Arb 验证的上轨位置盒 `[pxLo, pxHi] × [pyLo, pyHi]`。 -/
def realFirstStripGuardSegs16 : List UpperRailGuardSeg :=
  [ ⟨⟨-369543/500000, -682189/1000000, 1667/2000, 877/1000, -1621/5000, 8293/10000, 983/1000, 134/125⟩, 4977/5000, 10099/10000, 499/10000, 58/625⟩,
    ⟨⟨-682189/1000000, -156323/250000, 1583/2000, 4169/5000, -457/1250, 4071/5000, 911/1000, 247/250⟩, 2523/2500, 10197/10000, 177/10000, 253/5000⟩,
    ⟨⟨-156323/250000, -113679/200000, 7507/10000, 3959/5000, -3903/10000, 319/400, 847/1000, 229/250⟩, 1019/1000, 1027/1000, -3/400, 23/1250⟩,
    ⟨⟨-113679/200000, -511497/1000000, 7109/10000, 751/1000, -1011/2500, 779/1000, 197/250, 213/250⟩, 10263/10000, 1291/1250, -69/2500, -17/2500⟩,
    ⟨⟨-511497/1000000, -2273/5000, 6721/10000, 889/1250, -823/2000, 1897/2500, 147/200, 397/500⟩, 10321/10000, 83/80, -219/5000, -269/10000⟩,
    ⟨⟨-2273/5000, -426151/1000000, 6531/10000, 1681/2500, -2619/5000, 7481/10000, 709/1000, 37/50⟩, 648/625, 2079/2000, -507/10000, -431/10000⟩,
    ⟨⟨-426151/1000000, -198851/500000, 3171/5000, 3267/5000, -1303/2500, 737/1000, 171/250, 143/200⟩, 2597/2500, 10413/10000, -569/10000, -1/20⟩,
    ⟨⟨-198851/500000, -184627/500000, 1539/2500, 1269/2000, -5183/10000, 1451/2000, 661/1000, 69/100⟩, 5203/5000, 1043/1000, -1/16, -281/5000⟩,
    ⟨⟨-184627/500000, -35503/100000, 379/625, 6159/10000, -5777/10000, 1799/2500, 649/1000, 333/500⟩, 10423/10000, 5219/5000, -651/10000, -309/5000⟩,
    ⟨⟨-35503/100000, -68161/200000, 1493/2500, 6067/10000, -5751/10000, 446/625, 319/500, 327/500⟩, 10431/10000, 5223/5000, -27/400, -161/2500⟩,
    ⟨⟨-68161/200000, -326581/1000000, 5881/10000, 239/400, -2863/5000, 283/400, 313/500, 643/1000⟩, 10439/10000, 10453/10000, -699/10000, -167/2500⟩,
    ⟨⟨-326581/1000000, -78089/250000, 579/1000, 1471/2500, -57/100, 7013/10000, 123/200, 79/125⟩, 5223/5000, 523/500, -721/10000, -173/2500⟩,
    ⟨⟨-78089/250000, -76311/250000, 1149/2000, 5793/10000, -6007/10000, 6981/10000, 609/1000, 31/50⟩, 10453/10000, 10463/10000, -183/2500, -357/5000⟩,
    ⟨⟨-76311/250000, -74533/250000, 57/100, 1437/2500, -749/1250, 139/200, 151/250, 123/200⟩, 1307/1250, 10467/10000, -371/5000, -29/400⟩,
    ⟨⟨-74533/250000, -14551/50000, 1131/2000, 5703/10000, -5977/10000, 3459/5000, 599/1000, 609/1000⟩, 523/500, 1047/1000, -47/625, -147/2000⟩,
    ⟨⟨-14551/50000, -283907/1000000, 561/1000, 2829/5000, -2981/5000, 1377/2000, 593/1000, 151/250⟩, 10463/10000, 10473/10000, -381/5000, -149/2000⟩ ]

/-- **缩放副本 `t1` 及全部 `t_{m+1}` 完整 10 段保护盒证书**（覆盖 `[-398988/1000000, -283907/1000000] ⊇ [H, G]`）。 -/
def realCopyStripGuardSegs10 : List UpperRailGuardSeg :=
  [ ⟨⟨-99747/250000, -198851/500000, 3171/5000, 3267/5000, -1303/2500, 737/1000, 171/250, 143/200⟩, 10407/10000, 2603/2500, -71/1250, -7/125⟩,
    ⟨⟨-198851/500000, -184627/500000, 1539/2500, 1269/2000, -5183/10000, 1451/2000, 661/1000, 69/100⟩, 10407/10000, 10429/10000, -39/625, -563/10000⟩,
    ⟨⟨-184627/500000, -35503/100000, 379/625, 6159/10000, -5777/10000, 1799/2500, 649/1000, 333/500⟩, 1303/1250, 10437/10000, -13/200, -619/10000⟩,
    ⟨⟨-35503/100000, -68161/200000, 1493/2500, 6067/10000, -5751/10000, 446/625, 319/500, 327/500⟩, 652/625, 2089/2000, -337/5000, -129/2000⟩,
    ⟨⟨-68161/200000, -326581/1000000, 5881/10000, 239/400, -2863/5000, 283/400, 313/500, 643/1000⟩, 261/250, 2613/2500, -349/5000, -669/10000⟩,
    ⟨⟨-326581/1000000, -78089/250000, 579/1000, 1471/2500, -57/100, 7013/10000, 123/200, 79/125⟩, 10447/10000, 10459/10000, -9/125, -693/10000⟩,
    ⟨⟨-78089/250000, -76311/250000, 1149/2000, 5793/10000, -6007/10000, 6981/10000, 609/1000, 31/50⟩, 5227/5000, 5231/5000, -731/10000, -143/2000⟩,
    ⟨⟨-76311/250000, -74533/250000, 57/100, 1437/2500, -749/1250, 139/200, 151/250, 123/200⟩, 10457/10000, 5233/5000, -741/10000, -363/5000⟩,
    ⟨⟨-74533/250000, -14551/50000, 1131/2000, 5703/10000, -5977/10000, 3459/5000, 599/1000, 609/1000⟩, 10461/10000, 10469/10000, -751/10000, -46/625⟩,
    ⟨⟨-14551/50000, -283907/1000000, 561/1000, 2829/5000, -2981/5000, 1377/2000, 593/1000, 151/250⟩, 654/625, 1309/1250, -761/10000, -373/5000⟩ ]

theorem realFirstStripGuardSegs16_chain :
    SegChain (realFirstStripGuardSegs16.map UpperRailGuardSeg.base)
      (-739086 / 1000000) (-283907 / 1000000) := by
  simp only [realFirstStripGuardSegs16, List.map, SegChain]
  norm_num

theorem realFirstStripGuardSegs16_xpHi_nonpos :
    ∀ gseg ∈ realFirstStripGuardSegs16, gseg.base.xpHi ≤ 0 := by
  intro gseg hmem
  simp only [realFirstStripGuardSegs16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem realFirstStripGuardSegs16_valid :
    ∀ gseg ∈ realFirstStripGuardSegs16,
      gseg.Valid (219 / 1000) (390 / 1000)
        (113157 / 100000) (2829 / 2500) (-629 / 100000) (-627 / 100000) := by
  intro gseg hmem
  simp only [realFirstStripGuardSegs16, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold UpperRailGuardSeg.Valid UpperRailSeg.Valid cosLoPoly cosHiPoly sinLoPoly sinHiPoly; norm_num)

theorem realCopyStripGuardSegs10_chain :
    SegChain (realCopyStripGuardSegs10.map UpperRailGuardSeg.base)
      (-398988 / 1000000) (-283907 / 1000000) := by
  simp only [realCopyStripGuardSegs10, List.map, SegChain]
  norm_num

theorem realCopyStripGuardSegs10_xpHi_nonpos :
    ∀ gseg ∈ realCopyStripGuardSegs10, gseg.base.xpHi ≤ 0 := by
  intro gseg hmem
  simp only [realCopyStripGuardSegs10, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

theorem realCopyStripGuardSegs10_valid :
    ∀ gseg ∈ realCopyStripGuardSegs10,
      gseg.Valid (219 / 1000) (390 / 1000)
        (26407 / 25000) (105633 / 100000) (-393 / 6250) (-1257 / 20000) := by
  intro gseg hmem
  simp only [realCopyStripGuardSegs10, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (unfold UpperRailGuardSeg.Valid UpperRailSeg.Valid cosLoPoly cosHiPoly sinLoPoly sinHiPoly; norm_num)

/-- **首条带 `t0` 端到端上轨排除定理（真实保护点 `T:3` 逐段证出 `hguard`，不假设 `hguard`/`hcurv`/`hcos`/`hL`）**：
    仅输入：
    1. 区间范围 `[-0.739086, -0.283907] ⊇ [S.lo, S.hi]`；
    2. 16 段上的 `x' ≤ xpHi` 与离散段端点 `(x, r, rail 1)` 包络（含右端点 `T = S.rail 1 S.hi` 的点盒）；
    3. 构型成员性：闭上轨、开下轨与真实保护点 `guardT3 (S.rail 1 S.hi) ∈ K`。
    结论：对闭区间 `[S.lo, S.hi]` 上任意至少含一内点的相异参数对 `(g_p, g_q)`，均严格排除 `Support`。 -/
theorem StripData.strip_stop_first_upper_rail_of_T3
    {S : StripData} {K : Set P} {g_p g_q s : ℝ} {v : P}
    (hlo : (-739086 / 1000000 : ℝ) ≤ S.lo) (hhi : S.hi ≤ -283907 / 1000000)
    (hT_box : S.rail 1 S.hi 0 ∈ Icc (52347 / 50000 : ℝ) (20939 / 20000) ∧
      S.rail 1 S.hi 1 ∈ Icc (-1517 / 20000 : ℝ) (-237 / 3125))
    (hxp_seg : ∀ gseg ∈ realFirstStripGuardSegs16, ∀ g ∈ Icc S.lo S.hi,
      g ∈ Icc gseg.base.a gseg.base.b → S.x' g ≤ gseg.base.xpHi)
    (hend : ∀ gseg ∈ realFirstStripGuardSegs16,
      let ga := max S.lo gseg.base.a
      let gb := min S.hi gseg.base.b
      ga ≤ gb →
        gseg.base.xLo ≤ S.x gb ∧ S.x ga ≤ gseg.base.xHi ∧
        gseg.base.rLo ≤ S.r gb ∧
        gseg.pxLo ≤ S.rail 1 ga 0 ∧ S.rail 1 gb 0 ≤ gseg.pxHi ∧
        gseg.pyLo ≤ S.rail 1 gb 1 ∧ S.rail 1 ga 1 ≤ gseg.pyHi)
    (hrail : ∀ g ∈ Icc S.lo S.hi, S.rail 1 g ∈ K)
    (hmates : ∀ g ∈ Ioo S.lo S.hi, S.rail (-1) g ∈ K)
    (hT3_mem : guardT3 (S.rail 1 S.hi) ∈ K)
    (hp : g_p ∈ Icc S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hint : g_p ∈ Ioo S.lo S.hi ∨ g_q ∈ Ioo S.lo S.hi)
    (hsupp : Support K (S.rail 1 g_p) (S.rail 1 g_q) s v) : False := by
  have hcov := S.coveredByGuardSegs_of_endpoint_bounds
    realFirstStripGuardSegs16_chain hlo hhi (by norm_num) (by norm_num)
    (fun gseg hm => (realFirstStripGuardSegs16_valid gseg hm).1)
    realFirstStripGuardSegs16_xpHi_nonpos hxp_seg hend
  have hb := guardT3_box_of_T_box hT_box.1 hT_box.2
  exact S.strip_stop_upper_rail_any_interior_of_guardSegs hp hq hne hint hrail hmates
    hT3_mem hb realFirstStripGuardSegs16_valid hcov (by norm_num) hsupp

/-- **缩放副本 `t1` 及全部更高副本 `t_{m+1}`（`m : ℕ`）端到端上轨排除定理（真实保护点 `D(m)4` 逐段证出 `hguard`）**：
    对任意含水平反射的相似变换 `g_sim`（`g_sim.a = 1, g_sim.b = -1`，如 `S_glue`）及任意副本序号 `m : ℕ`，
    仅需原条带 `S` 在 `[H, G] ⊆ [-0.398988, -0.283907]` 上的 10 段离散端点包络、`x' ≤ xpHi`、
    以及物理副本上轨/下轨与真实保护点 `g_sim.f^[m] (guardD04 (g_sim.f (S.rail 1 H)) (g_sim.f (S.rail 1 G))) ∈ K`
    （即 `m = 0` 时 `D04 ∈ K`，一般 `m` 时 `D(m)4 ∈ K`），
    直接排除第 `m + 1` 个缩放副本上轨中任意至少含一内点的相异点对支撑！ -/
theorem StripData.strip_stop_copy_upper_rail_of_D04
    {S : StripData} {K : Set P} (g_sim : Similar) (ha : g_sim.a = 1) (hb_flip : g_sim.b = -1)
    (m : ℕ) {H G g_p g_q s : ℝ} {v : P}
    (hSlo : S.lo ≤ H) (hShi : G ≤ S.hi)
    (hH_lo : (-398988 / 1000000 : ℝ) ≤ H) (hG_hi : G ≤ -283907 / 1000000)
    (hH_box : S.rail 1 H 0 ∈ Icc (104091 / 100000 : ℝ) (26023 / 25000) ∧
      S.rail 1 H 1 ∈ Icc (-1407 / 25000 : ℝ) (-5627 / 100000))
    (hG_box : S.rail 1 G 0 ∈ Icc (52347 / 50000 : ℝ) (20939 / 20000) ∧
      S.rail 1 G 1 ∈ Icc (-1517 / 20000 : ℝ) (-237 / 3125))
    (hxp_seg : ∀ gseg ∈ realCopyStripGuardSegs10, ∀ g ∈ Icc H G,
      g ∈ Icc gseg.base.a gseg.base.b → S.x' g ≤ gseg.base.xpHi)
    (hend : ∀ gseg ∈ realCopyStripGuardSegs10,
      let ga := max H gseg.base.a
      let gb := min G gseg.base.b
      ga ≤ gb →
        gseg.base.xLo ≤ S.x gb ∧ S.x ga ≤ gseg.base.xHi ∧
        gseg.base.rLo ≤ S.r gb ∧
        gseg.pxLo ≤ S.rail 1 ga 0 ∧ S.rail 1 gb 0 ≤ gseg.pxHi ∧
        gseg.pyLo ≤ S.rail 1 gb 1 ∧ S.rail 1 ga 1 ≤ gseg.pyHi)
    (hrail_img : ∀ g ∈ Icc H G, g_sim.f^[m + 1] (S.rail 1 g) ∈ K)
    (hmate_img : ∀ g ∈ Ioo H G, g_sim.f^[m + 1] (S.rail (-1) g) ∈ K)
    (hD04_mem : g_sim.f^[m] (guardD04 (g_sim.f (S.rail 1 H)) (g_sim.f (S.rail 1 G))) ∈ K)
    (hp : g_p ∈ Icc H G) (hq : g_q ∈ Icc H G) (hne : g_p ≠ g_q)
    (hint : g_p ∈ Ioo H G ∨ g_q ∈ Ioo H G)
    (hsupp : Support K (g_sim.f^[m + 1] (S.rail 1 g_p)) (g_sim.f^[m + 1] (S.rail 1 g_q)) s v) :
    False := by
  let S_sub := S.restrict H G hSlo hShi
  have hcov : S_sub.CoveredByGuardSegs realCopyStripGuardSegs10 :=
    S_sub.coveredByGuardSegs_of_endpoint_bounds
      realCopyStripGuardSegs10_chain hH_lo hG_hi (by norm_num) (by norm_num)
      (fun gseg hm => (realCopyStripGuardSegs10_valid gseg hm).1)
      realCopyStripGuardSegs10_xpHi_nonpos hxp_seg hend
  have hb := guardD04Pre_box_of_endpoint_boxes hH_box.1 hH_box.2 hG_box.1 hG_box.2
  have hb_img : g_sim.f^[m + 1] (guardD04Pre (S.rail 1 H) (S.rail 1 G)) ∈ K := by
    rw [guardD04_iter_eq_map_pre g_sim ha hb_flip]
    exact hD04_mem
  exact S_sub.strip_copy_stop_upper_rail_of_guardSegs g_sim m
    hp hq hne hint hrail_img hmate_img hb_img hb
    realCopyStripGuardSegs10_valid hcov (by norm_num) hsupp

/-- **总联合定理（合并 G 门拼接与弧长原函数 + H 分段证书 + E 闭端点 + 本轮 `T:3`/`D(m)4` 保护点证明）**：
    在同一 `StripData`（满足 `S.lo < -X`、`G < S.hi`，对应 `chart.py` 略宽验证积分管）上，
    1. 由 G 的 `full_first_copy_glue_and_gate_chain_of_arcLen` 自动构造弧长标签 `u, v` 与唯一粘合相似变换 `S_glue`；
    2. 对**首条带 `t0`（`[-X, G]`）**，由 `T:3 ∈ K` 逐段证出 `hguard` 并排除任意含内点对的上轨支撑；
    3. 对**全部缩放副本 `t_{m+1}`（`m : ℕ`，`[H, G]` 在 `S_glue^[m+1]` 下的像）**，
       由 `S_glue.f^[m] (guardD04 W P) ∈ K`（即 `D(m)4 ∈ K`）逐段证出 `hguard` 并排除任意含内点对的上轨支撑。 -/
theorem StripData.full_glue_chain_and_upper_rail_stop
    {S : StripData} {K : Set P} {X G D α H : ℝ}
    (hlo : S.lo < -X) (hhi : G < S.hi)
    (hcosX : Real.cos X = X) (hX : 0 ≤ X)
    (hXH : -X ≤ H) (hHG : H ≤ G)
    (hH : H = -G - D + α)
    (hswitch : α + Real.sin α = D - Real.sin D)
    (hsinD : 0 < Real.sin D) (hsinα : 0 < Real.sin α)
    (hr0 : S.r (-X) = X / S.x (-X))
    (hO0 : S.O (-X) = (Real.cos (Real.pi / 2 - X) - S.r (-X) * S.c (-X)) • eVec (-X))
    -- 最小数值输入：端点包含、端点框与 16/10 段离散端点包络
    (hX_lo : (-739086 / 1000000 : ℝ) ≤ -X)
    (hH_lo : (-398988 / 1000000 : ℝ) ≤ H)
    (hG_hi : G ≤ -283907 / 1000000)
    (hH_box : S.rail 1 H 0 ∈ Icc (104091 / 100000 : ℝ) (26023 / 25000) ∧
      S.rail 1 H 1 ∈ Icc (-1407 / 25000 : ℝ) (-5627 / 100000))
    (hG_box : S.rail 1 G 0 ∈ Icc (52347 / 50000 : ℝ) (20939 / 20000) ∧
      S.rail 1 G 1 ∈ Icc (-1517 / 20000 : ℝ) (-237 / 3125))
    (hxp_first : ∀ gseg ∈ realFirstStripGuardSegs16, ∀ g ∈ Icc (-X) G,
      g ∈ Icc gseg.base.a gseg.base.b → S.x' g ≤ gseg.base.xpHi)
    (hend_first : ∀ gseg ∈ realFirstStripGuardSegs16,
      let ga := max (-X) gseg.base.a
      let gb := min G gseg.base.b
      ga ≤ gb →
        gseg.base.xLo ≤ S.x gb ∧ S.x ga ≤ gseg.base.xHi ∧
        gseg.base.rLo ≤ S.r gb ∧
        gseg.pxLo ≤ S.rail 1 ga 0 ∧ S.rail 1 gb 0 ≤ gseg.pxHi ∧
        gseg.pyLo ≤ S.rail 1 gb 1 ∧ S.rail 1 ga 1 ≤ gseg.pyHi)
    (hxp_copy : ∀ gseg ∈ realCopyStripGuardSegs10, ∀ g ∈ Icc H G,
      g ∈ Icc gseg.base.a gseg.base.b → S.x' g ≤ gseg.base.xpHi)
    (hend_copy : ∀ gseg ∈ realCopyStripGuardSegs10,
      let ga := max H gseg.base.a
      let gb := min G gseg.base.b
      ga ≤ gb →
        gseg.base.xLo ≤ S.x gb ∧ S.x ga ≤ gseg.base.xHi ∧
        gseg.base.rLo ≤ S.r gb ∧
        gseg.pxLo ≤ S.rail 1 ga 0 ∧ S.rail 1 gb 0 ≤ gseg.pxHi ∧
        gseg.pyLo ≤ S.rail 1 gb 1 ∧ S.rail 1 ga 1 ≤ gseg.pyHi) :
    let T := S.rail 1 G
    let r_star := switchRadius (S.r G) (S.x G) D
    let O_star := switchCenter T r_star G D
    let W := switchExit O_star r_star H α
    let k := glueScale r_star α (S.r H) (S.x H)
    ∃ (hk : 0 < k),
      let S_glue := glueSimilar T (S.rail (-1) H) k hk
      let P_pt := S_glue.f T
      -- (A) 首次粘合精确对齐
      (S_glue.f (S.rail (-1) H) = T ∧ S_glue.f (S.rail 1 H) = W) ∧
      -- (B) 首条带 t0 上轨排除（含闭端点，单侧内点即够，使用真实保护点 T:3）
      ((∀ g ∈ Icc (-X) G, S.rail 1 g ∈ K) →
       (∀ g ∈ Ioo (-X) G, S.rail (-1) g ∈ K) →
       guardT3 T ∈ K →
       ∀ {g_p g_q s : ℝ} {v : P},
         g_p ∈ Icc (-X) G → g_q ∈ Icc (-X) G → g_p ≠ g_q →
         (g_p ∈ Ioo (-X) G ∨ g_q ∈ Ioo (-X) G) →
         Support K (S.rail 1 g_p) (S.rail 1 g_q) s v → False) ∧
      -- (C) 全部缩放副本 t_{m+1} (m : ℕ) 上轨排除（含闭端点，使用真实保护点 D(m)4）
      (∀ m : ℕ,
       (∀ g ∈ Icc H G, S_glue.f^[m + 1] (S.rail 1 g) ∈ K) →
       (∀ g ∈ Ioo H G, S_glue.f^[m + 1] (S.rail (-1) g) ∈ K) →
       S_glue.f^[m] (guardD04 W P_pt) ∈ K →
       ∀ {g_p g_q s : ℝ} {v : P},
         g_p ∈ Icc H G → g_q ∈ Icc H G → g_p ≠ g_q →
         (g_p ∈ Ioo H G ∨ g_q ∈ Ioo H G) →
         Support K (S_glue.f^[m + 1] (S.rail 1 g_p)) (S_glue.f^[m + 1] (S.rail 1 g_q)) s v →
         False) := by
  obtain ⟨hk, _, _, _, hglue, _⟩ :=
    S.full_first_copy_glue_and_gate_chain_of_arcLen
      hlo hhi hcosX hX hXH hHG hH hswitch hsinD hsinα hr0 hO0
  refine ⟨hk, ⟨hglue.1, hglue.2.1⟩, ?_, ?_⟩
  · intro hrail hmates hT3 g_p g_q s v hp hq hne hint hsupp
    let S0 := S.restrict (-X) G hlo.le hhi.le
    exact S0.strip_stop_first_upper_rail_of_T3 hX_lo hG_hi hG_box hxp_first hend_first
      hrail hmates hT3 hp hq hne hint hsupp
  · intro m hrail_img hmate_img hD04 g_p g_q s v hp hq hne hint hsupp
    have hD04' : (glueSimilar (S.rail 1 G) (S.rail (-1) H) _ hk).f^[m]
        (guardD04 ((glueSimilar (S.rail 1 G) (S.rail (-1) H) _ hk).f (S.rail 1 H))
                  ((glueSimilar (S.rail 1 G) (S.rail (-1) H) _ hk).f (S.rail 1 G))) ∈ K := by
      simpa [hglue.2.1] using hD04
    exact S.strip_stop_copy_upper_rail_of_D04
      (glueSimilar (S.rail 1 G) (S.rail (-1) H) _ hk) rfl rfl m
      (hlo.le.trans hXH) hhi.le hH_lo hG_hi hH_box hG_box hxp_copy hend_copy
      hrail_img hmate_img hD04' hp hq hne hint hsupp

/-! ## 7. 形式化反例：缺少 `hguard` 时即使满足曲率 `< 2`、`cos > 0.8`、`NormalAt` 与下侧对偶点仍存在合法支撑 -/

/-- **反例（`hguard` 不可或缺）**：
    取半径为 `1`（曲率恒为 `1 < 2`）的单位圆弧 `A_up = {(sin t, 1 - cos t) | t ∈ [-0.1, 0.1]}`
    及下方对偶弧 `A_lo = {(sin t, -1) | t ∈ [-0.1, 0.1]}`，内点 `p = (0, 0)`、`q = (sin 0.05, 1 - cos 0.05)`。
    即使：
    1. 弧曲率恒为 `1 < 2` 且全段法向夹角余弦 `cos t > 0.8`；
    2. `NormalAt (A_up ∪ A_lo) p (0, 1)` 成立；
    3. 下侧对偶点 `a = (0, -1) ∈ A_lo` 满足下侧负内积 `⟪n, a - p⟫ = -1 < 0`；
    因缺少上侧保护点（`hguard`），以 `(0, 1)` 为圆心、半径为 `1` 的外切圆仍构成合法支撑 `Support (A_up ∪ A_lo) p q`！ -/
theorem counterexample_upper_rail_needs_hguard :
    let A_up : Set P := { z : P | ∃ t ∈ Icc (-0.1 : ℝ) 0.1, z = linVec2 (Real.sin t) (1 - Real.cos t) }
    let A_lo : Set P := { z : P | ∃ t ∈ Icc (-0.1 : ℝ) 0.1, z = linVec2 (Real.sin t) (-1) }
    let K : Set P := A_up ∪ A_lo
    let p : P := linVec2 0 0
    let q : P := linVec2 (Real.sin 0.05) (1 - Real.cos 0.05)
    let n : P := linVec2 0 1
    p ≠ q ∧
    (∀ t ∈ Icc (-0.1 : ℝ) 0.1, 0.8 < Real.cos t) ∧
    NormalAt K p n ∧
    ∃ s v, Support K p q s v := by
  dsimp only
  let A_up : Set P := { z : P | ∃ t ∈ Icc (-0.1 : ℝ) 0.1, z = linVec2 (Real.sin t) (1 - Real.cos t) }
  let A_lo : Set P := { z : P | ∃ t ∈ Icc (-0.1 : ℝ) 0.1, z = linVec2 (Real.sin t) (-1) }
  let K : Set P := A_up ∪ A_lo
  let p : P := linVec2 0 0
  let q : P := linVec2 (Real.sin 0.05) (1 - Real.cos 0.05)
  let n : P := linVec2 0 1
  have hpq : p ≠ q := by
    intro h
    have h0 : p 0 = q 0 := congrArg (fun z : P => z 0) h
    simp only [p, q, linVec2_zero] at h0
    have hsin_pos : 0 < Real.sin (0.05 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    linarith
  have hcos_gt : ∀ t ∈ Icc (-0.1 : ℝ) 0.1, 0.8 < Real.cos t := by
    intro t ht
    refine cos_gt_point_eight_of_sq_lt ?_
    nlinarith [ht.1, ht.2]
  have hnorm : NormalAt K p n := by
    have hn_ne : n ≠ 0 := by
      intro h
      have h1 : n 1 = 0 := congrArg (fun z : P => z 1) h
      simp [n] at h1
    let f : ℝ → P := fun t => linVec2 (Real.sin t) (1 - Real.cos t)
    have hf0 : f 0 = p := by simp [f, p]
    have hrot : rot90 n = linVec2 (-1) 0 := by
      apply PiLp.ext; intro i; fin_cases i <;> simp [n]
    have hderiv : HasDerivAt f ((-1 : ℝ) • rot90 n) 0 := by
      have hd1 : HasDerivAt (fun t : ℝ => Real.sin t) (Real.cos 0) 0 := Real.hasDerivAt_sin 0
      have hd2 : HasDerivAt (fun t : ℝ => 1 - Real.cos t) (0 - (-Real.sin 0)) 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (Real.hasDerivAt_cos 0)
      have hvec : HasDerivAt (fun t => Real.sin t • e0 + (1 - Real.cos t) • e1)
          ((Real.cos 0) • e0 + (0 - (-Real.sin 0)) • e1) 0 :=
        (hd1.smul_const e0).add (hd2.smul_const e1)
      have heq : (Real.cos 0) • e0 + (0 - (-Real.sin 0)) • e1 = (-1 : ℝ) • rot90 n := by
        rw [hrot]
        apply PiLp.ext; intro i; fin_cases i <;> simp [e0, e1, linVec2]
      rw [heq] at hvec
      exact hvec
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), f t ∈ K := by
      filter_upwards [Icc_mem_nhds (by norm_num : (-0.1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 0.1)] with t ht
      exact Or.inl ⟨t, ht, rfl⟩
    have hna := StripData.normalAt_of_curve hn_ne (by norm_num : (-1 : ℝ) ≠ 0) hderiv hmem
    rwa [hf0] at hna
  refine ⟨hpq, hcos_gt, hnorm, ?_⟩
  -- 构造以 `(0, 1)` 为圆心、半径为 `1` 的支撑圆：`s = 1/2`, `v = (1/2) • n`
  let s : ℝ := 1 / 2
  let v : P := (1 / 2 : ℝ) • n
  have hn_norm : ‖n‖ = 1 := by
    have hsq : ‖n‖ ^ 2 = 1 := by rw [norm2]; simp [n]
    nlinarith [norm_nonneg n]
  have hval_eq : ∀ z : P, val s v z = (1 / 2 : ℝ) * ((z 0) ^ 2 + (z 1 - 1) ^ 2 - 1) := by
    intro z
    unfold val
    rw [norm2, dot2]
    simp only [s, v, n, PiLp.smul_apply, smul_eq_mul, linVec2_zero, linVec2_one]
    ring
  refine ⟨s, v, by norm_num, ?_, ?_, ?_⟩
  · dsimp only [s, v]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), hn_norm]
    norm_num
  · rw [hval_eq p, hval_eq q]
    simp only [p, q, linVec2_zero, linVec2_one]
    have hsc := Real.sin_sq_add_cos_sq (0.05 : ℝ)
    nlinarith
  · intro z hz
    rw [hval_eq p, hval_eq z]
    have hp0 : (p 0) ^ 2 + (p 1 - 1) ^ 2 - 1 = 0 := by simp [p]
    rw [hp0, mul_zero]
    rcases hz with ⟨t, _, rfl⟩ | ⟨t, _, rfl⟩
    · simp only [linVec2_zero, linVec2_one]
      have hsc := Real.sin_sq_add_cos_sq t
      nlinarith
    · simp only [linVec2_zero, linVec2_one]
      have hsq : 0 ≤ (Real.sin t) ^ 2 := sq_nonneg _
      nlinarith

/-! ## 8. 公理审计 -/

#print axioms StripData.restrict
#print axioms StripData.hasDerivAt_rail_upper_zero
#print axioms StripData.hasDerivAt_rail_upper_one
#print axioms StripData.rail_upper_x_strictMonoOn
#print axioms StripData.rail_upper_y_strictAntiOn
#print axioms StripData.x_antitoneOn_of_x'_nonpos
#print axioms cos_mem_Icc_of_angle_Icc
#print axioms sin_mem_Icc_of_angle_Icc
#print axioms sq_le_max_sq_of_mem_Icc
#print axioms guard_iff_disk
#print axioms guard_of_box
#print axioms StripData.coveredBySegs_of_guardSegs
#print axioms StripData.coveredByGuardSegs_of_endpoint_bounds
#print axioms StripData.upperRailGuardSeg_point
#print axioms StripData.guard_of_guardSegs
#print axioms StripData.guard_of_perSeg_guardSegs
#print axioms StripData.strip_arcData_upper_of_segs_no_L
#print axioms StripData.strip_stop_upper_rail_of_guardSegs
#print axioms StripData.strip_stop_upper_rail_of_guardSegs_via_arcLen
#print axioms StripData.strip_stop_upper_rail_any_interior_of_guardSegs
#print axioms StripData.strip_stop_upper_rail_any_interior_of_perSeg_guardSegs
#print axioms StripData.strip_stop_upper_rail_of_normalAt_guardSegs
#print axioms Similar.comp_f
#print axioms Similar.iter_f
#print axioms Similar.f_inv
#print axioms Similar.inv_f
#print axioms Similar.guard_iff
#print axioms StripData.strip_copy_stop_upper_rail_of_guardSegs
#print axioms guardD04_eq_map_pre
#print axioms guardD04_iter_eq_map_pre
#print axioms guardT3_box_of_T_box
#print axioms guardD04Pre_box_of_endpoint_boxes
#print axioms realFirstStripGuardSegs16_chain
#print axioms realFirstStripGuardSegs16_xpHi_nonpos
#print axioms realFirstStripGuardSegs16_valid
#print axioms realCopyStripGuardSegs10_chain
#print axioms realCopyStripGuardSegs10_xpHi_nonpos
#print axioms realCopyStripGuardSegs10_valid
#print axioms StripData.strip_stop_first_upper_rail_of_T3
#print axioms StripData.strip_stop_copy_upper_rail_of_D04
#print axioms StripData.full_glue_chain_and_upper_rail_stop
#print axioms counterexample_upper_rail_needs_hguard

end
end DT
