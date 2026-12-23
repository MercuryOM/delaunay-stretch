import Lean13E_ActualKh
import Lean13KAssembly

open Filter Topology Metric Set
open scoped RealInnerProductSpace Classical

namespace DT
namespace Lean14C
noncomputable section

open DT.Lean13E
open DT.Lean13K

/-!
# Lean14C：实际核心站点 `Z` 列 `Axial` 显式归约与 `hCore_wing` 无限射线有限化

本模块严格位于独立命名空间 `DT.Lean14C`，仅只读导入预编译 `.olean`
（`Lean13E_ActualKh` 与 `Lean13KAssembly`），零 `sorry`、零 `admit`、
零自定义公理、零 `native_decide`、零 `unsafe`。

聚焦 C 组任务（不重复 Mesh 存在性与镜像）：
1. 对照 `Delaunay.tex` §6、`paste/lower/skeleton.py`、`paste/lower/fans.py` 与
   `Lean13E_ActualKh.lean`，将 `Z` 列（基点 `-i = (0, -1)`、方向 `-π/2`、
   初始距离 `0.18`、比值 `ρ = 1.18 = 59/50`）的全部 `Axial` 精确归约到显式坐标公式
   `(0, DT.Zheight n) = (0, -1 - 0.18 * (50/59)^n)` 与极限点 `(0, -1)`。
2. 定义与 `Lean13KAssembly` 中 `hCore_wing` 精确一致的开半平面交 `WingCore`
   及其闭包 `WingCoreClosure`，利用凸性把任意无限保护射线 `guardRaySet q θ w ρ`
   上的 `hCore_wing` 无损归约到有限首点 `q_0`（或 `q_N` + 有限前缀）与极限基点 `q`。
3. 证明极限基点闭条件 `WingCoreClosure q` 的必要性（否则无穷尾部必离开 `WingCore`）。
4. 在 Lean 内核中无条件消除中央右半弧与 `Z` 列的 `hCore_wing` 与 `Axial` 义务，
   并直接对接 `Lean13K.axial_guards_of_core` 与 `Lean13K.wings_of_core_and_E1`。
-/

/-! ## 第一部分：`Z` 列显式坐标公式与全部 `Axial` 双向归约 -/

/-- `Delaunay.tex` §6 与 `fans.py` 中 `Z` 列的初始距离 `0.18`。 -/
def zInitDist : ℝ := 0.18

/-- `Delaunay.tex` §6 与 `skeleton.py` 中全部保护列共用的几何比值 `ρ = 1.18 = 59/50`。 -/
def rayRatio : ℝ := 1.18

/-- `Z` 列的方向角 `-L = -π/2`。 -/
def zDir : ℝ := -(Real.pi / 2)

/-- `Z` 列第 `n` 号保护站点：`centralZ + 0.18 * 1.18^{-n} * e(-π/2)`。 -/
def actualZPt (n : ℕ) : P :=
  guardRayPt centralZ zDir zInitDist rayRatio n

/-- 实际 `Z` 列闭射线：`{centralZ} ∪ {actualZPt n | n ∈ ℕ}`。 -/
def actualZRay : Set P :=
  guardRaySet centralZ zDir zInitDist rayRatio

theorem zInitDist_pos : 0 < zInitDist := by norm_num [zInitDist]
theorem one_lt_rayRatio : 1 < rayRatio := by norm_num [rayRatio]

theorem rayRatio_inv_eq : rayRatio⁻¹ = (50 / 59 : ℝ) := by
  norm_num [rayRatio]

theorem centralZ_coords : centralZ 0 = 0 ∧ centralZ 1 = -1 := by
  constructor <;> simp [centralZ]

/-- **显式坐标公式**：`actualZPt n` 精确等于 `(0, DT.Zheight n)`。 -/
theorem actualZPt_coords (n : ℕ) :
    actualZPt n 0 = 0 ∧ actualZPt n 1 = Zheight n := by
  unfold actualZPt guardRayPt zInitDist zDir Zheight
  have hcos : Real.cos (-(Real.pi / 2)) = 0 := by
    rw [Real.cos_neg, Real.cos_pi_div_two]
  have hsin : Real.sin (-(Real.pi / 2)) = -1 := by
    rw [Real.sin_neg, Real.sin_pi_div_two]
  have hpow : (rayRatio ^ n)⁻¹ = (50 / 59 : ℝ) ^ n := by
    rw [← inv_pow, rayRatio_inv_eq]
  constructor
  · simp [centralZ, unitVec, hcos]
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, unitVec_one, hsin, hpow]
    change (-1 : ℝ) + 0.18 * (50 / 59 : ℝ) ^ n * (-1) = -1 - 0.18 * (50 / 59 : ℝ) ^ n
    ring

theorem actualZPt_eq_vec2 (n : ℕ) : actualZPt n = vec2 0 (Zheight n) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact (actualZPt_coords n).1
  · exact (actualZPt_coords n).2

/-- 整条 `actualZRay` 等于极限点与全部显式坐标点 `(0, Zheight n)` 的并。 -/
theorem actualZRay_eq_insert_range :
    actualZRay = insert centralZ (Set.range (fun n : ℕ => vec2 0 (Zheight n))) := by
  ext z
  simp only [actualZRay, guardRaySet, mem_union, mem_singleton_iff, mem_insert_iff, mem_range]
  constructor
  · rintro (rfl | ⟨n, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨n, (actualZPt_eq_vec2 n).symm⟩
  · rintro (rfl | ⟨n, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨n, actualZPt_eq_vec2 n⟩

theorem actualZRay_x_zero {z : P} (hz : z ∈ actualZRay) : z 0 = 0 := by
  rcases hz with rfl | ⟨n, rfl⟩
  · exact centralZ_coords.1
  · exact (actualZPt_coords n).1

theorem actualZRay_x_nonneg {z : P} (hz : z ∈ actualZRay) : 0 ≤ z 0 :=
  (actualZRay_x_zero hz).ge

/-- **`Z` 列全部 `Axial` 的精确充要刻画**。 -/
theorem actualZRay_axial_iff (y : ℝ) :
    Axial actualZRay y ↔ y = -1 ∨ ∃ n : ℕ, y = Zheight n := by
  constructor
  · rintro ⟨z, hz, _, hy⟩
    rcases hz with rfl | ⟨n, rfl⟩
    · exact Or.inl (by rw [← hy, centralZ_coords.2])
    · exact Or.inr ⟨n, by rw [← hy]; exact (actualZPt_coords n).2⟩
  · rintro (rfl | ⟨n, rfl⟩)
    · exact ⟨centralZ, Or.inl rfl, centralZ_coords.1, centralZ_coords.2⟩
    · exact ⟨actualZPt n, Or.inr ⟨n, rfl⟩, (actualZPt_coords n).1, (actualZPt_coords n).2⟩

theorem actualZRay_guards (n : ℕ) : Axial actualZRay (Zheight n) :=
  (actualZRay_axial_iff (Zheight n)).mpr (Or.inr ⟨n, rfl⟩)

theorem actualZRay_base : Axial actualZRay (-1) :=
  (actualZRay_axial_iff (-1)).mpr (Or.inl rfl)

/-- 由 `actualZRay ⊆ Core` 无条件导出 `hguards_core`。 -/
theorem hguards_core_of_ZRay_subset {Core : Set P} (hZ : actualZRay ⊆ Core) :
    ∀ n : ℕ, Axial Core (Zheight n) := fun n => by
  obtain ⟨z, hz, hx, hy⟩ := actualZRay_guards n
  exact ⟨z, hZ hz, hx, hy⟩

/-- 更弱版本：仅需全部 `actualZPt n ∈ Core` 即可导出 `hguards_core`。 -/
theorem hguards_core_of_ZPts_mem {Core : Set P} (hZ : ∀ n : ℕ, actualZPt n ∈ Core) :
    ∀ n : ℕ, Axial Core (Zheight n) := fun n =>
  ⟨actualZPt n, hZ n, (actualZPt_coords n).1, (actualZPt_coords n).2⟩

/-- 由 `actualZRay ⊆ Core` 亦可导出 `Axial Core (-1)`。 -/
theorem hbase_core_of_ZRay_subset {Core : Set P} (hZ : actualZRay ⊆ Core) :
    Axial Core (-1) := by
  obtain ⟨z, hz, hx, hy⟩ := actualZRay_base
  exact ⟨z, hZ hz, hx, hy⟩

/-- 对接 `Lean13K.axial_guards_of_core`：直接提升至全构型 `D.K`。 -/
theorem hguards_K_of_ZRay_subset (D : RealConfigJointData) (hZ : actualZRay ⊆ D.Core) :
    ∀ n : ℕ, Axial D.K (Zheight n) :=
  axial_guards_of_core D (hguards_core_of_ZRay_subset hZ)

/-- `actualZRay` 紧且零斜率标签恒为 `0`（复用 `Lean13E_ActualKh.axial_Z_ray_props`）。 -/
theorem actualZRay_compact_and_zero_label :
    IsCompact actualZRay ∧
    (∀ z ∈ actualZRay, z 0 = 0) ∧
    (∀ z ∈ actualZRay,
      guardRayLabel centralZ 0 zDir zInitDist rayRatio (fun _ => 0) z = 0) ∧
    ContinuousOn (guardRayLabel centralZ 0 zDir zInitDist rayRatio (fun _ => 0)) actualZRay :=
  axial_Z_ray_props zInitDist_pos one_lt_rayRatio

/-! ## 第二部分：`WingCore` 凸性与无限保护射线归约到有限首点 + 极限 -/

/-- 与 `Lean13KAssembly.lean` 中 `hCore_wing` 逐字对齐的三开半平面交谓词。 -/
def WingCore (p : P) : Prop :=
  -1.18 < p 1 ∧ p 1 < 1 ∧ -1 - p 1 < p 0

/-- `WingCore` 的闭半平面交版本（允许极限基点落在边界上）。 -/
def WingCoreClosure (p : P) : Prop :=
  -1.18 ≤ p 1 ∧ p 1 ≤ 1 ∧ -1 - p 1 ≤ p 0

theorem wingCore_to_closure {p : P} (hp : WingCore p) : WingCoreClosure p :=
  ⟨hp.1.le, hp.2.1.le, hp.2.2.le⟩

theorem isClosed_wingCoreClosure : IsClosed {p : P | WingCoreClosure p} := by
  have hc0 : Continuous (fun p : P => p 0) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 0)
  have hc1 : Continuous (fun p : P => p 1) :=
    (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 2 => ℝ) 1)
  have h1 : IsClosed {p : P | (-1.18 : ℝ) ≤ p 1} := isClosed_le continuous_const hc1
  have h2 : IsClosed {p : P | p 1 ≤ (1 : ℝ)} := isClosed_le hc1 continuous_const
  have h3 : IsClosed {p : P | (-1 : ℝ) - p 1 ≤ p 0} := isClosed_le (continuous_const.sub hc1) hc0
  exact h1.inter (h2.inter h3)

/-- 半开半闭严格凸组合：极限点只需在闭包 `WingCoreClosure`，首点严格在 `WingCore`。 -/
theorem wingCore_convex_combo {a b : P} {t : ℝ}
    (ha : WingCoreClosure a) (hb : WingCore b) (ht0 : 0 < t) (ht1 : t ≤ 1) :
    WingCore ((1 - t) • a + t • b) := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hc0 : ((1 - t) • a + t • b) 0 = (1 - t) * a 0 + t * b 0 := by simp
  have hc1 : ((1 - t) • a + t • b) 1 = (1 - t) * a 1 + t * b 1 := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [hc1]; nlinarith [ha.1, hb.1]
  · rw [hc1]; nlinarith [ha.2.1, hb.2.1]
  · rw [hc0, hc1]; nlinarith [ha.2.2, hb.2.2]

/-- 任意保护射线第 `n` 号点是基点 `q` 与第 `N` 号点（`N ≤ n`）的精确凸组合。 -/
theorem guardRayPt_eq_convex_combo_from (q : P) (θ w ρ : ℝ) {N n : ℕ}
    (hN : N ≤ n) :
    guardRayPt q θ w ρ n =
      (1 - (ρ ^ (n - N))⁻¹) • q + (ρ ^ (n - N))⁻¹ • guardRayPt q θ w ρ N := by
  apply PiLp.ext
  intro i
  have hpow : (ρ ^ n)⁻¹ = (ρ ^ (n - N))⁻¹ * (ρ ^ N)⁻¹ := by
    rw [← mul_inv, ← pow_add, Nat.sub_add_cancel hN]
  change q i + w * (ρ ^ n)⁻¹ * unitVec θ i =
    (1 - (ρ ^ (n - N))⁻¹) * q i + (ρ ^ (n - N))⁻¹ * (q i + w * (ρ ^ N)⁻¹ * unitVec θ i)
  rw [hpow]
  ring

theorem guardRayPt_eq_convex_combo (q : P) (θ w ρ : ℝ) {n : ℕ} :
    guardRayPt q θ w ρ n =
      (1 - (ρ ^ n)⁻¹) • q + (ρ ^ n)⁻¹ • guardRayPt q θ w ρ 0 := by
  simpa using guardRayPt_eq_convex_combo_from q θ w ρ (N := 0) (n := n) (Nat.zero_le n)

/-- **核心归约 1（首点 + 闭极限 → 全部无穷射线点）**。 -/
theorem wingCore_guardRayPt_of_head_and_limit {q : P} {θ w ρ : ℝ}
    (hρ : 1 < ρ) (hlim : WingCoreClosure q) (hhead : WingCore (guardRayPt q θ w ρ 0)) :
    ∀ n : ℕ, WingCore (guardRayPt q θ w ρ n) := fun n => by
  have hρ0 : 0 < ρ := by linarith
  have ht0 : 0 < (ρ ^ n)⁻¹ := inv_pos.mpr (pow_pos hρ0 n)
  have ht1 : (ρ ^ n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hρ.le)
  rw [guardRayPt_eq_convex_combo q θ w ρ]
  exact wingCore_convex_combo hlim hhead ht0 ht1

/-- **核心归约 2（整条闭保护射线 `guardRaySet`）**：
    仅需极限基点 `q` 落在闭包 `WingCoreClosure`（非虚轴时严格在内）且首点 `q_0` 严格在内。 -/
theorem wingCore_guardRaySet_of_head_and_limit {q : P} {θ w ρ : ℝ}
    (hρ : 1 < ρ)
    (hlim : WingCoreClosure q)
    (hlim_off : q 0 ≠ 0 → WingCore q)
    (hhead : WingCore (guardRayPt q θ w ρ 0)) :
    ∀ p ∈ guardRaySet q θ w ρ, p 0 ≠ 0 → WingCore p := by
  intro p hp hp0
  rcases hp with rfl | ⟨n, rfl⟩
  · exact hlim_off hp0
  · exact wingCore_guardRayPt_of_head_and_limit hρ hlim hhead n

/-- **核心归约 3（带有限前缀 `n < N` 的尾部归约版）**。 -/
theorem wingCore_guardRaySet_of_tail_head_and_limit {q : P} {θ w ρ : ℝ} {N : ℕ}
    (hρ : 1 < ρ)
    (hlim : WingCoreClosure q)
    (hlim_off : q 0 ≠ 0 → WingCore q)
    (hhead : WingCore (guardRayPt q θ w ρ N))
    (hfin : ∀ n < N, guardRayPt q θ w ρ n 0 ≠ 0 → WingCore (guardRayPt q θ w ρ n)) :
    ∀ p ∈ guardRaySet q θ w ρ, p 0 ≠ 0 → WingCore p := by
  have hρ0 : 0 < ρ := by linarith
  intro p hp hp0
  rcases hp with rfl | ⟨n, rfl⟩
  · exact hlim_off hp0
  · by_cases hlt : n < N
    · exact hfin n hlt hp0
    · have hle : N ≤ n := Nat.le_of_not_lt hlt
      have ht0 : 0 < (ρ ^ (n - N))⁻¹ := inv_pos.mpr (pow_pos hρ0 (n - N))
      have ht1 : (ρ ^ (n - N))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hρ.le)
      rw [guardRayPt_eq_convex_combo_from q θ w ρ hle]
      exact wingCore_convex_combo hlim hhead ht0 ht1

/-- 显式坐标判据版本（便于直接代入 `q 0, q 1, w * cos θ, w * sin θ` 数值盒）。 -/
theorem wingCore_guardRaySet_of_coords {q : P} {θ w ρ : ℝ}
    (hρ : 1 < ρ)
    (hq_lo : -1.18 ≤ q 1) (hq_hi : q 1 ≤ 1) (hq_diag : -1 - q 1 ≤ q 0)
    (hq_off : q 0 ≠ 0 → -1.18 < q 1 ∧ q 1 < 1 ∧ -1 - q 1 < q 0)
    (h0_lo : -1.18 < q 1 + w * Real.sin θ)
    (h0_hi : q 1 + w * Real.sin θ < 1)
    (h0_diag : -1 - (q 1 + w * Real.sin θ) < q 0 + w * Real.cos θ) :
    ∀ p ∈ guardRaySet q θ w ρ, p 0 ≠ 0 → WingCore p := by
  apply wingCore_guardRaySet_of_head_and_limit hρ ⟨hq_lo, hq_hi, hq_diag⟩ hq_off
  refine ⟨?_, ?_, ?_⟩
  · simpa [guardRayPt, unitVec] using h0_lo
  · simpa [guardRayPt, unitVec] using h0_hi
  · simpa [guardRayPt, unitVec] using h0_diag

/-- **必要性定理（说明 `WingCoreClosure q` 不可省略）**：
    若极限基点 `q` 不满足 `WingCoreClosure q`，则任意 `w > 0`、`ρ > 1` 的保护射线
    必然在足够大的编号 `n` 处严格离开 `WingCore`。 -/
theorem wingCore_limit_closure_necessary {q : P} {θ w ρ : ℝ}
    (hw : 0 < w) (hρ : 1 < ρ) (hbad : ¬ WingCoreClosure q) :
    ∃ N : ℕ, ∀ n ≥ N, ¬ WingCore (guardRayPt q θ w ρ n) := by
  have htend := guardRayPt_tendsto q θ hw hρ
  have hopen : IsOpen {p : P | WingCoreClosure p}ᶜ := isClosed_wingCoreClosure.isOpen_compl
  have hmem : {p : P | WingCoreClosure p}ᶜ ∈ 𝓝 q := hopen.mem_nhds hbad
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually hmem)
  exact ⟨N, fun n hn hwcore => hN n hn (wingCore_to_closure hwcore)⟩

/-! ## 第三部分：实际 `Core` 片段直接验证与 `Lean13K` 总装对接 -/

/-- `Z` 列位于虚轴 `p 0 = 0`，因此对 `hCore_wing` 空真成立。 -/
theorem actualZRay_vacuously_wingCore :
    ∀ p ∈ actualZRay, p 0 ≠ 0 → WingCore p := fun _ hp hp0 =>
  (hp0 (actualZRay_x_zero hp)).elim

/-- **中央右半弧无条件满足 `WingCore`**（纯三角函数证明，零数值参数）。 -/
theorem centralArc_wingCore {X : ℝ} (hX0 : 0 < X) (hXpi : 2 * X < Real.pi) :
    ∀ p ∈ centralArcPt X '' Icc 0 1, p 0 ≠ 0 → WingCore p := by
  rintro _ ⟨u, hu, rfl⟩ hp0
  have h0 : centralArcPt X u 0 = Real.sin (2 * X * u) := by
    simp [centralArcPt, unitVec, Real.cos_pi_div_two_sub]
  have h1 : centralArcPt X u 1 = Real.cos (2 * X * u) := by
    simp [centralArcPt, unitVec, Real.sin_pi_div_two_sub]
  have hθ_ge : 0 ≤ 2 * X * u := by nlinarith [hu.1]
  have hθ_lt : 2 * X * u < Real.pi := by nlinarith [hu.2]
  have hθ_pos : 0 < 2 * X * u := by
    apply lt_of_le_of_ne hθ_ge
    intro heq
    apply hp0
    rw [h0, ← heq, Real.sin_zero]
  have hsin_pos : 0 < Real.sin (2 * X * u) := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hcos_lt : Real.cos (2 * X * u) < 1 := by
    have h := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_ge, hθ_lt.le⟩ hθ_pos
    simpa [Real.cos_zero] using h
  have hcos_gt : -1 < Real.cos (2 * X * u) := by
    have h := Real.strictAntiOn_cos ⟨hθ_ge, hθ_lt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hθ_lt
    simpa [Real.cos_pi] using h
  exact ⟨by linarith [h1], by linarith [h1], by linarith [h0, h1]⟩

/-- 中央右半弧顶轴点满足 `Axial ... 1`。 -/
theorem centralArc_top_axial (X : ℝ) :
    Axial (centralArcPt X '' Icc 0 1) 1 := by
  refine ⟨centralArcPt X 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_, ?_⟩
  · rw [centralArcPt_zero]; simp [vec2]
  · rw [centralArcPt_zero]; simp [vec2]

/-- 有限额外点集（如 `D00..D05`）上的 `WingCore` 精确等价于有限逐点检查。 -/
theorem wingCore_finset_iff (F : Finset P) :
    (∀ p ∈ (F : Set P), p 0 ≠ 0 → WingCore p) ↔ ∀ p ∈ F, p 0 ≠ 0 → WingCore p :=
  ⟨fun h p hp => h p hp, fun h p hp => h p hp⟩

/-- 单条保护射线几何参数（覆盖 `C, B, T, U, W0, P0, R0` 及其相似像）。 -/
structure GuardRaySpec where
  base : P
  dir : ℝ
  initDist : ℝ
  ratio : ℝ
  hratio : 1 < ratio

namespace GuardRaySpec

def pt (R : GuardRaySpec) (n : ℕ) : P :=
  guardRayPt R.base R.dir R.initDist R.ratio n

def carrier (R : GuardRaySpec) : Set P :=
  guardRaySet R.base R.dir R.initDist R.ratio

/-- 每条保护射线的 `WingCore` 归约为有限首点 `pt 0` + 极限基点 `base`。 -/
theorem wingCore_of_head_and_limit (R : GuardRaySpec)
    (hlim : WingCoreClosure R.base)
    (hlim_off : R.base 0 ≠ 0 → WingCore R.base)
    (hhead : WingCore (R.pt 0)) :
    ∀ p ∈ R.carrier, p 0 ≠ 0 → WingCore p :=
  wingCore_guardRaySet_of_head_and_limit R.hratio hlim hlim_off hhead

end GuardRaySpec

/-- 任意有限族保护射线（如 `{C, B, T, U, W0, P0, R0}`）的 `WingCore` 全部归约至有限首点与极限基点。 -/
theorem guardRayFamily_wingCore {ι : Type*} (S : Finset ι) (R : ι → GuardRaySpec)
    (h : ∀ i ∈ S,
      WingCoreClosure (R i).base ∧
      ((R i).base 0 ≠ 0 → WingCore (R i).base) ∧
      WingCore ((R i).pt 0)) :
    ∀ p ∈ ⋃ i ∈ S, (R i).carrier, p 0 ≠ 0 → WingCore p := by
  intro p hp hp0
  obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.mp hp
  obtain ⟨hlim, hlim_off, hhead⟩ := h i hi
  exact (R i).wingCore_of_head_and_limit hlim hlim_off hhead p hpi hp0

/-- **核心 `Center` 前提总装归约定理**：
    对包含中央右半弧、实际 `Z` 列、有限族保护射线（每条无限）、有限额外点集与剩余连续片段 `rem` 的 `Core`：
    - `hguards_core : ∀ n, Axial Core (Zheight n)` **完全无条件导出**；
    - `Axial Core (-1)` 与 `Axial Core 1` **完全无条件导出**；
    - `hCore_wing` 消除中央右半弧与 `Z` 列，并将全部无限射线归约为有限首点 + 极限基点，
      仅余有限点 `extra` 与剩余片段 `rem`。 -/
theorem core_center_hypotheses_reduced {ι : Type*}
    {X : ℝ} (hX0 : 0 < X) (hXpi : 2 * X < Real.pi)
    (rays : Finset ι) (R : ι → GuardRaySpec) (extra : Finset P) (rem : Set P)
    (hRays : ∀ i ∈ rays,
      WingCoreClosure (R i).base ∧
      ((R i).base 0 ≠ 0 → WingCore (R i).base) ∧
      WingCore ((R i).pt 0))
    (hExtra : ∀ p ∈ extra, p 0 ≠ 0 → WingCore p)
    (hRem : ∀ p ∈ rem, p 0 ≠ 0 → WingCore p) :
    let Core : Set P :=
      (centralArcPt X '' Icc 0 1) ∪ actualZRay ∪
      (⋃ i ∈ rays, (R i).carrier) ∪ (extra : Set P) ∪ rem
    (∀ n : ℕ, Axial Core (Zheight n)) ∧
    Axial Core (-1) ∧
    Axial Core 1 ∧
    (∀ p ∈ Core, p 0 ≠ 0 → -1.18 < p 1 ∧ p 1 < 1 ∧ -1 - p 1 < p 0) := by
  intro Core
  have hZsub : actualZRay ⊆ Core := fun z hz =>
    Or.inl (Or.inl (Or.inl (Or.inr hz)))
  have hCsub : centralArcPt X '' Icc 0 1 ⊆ Core := fun z hz =>
    Or.inl (Or.inl (Or.inl (Or.inl hz)))
  refine ⟨hguards_core_of_ZRay_subset hZsub, hbase_core_of_ZRay_subset hZsub, ?_, ?_⟩
  · obtain ⟨z, hz, hx, hy⟩ := centralArc_top_axial X
    exact ⟨z, hCsub hz, hx, hy⟩
  · intro p hp hp0
    rcases hp with (((hC | hZ) | hR) | hE) | hrem
    · exact centralArc_wingCore hX0 hXpi p hC hp0
    · exact actualZRay_vacuously_wingCore p hZ hp0
    · exact guardRayFamily_wingCore rays R hRays p hR hp0
    · exact hExtra p hE hp0
    · exact hRem p hrem hp0

/-- **端到端对接 `Lean13KAssembly.lean`**：
    直接交付 `Lean13K.axial_guards_of_core` 与 `Lean13K.wings_of_core_and_E1`
    所需的全构型 `D.K` 上全部 `Zheight` 守卫与全部 `Wing` 结论。 -/
theorem guards_and_wings_for_Lean13K {ι : Type*} (D : RealConfigJointData)
    (rays : Finset ι) (R : ι → GuardRaySpec) (extra : Finset P) (rem : Set P)
    (hCore_eq : D.Core =
      (centralArcPt D.X '' Icc 0 1) ∪ actualZRay ∪
      (⋃ i ∈ rays, (R i).carrier) ∪ (extra : Set P) ∪ rem)
    (hE1_lo : -0.42 ≤ D.E 1) (hE1_hi : D.E 1 ≤ 0.25)
    (hRays : ∀ i ∈ rays,
      WingCoreClosure (R i).base ∧
      ((R i).base 0 ≠ 0 → WingCore (R i).base) ∧
      WingCore ((R i).pt 0))
    (hExtra : ∀ p ∈ extra, p 0 ≠ 0 → WingCore p)
    (hRem : ∀ p ∈ rem, p 0 ≠ 0 → WingCore p) :
    (∀ n : ℕ, Axial D.K (Zheight n)) ∧
    (∀ p ∈ D.K, p 0 ≠ 0 → Wing p) := by
  have hred := core_center_hypotheses_reduced D.hX_pos D.hX_width rays R extra rem
    hRays hExtra hRem
  have hguards : ∀ n : ℕ, Axial D.Core (Zheight n) := by
    rw [hCore_eq]; exact hred.1
  have hwing : ∀ p ∈ D.Core, p 0 ≠ 0 → -1.18 < p 1 ∧ p 1 < 1 ∧ -1 - p 1 < p 0 := by
    rw [hCore_eq]; exact hred.2.2.2
  exact ⟨axial_guards_of_core D hguards, wings_of_core_and_E1 D hE1_lo hE1_hi hwing⟩

/-! ## 公理审计 (`#print axioms`) -/

#print axioms actualZPt_coords
#print axioms actualZPt_eq_vec2
#print axioms actualZRay_eq_insert_range
#print axioms actualZRay_x_zero
#print axioms actualZRay_axial_iff
#print axioms actualZRay_guards
#print axioms actualZRay_base
#print axioms hguards_core_of_ZRay_subset
#print axioms hguards_core_of_ZPts_mem
#print axioms hbase_core_of_ZRay_subset
#print axioms hguards_K_of_ZRay_subset
#print axioms actualZRay_compact_and_zero_label
#print axioms isClosed_wingCoreClosure
#print axioms wingCore_convex_combo
#print axioms guardRayPt_eq_convex_combo_from
#print axioms guardRayPt_eq_convex_combo
#print axioms wingCore_guardRayPt_of_head_and_limit
#print axioms wingCore_guardRaySet_of_head_and_limit
#print axioms wingCore_guardRaySet_of_tail_head_and_limit
#print axioms wingCore_guardRaySet_of_coords
#print axioms wingCore_limit_closure_necessary
#print axioms actualZRay_vacuously_wingCore
#print axioms centralArc_wingCore
#print axioms centralArc_top_axial
#print axioms wingCore_finset_iff
#print axioms GuardRaySpec.wingCore_of_head_and_limit
#print axioms guardRayFamily_wingCore
#print axioms core_center_hypotheses_reduced
#print axioms guards_and_wings_for_Lean13K

end
end Lean14C
end DT
