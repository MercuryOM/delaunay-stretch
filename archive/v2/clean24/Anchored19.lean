import Mathlib.Analysis.Real.Pi.Bounds
import StripODE
import BarrierCert
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Anchored19: `chart.py` `root(table)` 严格内核验证与 `#49` 上游 ODE 紧包围

独立命名空间：`DT.Anchored19`

本文件针对 `outputs/Lean17/Lean17I.md` §2 定位的 `#49` 首个缺失函数界与
`outputs/Delaunay-v1/paste/lower/chart.py` L28–50 的 `root(table)` 根包围，
**完全在 Lean 4 内核中**（零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理、
零外部 ODE 数值假设）完成：

1. **高精度整数区间 (`Iv`, `S = 10²⁰`) 与 10 阶 Taylor 模型 (`TM`) 引擎**：
   - `fdiv`/`cdiv` 精确整数舍入（严格对齐 `Int.ediv` 语义），支持 `add`/`sub`/`neg`/`mul`/`sq`/`inv`/`div`/`sqrtWith`。
   - 自包含 20/21 阶交错 Maclaurin 三角上下界（`[-1, 1]` 精度 `< 10⁻¹⁸`）。
   - `TM` 多项式-余项算术及 `cosSinShift`，纯 `by decide` 验证（零公理）。
2. **Dottie 常数 `X` 与中央初值 `x₀` 紧包围**：
   - 对 `U ∈ [159349860184618149760/10²⁰, 159349860184618149764/10²⁰]`（`chart.py` L18–19 精确区间），
     证明 `X ∈ [73908513321516064155/10²⁰, 73908513321516064176/10²⁰]`（宽 `2.1×10⁻¹⁹`），
     `x₀ ∈ [87683692369486871575/10²⁰, 87683692369486891575/10²⁰]`（宽 `2.0×10⁻¹⁶`）。
3. **16 段 Taylor 模型严格 ODE 包围（零外部假设）**：
   - 证明一维标量 ODE 严格上下解比较引理 `ode_bracket_Icc`（无需单调性/Lipschitz 假设）。
   - 用 16 段 `10` 阶上下解多项式在 `[-X, -0.283]` 上以 `by decide` 严格验证
     `pLo' < odeR U g pLo` 与 `odeR U g pHi < pHi'`（分母处处严格负）。
   - 端到端实例化 `BarrierCert.global_central_stripData_wide`，无条件产出真实 `StripData`，
     并把 `S.x` 的误差从 `BarrierCert` 的 `> 0.3` 收紧 10 个数量级至 **`≤ 5.4×10⁻¹²`**。
4. **精确导数恒等式与 `root(table)` 存在唯一性与紧包围**：
   - 证明 `dK/dg = D`、`dD/dg = H`（沿 `x' = odeR U g x`）、换向角 `switchA b`（解 `a + sin a = b - sin b`）
     的存在唯一性与一二阶导数公式，以及 `mFn` 的一阶梯度与二阶 Hessian 严格匹配 `arbproof.py` L115–129。
   - 在 `chart.py` 完整局部盒 `B_{2×10⁻⁵} = [GG ± 2×10⁻⁵] × [BB ± 2×10⁻⁵]` 上内核验证
     Hessian 严格正定（`m_gg ∈ [0.1733, 0.1738]`, `m_bb ∈ [0.2356, 0.2367]`, `det ∈ [0.0011, 0.0017] > 0`），
     并满足 `good(Hess, 0.0005)`（对应 `cert.py` L93）。
   - 用 2D Krawczyk / Banach 压缩映射（`L = 1/4`）证明 `∇m = 0` 在 `B_{2×10⁻⁵}` 内存在**唯一**解
     `(g*, b*)`，且满足紧根包围 **`|g* - GG| ≤ 1.2×10⁻⁸ ∧ |b* - BB| ≤ 1.2×10⁻⁸`**。
   - 附带给出 `#49` 上游参数 `switchA b*`, `h*`, `S.x g*`, `S.x h*`, `K(g*), D(g*), K(h*), D(h*)` 的内核包围。
-/

open Set Real Filter Topology Metric

namespace DT
namespace Anchored19

/-! ## 1. 精确整数区间引擎 (`Iv`, `S = 10²⁰`) -/

def S : ℤ := 100000000000000000000
def SR : ℝ := (S : ℝ)
abbrev DEG : Nat := 10

lemma S_pos : (0 : ℤ) < S := by decide
lemma SR_pos : (0 : ℝ) < SR := by unfold SR S; norm_num
lemma SR_ne : SR ≠ 0 := SR_pos.ne'

/-- 向下整除（当 `b > 0` 时与 `Int.ediv` 一致）。 -/
def fdivBy (a b : ℤ) : ℤ := a / b
/-- 向上整除（当 `b > 0` 时）。 -/
def cdivBy (a b : ℤ) : ℤ := -((-a) / b)

def fdiv (a : ℤ) : ℤ := a / S
def cdiv (a : ℤ) : ℤ := -((-a) / S)

theorem fdivBy_le {a b : ℤ} (hb : 0 < b) : ((fdivBy a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  unfold fdivBy
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbr]
  have hz : a / b * b ≤ a := Int.ediv_mul_le a (ne_of_gt hb)
  exact_mod_cast hz

theorem le_cdivBy {a b : ℤ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((cdivBy a b : ℤ) : ℝ) := by
  unfold cdivBy
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbr]
  have hz : (-a) / b * b ≤ -a := Int.ediv_mul_le (-a) (ne_of_gt hb)
  have hz' : a ≤ -((-a) / b) * b := by linarith
  exact_mod_cast hz'

theorem fdiv_le (a : ℤ) : ((fdiv a : ℤ) : ℝ) ≤ (a : ℝ) / SR := fdivBy_le S_pos
theorem le_cdiv (a : ℤ) : (a : ℝ) / SR ≤ ((cdiv a : ℤ) : ℝ) := le_cdivBy S_pos

/-- 尺度 `S = 10²⁰` 的闭整数区间 `[lo / S, hi / S]`。 -/
structure Iv where
  lo : ℤ
  hi : ℤ
deriving Repr, DecidableEq

namespace Iv

def mem (I : Iv) (x : ℝ) : Prop :=
  (I.lo : ℝ) / SR ≤ x ∧ x ≤ (I.hi : ℝ) / SR

def ofIntScaled (c : ℤ) : Iv := ⟨c, c⟩
def add (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi⟩
def sub (I J : Iv) : Iv := ⟨I.lo - J.hi, I.hi - J.lo⟩
def neg (I : Iv) : Iv := ⟨-I.hi, -I.lo⟩

def mul (I J : Iv) : Iv :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  ⟨fdiv (min (min p1 p2) (min p3 p4)), cdiv (max (max p1 p2) (max p3 p4))⟩

def sq (I : Iv) : Iv :=
  if 0 ≤ I.lo then ⟨fdiv (I.lo * I.lo), cdiv (I.hi * I.hi)⟩
  else if I.hi ≤ 0 then ⟨fdiv (I.hi * I.hi), cdiv (I.lo * I.lo)⟩
  else ⟨0, cdiv (max (I.lo * I.lo) (I.hi * I.hi))⟩

def inv (I : Iv) : Iv :=
  if 0 < I.lo then ⟨fdivBy (S * S) I.hi, cdivBy (S * S) I.lo⟩
  else if I.hi < 0 then
    let nx := neg I
    neg ⟨fdivBy (S * S) nx.hi, cdivBy (S * S) nx.lo⟩
  else ⟨0, 0⟩

def div (I J : Iv) : Iv := mul I (inv J)

def divPosNat (I : Iv) (n : ℕ) : Iv :=
  ⟨fdivBy I.lo (n : ℤ), cdivBy I.hi (n : ℤ)⟩

def absMax (I : Iv) : ℤ := max I.lo.natAbs I.hi.natAbs

theorem mem_ofIntScaled (c : ℤ) : (ofIntScaled c).mem ((c : ℝ) / SR) :=
  ⟨le_rfl, le_rfl⟩

theorem mem_mono {I J : Iv} {x : ℝ} (hx : I.mem x) (hlo : J.lo ≤ I.lo) (hhi : I.hi ≤ J.hi) :
    J.mem x := by
  have h1 : (J.lo : ℝ) / SR ≤ (I.lo : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlo) SR_pos.le
  have h2 : (I.hi : ℝ) / SR ≤ (J.hi : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hhi) SR_pos.le
  exact ⟨h1.trans hx.1, hx.2.trans h2⟩

theorem mem_add {I J : Iv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (add I J).mem (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp only [add, Int.cast_add, add_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem mem_sub {I J : Iv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (sub I J).mem (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp only [sub, Int.cast_sub, sub_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem mem_neg {I : Iv} {x : ℝ} (hx : I.mem x) :
    (neg I).mem (-x) := by
  refine ⟨?_, ?_⟩ <;> simp only [neg, Int.cast_neg, neg_div] <;> linarith [hx.1, hx.2]

theorem mem_mul {I J : Iv} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) :
    (mul I J).mem (x * y) := by
  set a := (I.lo : ℝ); set b := (I.hi : ℝ)
  set c := (J.lo : ℝ); set d := (J.hi : ℝ)
  set X := x * SR; set Y := y * SR
  have hX1 : a ≤ X := by have := mul_le_mul_of_nonneg_right hx.1 SR_pos.le; rwa [div_mul_cancel₀ _ SR_ne] at this
  have hX2 : X ≤ b := by have := mul_le_mul_of_nonneg_right hx.2 SR_pos.le; rwa [div_mul_cancel₀ _ SR_ne] at this
  have hY1 : c ≤ Y := by have := mul_le_mul_of_nonneg_right hy.1 SR_pos.le; rwa [div_mul_cancel₀ _ SR_ne] at this
  have hY2 : Y ≤ d := by have := mul_le_mul_of_nonneg_right hy.2 SR_pos.le; rwa [div_mul_cancel₀ _ SR_ne] at this
  have hloR : min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ X * Y := by
    by_cases hY : 0 ≤ Y
    · have h1 : a * Y ≤ X * Y := mul_le_mul_of_nonneg_right hX1 hY
      have h2 : min (a * c) (a * d) ≤ a * Y := by
        by_cases ha : 0 ≤ a
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hY1 ha)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hY2 (le_of_not_ge ha))
      exact (min_le_left _ _).trans (h2.trans h1)
    · have hYn : Y ≤ 0 := le_of_not_ge hY
      have h1 : b * Y ≤ X * Y := mul_le_mul_of_nonpos_right hX2 hYn
      have h2 : min (b * c) (b * d) ≤ b * Y := by
        by_cases hb : 0 ≤ b
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hY1 hb)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hY2 (le_of_not_ge hb))
      exact (min_le_right _ _).trans (h2.trans h1)
  have hhiR : X * Y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
    by_cases hY : 0 ≤ Y
    · have h1 : X * Y ≤ b * Y := mul_le_mul_of_nonneg_right hX2 hY
      have h2 : b * Y ≤ max (b * c) (b * d) := by
        by_cases hb : 0 ≤ b
        · exact (mul_le_mul_of_nonneg_left hY2 hb).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_left hY1 (le_of_not_ge hb)).trans (le_max_left _ _)
      exact (h1.trans h2).trans (le_max_right _ _)
    · have hYn : Y ≤ 0 := le_of_not_ge hY
      have h1 : X * Y ≤ a * Y := mul_le_mul_of_nonpos_right hX1 hYn
      have h2 : a * Y ≤ max (a * c) (a * d) := by
        by_cases ha : 0 ≤ a
        · exact (mul_le_mul_of_nonneg_left hY2 ha).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_left hY1 (le_of_not_ge ha)).trans (le_max_left _ _)
      exact (h1.trans h2).trans (le_max_left _ _)
  have hXY : X * Y = x * y * (SR * SR) := by dsimp [X, Y]; ring
  constructor
  · change ((fdiv (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))) : ℤ) : ℝ) / SR ≤ x * y
    refine (div_le_div_of_nonneg_right (fdiv_le _) SR_pos.le).trans ?_
    rw [div_div]
    rw [div_le_iff₀ (mul_pos SR_pos SR_pos), ← hXY]
    push_cast
    exact hloR
  · change x * y ≤ ((cdiv (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))) : ℤ) : ℝ) / SR
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdiv _) SR_pos.le)
    rw [div_div]
    rw [le_div_iff₀ (mul_pos SR_pos SR_pos), ← hXY]
    push_cast
    exact hhiR

theorem mem_sq {I : Iv} {x : ℝ} (hx : I.mem x) : (sq I).mem (x ^ 2) := by
  have hlo : (I.lo : ℝ) ≤ x * SR := by
    have := mul_le_mul_of_nonneg_right hx.1 SR_pos.le; rwa [div_mul_cancel₀ _ SR_ne] at this
  have hhi : x * SR ≤ (I.hi : ℝ) := by
    have := mul_le_mul_of_nonneg_right hx.2 SR_pos.le; rwa [div_mul_cancel₀ _ SR_ne] at this
  have hsq : x ^ 2 * (SR * SR) = (x * SR) ^ 2 := by ring
  unfold sq
  split_ifs with h1 h2
  · have h1r : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast h1
    constructor
    · refine (div_le_div_of_nonneg_right (fdiv_le _) SR_pos.le).trans ?_
      rw [div_div, div_le_iff₀ (mul_pos SR_pos SR_pos), hsq]
      rw [Int.cast_mul]; nlinarith
    · refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdiv _) SR_pos.le)
      rw [div_div, le_div_iff₀ (mul_pos SR_pos SR_pos), hsq]
      rw [Int.cast_mul]; nlinarith
  · have h2r : (I.hi : ℝ) ≤ 0 := by exact_mod_cast h2
    constructor
    · refine (div_le_div_of_nonneg_right (fdiv_le _) SR_pos.le).trans ?_
      rw [div_div, div_le_iff₀ (mul_pos SR_pos SR_pos), hsq]
      rw [Int.cast_mul]; nlinarith
    · refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdiv _) SR_pos.le)
      rw [div_div, le_div_iff₀ (mul_pos SR_pos SR_pos), hsq]
      rw [Int.cast_mul]; nlinarith
  · constructor
    · simp only [Int.cast_zero, zero_div]; exact sq_nonneg x
    · refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdiv _) SR_pos.le)
      rw [div_div, le_div_iff₀ (mul_pos SR_pos SR_pos), hsq]
      push_cast
      have : (x * SR) ^ 2 ≤ max ((I.lo : ℝ) * (I.lo : ℝ)) ((I.hi : ℝ) * (I.hi : ℝ)) := by
        by_cases hx0 : 0 ≤ x * SR
        · exact (by nlinarith : (x * SR) ^ 2 ≤ (I.hi : ℝ) * (I.hi : ℝ)).trans (le_max_right _ _)
        · exact (by nlinarith : (x * SR) ^ 2 ≤ (I.lo : ℝ) * (I.lo : ℝ)).trans (le_max_left _ _)
      exact this

private theorem mem_inv_pos {I : Iv} {x : ℝ} (hpos : 0 < I.lo) (hx : I.mem x) :
    (⟨fdivBy (S * S) I.hi, cdivBy (S * S) I.lo⟩ : Iv).mem x⁻¹ := by
  have hlo : (I.lo : ℝ) ≤ x * SR := by
    have := mul_le_mul_of_nonneg_right hx.1 SR_pos.le; rwa [div_mul_cancel₀ _ SR_ne] at this
  have hhi : x * SR ≤ (I.hi : ℝ) := by
    have := mul_le_mul_of_nonneg_right hx.2 SR_pos.le; rwa [div_mul_cancel₀ _ SR_ne] at this
  have hlo_pos : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hpos
  have hhi_pos_z : 0 < I.hi := by
    have : (I.lo : ℝ) ≤ (I.hi : ℝ) := hlo.trans hhi
    exact_mod_cast (hlo_pos.trans_le this)
  have hhi_pos : (0 : ℝ) < (I.hi : ℝ) := by exact_mod_cast hhi_pos_z
  have hx_pos : 0 < x := by nlinarith [SR_pos]
  constructor
  · refine (div_le_div_of_nonneg_right (fdivBy_le hhi_pos_z) SR_pos.le).trans ?_
    rw [div_div, div_le_iff₀ (mul_pos hhi_pos SR_pos)]
    have : ((S * S : ℤ) : ℝ) = SR * SR := by push_cast [SR]; ring
    rw [this]
    have hmul := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hx_pos.le)
    rw [show x⁻¹ * (x * SR) = SR by field_simp [hx_pos.ne']] at hmul
    nlinarith [SR_pos]
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdivBy hpos) SR_pos.le)
    rw [div_div, le_div_iff₀ (mul_pos hlo_pos SR_pos)]
    have : ((S * S : ℤ) : ℝ) = SR * SR := by push_cast [SR]; ring
    rw [this]
    have hmul := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hx_pos.le)
    rw [show x⁻¹ * (x * SR) = SR by field_simp [hx_pos.ne']] at hmul
    nlinarith [SR_pos]

theorem mem_inv_of_pos {I : Iv} {x : ℝ} (hpos : 0 < I.lo) (hx : I.mem x) :
    (inv I).mem x⁻¹ := by
  unfold inv; rw [ite_eq_left hpos]; exact mem_inv_pos hpos hx

theorem mem_inv_of_neg {I : Iv} {x : ℝ} (hneg : I.hi < 0) (hx : I.mem x) :
    (inv I).mem x⁻¹ := by
  have h1 : ¬ (0 < I.lo) := by
    have : (I.lo : ℝ) / SR ≤ (I.hi : ℝ) / SR := hx.1.trans hx.2
    have hle : I.lo ≤ I.hi := by
      have h2 := mul_le_mul_of_nonneg_right this SR_pos.le
      rw [div_mul_cancel₀ _ SR_ne, div_mul_cancel₀ _ SR_ne] at h2
      exact_mod_cast h2
    omega
  unfold inv; rw [ite_eq_right h1, ite_eq_left hneg]
  have hpos' : 0 < (neg I).lo := by change 0 < -I.hi; omega
  have h := mem_neg (mem_inv_pos hpos' (mem_neg hx))
  simpa [inv_neg] using h

theorem mem_div_of_pos {I J : Iv} {x y : ℝ} (hpos : 0 < J.lo) (hx : I.mem x) (hy : J.mem y) :
    (div I J).mem (x / y) := by
  rw [div_eq_mul_inv]; exact mem_mul hx (mem_inv_of_pos hpos hy)

theorem mem_divPosNat {I : Iv} {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : I.mem x) :
    (divPosNat I n).mem (x / (n : ℝ)) := by
  have hnz : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  constructor
  · refine (div_le_div_of_nonneg_right (fdivBy_le hnz) SR_pos.le).trans ?_
    rw [div_div, show ((n : ℤ) : ℝ) * SR = SR * (n : ℝ) by push_cast; ring, ← div_div]
    exact div_le_div_of_nonneg_right hx.1 hnr.le
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdivBy hnz) SR_pos.le)
    rw [div_div, show ((n : ℤ) : ℝ) * SR = SR * (n : ℝ) by push_cast; ring, ← div_div]
    exact div_le_div_of_nonneg_right hx.2 hnr.le

theorem mem_sqrtWith {I : Iv} {x : ℝ} (sw : Nat × Nat)
    (hlo_nn : 0 ≤ I.lo)
    (hlo_ok : (sw.1 : ℤ) * (sw.1 : ℤ) ≤ I.lo * S)
    (hhi_ok : I.hi * S ≤ (sw.2 : ℤ) * (sw.2 : ℤ))
    (hx : I.mem x) :
    (⟨sw.1, sw.2⟩ : Iv).mem (Real.sqrt x) := by
  have hx_nn : 0 ≤ x := (div_nonneg (by exact_mod_cast hlo_nn) SR_pos.le).trans hx.1
  have hsqrt_sq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx_nn
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  constructor
  · have h1 : ((sw.1 : ℤ) : ℝ) ^ 2 ≤ (Real.sqrt x * SR) ^ 2 := by
      have ha : ((sw.1 : ℤ) : ℝ) * ((sw.1 : ℤ) : ℝ) ≤ (I.lo : ℝ) * SR := by
        have := (Int.cast_le (R := ℝ)).mpr hlo_ok; simpa [SR] using this
      have hb : (I.lo : ℝ) * SR ≤ x * (SR * SR) := by
        have := mul_le_mul_of_nonneg_right hx.1 (mul_pos SR_pos SR_pos).le
        have heq : (I.lo : ℝ) / SR * (SR * SR) = (I.lo : ℝ) * SR := by field_simp [SR_ne]
        rwa [heq] at this
      nlinarith [hsqrt_sq]
    have hsw1_nn : (0 : ℝ) ≤ ((sw.1 : ℤ) : ℝ) := by positivity
    change ((sw.1 : ℤ) : ℝ) / SR ≤ Real.sqrt x
    rw [div_le_iff₀ SR_pos]
    have hprod_nn : 0 ≤ Real.sqrt x * SR := mul_nonneg hsqrt_nn SR_pos.le
    nlinarith [mul_self_nonneg (Real.sqrt x * SR - ((sw.1 : ℤ) : ℝ))]
  · have h2 : (Real.sqrt x * SR) ^ 2 ≤ ((sw.2 : ℤ) : ℝ) ^ 2 := by
      have ha : (I.hi : ℝ) * SR ≤ ((sw.2 : ℤ) : ℝ) * ((sw.2 : ℤ) : ℝ) := by
        have := (Int.cast_le (R := ℝ)).mpr hhi_ok; simpa [SR] using this
      have hb : x * (SR * SR) ≤ (I.hi : ℝ) * SR := by
        have := mul_le_mul_of_nonneg_right hx.2 (mul_pos SR_pos SR_pos).le
        have heq : (I.hi : ℝ) / SR * (SR * SR) = (I.hi : ℝ) * SR := by field_simp [SR_ne]
        rwa [heq] at this
      nlinarith [hsqrt_sq]
    have hsw2_nn : (0 : ℝ) ≤ ((sw.2 : ℤ) : ℝ) := by positivity
    change Real.sqrt x ≤ ((sw.2 : ℤ) : ℝ) / SR
    rw [le_div_iff₀ SR_pos]; nlinarith [hsqrt_nn, SR_pos]

theorem abs_le_absMax {I : Iv} {x : ℝ} (hx : I.mem x) :
    |x| ≤ ((I.absMax : ℤ) : ℝ) / SR := by
  have h1 : (-(I.absMax : ℤ) : ℤ) ≤ I.lo := by
    unfold absMax; omega
  have h2 : I.hi ≤ (I.absMax : ℤ) := by
    unfold absMax; omega
  have h1r : -(((I.absMax : ℤ) : ℝ) / SR) ≤ x := by
    have := div_le_div_of_nonneg_right (by exact_mod_cast h1 : (-(I.absMax : ℤ) : ℝ) ≤ I.lo) SR_pos.le
    simp only [neg_div] at this
    exact this.trans hx.1
  have h2r : x ≤ ((I.absMax : ℤ) : ℝ) / SR :=
    hx.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast h2) SR_pos.le)
  exact abs_le.mpr ⟨h1r, h2r⟩

/-! ### 1.1 高阶交错 Maclaurin 三角上下界（`[-1, 1]`，误差 `< 10⁻¹⁸`） -/

private theorem nonneg_of_hd_nonneg {f f' : ℝ → ℝ}
    (h0 : f 0 = 0)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hp : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y).deriv]; exact hp y (interior_subset hy))
  have := hmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx
  linarith

/-- 偶次交错部分和：`cosPS n x = ∑_{k=0}^{n} (-1)^k x^{2k} / (2k)!`。 -/
noncomputable def cosPS : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, x => cosPS n x + (-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)

/-- 奇次交错部分和：`sinPS n x = ∑_{k=0}^{n} (-1)^k x^{2k+1} / (2k+1)!`。 -/
noncomputable def sinPS : ℕ → ℝ → ℝ
  | 0, x => x
  | n + 1, x => sinPS n x + (-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ)

private theorem hasDerivAt_cosPS_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (cosPS (n + 1)) (-sinPS n x) x := by
  induction n with
  | zero =>
    change HasDerivAt (fun t => (1 : ℝ) + (-1 : ℝ) ^ 1 * t ^ 2 / ((2 : ℕ).factorial : ℝ)) (-x) x
    have hd := (hasDerivAt_const x (1 : ℝ)).add
      (((hasDerivAt_pow 2 x).const_mul ((-1 : ℝ) ^ 1)).div_const ((2 : ℕ).factorial : ℝ))
    convert hd using 1; norm_num; ring
  | succ n ih =>
    change HasDerivAt (fun t => cosPS (n + 1) t +
      (-1 : ℝ) ^ (n + 2) * t ^ (2 * (n + 2)) / ((2 * (n + 2)).factorial : ℝ)) (-sinPS (n + 1) x) x
    have ht : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ (n + 2) * t ^ (2 * (n + 2)) / ((2 * (n + 2)).factorial : ℝ))
        ((-1 : ℝ) ^ (n + 2) * ((2 * (n + 2) : ℕ) : ℝ) * x ^ (2 * (n + 2) - 1) / ((2 * (n + 2)).factorial : ℝ)) x := by
      have hp := ((hasDerivAt_pow (2 * (n + 2)) x).const_mul ((-1 : ℝ) ^ (n + 2))).div_const ((2 * (n + 2)).factorial : ℝ)
      convert hp using 1; ring
    have hd := ih.add ht
    convert hd using 1
    have hfac : ((2 * (n + 2)).factorial : ℝ) = ((2 * (n + 2) : ℕ) : ℝ) * ((2 * (n + 1) + 1).factorial : ℝ) := by
      have : 2 * (n + 2) = (2 * (n + 1) + 1) + 1 := by omega
      rw [this, Nat.factorial_succ]; push_cast; ring
    have hpow_idx : 2 * (n + 2) - 1 = 2 * (n + 1) + 1 := by omega
    have hsign : (-1 : ℝ) ^ (n + 2) = -((-1 : ℝ) ^ (n + 1)) := by ring
    have hne : ((2 * (n + 2) : ℕ) : ℝ) ≠ 0 := by positivity
    have hsin_eq : sinPS (n + 1) x = sinPS n x + (-1 : ℝ) ^ (n + 1) * x ^ (2 * (n + 1) + 1) / ((2 * (n + 1) + 1).factorial : ℝ) := rfl
    rw [hsin_eq, hfac, hpow_idx, hsign]
    field_simp [hne]; ring

private theorem hasDerivAt_sinPS_succ (n : ℕ) (x : ℝ) :
    HasDerivAt (sinPS (n + 1)) (cosPS (n + 1) x) x := by
  induction n with
  | zero =>
    change HasDerivAt (fun t => t + (-1 : ℝ) ^ 1 * t ^ 3 / ((3 : ℕ).factorial : ℝ))
      ((1 : ℝ) + (-1 : ℝ) ^ 1 * x ^ 2 / ((2 : ℕ).factorial : ℝ)) x
    have hd := (hasDerivAt_id' x).add
      (((hasDerivAt_pow 3 x).const_mul ((-1 : ℝ) ^ 1)).div_const ((3 : ℕ).factorial : ℝ))
    convert hd using 1; norm_num; ring
  | succ n ih =>
    change HasDerivAt (fun t => sinPS (n + 1) t +
      (-1 : ℝ) ^ (n + 2) * t ^ (2 * (n + 2) + 1) / ((2 * (n + 2) + 1).factorial : ℝ)) (cosPS (n + 2) x) x
    have ht : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ (n + 2) * t ^ (2 * (n + 2) + 1) / ((2 * (n + 2) + 1).factorial : ℝ))
        ((-1 : ℝ) ^ (n + 2) * ((2 * (n + 2) + 1 : ℕ) : ℝ) * x ^ (2 * (n + 2)) / ((2 * (n + 2) + 1).factorial : ℝ)) x := by
      have hp := ((hasDerivAt_pow (2 * (n + 2) + 1) x).const_mul ((-1 : ℝ) ^ (n + 2))).div_const ((2 * (n + 2) + 1).factorial : ℝ)
      convert hp using 1; simp; ring
    have hd := ih.add ht
    convert hd using 1
    have hfac : ((2 * (n + 2) + 1).factorial : ℝ) = ((2 * (n + 2) + 1 : ℕ) : ℝ) * ((2 * (n + 2)).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hne : ((2 * (n + 2) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hcos_eq : cosPS (n + 2) x = cosPS (n + 1) x + (-1 : ℝ) ^ (n + 2) * x ^ (2 * (n + 2)) / ((2 * (n + 2)).factorial : ℝ) := rfl
    rw [hcos_eq, hfac]
    field_simp [hne]

private theorem cosPS_zero (n : ℕ) : cosPS n 0 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => unfold cosPS; simp [ih, zero_pow (by omega : 2 * (n + 1) ≠ 0)]

private theorem sinPS_zero (n : ℕ) : sinPS n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => unfold sinPS; simp [ih, zero_pow (by omega : 2 * (n + 1) + 1 ≠ 0)]

private theorem trig_maclaurin_bounds (n : ℕ) :
    (∀ x : ℝ, 0 ≤ x →
      if n % 2 = 0 then Real.cos x ≤ cosPS n x else cosPS n x ≤ Real.cos x) ∧
    (∀ x : ℝ, 0 ≤ x →
      if n % 2 = 0 then Real.sin x ≤ sinPS n x else sinPS n x ≤ Real.sin x) := by
  induction n with
  | zero =>
    constructor
    · intro x _; simp only [Nat.zero_mod, ↓reduceIte, cosPS]; exact Real.cos_le_one x
    · intro x hx
      simp only [Nat.zero_mod, ↓reduceIte, sinPS]
      have h := nonneg_of_hd_nonneg (f := fun t => t - Real.sin t) (f' := fun t => 1 - Real.cos t)
        (by simp) (fun t => (hasDerivAt_id t).sub (Real.hasDerivAt_sin t))
        (fun t _ => by linarith [Real.cos_le_one t]) x hx
      linarith
  | succ n ih =>
    have hcos : ∀ x : ℝ, 0 ≤ x →
        if (n + 1) % 2 = 0 then Real.cos x ≤ cosPS (n + 1) x else cosPS (n + 1) x ≤ Real.cos x := by
      intro x hx
      by_cases hn : n % 2 = 0
      · have hmod : ¬ ((n + 1) % 2 = 0) := by omega
        rw [ite_eq_right hmod]
        have h := nonneg_of_hd_nonneg
          (f := fun t => Real.cos t - cosPS (n + 1) t)
          (f' := fun t => sinPS n t - Real.sin t)
          (by rw [Real.cos_zero, cosPS_zero]; ring)
          (fun t => by convert (Real.hasDerivAt_cos t).sub (hasDerivAt_cosPS_succ n t) using 1; ring)
          (fun t ht => by have hs := ih.2 t ht; rw [ite_eq_left hn] at hs; linarith) x hx
        linarith
      · have hmod : (n + 1) % 2 = 0 := by omega
        rw [ite_eq_left hmod]
        have h := nonneg_of_hd_nonneg
          (f := fun t => cosPS (n + 1) t - Real.cos t)
          (f' := fun t => Real.sin t - sinPS n t)
          (by rw [Real.cos_zero, cosPS_zero]; ring)
          (fun t => by convert (hasDerivAt_cosPS_succ n t).sub (Real.hasDerivAt_cos t) using 1; ring)
          (fun t ht => by have hs := ih.2 t ht; rw [ite_eq_right hn] at hs; linarith) x hx
        linarith
    have hsin : ∀ x : ℝ, 0 ≤ x →
        if (n + 1) % 2 = 0 then Real.sin x ≤ sinPS (n + 1) x else sinPS (n + 1) x ≤ Real.sin x := by
      intro x hx
      by_cases hn : n % 2 = 0
      · have hmod : ¬ ((n + 1) % 2 = 0) := by omega
        rw [ite_eq_right hmod]
        have h := nonneg_of_hd_nonneg
          (f := fun t => Real.sin t - sinPS (n + 1) t)
          (f' := fun t => Real.cos t - cosPS (n + 1) t)
          (by rw [Real.sin_zero, sinPS_zero]; ring)
          (fun t => (Real.hasDerivAt_sin t).sub (hasDerivAt_sinPS_succ n t))
          (fun t ht => by have hc := hcos t ht; rw [ite_eq_right hmod] at hc; linarith) x hx
        linarith
      · have hmod : (n + 1) % 2 = 0 := by omega
        rw [ite_eq_left hmod]
        have h := nonneg_of_hd_nonneg
          (f := fun t => sinPS (n + 1) t - Real.sin t)
          (f' := fun t => cosPS (n + 1) t - Real.cos t)
          (by rw [Real.sin_zero, sinPS_zero]; ring)
          (fun t => (hasDerivAt_sinPS_succ n t).sub (Real.hasDerivAt_sin t))
          (fun t ht => by have hc := hcos t ht; rw [ite_eq_left hmod] at hc; linarith) x hx
        linarith
    exact ⟨hcos, hsin⟩

private theorem cosPS_neg (n : ℕ) (x : ℝ) : cosPS n (-x) = cosPS n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold cosPS; rw [ih]
    have : (-x) ^ (2 * (n + 1)) = x ^ (2 * (n + 1)) := by
      rw [pow_mul, pow_mul]; norm_num
    rw [this]

theorem cosPS9_le_cos (x : ℝ) : cosPS 9 x ≤ Real.cos x := by
  rcases le_total 0 x with hx | hx
  · have h := (trig_maclaurin_bounds 9).1 x hx; norm_num at h; exact h
  · have h := (trig_maclaurin_bounds 9).1 (-x) (by linarith); norm_num at h
    simpa [Real.cos_neg, cosPS_neg] using h

theorem cos_le_cosPS10 (x : ℝ) : Real.cos x ≤ cosPS 10 x := by
  rcases le_total 0 x with hx | hx
  · have h := (trig_maclaurin_bounds 10).1 x hx; norm_num at h; exact h
  · have h := (trig_maclaurin_bounds 10).1 (-x) (by linarith); norm_num at h
    simpa [Real.cos_neg, cosPS_neg] using h

theorem sinPS9_le_sin {x : ℝ} (hx : 0 ≤ x) : sinPS 9 x ≤ Real.sin x := by
  have h := (trig_maclaurin_bounds 9).2 x hx; norm_num at h; exact h

theorem sin_le_sinPS10 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ sinPS 10 x := by
  have h := (trig_maclaurin_bounds 10).2 x hx; norm_num at h; exact h

private def cosMacStep (sqI : Iv) (st : Iv × Iv × Iv) (k : ℕ) : Iv × Iv × Iv :=
  let (p, lo, hi) := st
  let p' := mul p sqI
  let t := divPosNat p' (2 * k).factorial
  let t' := if k % 2 = 1 then neg t else t
  (p', if k ≤ 9 then add lo t' else lo, if k ≤ 10 then add hi t' else hi)

private def sinMacStep (sqI : Iv) (st : Iv × Iv × Iv) (k : ℕ) : Iv × Iv × Iv :=
  let (p, lo, hi) := st
  let p' := mul p sqI
  let t := divPosNat p' (2 * k + 1).factorial
  let t' := if k % 2 = 1 then neg t else t
  (p', if k ≤ 9 then add lo t' else lo, if k ≤ 10 then add hi t' else hi)

/-- 区间版 `cos`（精度 `< 10⁻¹⁸`）：`[cosPS 9, cosPS 10]`。 -/
def cosMac (I : Iv) : Iv :=
  let (_, lo, hi) := (List.range' 1 10).foldl (cosMacStep (sq I))
    (ofIntScaled S, ofIntScaled S, ofIntScaled S)
  ⟨lo.lo, hi.hi⟩

/-- 区间版 `sin`（`x ≥ 0`）：`[sinPS 9, sinPS 10]`。 -/
def sinMacPos (I : Iv) : Iv :=
  let (_, lo, hi) := (List.range' 1 10).foldl (sinMacStep (sq I)) (I, I, I)
  ⟨lo.lo, hi.hi⟩

/-- 区间版 `sin`（`x ≤ 0`）。 -/
def sinMacNeg (I : Iv) : Iv :=
  neg (sinMacPos (neg I))

private theorem neg_one_pow_of_mod {k : ℕ} :
    (-1 : ℝ) ^ k = if k % 2 = 1 then -1 else 1 := by
  by_cases hodd : k % 2 = 1
  · rw [ite_eq_left hodd]
    have h := Nat.div_add_mod k 2; rw [hodd] at h
    rw [← h, pow_add, pow_mul]; norm_num
  · rw [ite_eq_right hodd]
    have hev : k % 2 = 0 := by omega
    have h := Nat.div_add_mod k 2; rw [hev] at h
    rw [← h, pow_add, pow_mul]; norm_num

private theorem cosMacStep_mem {x : ℝ} {sqI : Iv} (hsq : sqI.mem (x ^ 2))
    {m : ℕ} (hm : m < 10) {st : Iv × Iv × Iv}
    (hp : st.1.mem (x ^ (2 * m)))
    (hlo : st.2.1.mem (cosPS (min m 9) x))
    (hhi : st.2.2.mem (cosPS (min m 10) x)) :
    let st' := cosMacStep sqI st (m + 1)
    st'.1.mem (x ^ (2 * (m + 1))) ∧
    st'.2.1.mem (cosPS (min (m + 1) 9) x) ∧
    st'.2.2.mem (cosPS (min (m + 1) 10) x) := by
  have hp' : (mul st.1 sqI).mem (x ^ (2 * (m + 1))) := by
    have := mem_mul hp hsq
    have hexp : x ^ (2 * m) * x ^ 2 = x ^ (2 * (m + 1)) := by rw [← pow_add]; congr 1
    rwa [hexp] at this
  set t := divPosNat (mul st.1 sqI) (2 * (m + 1)).factorial
  have ht : t.mem (x ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ)) :=
    mem_divPosNat (Nat.factorial_pos _) hp'
  set t' := if (m + 1) % 2 = 1 then neg t else t
  have ht' : t'.mem ((-1 : ℝ) ^ (m + 1) * x ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ)) := by
    dsimp only [t']; rw [neg_one_pow_of_mod]
    by_cases hodd : (m + 1) % 2 = 1
    · rw [ite_eq_left hodd, ite_eq_left hodd]; simpa [neg_div] using mem_neg ht
    · rw [ite_eq_right hodd, ite_eq_right hodd]; simpa using ht
  have hlo' : (if m + 1 ≤ 9 then add st.2.1 t' else st.2.1).mem (cosPS (min (m + 1) 9) x) := by
    by_cases hle : m + 1 ≤ 9
    · rw [ite_eq_left hle, show min (m + 1) 9 = m + 1 by omega]
      rw [show min m 9 = m by omega] at hlo
      exact mem_add hlo ht'
    · rw [ite_eq_right hle, show min (m + 1) 9 = 9 by omega]
      rw [show min m 9 = 9 by omega] at hlo; exact hlo
  have hhi' : (if m + 1 ≤ 10 then add st.2.2 t' else st.2.2).mem (cosPS (min (m + 1) 10) x) := by
    have hle : m + 1 ≤ 10 := by omega
    rw [ite_eq_left hle, show min (m + 1) 10 = m + 1 by omega]
    rw [show min m 10 = m by omega] at hhi
    exact mem_add hhi ht'
  exact ⟨hp', hlo', hhi'⟩

private theorem sinMacStep_mem {x : ℝ} {sqI : Iv} (hsq : sqI.mem (x ^ 2))
    {m : ℕ} (hm : m < 10) {st : Iv × Iv × Iv}
    (hp : st.1.mem (x ^ (2 * m + 1)))
    (hlo : st.2.1.mem (sinPS (min m 9) x))
    (hhi : st.2.2.mem (sinPS (min m 10) x)) :
    let st' := sinMacStep sqI st (m + 1)
    st'.1.mem (x ^ (2 * (m + 1) + 1)) ∧
    st'.2.1.mem (sinPS (min (m + 1) 9) x) ∧
    st'.2.2.mem (sinPS (min (m + 1) 10) x) := by
  have hp' : (mul st.1 sqI).mem (x ^ (2 * (m + 1) + 1)) := by
    have := mem_mul hp hsq
    have hexp : x ^ (2 * m + 1) * x ^ 2 = x ^ (2 * (m + 1) + 1) := by rw [← pow_add]; congr 1
    rwa [hexp] at this
  set t := divPosNat (mul st.1 sqI) (2 * (m + 1) + 1).factorial
  have ht : t.mem (x ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ)) :=
    mem_divPosNat (Nat.factorial_pos _) hp'
  set t' := if (m + 1) % 2 = 1 then neg t else t
  have ht' : t'.mem ((-1 : ℝ) ^ (m + 1) * x ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ)) := by
    dsimp only [t']; rw [neg_one_pow_of_mod]
    by_cases hodd : (m + 1) % 2 = 1
    · rw [ite_eq_left hodd, ite_eq_left hodd]; simpa [neg_div] using mem_neg ht
    · rw [ite_eq_right hodd, ite_eq_right hodd]; simpa using ht
  have hlo' : (if m + 1 ≤ 9 then add st.2.1 t' else st.2.1).mem (sinPS (min (m + 1) 9) x) := by
    by_cases hle : m + 1 ≤ 9
    · rw [ite_eq_left hle, show min (m + 1) 9 = m + 1 by omega]
      rw [show min m 9 = m by omega] at hlo
      exact mem_add hlo ht'
    · rw [ite_eq_right hle, show min (m + 1) 9 = 9 by omega]
      rw [show min m 9 = 9 by omega] at hlo; exact hlo
  have hhi' : (if m + 1 ≤ 10 then add st.2.2 t' else st.2.2).mem (sinPS (min (m + 1) 10) x) := by
    have hle : m + 1 ≤ 10 := by omega
    rw [ite_eq_left hle, show min (m + 1) 10 = m + 1 by omega]
    rw [show min m 10 = m by omega] at hhi
    exact mem_add hhi ht'
  exact ⟨hp', hlo', hhi'⟩

theorem mem_cosMac {I : Iv} {x : ℝ} (hx : I.mem x) : (cosMac I).mem (Real.cos x) := by
  have h1 : (ofIntScaled S).mem (1 : ℝ) := by
    have heq : (S : ℝ) / SR = 1 := by change SR / SR = 1; exact div_self SR_ne
    exact ⟨by change (S : ℝ) / SR ≤ 1; linarith, by change 1 ≤ (S : ℝ) / SR; linarith⟩
  have hsq : (sq I).mem (x ^ 2) := mem_sq hx
  have s0 : (ofIntScaled S, ofIntScaled S, ofIntScaled S).1.mem (x ^ (2 * 0)) ∧
      (ofIntScaled S, ofIntScaled S, ofIntScaled S).2.1.mem (cosPS (min 0 9) x) ∧
      (ofIntScaled S, ofIntScaled S, ofIntScaled S).2.2.mem (cosPS (min 0 10) x) :=
    ⟨by simpa using h1, by simpa [cosPS] using h1, by simpa [cosPS] using h1⟩
  have s1 := cosMacStep_mem hsq (by decide : 0 < 10) s0.1 s0.2.1 s0.2.2
  have s2 := cosMacStep_mem hsq (by decide : 1 < 10) s1.1 s1.2.1 s1.2.2
  have s3 := cosMacStep_mem hsq (by decide : 2 < 10) s2.1 s2.2.1 s2.2.2
  have s4 := cosMacStep_mem hsq (by decide : 3 < 10) s3.1 s3.2.1 s3.2.2
  have s5 := cosMacStep_mem hsq (by decide : 4 < 10) s4.1 s4.2.1 s4.2.2
  have s6 := cosMacStep_mem hsq (by decide : 5 < 10) s5.1 s5.2.1 s5.2.2
  have s7 := cosMacStep_mem hsq (by decide : 6 < 10) s6.1 s6.2.1 s6.2.2
  have s8 := cosMacStep_mem hsq (by decide : 7 < 10) s7.1 s7.2.1 s7.2.2
  have s9 := cosMacStep_mem hsq (by decide : 8 < 10) s8.1 s8.2.1 s8.2.2
  have s10 := cosMacStep_mem hsq (by decide : 9 < 10) s9.1 s9.2.1 s9.2.2
  exact ⟨s10.2.1.1.trans (cosPS9_le_cos x), (cos_le_cosPS10 x).trans s10.2.2.2⟩

theorem mem_sinMacPos {I : Iv} {x : ℝ} (hx_nn : 0 ≤ x) (hx : I.mem x) :
    (sinMacPos I).mem (Real.sin x) := by
  have hsq : (sq I).mem (x ^ 2) := mem_sq hx
  have s0 : (I, I, I).1.mem (x ^ (2 * 0 + 1)) ∧
      (I, I, I).2.1.mem (sinPS (min 0 9) x) ∧
      (I, I, I).2.2.mem (sinPS (min 0 10) x) :=
    ⟨by simpa using hx, by simpa [sinPS] using hx, by simpa [sinPS] using hx⟩
  have s1 := sinMacStep_mem hsq (by decide : 0 < 10) s0.1 s0.2.1 s0.2.2
  have s2 := sinMacStep_mem hsq (by decide : 1 < 10) s1.1 s1.2.1 s1.2.2
  have s3 := sinMacStep_mem hsq (by decide : 2 < 10) s2.1 s2.2.1 s2.2.2
  have s4 := sinMacStep_mem hsq (by decide : 3 < 10) s3.1 s3.2.1 s3.2.2
  have s5 := sinMacStep_mem hsq (by decide : 4 < 10) s4.1 s4.2.1 s4.2.2
  have s6 := sinMacStep_mem hsq (by decide : 5 < 10) s5.1 s5.2.1 s5.2.2
  have s7 := sinMacStep_mem hsq (by decide : 6 < 10) s6.1 s6.2.1 s6.2.2
  have s8 := sinMacStep_mem hsq (by decide : 7 < 10) s7.1 s7.2.1 s7.2.2
  have s9 := sinMacStep_mem hsq (by decide : 8 < 10) s8.1 s8.2.1 s8.2.2
  have s10 := sinMacStep_mem hsq (by decide : 9 < 10) s9.1 s9.2.1 s9.2.2
  exact ⟨s10.2.1.1.trans (sinPS9_le_sin hx_nn), (sin_le_sinPS10 hx_nn).trans s10.2.2.2⟩

theorem mem_sinMacNeg {I : Iv} {x : ℝ} (hx_np : x ≤ 0) (hx : I.mem x) :
    (sinMacNeg I).mem (Real.sin x) := by
  have h := mem_neg (mem_sinMacPos (by linarith : 0 ≤ -x) (mem_neg hx))
  rw [Real.sin_neg, neg_neg] at h
  exact h

end Iv

/-! ## 2. 精确整数多项式求值与 10 阶 Taylor 模型引擎 (`TM`) -/

/-- Horner 实数求值：`evalZ cs u = ∑_{k} (cs[k] / S) * u^k`。 -/
noncomputable def evalZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, u => (c : ℝ) / SR + u * evalZ cs u

/-- 形式导数系数：`derivZ cs` 表示 `d/du evalZ cs u`。 -/
def derivZ (cs : List ℤ) : List ℤ :=
  match cs with
  | [] => []
  | _ :: rest => (rest.zipIdx 1).map (fun (c, k) => (k : ℤ) * c)

theorem evalZ_append (a b : List ℤ) (u : ℝ) :
    evalZ (a ++ b) u = evalZ a u + u ^ a.length * evalZ b u := by
  induction a with
  | nil => simp [evalZ]
  | cons c cs ih =>
    simp only [List.cons_append, evalZ, List.length_cons, pow_succ', ih]
    ring

theorem evalZ_eq_sum (cs : List ℤ) (u : ℝ) :
    evalZ cs u = ∑ i : Fin cs.length, ((cs[i] : ℤ) : ℝ) / SR * u ^ (i : ℕ) := by
  induction cs with
  | nil => simp [evalZ]
  | cons c cs ih =>
    simp only [evalZ, ih, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
      Fin.val_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change u * (((cs[i] : ℤ) : ℝ) / SR * u ^ (i : ℕ)) = ((cs[i] : ℤ) : ℝ) / SR * u ^ ((i : ℕ) + 1)
    ring

theorem evalZ_getD_sum (cs : List ℤ) (n : ℕ) (hlen : cs.length ≤ n) (u : ℝ) :
    evalZ cs u = ∑ k ∈ Finset.range n, ((cs.getD k 0 : ℤ) : ℝ) / SR * u ^ k := by
  rw [evalZ_eq_sum]
  let f : ℕ → ℝ := fun k => ((cs.getD k 0 : ℤ) : ℝ) / SR * u ^ k
  have hsub : ∑ i : Fin cs.length, ((cs[i] : ℤ) : ℝ) / SR * u ^ (i : ℕ) =
      ∑ i : Fin cs.length, f i.val := by
    apply Finset.sum_congr rfl
    intro i _
    simp [f, List.getD_eq_getElem?_getD]
  rw [hsub]
  calc ∑ i : Fin cs.length, f i.val
      = ∑ k ∈ Finset.range cs.length, f k := Fin.sum_univ_eq_sum_range f cs.length
    _ = ∑ k ∈ Finset.range n, f k := by
        apply Finset.sum_subset (Finset.range_mono hlen)
        intro k _ hk
        have hge : cs.length ≤ k := by simpa [Finset.mem_range] using hk
        simp [f, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

private theorem hasDerivAt_evalZ_aux (cs : List ℤ) (u : ℝ) :
    HasDerivAt (evalZ cs) (∑ k ∈ Finset.range cs.length,
      (k : ℝ) * ((cs.getD k 0 : ℤ) : ℝ) / SR * u ^ (k - 1)) u := by
  induction cs with
  | nil => simp [evalZ]; exact hasDerivAt_const u 0
  | cons c cs ih =>
    have hd : HasDerivAt (fun t => (c : ℝ) / SR + t * evalZ cs t)
        (0 + (1 * evalZ cs u + u * ∑ k ∈ Finset.range cs.length,
          (k : ℝ) * ((cs.getD k 0 : ℤ) : ℝ) / SR * u ^ (k - 1))) u :=
      (hasDerivAt_const u _).add ((hasDerivAt_id' u).mul ih)
    refine hd.congr_deriv ?_
    rw [show (c :: cs).length = cs.length + 1 from rfl, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
    have hgd : ∀ k : ℕ, (c :: cs).getD (k + 1) 0 = cs.getD k 0 := fun _ => rfl
    simp_rw [hgd]
    rw [evalZ_getD_sum cs cs.length le_rfl u, zero_add, one_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    cases k with
    | zero => push_cast; ring
    | succ k => push_cast; rw [pow_succ]; ring

theorem hasDerivAt_evalZ (cs : List ℤ) (u : ℝ) :
    HasDerivAt (evalZ cs) (evalZ (derivZ cs) u) u := by
  have hd := hasDerivAt_evalZ_aux cs u
  convert hd using 1
  cases cs with
  | nil => simp [derivZ, evalZ]
  | cons c rest =>
    have hlen : (derivZ (c :: rest)).length = rest.length := by simp [derivZ]
    rw [evalZ_getD_sum (derivZ (c :: rest)) rest.length hlen.le u]
    simp only [List.length_cons, Finset.sum_range_succ', Nat.cast_zero, zero_mul, zero_div, add_zero,
      List.getD_cons_succ, Nat.add_sub_cancel]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k < rest.length
    · have hget : (derivZ (c :: rest)).getD k 0 = ((k + 1 : ℕ) : ℤ) * rest.getD k 0 := by
        simp [derivZ, List.getD_eq_getElem?_getD, hk]; left; ring
      rw [hget]; push_cast; ring
    · have hge : rest.length ≤ k := Nat.le_of_not_lt hk
      have h1 : (derivZ (c :: rest)).getD k 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (derivZ (c :: rest)).length ≤ k)]
      have h2 : rest.getD k 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      rw [h1, h2]; simp

/-- Horner 区间求值。 -/
def evalZIv (cs : List ℤ) (u : Iv) : Iv :=
  cs.foldr (fun c acc => Iv.add (Iv.ofIntScaled c) (Iv.mul u acc)) (Iv.ofIntScaled 0)

theorem mem_evalZIv (cs : List ℤ) (uI : Iv) {u : ℝ} (hu : uI.mem u) :
    (evalZIv cs uI).mem (evalZ cs u) := by
  induction cs with
  | nil =>
    simp only [evalZIv, List.foldr_nil, evalZ]
    have := Iv.mem_ofIntScaled 0; simpa using this
  | cons c cs ih =>
    simp only [evalZIv, List.foldr_cons, evalZ]
    exact Iv.mem_add (Iv.mem_ofIntScaled c) (Iv.mem_mul hu ih)

/-- 10 阶 Taylor 模型：`∀ u, |u| ≤ W → |f u - evalZ cs u| ≤ rem / S`。 -/
structure TM where
  cs : List ℤ
  rem : ℤ
deriving Repr, DecidableEq

namespace TM

def Denotes (W : ℝ) (t : TM) (f : ℝ → ℝ) : Prop :=
  0 ≤ t.rem ∧ ∀ u : ℝ, |u| ≤ W → |f u - evalZ t.cs u| ≤ (t.rem : ℝ) / SR

def pad (cs : List ℤ) : List ℤ :=
  (List.range (DEG + 1)).map (fun k => cs.getD k 0)

theorem pad_length (cs : List ℤ) : (pad cs).length = DEG + 1 := by simp [pad]

theorem evalZ_pad (cs : List ℤ) (hlen : cs.length ≤ DEG + 1) (u : ℝ) :
    evalZ (pad cs) u = evalZ cs u := by
  rw [evalZ_getD_sum (pad cs) (DEG + 1) (pad_length cs).le u, evalZ_getD_sum cs (DEG + 1) hlen u]
  apply Finset.sum_congr rfl
  intro k hk
  have hlt : k < DEG + 1 := Finset.mem_range.mp hk
  simp [pad, List.getD_eq_getElem?_getD, hlt]

def add (a b : TM) : TM :=
  ⟨List.zipWith (· + ·) (pad a.cs) (pad b.cs), a.rem + b.rem⟩

def sub (a b : TM) : TM :=
  ⟨List.zipWith (· - ·) (pad a.cs) (pad b.cs), a.rem + b.rem⟩

def neg (a : TM) : TM :=
  ⟨a.cs.map (· * (-1)), a.rem⟩

def const (c : ℤ) (r : ℤ := 0) : TM :=
  ⟨pad [c], r⟩

def constIv (iv : Iv) : TM :=
  let mid := (iv.lo + iv.hi) / 2
  let rad := max (mid - iv.lo) (iv.hi - mid)
  ⟨pad [mid], rad⟩

def deriv (cs : List ℤ) : TM :=
  ⟨pad (derivZ cs), 0⟩

private theorem evalZ_zipWith_add (a b : List ℤ) (hlen : a.length = b.length) (u : ℝ) :
    evalZ (List.zipWith (· + ·) a b) u = evalZ a u + evalZ b u := by
  induction a generalizing b with
  | nil => cases b with | nil => simp [evalZ] | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zipWith_cons_cons, evalZ, Int.cast_add, add_div]
      rw [ih ys (by simpa using hlen)]; ring

private theorem evalZ_zipWith_sub (a b : List ℤ) (hlen : a.length = b.length) (u : ℝ) :
    evalZ (List.zipWith (· - ·) a b) u = evalZ a u - evalZ b u := by
  induction a generalizing b with
  | nil => cases b with | nil => simp [evalZ] | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zipWith_cons_cons, evalZ, Int.cast_sub, sub_div]
      rw [ih ys (by simpa using hlen)]; ring

theorem denotes_add {W : ℝ} {a b : TM} {f g : ℝ → ℝ}
    (haL : a.cs.length ≤ DEG + 1) (hbL : b.cs.length ≤ DEG + 1)
    (ha : a.Denotes W f) (hb : b.Denotes W g) :
    (add a b).Denotes W (fun u => f u + g u) := by
  refine ⟨add_nonneg ha.1 hb.1, fun u hu => ?_⟩
  change |(f u + g u) - evalZ (List.zipWith (· + ·) (pad a.cs) (pad b.cs)) u| ≤ ((a.rem + b.rem : ℤ) : ℝ) / SR
  rw [evalZ_zipWith_add _ _ (by simp [pad]), evalZ_pad _ haL, evalZ_pad _ hbL]
  push_cast; rw [add_div]
  calc |(f u + g u) - (evalZ a.cs u + evalZ b.cs u)|
      = |(f u - evalZ a.cs u) + (g u - evalZ b.cs u)| := by congr 1; ring
    _ ≤ |f u - evalZ a.cs u| + |g u - evalZ b.cs u| := abs_add_le _ _
    _ ≤ (a.rem : ℝ) / SR + (b.rem : ℝ) / SR := add_le_add (ha.2 u hu) (hb.2 u hu)

theorem denotes_sub {W : ℝ} {a b : TM} {f g : ℝ → ℝ}
    (haL : a.cs.length ≤ DEG + 1) (hbL : b.cs.length ≤ DEG + 1)
    (ha : a.Denotes W f) (hb : b.Denotes W g) :
    (sub a b).Denotes W (fun u => f u - g u) := by
  refine ⟨add_nonneg ha.1 hb.1, fun u hu => ?_⟩
  change |(f u - g u) - evalZ (List.zipWith (· - ·) (pad a.cs) (pad b.cs)) u| ≤ ((a.rem + b.rem : ℤ) : ℝ) / SR
  rw [evalZ_zipWith_sub _ _ (by simp [pad]), evalZ_pad _ haL, evalZ_pad _ hbL]
  push_cast; rw [add_div]
  calc |(f u - g u) - (evalZ a.cs u - evalZ b.cs u)|
      = |(f u - evalZ a.cs u) - (g u - evalZ b.cs u)| := by congr 1; ring
    _ ≤ |f u - evalZ a.cs u| + |g u - evalZ b.cs u| := abs_sub _ _
    _ ≤ (a.rem : ℝ) / SR + (b.rem : ℝ) / SR := add_le_add (ha.2 u hu) (hb.2 u hu)

theorem denotes_const (W : ℝ) (c : ℤ) :
    (const c 0).Denotes W (fun _ => (c : ℝ) / SR) := by
  refine ⟨le_rfl, fun u _ => ?_⟩
  dsimp only [const]
  rw [evalZ_pad [c] (by simp [DEG])]; simp [evalZ]

theorem denotes_constIv (W : ℝ) {iv : Iv} {x : ℝ} (hx : iv.mem x) :
    (constIv iv).Denotes W (fun _ => x) := by
  set mid := (iv.lo + iv.hi) / 2
  set rad := max (mid - iv.lo) (iv.hi - mid)
  have hrad_nn : 0 ≤ rad := by
    have hle : iv.lo ≤ iv.hi := by
      have := mul_le_mul_of_nonneg_right (hx.1.trans hx.2) SR_pos.le
      rw [div_mul_cancel₀ _ SR_ne, div_mul_cancel₀ _ SR_ne] at this
      exact_mod_cast this
    dsimp [rad, mid]; omega
  refine ⟨hrad_nn, fun u _ => ?_⟩
  change |x - evalZ (pad [mid]) u| ≤ (rad : ℝ) / SR
  rw [evalZ_pad [mid] (by simp [DEG])]; simp only [evalZ, mul_zero, add_zero]
  have h1 : (iv.lo : ℝ) - (mid : ℝ) ≥ -(rad : ℝ) := by
    have : mid - iv.lo ≤ rad := le_max_left _ _; exact_mod_cast (by omega : -rad ≤ iv.lo - mid)
  have h2 : (iv.hi : ℝ) - (mid : ℝ) ≤ (rad : ℝ) := by
    have : iv.hi - mid ≤ rad := le_max_right _ _; exact_mod_cast this
  rw [abs_le]
  constructor
  · have : (-(rad : ℝ)) / SR ≤ ((iv.lo : ℝ) - (mid : ℝ)) / SR := div_le_div_of_nonneg_right h1 SR_pos.le
    rw [neg_div, sub_div] at this; linarith [hx.1]
  · have : ((iv.hi : ℝ) - (mid : ℝ)) / SR ≤ (rad : ℝ) / SR := div_le_div_of_nonneg_right h2 SR_pos.le
    rw [sub_div] at this; linarith [hx.2]

theorem denotes_deriv (W : ℝ) (cs : List ℤ) (hlen : cs.length ≤ DEG + 1) :
    (deriv cs).Denotes W (evalZ (derivZ cs)) := by
  refine ⟨le_rfl, fun u _ => ?_⟩
  dsimp only [deriv]
  have hdlen : (derivZ cs).length ≤ DEG + 1 := by
    cases cs with | nil => simp [derivZ] | cons _ r => simp [derivZ] at hlen ⊢; omega
  rw [evalZ_pad _ hdlen]; simp

/-- `wPowCeil` 满足 `∀ k ≤ 2*DEG, (w/S)^k ≤ wPowCeil[k] / S`。 -/
def WPowOk (w : ℤ) (wp : List ℤ) : Prop :=
  wp.length = 2 * DEG + 1 ∧
  ∀ k : ℕ, k ≤ 2 * DEG →
    0 ≤ wp.getD k 0 ∧
    ((w : ℝ) / SR) ^ k ≤ ((wp.getD k 0 : ℤ) : ℝ) / SR

/-- 多项式部分绝对值上界（单位 `1/S`）。 -/
def csAbsBound (wp : List ℤ) (cs : List ℤ) : ℤ :=
  (List.range (DEG + 1)).foldl
    (fun acc k =>
      let c := cs.getD k 0
      if c = 0 then acc else acc + cdiv (|c| * wp.getD k 0)) 0

private lemma mul_div_le_cdiv_div {x y : ℝ} {a b : ℤ}
    (hx_nn : 0 ≤ x) (hx : x ≤ (a : ℝ) / SR) (hy_nn : 0 ≤ y) (hy : y ≤ (b : ℝ) / SR) :
    x * y ≤ ((cdiv (a * b) : ℤ) : ℝ) / SR := by
  have h1 : x * y ≤ (a : ℝ) / SR * ((b : ℝ) / SR) := mul_le_mul hx hy hy_nn (hx_nn.trans hx)
  refine h1.trans ?_
  rw [div_mul_div_comm, ← div_div, ← Int.cast_mul]
  exact div_le_div_of_nonneg_right (le_cdiv (a * b)) SR_pos.le

theorem csAbsBound_nonneg {w : ℤ} {wp : List ℤ} (hwp : WPowOk w wp) (_hw : 0 ≤ w) (cs : List ℤ) :
    0 ≤ csAbsBound wp cs := by
  have hstep : ∀ (l : List ℕ) (acc : ℤ), 0 ≤ acc →
      0 ≤ l.foldl (fun a k => let c := cs.getD k 0; if c = 0 then a else a + cdiv (|c| * wp.getD k 0)) acc := by
    intro l
    induction l with
    | nil => intro acc hacc; exact hacc
    | cons k ks ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split_ifs with h0
      · exact hacc
      · by_cases hk : k ≤ 2 * DEG
        · have hwp_nn := (hwp.2 k hk).1
          have hprod : 0 ≤ |cs.getD k 0| * wp.getD k 0 := mul_nonneg (abs_nonneg _) hwp_nn
          have hcd : 0 ≤ cdiv (|cs.getD k 0| * wp.getD k 0) := by
            have := le_cdiv (|cs.getD k 0| * wp.getD k 0)
            have hnn : (0 : ℝ) ≤ ((|cs.getD k 0| * wp.getD k 0 : ℤ) : ℝ) / SR :=
              div_nonneg (by exact_mod_cast hprod) SR_pos.le
            exact_mod_cast (hnn.trans this)
          linarith
        · have hnone : wp[k]? = none := List.getElem?_eq_none (by rw [hwp.1]; omega)
          have h0wp : wp.getD k 0 = 0 := by simp [List.getD_eq_getElem?_getD, hnone]
          rw [h0wp, mul_zero]
          have : cdiv 0 = 0 := by decide
          linarith
  exact hstep _ 0 le_rfl

private theorem list_sum_range_eq (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem evalZ_abs_le_csAbsBound {w : ℤ} {wp : List ℤ} (hwp : WPowOk w wp)
    (cs : List ℤ) (hlen : cs.length ≤ DEG + 1) {u : ℝ} (hu : |u| ≤ (w : ℝ) / SR) :
    |evalZ cs u| ≤ ((csAbsBound wp cs : ℤ) : ℝ) / SR := by
  rw [evalZ_getD_sum cs (DEG + 1) hlen u]
  have hsum_eq : ((csAbsBound wp cs : ℤ) : ℝ) / SR =
      ∑ k ∈ Finset.range (DEG + 1),
        (if cs.getD k 0 = 0 then (0 : ℝ) else ((cdiv (|cs.getD k 0| * wp.getD k 0) : ℤ) : ℝ) / SR) := by
    unfold csAbsBound
    have haux : ∀ (l : List ℕ) (acc : ℤ),
        ((l.foldl (fun a k => let c := cs.getD k 0; if c = 0 then a else a + cdiv (|c| * wp.getD k 0)) acc : ℤ) : ℝ) / SR =
        (acc : ℝ) / SR + (l.map (fun k =>
          if cs.getD k 0 = 0 then (0 : ℝ) else ((cdiv (|cs.getD k 0| * wp.getD k 0) : ℤ) : ℝ) / SR)).sum := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons k ks ih =>
        intro acc
        rw [List.foldl_cons, ih _, List.map_cons, List.sum_cons]
        by_cases hc : cs.getD k 0 = 0
        · simp only [hc, ite_true, zero_add]
        · simp only [hc, ite_false, Int.cast_add, add_div]; ring
    rw [haux, Int.cast_zero, zero_div, zero_add, list_sum_range_eq]
  rw [hsum_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro k hk
  have hk_le : k ≤ 2 * DEG := by have := Finset.mem_range.mp hk; omega
  by_cases h0 : cs.getD k 0 = 0
  · rw [ite_eq_left h0, h0]; simp
  · rw [ite_eq_right h0, abs_mul, abs_div, abs_of_pos SR_pos, abs_pow]
    have hpow : |u| ^ k ≤ ((wp.getD k 0 : ℤ) : ℝ) / SR :=
      (pow_le_pow_left₀ (abs_nonneg u) hu k).trans (hwp.2 k hk_le).2
    exact mul_div_le_cdiv_div (div_nonneg (abs_nonneg _) SR_pos.le)
      (by rw [Int.cast_abs]) (pow_nonneg (abs_nonneg u) k) hpow

/-- `rawConv a b k = ∑_{i=0..k} a[i] * b[k - i]`（单位 `1/S²`）。 -/
def rawConv (a b : List ℤ) (k : ℕ) : ℤ :=
  (List.range (k + 1)).foldl (fun acc i => acc + a.getD i 0 * b.getD (k - i) 0) 0

private theorem rawConv_real_eq (a b : List ℤ) (k : ℕ) :
    ((rawConv a b k : ℤ) : ℝ) =
      ∑ i ∈ Finset.range (k + 1), ((a.getD i 0 : ℤ) : ℝ) * ((b.getD (k - i) 0 : ℤ) : ℝ) := by
  unfold rawConv
  have haux : ∀ (l : List ℕ) (acc : ℤ),
      ((l.foldl (fun s i => s + a.getD i 0 * b.getD (k - i) 0) acc : ℤ) : ℝ) =
      (acc : ℝ) + (l.map (fun i => ((a.getD i 0 : ℤ) : ℝ) * ((b.getD (k - i) 0 : ℤ) : ℝ))).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons i is ih =>
      intro acc
      rw [List.foldl_cons, ih _, List.map_cons, List.sum_cons]
      push_cast; ring
  rw [haux, Int.cast_zero, zero_add, list_sum_range_eq]

private theorem evalZ_mul_eq_conv (a b : List ℤ)
    (ha : a.length ≤ DEG + 1) (hb : b.length ≤ DEG + 1) (u : ℝ) :
    evalZ a u * evalZ b u =
      ∑ k ∈ Finset.range (2 * DEG + 1), ((rawConv a b k : ℤ) : ℝ) / (SR * SR) * u ^ k := by
  rw [evalZ_getD_sum a (DEG + 1) ha u, evalZ_getD_sum b (DEG + 1) hb u]
  rw [Finset.sum_mul_sum]
  have hterm : ∀ i j : ℕ,
      (((a.getD i 0 : ℤ) : ℝ) / SR * u ^ i) * (((b.getD j 0 : ℤ) : ℝ) / SR * u ^ j) =
      (((a.getD i 0 : ℤ) : ℝ) * ((b.getD j 0 : ℤ) : ℝ)) / (SR * SR) * u ^ (i + j) := by
    intro i j; rw [pow_add]; ring
  simp_rw [hterm]
  have hgroup :
      ∑ i ∈ Finset.range (DEG + 1), ∑ j ∈ Finset.range (DEG + 1),
        (((a.getD i 0 : ℤ) : ℝ) * ((b.getD j 0 : ℤ) : ℝ)) / (SR * SR) * u ^ (i + j) =
      ∑ k ∈ Finset.range (2 * DEG + 1),
        (∑ i ∈ Finset.range (k + 1), ((a.getD i 0 : ℤ) : ℝ) * ((b.getD (k - i) 0 : ℤ) : ℝ)) / (SR * SR) * u ^ k := by
    let F : ℕ × ℕ → ℝ := fun p =>
      (((a.getD p.1 0 : ℤ) : ℝ) * ((b.getD p.2 0 : ℤ) : ℝ)) / (SR * SR) * u ^ (p.1 + p.2)
    rw [← Finset.sum_product']
    have hfiber := (Finset.sum_fiberwise_of_maps_to
      (s := Finset.range (DEG + 1) ×ˢ Finset.range (DEG + 1))
      (t := Finset.range (2 * DEG + 1))
      (g := fun p => p.1 + p.2)
      (f := F)
      (by
        intro p hp
        simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
        omega)).symm
    rw [hfiber]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_div, Finset.sum_mul]
    have hzero :
        ∑ i ∈ Finset.range (k + 1),
          ((a.getD i 0 : ℤ) : ℝ) * ((b.getD (k - i) 0 : ℤ) : ℝ) / (SR * SR) * u ^ k =
        ∑ i ∈ (Finset.range (k + 1)).filter (fun i => i < DEG + 1 ∧ k - i < DEG + 1),
          ((a.getD i 0 : ℤ) : ℝ) * ((b.getD (k - i) 0 : ℤ) : ℝ) / (SR * SR) * u ^ k := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i hi hnot
      simp only [Finset.mem_filter, hi, true_and, not_and_or, not_lt] at hnot
      rcases hnot with h1 | h2
      · have hn : a[i]? = none := List.getElem?_eq_none (by omega)
        simp [List.getD_eq_getElem?_getD, hn]
      · have hn : b[k - i]? = none := List.getElem?_eq_none (by omega)
        simp [List.getD_eq_getElem?_getD, hn]
    rw [hzero]
    symm
    refine Finset.sum_bij (fun i _ => (i, k - i)) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨hi.2.1, hi.2.2⟩, by omega⟩
    · intro i₁ _ i₂ _ heq; exact congrArg Prod.fst heq
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      exact ⟨p.1, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by ext; dsimp; omega⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      dsimp only [F]; rw [show i + (k - i) = k by omega]
  rw [hgroup]
  apply Finset.sum_congr rfl
  intro k _
  rw [rawConv_real_eq]

/-- 10 阶 Taylor 模型乘法（严格舍入 + 截断尾项 + 余项交叉项）。 -/
def mul (wp : List ℤ) (a b : TM) : TM :=
  let raw (k : ℕ) : ℤ := rawConv a.cs b.cs k
  let cs := (List.range (DEG + 1)).map (fun k => fdiv (raw k))
  let roundRem := (List.range (DEG + 1)).foldl (fun acc k =>
    let rk := raw k
    let q := fdiv rk
    let r := rk - q * S
    if r = 0 then acc else acc + cdivBy (r * wp.getD k 0) (S * S)) 0
  let tailRem2 := (List.range' (DEG + 1) DEG).foldl (fun acc k =>
    let rk := raw k
    if rk = 0 then acc else acc + cdivBy (|rk| * wp.getD k 0) (S * S)) 0
  let ba := csAbsBound wp a.cs
  let bb := csAbsBound wp b.cs
  let crossRem := cdiv (a.rem * bb) + cdiv (b.rem * ba) + cdiv (a.rem * b.rem)
  ⟨cs, roundRem + tailRem2 + crossRem⟩

theorem mul_length (wp : List ℤ) (a b : TM) : (mul wp a b).cs.length = DEG + 1 := by
  simp [mul]

private theorem foldl_add_nonneg_of {l : List ℕ} {f : ℕ → ℤ} (hf : ∀ k, 0 ≤ f k) (acc : ℤ) (hacc : 0 ≤ acc) :
    0 ≤ l.foldl (fun s k => s + f k) acc := by
  induction l generalizing acc with
  | nil => exact hacc
  | cons k ks ih => exact ih (acc + f k) (add_nonneg hacc (hf k))

private theorem cdivBy_nonneg {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ cdivBy a b := by
  have h := le_cdivBy (a := a) hb
  have hnn : (0 : ℝ) ≤ (a : ℝ) / (b : ℝ) := div_nonneg (by exact_mod_cast ha) (by exact_mod_cast hb.le)
  exact_mod_cast (hnn.trans h)

theorem denotes_mul {w : ℤ} {wp : List ℤ} (hwp : WPowOk w wp) (hw : 0 ≤ w)
    {a b : TM} {f g : ℝ → ℝ}
    (haL : a.cs.length ≤ DEG + 1) (hbL : b.cs.length ≤ DEG + 1)
    (ha : a.Denotes ((w : ℝ) / SR) f) (hb : b.Denotes ((w : ℝ) / SR) g) :
    (mul wp a b).Denotes ((w : ℝ) / SR) (fun u => f u * g u) := by
  have hS2_pos : (0 : ℤ) < S * S := mul_pos S_pos S_pos
  have hS2R_pos : (0 : ℝ) < SR * SR := mul_pos SR_pos SR_pos
  have hround_nn : 0 ≤ (List.range (DEG + 1)).foldl (fun acc k =>
      let rk := rawConv a.cs b.cs k; let r := rk - fdiv rk * S
      if r = 0 then acc else acc + cdivBy (r * wp.getD k 0) (S * S)) 0 := by
    have hst : ∀ k : ℕ, 0 ≤ (let rk := rawConv a.cs b.cs k; let r := rk - fdiv rk * S
        if r = 0 then (0 : ℤ) else cdivBy (r * wp.getD k 0) (S * S)) := by
      intro k
      dsimp only
      by_cases h0 : rawConv a.cs b.cs k - fdiv (rawConv a.cs b.cs k) * S = 0
      · rw [ite_eq_left h0]
      · rw [ite_eq_right h0]
        have hr_nn : 0 ≤ rawConv a.cs b.cs k - fdiv (rawConv a.cs b.cs k) * S := by
          have := Int.ediv_mul_le (rawConv a.cs b.cs k) (ne_of_gt S_pos)
          unfold fdiv; linarith
        have hwp_nn : 0 ≤ wp.getD k 0 := by
          by_cases hk : k ≤ 2 * DEG
          · exact (hwp.2 k hk).1
          · have hn : wp[k]? = none := List.getElem?_eq_none (by rw [hwp.1]; omega)
            simp [List.getD_eq_getElem?_getD, hn]
        exact cdivBy_nonneg (mul_nonneg hr_nn hwp_nn) hS2_pos
    have haux : ∀ (l : List ℕ) (acc : ℤ), 0 ≤ acc →
        0 ≤ l.foldl (fun s k => let rk := rawConv a.cs b.cs k; let r := rk - fdiv rk * S
          if r = 0 then s else s + cdivBy (r * wp.getD k 0) (S * S)) acc := by
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons k ks ih =>
        intro acc h; rw [List.foldl_cons]; apply ih
        have := hst k; dsimp only at this
        by_cases h0 : rawConv a.cs b.cs k - fdiv (rawConv a.cs b.cs k) * S = 0
        · rw [ite_eq_left h0]; exact h
        · rw [ite_eq_right h0] at this ⊢; linarith
    exact haux _ 0 le_rfl
  have htail_nn : 0 ≤ (List.range' (DEG + 1) DEG).foldl (fun acc k =>
      let rk := rawConv a.cs b.cs k
      if rk = 0 then acc else acc + cdivBy (|rk| * wp.getD k 0) (S * S)) 0 := by
    have haux : ∀ (l : List ℕ) (acc : ℤ), 0 ≤ acc →
        0 ≤ l.foldl (fun s k => let rk := rawConv a.cs b.cs k
          if rk = 0 then s else s + cdivBy (|rk| * wp.getD k 0) (S * S)) acc := by
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons k ks ih =>
        intro acc h; rw [List.foldl_cons]; apply ih
        by_cases h0 : rawConv a.cs b.cs k = 0
        · rw [ite_eq_left h0]; exact h
        · rw [ite_eq_right h0]
          have hwp_nn : 0 ≤ wp.getD k 0 := by
            by_cases hk : k ≤ 2 * DEG
            · exact (hwp.2 k hk).1
            · have hn : wp[k]? = none := List.getElem?_eq_none (by rw [hwp.1]; omega)
              simp [List.getD_eq_getElem?_getD, hn]
          linarith [cdivBy_nonneg (a := |rawConv a.cs b.cs k| * wp.getD k 0)
            (mul_nonneg (abs_nonneg _) hwp_nn) hS2_pos]
    exact haux _ 0 le_rfl
  have hba_nn : 0 ≤ csAbsBound wp a.cs := csAbsBound_nonneg hwp hw a.cs
  have hbb_nn : 0 ≤ csAbsBound wp b.cs := csAbsBound_nonneg hwp hw b.cs
  have hcross_nn : 0 ≤ cdiv (a.rem * csAbsBound wp b.cs) + cdiv (b.rem * csAbsBound wp a.cs) + cdiv (a.rem * b.rem) := by
    have h1 := cdivBy_nonneg (mul_nonneg ha.1 hbb_nn) S_pos
    have h2 := cdivBy_nonneg (mul_nonneg hb.1 hba_nn) S_pos
    have h3 := cdivBy_nonneg (mul_nonneg ha.1 hb.1) S_pos
    change 0 ≤ cdivBy _ S + cdivBy _ S + cdivBy _ S
    linarith
  refine ⟨by dsimp [mul]; linarith, fun u hu => ?_⟩
  set pa := evalZ a.cs u; set pb := evalZ b.cs u
  set ea := f u - pa; set eb := g u - pb
  have hdecomp : f u * g u - evalZ (mul wp a b).cs u =
      (pa * pb - evalZ (mul wp a b).cs u) + (ea * pb + eb * pa + ea * eb) := by
    dsimp [ea, eb]; ring
  have hpoly_err : |pa * pb - evalZ (mul wp a b).cs u| ≤
      (((List.range (DEG + 1)).foldl (fun acc k =>
        let rk := rawConv a.cs b.cs k; let r := rk - fdiv rk * S
        if r = 0 then acc else acc + cdivBy (r * wp.getD k 0) (S * S)) 0 : ℤ) : ℝ) / SR +
      (((List.range' (DEG + 1) DEG).foldl (fun acc k =>
        let rk := rawConv a.cs b.cs k
        if rk = 0 then acc else acc + cdivBy (|rk| * wp.getD k 0) (S * S)) 0 : ℤ) : ℝ) / SR := by
    have hconv := evalZ_mul_eq_conv a.cs b.cs haL hbL u
    have hmul_eval : evalZ (mul wp a b).cs u =
        ∑ k ∈ Finset.range (DEG + 1), ((fdiv (rawConv a.cs b.cs k) : ℤ) : ℝ) / SR * u ^ k := by
      rw [evalZ_getD_sum (mul wp a b).cs (DEG + 1) (mul_length wp a b).le u]
      apply Finset.sum_congr rfl
      intro k hk
      have hlt : k < DEG + 1 := Finset.mem_range.mp hk
      simp [mul, List.getD_eq_getElem?_getD, hlt]
    rw [show pa * pb = evalZ a.cs u * evalZ b.cs u from rfl, hconv, hmul_eval]
    have hsplit : ∑ k ∈ Finset.range (2 * DEG + 1), ((rawConv a.cs b.cs k : ℤ) : ℝ) / (SR * SR) * u ^ k =
        (∑ k ∈ Finset.range (DEG + 1), ((rawConv a.cs b.cs k : ℤ) : ℝ) / (SR * SR) * u ^ k) +
        (∑ k ∈ Finset.Ico (DEG + 1) (2 * DEG + 1), ((rawConv a.cs b.cs k : ℤ) : ℝ) / (SR * SR) * u ^ k) := by
      exact (Finset.sum_range_add_sum_Ico _ (by omega)).symm
    rw [hsplit]
    have hround_eq : (((List.range (DEG + 1)).foldl (fun acc k =>
        let rk := rawConv a.cs b.cs k; let r := rk - fdiv rk * S
        if r = 0 then acc else acc + cdivBy (r * wp.getD k 0) (S * S)) 0 : ℤ) : ℝ) / SR =
        ∑ k ∈ Finset.range (DEG + 1),
          (if rawConv a.cs b.cs k - fdiv (rawConv a.cs b.cs k) * S = 0 then (0 : ℝ)
           else ((cdivBy ((rawConv a.cs b.cs k - fdiv (rawConv a.cs b.cs k) * S) * wp.getD k 0) (S * S) : ℤ) : ℝ) / SR) := by
      have haux : ∀ (l : List ℕ) (acc : ℤ),
          ((l.foldl (fun s k => let rk := rawConv a.cs b.cs k; let r := rk - fdiv rk * S
            if r = 0 then s else s + cdivBy (r * wp.getD k 0) (S * S)) acc : ℤ) : ℝ) / SR =
          (acc : ℝ) / SR + (l.map (fun k =>
            let rk := rawConv a.cs b.cs k; let r := rk - fdiv rk * S
            if r = 0 then (0 : ℝ) else ((cdivBy (r * wp.getD k 0) (S * S) : ℤ) : ℝ) / SR)).sum := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons k ks ih =>
          intro acc; rw [List.foldl_cons, ih _, List.map_cons, List.sum_cons]
          by_cases h0 : rawConv a.cs b.cs k - fdiv (rawConv a.cs b.cs k) * S = 0
          · simp only [h0, ite_true, zero_add]
          · simp only [h0, ite_false, Int.cast_add, add_div]; ring
      rw [haux, Int.cast_zero, zero_div, zero_add, list_sum_range_eq]
    have htail_eq : (((List.range' (DEG + 1) DEG).foldl (fun acc k =>
        let rk := rawConv a.cs b.cs k
        if rk = 0 then acc else acc + cdivBy (|rk| * wp.getD k 0) (S * S)) 0 : ℤ) : ℝ) / SR =
        ∑ k ∈ Finset.Ico (DEG + 1) (2 * DEG + 1),
          (if rawConv a.cs b.cs k = 0 then (0 : ℝ)
           else ((cdivBy (|rawConv a.cs b.cs k| * wp.getD k 0) (S * S) : ℤ) : ℝ) / SR) := by
      have haux : ∀ (l : List ℕ) (acc : ℤ),
          ((l.foldl (fun s k => let rk := rawConv a.cs b.cs k
            if rk = 0 then s else s + cdivBy (|rk| * wp.getD k 0) (S * S)) acc : ℤ) : ℝ) / SR =
          (acc : ℝ) / SR + (l.map (fun k =>
            if rawConv a.cs b.cs k = 0 then (0 : ℝ)
            else ((cdivBy (|rawConv a.cs b.cs k| * wp.getD k 0) (S * S) : ℤ) : ℝ) / SR)).sum := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons k ks ih =>
          intro acc; rw [List.foldl_cons, ih _, List.map_cons, List.sum_cons]
          by_cases h0 : rawConv a.cs b.cs k = 0
          · simp only [h0, ite_true, zero_add]
          · simp only [h0, ite_false, Int.cast_add, add_div]; ring
      rw [haux, Int.cast_zero, zero_div, zero_add]
      have hmap_ico : ∀ (start len : ℕ) (g : ℕ → ℝ),
          ((List.range' start len).map g).sum = ∑ k ∈ Finset.Ico start (start + len), g k := by
        intro start len g
        induction len generalizing start with
        | zero => simp [List.range']
        | succ len ih =>
          have : start + (len + 1) = (start + 1) + len := by omega
          rw [List.range'_succ, List.map_cons, List.sum_cons, ih (start + 1), this]
          rw [← Finset.sum_insert (by simp)]
          congr 1; ext k; simp; omega
      rw [hmap_ico (DEG + 1) DEG, show DEG + 1 + DEG = 2 * DEG + 1 by omega]
    rw [hround_eq, htail_eq]
    have hrearr :
        (∑ k ∈ Finset.range (DEG + 1), ((rawConv a.cs b.cs k : ℤ) : ℝ) / (SR * SR) * u ^ k) +
        (∑ k ∈ Finset.Ico (DEG + 1) (2 * DEG + 1), ((rawConv a.cs b.cs k : ℤ) : ℝ) / (SR * SR) * u ^ k) -
        (∑ k ∈ Finset.range (DEG + 1), ((fdiv (rawConv a.cs b.cs k) : ℤ) : ℝ) / SR * u ^ k) =
        (∑ k ∈ Finset.range (DEG + 1),
          (((rawConv a.cs b.cs k : ℤ) : ℝ) / (SR * SR) - ((fdiv (rawConv a.cs b.cs k) : ℤ) : ℝ) / SR) * u ^ k) +
        (∑ k ∈ Finset.Ico (DEG + 1) (2 * DEG + 1), ((rawConv a.cs b.cs k : ℤ) : ℝ) / (SR * SR) * u ^ k) := by
      rw [show (∑ k ∈ Finset.range (DEG + 1),
          (((rawConv a.cs b.cs k : ℤ) : ℝ) / (SR * SR) - ((fdiv (rawConv a.cs b.cs k) : ℤ) : ℝ) / SR) * u ^ k) =
        (∑ k ∈ Finset.range (DEG + 1), ((rawConv a.cs b.cs k : ℤ) : ℝ) / (SR * SR) * u ^ k) -
        (∑ k ∈ Finset.range (DEG + 1), ((fdiv (rawConv a.cs b.cs k) : ℤ) : ℝ) / SR * u ^ k) by
        rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro k _; ring]
      ring
    rw [hrearr]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hk_le : k ≤ 2 * DEG := by have := Finset.mem_range.mp hk; omega
      set rk := rawConv a.cs b.cs k; set r := rk - fdiv rk * S
      have hdiff : (rk : ℝ) / (SR * SR) - ((fdiv rk : ℤ) : ℝ) / SR = (r : ℝ) / (SR * SR) := by
        have : (r : ℝ) = (rk : ℝ) - ((fdiv rk : ℤ) : ℝ) * SR := by dsimp [r]; push_cast [SR]; ring
        rw [this]; field_simp [SR_ne]
      have hr_nn : 0 ≤ r := by
        have := Int.ediv_mul_le rk (ne_of_gt S_pos); dsimp [r, fdiv]; linarith
      rw [hdiff]
      by_cases h0 : r = 0
      · rw [ite_eq_left h0, h0]; simp
      · rw [ite_eq_right h0, abs_mul, abs_div, abs_of_nonneg (by exact_mod_cast hr_nn), abs_of_pos hS2R_pos, abs_pow]
        have hpow : |u| ^ k ≤ ((wp.getD k 0 : ℤ) : ℝ) / SR :=
          (pow_le_pow_left₀ (abs_nonneg u) hu k).trans (hwp.2 k hk_le).2
        refine (mul_le_mul_of_nonneg_left hpow (div_nonneg (by exact_mod_cast hr_nn) hS2R_pos.le)).trans ?_
        have heq : (r : ℝ) / (SR * SR) * (((wp.getD k 0 : ℤ) : ℝ) / SR) =
            ((r * wp.getD k 0 : ℤ) : ℝ) / ((S * S : ℤ) : ℝ) / SR := by
          rw [Int.cast_mul, Int.cast_mul]; dsimp [SR]; field_simp [SR_ne]
        rw [heq]
        exact div_le_div_of_nonneg_right (le_cdivBy hS2_pos) SR_pos.le
    · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      have hk_le : k ≤ 2 * DEG := by have := Finset.mem_Ico.mp hk; omega
      set rk := rawConv a.cs b.cs k
      by_cases h0 : rk = 0
      · rw [ite_eq_left h0, h0]; simp
      · rw [ite_eq_right h0, abs_mul, abs_div, abs_of_pos hS2R_pos, abs_pow]
        have hpow : |u| ^ k ≤ ((wp.getD k 0 : ℤ) : ℝ) / SR :=
          (pow_le_pow_left₀ (abs_nonneg u) hu k).trans (hwp.2 k hk_le).2
        refine (mul_le_mul_of_nonneg_left hpow (div_nonneg (abs_nonneg _) hS2R_pos.le)).trans ?_
        have heq : |(rk : ℝ)| / (SR * SR) * (((wp.getD k 0 : ℤ) : ℝ) / SR) =
            ((|rk| * wp.getD k 0 : ℤ) : ℝ) / ((S * S : ℤ) : ℝ) / SR := by
          rw [Int.cast_mul, Int.cast_abs, Int.cast_mul]; dsimp [SR]; field_simp [SR_ne]
        rw [heq]
        exact div_le_div_of_nonneg_right (le_cdivBy hS2_pos) SR_pos.le
  have hcross_err : |ea * pb + eb * pa + ea * eb| ≤
      ((cdiv (a.rem * csAbsBound wp b.cs) + cdiv (b.rem * csAbsBound wp a.cs) + cdiv (a.rem * b.rem) : ℤ) : ℝ) / SR := by
    have hea : |ea| ≤ (a.rem : ℝ) / SR := ha.2 u hu
    have heb : |eb| ≤ (b.rem : ℝ) / SR := hb.2 u hu
    have hpa : |pa| ≤ ((csAbsBound wp a.cs : ℤ) : ℝ) / SR := evalZ_abs_le_csAbsBound hwp a.cs haL hu
    have hpb : |pb| ≤ ((csAbsBound wp b.cs : ℤ) : ℝ) / SR := evalZ_abs_le_csAbsBound hwp b.cs hbL hu
    have h1 : |ea * pb| ≤ ((cdiv (a.rem * csAbsBound wp b.cs) : ℤ) : ℝ) / SR := by
      rw [abs_mul]
      exact mul_div_le_cdiv_div (abs_nonneg _) hea (abs_nonneg _) hpb
    have h2 : |eb * pa| ≤ ((cdiv (b.rem * csAbsBound wp a.cs) : ℤ) : ℝ) / SR := by
      rw [abs_mul]
      exact mul_div_le_cdiv_div (abs_nonneg _) heb (abs_nonneg _) hpa
    have h3 : |ea * eb| ≤ ((cdiv (a.rem * b.rem) : ℤ) : ℝ) / SR := by
      rw [abs_mul]
      exact mul_div_le_cdiv_div (abs_nonneg _) hea (abs_nonneg _) heb
    have htri : |ea * pb + eb * pa + ea * eb| ≤ |ea * pb| + |eb * pa| + |ea * eb| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    push_cast; rw [add_div, add_div]; linarith
  rw [hdecomp]
  refine (abs_add_le _ _).trans ?_
  have hr : ((mul wp a b).rem : ℝ) / SR =
      (((List.range (DEG + 1)).foldl (fun acc k =>
        let rk := rawConv a.cs b.cs k; let r := rk - fdiv rk * S
        if r = 0 then acc else acc + cdivBy (r * wp.getD k 0) (S * S)) 0 : ℤ) : ℝ) / SR +
      (((List.range' (DEG + 1) DEG).foldl (fun acc k =>
        let rk := rawConv a.cs b.cs k
        if rk = 0 then acc else acc + cdivBy (|rk| * wp.getD k 0) (S * S)) 0 : ℤ) : ℝ) / SR +
      ((cdiv (a.rem * csAbsBound wp b.cs) + cdiv (b.rem * csAbsBound wp a.cs) + cdiv (a.rem * b.rem) : ℤ) : ℝ) / SR := by
    dsimp [mul]; push_cast; ring
  rw [hr]
  linarith [hpoly_err, hcross_err]

/-- `cos u` 与 `sin u` 在 `|u| ≤ w/S`（且 `w/S ≤ 1/10`）上的 10 阶 Taylor 模型（余项 `≤ 1/S` + 系数截断）。 -/
def cosUnitTM (wp : List ℤ) : TM :=
  let cs := (List.range (DEG + 1)).map (fun k =>
    if k % 2 = 0 then (if (k / 2) % 2 = 0 then 1 else -1) * fdivBy S (k.factorial : ℤ) else 0)
  let rem := 1 + (List.range (DEG + 1)).foldl (fun acc k =>
    if k % 2 = 0 then acc + cdiv (wp.getD k 0) else acc) 0
  ⟨cs, rem⟩

def sinUnitTM (wp : List ℤ) : TM :=
  let cs := (List.range (DEG + 1)).map (fun k =>
    if k % 2 = 1 then (if ((k - 1) / 2) % 2 = 0 then 1 else -1) * fdivBy S (k.factorial : ℤ) else 0)
  let rem := 1 + (List.range (DEG + 1)).foldl (fun acc k =>
    if k % 2 = 1 then acc + cdiv (wp.getD k 0) else acc) 0
  ⟨cs, rem⟩

/-- `cos(m + u)` 与 `sin(m + u)` 的 10 阶 Taylor 模型。 -/
def cosSinShift (wp : List ℤ) (cm sm : Iv) : TM × TM :=
  let cu := cosUnitTM wp
  let su := sinUnitTM wp
  let c := constIv cm
  let s := constIv sm
  (sub (mul wp c cu) (mul wp s su), add (mul wp s cu) (mul wp c su))

/-- 多项式下界（`∀ |u| ≤ W, f u ≥ lowerBound wp t / S`）。 -/
def lowerBound (wp : List ℤ) (t : TM) : ℤ :=
  t.cs.getD 0 0 - t.rem - (List.range' 1 DEG).foldl (fun acc k =>
    let c := t.cs.getD k 0
    if c = 0 then acc else acc + cdiv (|c| * wp.getD k 0)) 0

/-- 多项式上界（`∀ |u| ≤ W, f u ≤ upperBound wp t / S`）。 -/
def upperBound (wp : List ℤ) (t : TM) : ℤ :=
  t.cs.getD 0 0 + t.rem + (List.range' 1 DEG).foldl (fun acc k =>
    let c := t.cs.getD k 0
    if c = 0 then acc else acc + cdiv (|c| * wp.getD k 0)) 0

private theorem tail_abs_le {w : ℤ} {wp : List ℤ} (hwp : WPowOk w wp)
    (cs : List ℤ) (hlen : cs.length ≤ DEG + 1) {u : ℝ} (hu : |u| ≤ (w : ℝ) / SR) :
    |evalZ cs u - ((cs.getD 0 0 : ℤ) : ℝ) / SR| ≤
      (((List.range' 1 DEG).foldl (fun acc k =>
        let c := cs.getD k 0
        if c = 0 then acc else acc + cdiv (|c| * wp.getD k 0)) 0 : ℤ) : ℝ) / SR := by
  have hsum_eq :
      evalZ cs u - ((cs.getD 0 0 : ℤ) : ℝ) / SR =
      ∑ k ∈ Finset.Ico 1 (DEG + 1), ((cs.getD k 0 : ℤ) : ℝ) / SR * u ^ k := by
    rw [evalZ_getD_sum cs (DEG + 1) hlen u]
    have h0' : ∑ k ∈ Finset.range (DEG + 1), ((cs.getD k 0 : ℤ) : ℝ) / SR * u ^ k =
        ((cs.getD 0 0 : ℤ) : ℝ) / SR + ∑ k ∈ Finset.Ico 1 (DEG + 1), ((cs.getD k 0 : ℤ) : ℝ) / SR * u ^ k := by
      have := Finset.sum_range_add_sum_Ico
        (fun k => ((cs.getD k 0 : ℤ) : ℝ) / SR * u ^ k) (by decide : 1 ≤ DEG + 1)
      simp only [Finset.sum_range_one, pow_zero, mul_one] at this
      exact this.symm
    linarith [h0']
  have hbnd_eq :
      (((List.range' 1 DEG).foldl (fun acc k =>
        let c := cs.getD k 0
        if c = 0 then acc else acc + cdiv (|c| * wp.getD k 0)) 0 : ℤ) : ℝ) / SR =
      ∑ k ∈ Finset.Ico 1 (DEG + 1),
        (if cs.getD k 0 = 0 then (0 : ℝ) else ((cdiv (|cs.getD k 0| * wp.getD k 0) : ℤ) : ℝ) / SR) := by
    have haux : ∀ (l : List ℕ) (acc : ℤ),
        ((l.foldl (fun a k => let c := cs.getD k 0; if c = 0 then a else a + cdiv (|c| * wp.getD k 0)) acc : ℤ) : ℝ) / SR =
        (acc : ℝ) / SR + (l.map (fun k =>
          if cs.getD k 0 = 0 then (0 : ℝ) else ((cdiv (|cs.getD k 0| * wp.getD k 0) : ℤ) : ℝ) / SR)).sum := by
      intro l; induction l with
      | nil => intro acc; simp
      | cons k ks ih =>
        intro acc; rw [List.foldl_cons, ih _, List.map_cons, List.sum_cons]
        by_cases hc : cs.getD k 0 = 0
        · simp only [hc, ite_true, zero_add]
        · simp only [hc, ite_false, Int.cast_add, add_div]; ring
    rw [haux, Int.cast_zero, zero_div, zero_add]
    have hmap_ico : ∀ (start len : ℕ) (g : ℕ → ℝ),
        ((List.range' start len).map g).sum = ∑ k ∈ Finset.Ico start (start + len), g k := by
      intro start len g
      induction len generalizing start with
      | zero => simp [List.range']
      | succ len ih =>
        have : start + (len + 1) = (start + 1) + len := by omega
        rw [List.range'_succ, List.map_cons, List.sum_cons, ih (start + 1), this]
        rw [← Finset.sum_insert (by simp)]
        congr 1; ext k; simp; omega
    rw [hmap_ico 1 DEG, show 1 + DEG = DEG + 1 by omega]
  rw [hsum_eq, hbnd_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  have hk_le : k ≤ 2 * DEG := by have := Finset.mem_Ico.mp hk; omega
  by_cases h0 : cs.getD k 0 = 0
  · rw [ite_eq_left h0, h0]; simp
  · rw [ite_eq_right h0, abs_mul, abs_div, abs_of_pos SR_pos, abs_pow]
    have hpow : |u| ^ k ≤ ((wp.getD k 0 : ℤ) : ℝ) / SR :=
      (pow_le_pow_left₀ (abs_nonneg u) hu k).trans (hwp.2 k hk_le).2
    exact mul_div_le_cdiv_div (div_nonneg (abs_nonneg _) SR_pos.le)
      (by rw [Int.cast_abs]) (pow_nonneg (abs_nonneg u) k) hpow

theorem lowerBound_le {w : ℤ} {wp : List ℤ} (hwp : WPowOk w wp)
    {t : TM} {f : ℝ → ℝ} (hlen : t.cs.length ≤ DEG + 1)
    (ht : t.Denotes ((w : ℝ) / SR) f) {u : ℝ} (hu : |u| ≤ (w : ℝ) / SR) :
    ((lowerBound wp t : ℤ) : ℝ) / SR ≤ f u := by
  have h1 := (abs_le.mp (ht.2 u hu)).1
  have h2 := (abs_le.mp (tail_abs_le hwp t.cs hlen hu)).1
  unfold lowerBound; push_cast; rw [sub_div, sub_div]; linarith

theorem le_upperBound {w : ℤ} {wp : List ℤ} (hwp : WPowOk w wp)
    {t : TM} {f : ℝ → ℝ} (hlen : t.cs.length ≤ DEG + 1)
    (ht : t.Denotes ((w : ℝ) / SR) f) {u : ℝ} (hu : |u| ≤ (w : ℝ) / SR) :
    f u ≤ ((upperBound wp t : ℤ) : ℝ) / SR := by
  have h1 := (abs_le.mp (ht.2 u hu)).2
  have h2 := (abs_le.mp (tail_abs_le hwp t.cs hlen hu)).2
  unfold upperBound; push_cast; rw [add_div, add_div]; linarith

private theorem cos_err_le_12 {u : ℝ} (_hu : |u| ≤ 1) :
    |Real.cos u - Iv.cosPS 5 u| ≤ u ^ 12 / ((12 : ℕ).factorial : ℝ) := by
  have hcos_le : Real.cos u ≤ Iv.cosPS 6 u := by
    rcases le_total 0 u with h | h
    · have := (Iv.trig_maclaurin_bounds 6).1 u h; norm_num at this; exact this
    · have := (Iv.trig_maclaurin_bounds 6).1 (-u) (by linarith); norm_num at this
      simpa [Real.cos_neg, Iv.cosPS_neg] using this
  have hcos_ge : Iv.cosPS 5 u ≤ Real.cos u := by
    rcases le_total 0 u with h | h
    · have := (Iv.trig_maclaurin_bounds 5).1 u h; norm_num at this; exact this
    · have := (Iv.trig_maclaurin_bounds 5).1 (-u) (by linarith); norm_num at this
      simpa [Real.cos_neg, Iv.cosPS_neg] using this
  have hdiff : Iv.cosPS 6 u - Iv.cosPS 5 u = u ^ 12 / ((12 : ℕ).factorial : ℝ) := by
    change (Iv.cosPS 5 u + (-1 : ℝ) ^ 6 * u ^ 12 / ((12 : ℕ).factorial : ℝ)) - Iv.cosPS 5 u = _
    norm_num
  have hnn : 0 ≤ u ^ 12 / ((12 : ℕ).factorial : ℝ) := by positivity
  rw [abs_le]; constructor <;> linarith

private theorem sin_err_le_11 {u : ℝ} (_hu : |u| ≤ 1) :
    |Real.sin u - Iv.sinPS 4 u| ≤ |u| ^ 11 / ((11 : ℕ).factorial : ℝ) := by
  have hpos : ∀ t : ℝ, 0 ≤ t → |Real.sin t - Iv.sinPS 4 t| ≤ t ^ 11 / ((11 : ℕ).factorial : ℝ) := by
    intro t ht
    have hlo : Iv.sinPS 5 t ≤ Real.sin t := by
      have := (Iv.trig_maclaurin_bounds 5).2 t ht; norm_num at this; exact this
    have hhi : Real.sin t ≤ Iv.sinPS 4 t := by
      have := (Iv.trig_maclaurin_bounds 4).2 t ht; norm_num at this; exact this
    have hdiff : Iv.sinPS 4 t - Iv.sinPS 5 t = t ^ 11 / ((11 : ℕ).factorial : ℝ) := by
      change Iv.sinPS 4 t - (Iv.sinPS 4 t + (-1 : ℝ) ^ 5 * t ^ 11 / ((11 : ℕ).factorial : ℝ)) = _
      norm_num; ring
    have hnn : 0 ≤ t ^ 11 / ((11 : ℕ).factorial : ℝ) := by positivity
    rw [abs_le]; constructor <;> linarith
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h]; exact hpos u h
  · have hodd : ∀ n : ℕ, Iv.sinPS n (-u) = -Iv.sinPS n u := by
      intro n; induction n with
      | zero => simp [Iv.sinPS]
      | succ n ih =>
        unfold Iv.sinPS; rw [ih]
        have : (-u) ^ (2 * (n + 1) + 1) = -(u ^ (2 * (n + 1) + 1)) := by
          simp only [pow_succ, pow_mul]; ring
        rw [this]; ring
    have h1 := hpos (-u) (by linarith)
    rw [Real.sin_neg, hodd, show -Real.sin u - -Iv.sinPS 4 u = -(Real.sin u - Iv.sinPS 4 u) by ring,
        abs_neg, ← abs_of_nonpos h] at h1
    exact h1

private lemma fdivBy_S_err_le (m : ℕ) :
    |1 / (m.factorial : ℝ) - ((fdivBy S (m.factorial : ℤ) : ℤ) : ℝ) / SR| ≤ 1 / SR := by
  have hfn : (0 : ℤ) < (m.factorial : ℤ) := by exact_mod_cast Nat.factorial_pos m
  have hfp : (0 : ℝ) < (m.factorial : ℝ) := by positivity
  have hlo := fdivBy_le (a := S) hfn
  have hz : S < (S / (m.factorial : ℤ) + 1) * (m.factorial : ℤ) := by
    have hmod := Int.emod_lt_of_pos S hfn
    have hdm := Int.mul_ediv_add_emod S (m.factorial : ℤ)
    nlinarith
  have hr : SR < (((S / (m.factorial : ℤ) : ℤ) : ℝ) + 1) * (m.factorial : ℝ) := by
    have h := (Int.cast_lt (R := ℝ)).mpr hz
    rw [Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_natCast] at h
    exact h
  have hhi : SR / (m.factorial : ℝ) - 1 ≤ ((fdivBy S (m.factorial : ℤ) : ℤ) : ℝ) := by
    unfold fdivBy; rw [sub_le_iff_le_add]; exact (div_le_iff₀ hfp).mpr hr.le
  have h1 : SR / (m.factorial : ℝ) / SR = 1 / (m.factorial : ℝ) := by
    field_simp [SR_ne, hfp.ne']
  have hlo' : ((fdivBy S (m.factorial : ℤ) : ℤ) : ℝ) / SR ≤ 1 / (m.factorial : ℝ) := by
    have := div_le_div_of_nonneg_right hlo SR_pos.le
    rw [Int.cast_natCast] at this
    change ((fdivBy S (m.factorial : ℤ) : ℤ) : ℝ) / SR ≤ SR / (m.factorial : ℝ) / SR at this
    rwa [h1] at this
  have hhi' : 1 / (m.factorial : ℝ) - 1 / SR ≤ ((fdivBy S (m.factorial : ℤ) : ℤ) : ℝ) / SR := by
    have := div_le_div_of_nonneg_right hhi SR_pos.le
    rwa [sub_div, h1] at this
  rw [abs_le]; constructor <;> linarith

theorem denotes_cosUnitTM {w : ℤ} {wp : List ℤ} (hwp : WPowOk w wp) (_hw : 0 ≤ w)
    (hw_small : (w : ℝ) / SR ≤ 0.02) :
    (cosUnitTM wp).Denotes ((w : ℝ) / SR) Real.cos := by
  have hrem_nn : 0 ≤ (cosUnitTM wp).rem := by
    unfold cosUnitTM
    have haux : ∀ (l : List ℕ) (acc : ℤ), 0 ≤ acc →
        0 ≤ l.foldl (fun a k => if k % 2 = 0 then a + cdiv (wp.getD k 0) else a) acc := by
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons k ks ih =>
        intro acc h; rw [List.foldl_cons]; apply ih
        by_cases he : k % 2 = 0
        · rw [ite_eq_left he]
          have hwp_nn : 0 ≤ wp.getD k 0 := by
            by_cases hk : k ≤ 2 * DEG
            · exact (hwp.2 k hk).1
            · have hn : wp[k]? = none := List.getElem?_eq_none (by rw [hwp.1]; omega)
              simp [List.getD_eq_getElem?_getD, hn]
          have hc : 0 ≤ cdiv (wp.getD k 0) := cdivBy_nonneg (a := wp.getD k 0) hwp_nn S_pos
          linarith
        · rw [ite_eq_right he]; exact h
    linarith [haux (List.range (DEG + 1)) 0 le_rfl]
  refine ⟨hrem_nn, fun u hu => ?_⟩
  have hu1 : |u| ≤ 1 := hu.trans (by linarith)
  have htail : |Real.cos u - Iv.cosPS 5 u| ≤ 1 / SR := by
    refine (cos_err_le_12 hu1).trans ?_
    have hpow : u ^ 12 ≤ (0.02 : ℝ) ^ 12 := by
      have : u ^ 12 = |u| ^ 12 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      rw [this]; exact pow_le_pow_left₀ (abs_nonneg u) (hu.trans hw_small) 12
    have hnum : (0.02 : ℝ) ^ 12 / ((12 : ℕ).factorial : ℝ) ≤ 1 / SR := by
      unfold SR S; norm_num [Nat.factorial]
    exact (div_le_div_of_nonneg_right hpow (by positivity)).trans hnum
  have hcoeff : |Iv.cosPS 5 u - evalZ (cosUnitTM wp).cs u| ≤
      (((List.range (DEG + 1)).foldl (fun acc k =>
        if k % 2 = 0 then acc + cdiv (wp.getD k 0) else acc) 0 : ℤ) : ℝ) / SR := by
    have hps_eq : Iv.cosPS 5 u =
        ∑ k ∈ Finset.range (DEG + 1),
          (if k % 2 = 0 then (if (k / 2) % 2 = 0 then (1 : ℝ) else -1) * (1 / (k.factorial : ℝ)) * u ^ k else 0) := by
      simp [Iv.cosPS, DEG, Finset.sum_range_succ, Nat.factorial]; ring
    have hev_eq : evalZ (cosUnitTM wp).cs u =
        ∑ k ∈ Finset.range (DEG + 1),
          (if k % 2 = 0 then (if (k / 2) % 2 = 0 then (1 : ℝ) else -1) * (((fdivBy S (k.factorial : ℤ) : ℤ) : ℝ) / SR) * u ^ k else 0) := by
      rw [evalZ_getD_sum (cosUnitTM wp).cs (DEG + 1) (by simp [cosUnitTM]) u]
      apply Finset.sum_congr rfl
      intro k hk
      have hlt : k < DEG + 1 := Finset.mem_range.mp hk
      by_cases he : k % 2 = 0
      · simp [cosUnitTM, List.getD_eq_getElem?_getD, hlt, he]
        by_cases h4 : (k / 2) % 2 = 0 <;> simp [h4]; ring
      · simp [cosUnitTM, List.getD_eq_getElem?_getD, hlt, he]
    have hbnd_eq : (((List.range (DEG + 1)).foldl (fun acc k =>
        if k % 2 = 0 then acc + cdiv (wp.getD k 0) else acc) 0 : ℤ) : ℝ) / SR =
        ∑ k ∈ Finset.range (DEG + 1),
          (if k % 2 = 0 then ((cdiv (wp.getD k 0) : ℤ) : ℝ) / SR else 0) := by
      have haux : ∀ (l : List ℕ) (acc : ℤ),
          ((l.foldl (fun a k => if k % 2 = 0 then a + cdiv (wp.getD k 0) else a) acc : ℤ) : ℝ) / SR =
          (acc : ℝ) / SR + (l.map (fun k => if k % 2 = 0 then ((cdiv (wp.getD k 0) : ℤ) : ℝ) / SR else 0)).sum := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons k ks ih =>
          intro acc; rw [List.foldl_cons, ih _, List.map_cons, List.sum_cons]
          by_cases he : k % 2 = 0
          · simp only [he, ite_true, Int.cast_add, add_div]; ring
          · simp only [he, ite_false, zero_add]
      rw [haux, Int.cast_zero, zero_div, zero_add, list_sum_range_eq]
    rw [hps_eq, hev_eq, hbnd_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk_le : k ≤ 2 * DEG := by have := Finset.mem_range.mp hk; omega
    by_cases he : k % 2 = 0
    · simp only [he, ite_true]
      have herr_c := fdivBy_S_err_le k
      have hsgn : |(if (k / 2) % 2 = 0 then (1 : ℝ) else -1)| = 1 := by
        by_cases h4 : (k / 2) % 2 = 0 <;> simp [h4]
      have hfac_eq :
          (if (k / 2) % 2 = 0 then (1 : ℝ) else -1) * (1 / (k.factorial : ℝ)) * u ^ k -
          (if (k / 2) % 2 = 0 then (1 : ℝ) else -1) * (((fdivBy S (k.factorial : ℤ) : ℤ) : ℝ) / SR) * u ^ k =
          (if (k / 2) % 2 = 0 then (1 : ℝ) else -1) * (1 / (k.factorial : ℝ) - ((fdivBy S (k.factorial : ℤ) : ℤ) : ℝ) / SR) * u ^ k := by ring
      rw [hfac_eq, abs_mul, abs_mul, hsgn, one_mul, abs_pow]
      have hpow : |u| ^ k ≤ ((wp.getD k 0 : ℤ) : ℝ) / SR :=
        (pow_le_pow_left₀ (abs_nonneg u) hu k).trans (hwp.2 k hk_le).2
      have hmul := mul_div_le_cdiv_div (a := 1) (b := wp.getD k 0)
        (abs_nonneg _) (by simpa using herr_c) (pow_nonneg (abs_nonneg u) k) hpow
      simpa only [one_mul, one_div] using hmul
    · simp [he]
  change |Real.cos u - evalZ (cosUnitTM wp).cs u| ≤ ((1 + _ : ℤ) : ℝ) / SR
  push_cast; rw [add_div]
  calc |Real.cos u - evalZ (cosUnitTM wp).cs u|
      = |(Real.cos u - Iv.cosPS 5 u) + (Iv.cosPS 5 u - evalZ (cosUnitTM wp).cs u)| := by congr 1; ring
    _ ≤ |Real.cos u - Iv.cosPS 5 u| + |Iv.cosPS 5 u - evalZ (cosUnitTM wp).cs u| := abs_add_le _ _
    _ ≤ _ := add_le_add htail hcoeff

theorem denotes_sinUnitTM {w : ℤ} {wp : List ℤ} (hwp : WPowOk w wp) (_hw : 0 ≤ w)
    (hw_small : (w : ℝ) / SR ≤ 0.02) :
    (sinUnitTM wp).Denotes ((w : ℝ) / SR) Real.sin := by
  have hrem_nn : 0 ≤ (sinUnitTM wp).rem := by
    unfold sinUnitTM
    have haux : ∀ (l : List ℕ) (acc : ℤ), 0 ≤ acc →
        0 ≤ l.foldl (fun a k => if k % 2 = 1 then a + cdiv (wp.getD k 0) else a) acc := by
      intro l; induction l with
      | nil => intro acc h; exact h
      | cons k ks ih =>
        intro acc h; rw [List.foldl_cons]; apply ih
        by_cases he : k % 2 = 1
        · rw [ite_eq_left he]
          have hwp_nn : 0 ≤ wp.getD k 0 := by
            by_cases hk : k ≤ 2 * DEG
            · exact (hwp.2 k hk).1
            · have hn : wp[k]? = none := List.getElem?_eq_none (by rw [hwp.1]; omega)
              simp [List.getD_eq_getElem?_getD, hn]
          have hc : 0 ≤ cdiv (wp.getD k 0) := cdivBy_nonneg (a := wp.getD k 0) hwp_nn S_pos
          linarith
        · rw [ite_eq_right he]; exact h
    linarith [haux (List.range (DEG + 1)) 0 le_rfl]
  refine ⟨hrem_nn, fun u hu => ?_⟩
  have hu1 : |u| ≤ 1 := hu.trans (by linarith)
  have htail : |Real.sin u - Iv.sinPS 4 u| ≤ 1 / SR := by
    refine (sin_err_le_11 hu1).trans ?_
    have hpow : |u| ^ 11 ≤ (0.02 : ℝ) ^ 11 := pow_le_pow_left₀ (abs_nonneg u) (hu.trans hw_small) 11
    have hnum : (0.02 : ℝ) ^ 11 / ((11 : ℕ).factorial : ℝ) ≤ 1 / SR := by
      unfold SR S; norm_num [Nat.factorial]
    exact (div_le_div_of_nonneg_right hpow (by positivity)).trans hnum
  have hcoeff : |Iv.sinPS 4 u - evalZ (sinUnitTM wp).cs u| ≤
      (((List.range (DEG + 1)).foldl (fun acc k =>
        if k % 2 = 1 then acc + cdiv (wp.getD k 0) else acc) 0 : ℤ) : ℝ) / SR := by
    have hps_eq : Iv.sinPS 4 u =
        ∑ k ∈ Finset.range (DEG + 1),
          (if k % 2 = 1 then (if ((k - 1) / 2) % 2 = 0 then (1 : ℝ) else -1) * (1 / (k.factorial : ℝ)) * u ^ k else 0) := by
      simp [Iv.sinPS, DEG, Finset.sum_range_succ, Nat.factorial]; ring
    have hev_eq : evalZ (sinUnitTM wp).cs u =
        ∑ k ∈ Finset.range (DEG + 1),
          (if k % 2 = 1 then (if ((k - 1) / 2) % 2 = 0 then (1 : ℝ) else -1) * (((fdivBy S (k.factorial : ℤ) : ℤ) : ℝ) / SR) * u ^ k else 0) := by
      rw [evalZ_getD_sum (sinUnitTM wp).cs (DEG + 1) (by simp [sinUnitTM]) u]
      apply Finset.sum_congr rfl
      intro k hk
      have hlt : k < DEG + 1 := Finset.mem_range.mp hk
      by_cases he : k % 2 = 1
      · simp [sinUnitTM, List.getD_eq_getElem?_getD, hlt, he]
        by_cases h4 : ((k - 1) / 2) % 2 = 0 <;> simp [h4]; ring
      · simp [sinUnitTM, List.getD_eq_getElem?_getD, hlt, he]
    have hbnd_eq : (((List.range (DEG + 1)).foldl (fun acc k =>
        if k % 2 = 1 then acc + cdiv (wp.getD k 0) else acc) 0 : ℤ) : ℝ) / SR =
        ∑ k ∈ Finset.range (DEG + 1),
          (if k % 2 = 1 then ((cdiv (wp.getD k 0) : ℤ) : ℝ) / SR else 0) := by
      have haux : ∀ (l : List ℕ) (acc : ℤ),
          ((l.foldl (fun a k => if k % 2 = 1 then a + cdiv (wp.getD k 0) else a) acc : ℤ) : ℝ) / SR =
          (acc : ℝ) / SR + (l.map (fun k => if k % 2 = 1 then ((cdiv (wp.getD k 0) : ℤ) : ℝ) / SR else 0)).sum := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons k ks ih =>
          intro acc; rw [List.foldl_cons, ih _, List.map_cons, List.sum_cons]
          by_cases he : k % 2 = 1
          · simp only [he, ite_true, Int.cast_add, add_div]; ring
          · simp only [he, ite_false, zero_add]
      rw [haux, Int.cast_zero, zero_div, zero_add, list_sum_range_eq]
    rw [hps_eq, hev_eq, hbnd_eq, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    have hk_le : k ≤ 2 * DEG := by have := Finset.mem_range.mp hk; omega
    by_cases he : k % 2 = 1
    · simp only [he, ite_true]
      have herr_c := fdivBy_S_err_le k
      have hsgn : |(if ((k - 1) / 2) % 2 = 0 then (1 : ℝ) else -1)| = 1 := by
        by_cases h4 : ((k - 1) / 2) % 2 = 0 <;> simp [h4]
      have hfac_eq :
          (if ((k - 1) / 2) % 2 = 0 then (1 : ℝ) else -1) * (1 / (k.factorial : ℝ)) * u ^ k -
          (if ((k - 1) / 2) % 2 = 0 then (1 : ℝ) else -1) * (((fdivBy S (k.factorial : ℤ) : ℤ) : ℝ) / SR) * u ^ k =
          (if ((k - 1) / 2) % 2 = 0 then (1 : ℝ) else -1) * (1 / (k.factorial : ℝ) - ((fdivBy S (k.factorial : ℤ) : ℤ) : ℝ) / SR) * u ^ k := by ring
      rw [hfac_eq, abs_mul, abs_mul, hsgn, one_mul, abs_pow]
      have hpow : |u| ^ k ≤ ((wp.getD k 0 : ℤ) : ℝ) / SR :=
        (pow_le_pow_left₀ (abs_nonneg u) hu k).trans (hwp.2 k hk_le).2
      have hmul := mul_div_le_cdiv_div (a := 1) (b := wp.getD k 0)
        (abs_nonneg _) (by simpa using herr_c) (pow_nonneg (abs_nonneg u) k) hpow
      simpa only [one_mul, one_div] using hmul
    · simp [he]
  change |Real.sin u - evalZ (sinUnitTM wp).cs u| ≤ ((1 + _ : ℤ) : ℝ) / SR
  push_cast; rw [add_div]
  calc |Real.sin u - evalZ (sinUnitTM wp).cs u|
      = |(Real.sin u - Iv.sinPS 4 u) + (Iv.sinPS 4 u - evalZ (sinUnitTM wp).cs u)| := by congr 1; ring
    _ ≤ |Real.sin u - Iv.sinPS 4 u| + |Iv.sinPS 4 u - evalZ (sinUnitTM wp).cs u| := abs_add_le _ _
    _ ≤ _ := add_le_add htail hcoeff

theorem denotes_cosSinShift {w : ℤ} {wp : List ℤ} (hwp : WPowOk w wp) (hw : 0 ≤ w)
    (hw_small : (w : ℝ) / SR ≤ 0.02) {m : ℝ} {cm sm : Iv}
    (hcm : cm.mem (Real.cos m)) (hsm : sm.mem (Real.sin m)) :
    let (ct, st) := cosSinShift wp cm sm
    ct.Denotes ((w : ℝ) / SR) (fun u => Real.cos (m + u)) ∧
    st.Denotes ((w : ℝ) / SR) (fun u => Real.sin (m + u)) := by
  have hcu := denotes_cosUnitTM hwp hw hw_small
  have hsu := denotes_sinUnitTM hwp hw hw_small
  have hcuL : (cosUnitTM wp).cs.length ≤ DEG + 1 := by simp [cosUnitTM]
  have hsuL : (sinUnitTM wp).cs.length ≤ DEG + 1 := by simp [sinUnitTM]
  have hcL : (constIv cm).cs.length ≤ DEG + 1 := by simp [constIv, pad]
  have hsL : (constIv sm).cs.length ≤ DEG + 1 := by simp [constIv, pad]
  have hc := denotes_constIv ((w : ℝ) / SR) hcm
  have hs := denotes_constIv ((w : ℝ) / SR) hsm
  constructor
  · have h := denotes_sub (mul_length wp _ _).le (mul_length wp _ _).le
      (denotes_mul hwp hw hcL hcuL hc hcu) (denotes_mul hwp hw hsL hsuL hs hsu)
    convert h using 1; ext u; exact Real.cos_add m u
  · have h := denotes_add (mul_length wp _ _).le (mul_length wp _ _).le
      (denotes_mul hwp hw hsL hcuL hs hcu) (denotes_mul hwp hw hcL hsuL hc hsu)
    convert h using 1; ext u; exact Real.sin_add m u

end TM

/-! ## 3. 一维标量 ODE 严格上下解比较定理 -/

theorem ode_lower_strict_Icc {f : ℝ → ℝ → ℝ} {x p p' : ℝ → ℝ} {a b : ℝ}
    (hinit : p a ≤ x a)
    (hx : ∀ g ∈ Icc a b, HasDerivAt x (f g (x g)) g)
    (hp : ∀ g ∈ Icc a b, HasDerivAt p (p' g) g)
    (hlt : ∀ g ∈ Icc a b, p' g < f g (p g)) :
    ∀ g ∈ Icc a b, p g ≤ x g := by
  by_contra hbad
  push Not at hbad
  obtain ⟨g0, hg0, hlt0⟩ := hbad
  let badSet : Set ℝ := {g ∈ Icc a b | x g < p g}
  have hne : badSet.Nonempty := ⟨g0, hg0, hlt0⟩
  have hbdd : BddBelow badSet := ⟨a, fun g hg => hg.1.1⟩
  set g1 := sInf badSet
  have hg1_a : a ≤ g1 := le_csInf hne (fun g hg => hg.1.1)
  have hg1_b : g1 ≤ b := (csInf_le hbdd ⟨hg0, hlt0⟩).trans hg0.2
  have hg1_mem : g1 ∈ Icc a b := ⟨hg1_a, hg1_b⟩
  have hcont_diff : ContinuousOn (fun g => x g - p g) (Icc a b) :=
    fun g hg => ((hx g hg).sub (hp g hg)).continuousAt.continuousWithinAt
  have hle_g1 : x g1 - p g1 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hnhd : ∀ᶠ g in 𝓝[Icc a b] g1, 0 < x g - p g :=
      (hcont_diff g1 hg1_mem).eventually (Ioi_mem_nhds hpos)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhd
    obtain ⟨g, hg_bad, hg_lt⟩ := exists_lt_of_csInf_lt hne (by linarith : g1 < g1 + δ)
    have hge_g1 : g1 ≤ g := csInf_le hbdd hg_bad
    have hmem_ball : g ∈ Metric.ball g1 δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    have : 0 < x g - p g := hball ⟨hmem_ball, hg_bad.1⟩
    linarith [hg_bad.2]
  have hge_g1 : 0 ≤ x g1 - p g1 := by
    rcases eq_or_lt_of_le hg1_a with heq | hgt
    · rw [← heq]; linarith
    · by_contra hneg
      push Not at hneg
      have hnhd : ∀ᶠ g in 𝓝[Icc a b] g1, x g - p g < 0 :=
        (hcont_diff g1 hg1_mem).eventually (Iio_mem_nhds hneg)
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhd
      set g' := max a (g1 - δ / 2)
      have hg'_mem : g' ∈ Icc a b := ⟨le_max_left _ _, (max_le hg1_a (by linarith)).trans hg1_b⟩
      have hg'_lt : g' < g1 := max_lt hgt (by linarith)
      have hmem_ball : g' ∈ Metric.ball g1 δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
        have : g1 - δ / 2 ≤ g' := le_max_right _ _
        linarith
      have : x g' - p g' < 0 := hball ⟨hmem_ball, hg'_mem⟩
      have hmem_bad : g' ∈ badSet := ⟨hg'_mem, by linarith⟩
      linarith [csInf_le hbdd hmem_bad]
  have heq_g1 : x g1 = p g1 := by linarith
  have hderiv_pos : 0 < f g1 (x g1) - p' g1 := by rw [heq_g1]; linarith [hlt g1 hg1_mem]
  have hd_g1 : HasDerivAt (fun g => x g - p g) (f g1 (x g1) - p' g1) g1 :=
    (hx g1 hg1_mem).sub (hp g1 hg1_mem)
  have hslope : Tendsto (slope (fun g => x g - p g) g1) (𝓝[≠] g1) (𝓝 (f g1 (x g1) - p' g1)) :=
    hasDerivAt_iff_tendsto_slope.mp hd_g1
  have hev_pos : ∀ᶠ g in 𝓝[≠] g1, 0 < slope (fun g => x g - p g) g1 g :=
    hslope.eventually (Ioi_mem_nhds hderiv_pos)
  obtain ⟨δ, hδ, hpos_sl⟩ := Metric.mem_nhdsWithin_iff.mp hev_pos
  obtain ⟨g, hg_bad, hg_lt⟩ := exists_lt_of_csInf_lt hne (by linarith : g1 < g1 + δ)
  have hge_g1' : g1 ≤ g := csInf_le hbdd hg_bad
  have hne_g1 : g ≠ g1 := by rintro rfl; linarith [hg_bad.2]
  have hgt_g1 : g1 < g := lt_of_le_of_ne hge_g1' hne_g1.symm
  have hmem_ball : g ∈ Metric.ball g1 δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]; linarith
  have hq : 0 < slope (fun g => x g - p g) g1 g := hpos_sl ⟨hmem_ball, hne_g1⟩
  rw [slope_def_field] at hq
  have hnum_pos : 0 < x g - p g - (x g1 - p g1) :=
    (div_pos_iff_of_pos_right (by linarith : 0 < g - g1)).mp hq
  linarith [hg_bad.2]

theorem ode_upper_strict_Icc {f : ℝ → ℝ → ℝ} {x q q' : ℝ → ℝ} {a b : ℝ}
    (hinit : x a ≤ q a)
    (hx : ∀ g ∈ Icc a b, HasDerivAt x (f g (x g)) g)
    (hq : ∀ g ∈ Icc a b, HasDerivAt q (q' g) g)
    (hgt : ∀ g ∈ Icc a b, f g (q g) < q' g) :
    ∀ g ∈ Icc a b, x g ≤ q g := by
  have h := ode_lower_strict_Icc (f := fun g y => -f g (-y))
    (x := fun g => -x g) (p := fun g => -q g) (p' := fun g => -q' g)
    (by linarith)
    (fun g hg => by convert (hx g hg).neg using 1; simp)
    (fun g hg => (hq g hg).neg)
    (fun g hg => by simp; linarith [hgt g hg])
  intro g hg; linarith [h g hg]

/-! ## 4. 精确整数证书数据（源自 `chart.py` L18–50）与内核验证 -/

structure SegCert where
  m : ℤ
  cm : Iv
  sm : Iv
  pLo : List ℤ
  pHi : List ℤ
deriving Repr, DecidableEq

def ULoZ : ℤ := 159349860184618149760
def UHiZ : ℤ := 159349860184618149764
def UIv : Iv := ⟨ULoZ, UHiZ⟩
noncomputable def ULoR : ℝ := (ULoZ : ℝ) / SR
noncomputable def UHiR : ℝ := (UHiZ : ℝ) / SR

def XLoZ : ℤ := 73908513321516064155
def XHiZ : ℤ := 73908513321516064176
def XIv : Iv := ⟨XLoZ, XHiZ⟩

def x0LoZ : ℤ := 87683692369486871575
def x0HiZ : ℤ := 87683692369486891575
def x0LoSW : Nat × Nat := (48078790463708524673, 48078790463708524675)
def x0HiSW : Nat × Nat := (48078790463708488197, 48078790463708488200)

def segA0Z : ℤ := -73910000000000000000
def segHZ : ℤ := 2851000000000000000
def segWZ : ℤ := 1425500000000000000
def wPowCeil : List ℤ := [100000000000000000000, 1425500000000000000, 20320502500000000, 289668763137500, 4129228218526, 58862148256, 839079924, 11961085, 170506, 2431, 35, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
def segs : List SegCert := [
  { m := -72484500000000000000, cm := ⟨74860219896801706353, 74860219896801706362⟩, sm := ⟨-66301941728749497626, -66301941728749497617⟩,
    pLo := [86590562759267703631, -76479266778417400183, 19881877640670832649, -7943709045202975852, 1241666589830176870, 2197615889530409639, -8136206338431388434, 33079704711482822394, -136457153938043962735, 596540454130134900385, -2693691552552231078772],
    pHi := [86590562759291560147, -76479266778124850733, 19881877642214964947, -7943709045202975852, 1241666589830176870, 2197615889530409639, -8136206338431388434, 33079704711482822394, -136457153938043962735, 596540454130134900385, -2693691552552231078772] },
  { m := -69633500000000000000, cm := ⟨76719810306208342480, 76719810306208342489⟩, sm := ⟨-64141022026308625038, -64141022026308625028⟩,
    pLo := [84426116027455049434, -75364850989696705251, 19208947665060887862, -7787373899564994881, 1477421438906880171, 1232788168839081377, -3767171713534701677, 13969524375619089269, -48280666459702957833, 181680898014667941057, -700858605895632093855],
    pHi := [84426116027489270996, -75364850989329021829, 19208947666834944798, -7787373899564994881, 1477421438906880171, 1232788168839081377, -3767171713534701677, 13969524375619089269, -48280666459702957833, 181680898014667941057, -700858605895632093855] },
  { m := -66782500000000000000, cm := ⟨78517045535530206031, 78517045535530206040⟩, sm := ⟨-61927970743206789996, -61927970743206789986⟩,
    pLo := [82292898081273220706, -74288405353963575171, 18550352077043891321, -7610335198323005960, 1616686481713485568, 776543624750367929, -1802028706276215304, 6798324385515759468, -19462493399727118093, 65173195345286673709, -218533303637326435731],
    pHi := [82292898081320310608, -74288405353493952607, 18550352079150086275, -7610335198323005960, 1616686481713485568, 776543624750367929, -1802028706276215304, 6798324385515759468, -19462493399727118093, 65173195345286673709, -218533303637326435731] },
  { m := -63931500000000000000, cm := ⟨80250464854795054182, 80250464854795054191⟩, sm := ⟨-59664586570169945520, -59664586570169945511⟩,
    pLo := [80189838467413123793, -73249069536671872432, 17907489081466454930, -7420352295873440505, 1710159110566777946, 563622624688110290, -786193698581402559, 3791642083983542532, -8518332645849661954, 26652107518677804667, -78005948709093896762],
    pHi := [80189838467476264199, -73249069536080090650, 17907489083965481044, -7420352295873440505, 1710159110566777946, 563622624688110290, -786193698581402559, 3791642083983542532, -8518332645849661954, 26652107518677804667, -78005948709093896762] },
  { m := -61080500000000000000, cm := ⟨81918659401371660681, 81918659401371660690⟩, sm := ⟨-57352709106737603450, -57352709106737603440⟩,
    pLo := [78115892246557081803, -72245918435923749651, 17281290864381873378, -7221029124111158644, 1783654888130656068, 484702837727122600, -180519687072845678, 2455127037536440927, -3806545622938696277, 12277637909941790553, -30742993592324781359],
    pHi := [78115892246640092579, -72245918435185083469, 17281290867349258402, -7221029124111158644, 1783654888130656068, 484702837727122600, -180519687072845678, 2455127037536440927, -3806545622938696277, 12277637909941790553, -30742993592324781359] },
  { m := -58229500000000000000, cm := ⟨83520273325044115883, 83520273325044115892⟩, sm := ⟨-54994217366100631719, -54994217366100631709⟩,
    pLo := [76070041543478747618, -71277980500006309480, 16672486440139384627, -7013711764605459359, 1852389637559065671, 491685665602729614, 243107472696006966, 1876690439849804621, -1511841180177184590, 6445628899704203697, -12851938065699905103],
    pHi := [76070041543586228066, -71277980499090553494, 16672486443668365853, -7013711764605459359, 1852389637559065671, 491685665602729614, 243107472696006966, 1876690439849804621, -1511841180177184590, 6445628899704203697, -12851938065699905103] },
  { m := -55378500000000000000, cm := ⟨85054004889999488641, 85054004889999488650⟩, sm := ⟨-52591028247905013498, -52591028247905013489⟩,
    pLo := [74051296752511985514, -70344244616882703380, 16081754702692600075, -6798313986646901198, 1926909691602870791, 563826705859646095, 594263290343427487, 1691307281001148962, -217101437136441764, 4000806278418009339, -5296202192958036071],
    pHi := [74051296752649487392, -70344244615752939554, 16081754706898032313, -6798313986646901198, 1926909691602870791, 563826705859646095, 594263290343427487, 1691307281001148962, -217101437136441764, 4000806278418009339, -5296202192958036071] },
  { m := -52527500000000000000, cm := ⟨86518607532833193051, 86518607532833193060⟩, sm := ⟨-50145094980262819958, -50145094980262819948⟩,
    pLo := [72058697655243037590, -69443659833490733532, 15509829508049178855, -6573671833355519465, 2015899329916710756, 694380435074204129, 934033114938827627, 1747162891847907572, 667228308264525749, 3062217006624622564, -1680827819785249653],
    pHi := [72058697655416277574, -69443659832101778938, 15509829513072633487, -6573671833355519465, 2015899329916710756, 694380435074204129, 934033114938827627, 1747162891847907572, 667228308264525749, 3062217006624622564, -1680827819785249653] },
  { m := -49676500000000000000, cm := ⟨87912890875712150191, 87912890875712150200⟩, sm := ⟨-47658405532236675635, -47658405532236675625⟩,
    pLo := [70091314625035532319, -68575129724935803026, 14957585608083881537, -6337660473437706629, 2127726325010242476, 885093572179721899, 1303693748733966665, 1985910038328817726, 1419498476982656200, 2898606894526675815, 380546990163535198],
    pHi := [70091314625253535955, -68575129723240987776, 14957585614069368749, -6337660473437706629, 2127726325010242476, 885093572179721899, 1303693748733966665, 1985910038328817726, 1419498476982656200, 2898606894526675815, 380546990163535198] },
  { m := -46825500000000000000, cm := ⟨89235721693872281363, 89235721693872281372⟩, sm := ⟨-45132980998087993561, -45132980998087993552⟩,
    pLo := [68148250060166527392, -67737502020778476129, 14426121094987153121, -6087168571236045474, 2271474754404122187, 1144087845186150229, 1738067686104430084, 2396649171319016465, 2196322927784181306, 3227284673562137758, 1880202146304634205],
    pHi := [68148250060439033530, -67737502018702892533, 14426121102176031905, -6087168571236045474, 2271474754404122187, 1144087845186150229, 1738067686104430084, 2396649171319016465, 2196322927784181306, 3227284673562137758, 1880202146304634205] },
  { m := -43974500000000000000, cm := ⟨90486024836663984565, 90486024836663984574⟩, sm := ⟨-42570873954602206699, -42570873954602206689⟩,
    pLo := [66228640180968140462, -66929553377700148012, 13916846700938890447, -5817966786608764350, 2457808846342450182, 1485439528666132325, 2272934725819917318, 2998220762139442752, 3110222165926346844, 3963113089526250801, 3294272477304342078],
    pHi := [66228640181307140486, -66929553375160310544, 13916846709598911619, -5817966786608764350, 2457808846342450182, 1485439528666132325, 2272934725819917318, 2998220762139442752, 3110222165926346844, 3963113089526250801, 3294272477304342078] },
  { m := -41123500000000000000, cm := ⟨91662784101397000736, 91662784101397000745⟩, sm := ⟨-39974166792826104334, -39974166792826104324⟩,
    pLo := [64331657337300823048, -66149968660222757694, 13431590527810697133, -5524478081852025655, 2699855972137122328, 1929807963147552535, 2950288598543882628, 3833785610631677343, 4266333151651237402, 5124661409996911091, 4906266002301101017],
    pHi := [64331657337720955694, -66149968657115494778, 13431590538275774407, -5524478081852025655, 2699855972137122328, 1929807963147552535, 2950288598543882628, 3833785610631677343, 4266333151651237402, 5124661409996911091, 4906266002301101017] },
  { m := -38272500000000000000, cm := ⟨92765043059274439145, 92765043059274439154⟩, sm := ⟨-37344970025573178975, -37344970025573178966⟩,
    pLo := [62456512997780275235, -65397313605119644348, 12972726924973024452, -5199439877457809253, 3014240435669964221, 2505911913436221550, 3823202394733401993, 4971754750823063449, 5783911537978990067, 6800497180359833448, 6937283607246516526],
    pHi := [62456512998299456009, -65397313601317060286, 12972726937661191092, -5199439877457809253, 3014240435669964221, 2505911913436221550, 3823202394733401993, 4971754750823063449, 5783911537978990067, 6800497180359833448, 6937283607246516526] },
  { m := -35421500000000000000, cm := ⟨93791905832744671651, 93791905832744671660⟩, sm := ⟨-34685420572072584291, -34685420572072584281⟩,
    pLo := [60602461631638898413, -64669999212139486885, 12543339695631987717, -4833434016521049203, 3422388720232321536, 3252879716689050128, 4961318678613194248, 6510933170946088503, 7812833371092666574, 9140415577721106539, 9601350802202206490],
    pHi := [60602461632279111681, -64669999207482512041, 12543339711068713377, -4833434016521049203, 3422388720232321536, 3252879716689050128, 4961318678613194248, 6510933170946088503, 7812833371092666574, 9140415577721106539, 9601350802202206490] },
  { m := -32570500000000000000, cm := ⟨94742537823639291369, 94742537823639291378⟩, sm := ⟨-31997680021155881403, -31997680021155881393⟩,
    pLo := [58768805750267116295, -63966235553148057246, 12147432472193100398, -4414246095774485009, 3952241605890790160, 4223647280688181158, 6457731087093866035, 8589294614266176705, 10549359819667339215, 12356707386696021632, 13123224879853418127],
    pHi := [58768805751055416055, -63966235547438157548, 12147432491041696964, -4414246095774485009, 3952241605890790160, 4223647280688181158, 6457731087093866035, 8589294614266176705, 10549359819667339215, 12356707386696021632, 13123224879853418127] },
  { m := -29719500000000000000, cm := ⟨95616166391505330658, 95616166391505330667⟩, sm := ⟨-29283932874393194694, -29283932874393194685⟩,
    pLo := [56954902452698927514, -63283971852680427363, 11790203097242639821, -3925998518114305535, 4640542424616358256, 5489703650391677934, 8437979954225485781, 11396416235521749264, 14252482455690412666, 16725784246934371396, 17721454454256671157],
    pHi := [56954902453668706958, -63283971845668904245, 11790203120344081639, -3925998518114305535, 4640542424616358256, 5489703650391677934, 8437979954225485781, 11396416235521749264, 14252482455690412666, 16725784246934371396, 17721454454256671157] }
]
def GGZ : ℤ := -28390762454500000000
def BBZ : ℤ := 71225316588500000000
def RBOXZ : ℤ := 2000000000000000
def RTIGHTZ : ℤ := 1250000000000
def J00Z : ℤ := 16650747500000000000000
def J01Z : ℤ := -14025272700000000000000
def J11Z : ℤ := 12237233400000000000000
def a0Iv : Iv := ⟨2935827648875996623, 2935827648875996644⟩
def aBIv : Iv := ⟨2935584494287820078, 2936070816546486662⟩
def h0Iv : Iv := ⟨-39898726485124003377, -39898726485124003356⟩
def hBIv : Iv := ⟨-39902969639712179922, -39894483317453513338⟩
def xg0Iv : Iv := ⟨56116097106812624813, 56116097107879647658⟩
def xh0Iv : Iv := ⟨63523474785338557461, 63523474785798316890⟩
def xgBIv : Iv := ⟨56114831408813113889, 56117362796487257135⟩
def xhBIv : Iv := ⟨63520667872048231374, 63526281642352396844⟩
def xg0SW : Nat × Nat := (82770668991974575218, 82770668992697985557)
def xh0SW : Nat × Nat := (77231911481835314459, 77231911482213467946)
def xgBSW : Nat × Nat := (82769810877924735605, 82771527084864643326)
def xhBSW : Nat × Nat := (77229602748534974330, 77234220091154799034)
def aTIv : Iv := ⟨2935827496900293376, 2935827800851705000⟩
def hTIv : Iv := ⟨-39898729137099706624, -39898723833148295000⟩
def xgTIv : Iv := ⟨56116096315754308190, 56116097898937960525⟩
def xhTIv : Iv := ⟨63523473031035469720, 63523476540101382388⟩
def xgTSW : Nat × Nat := (82770668455660128323, 82770669529012423948)
def xhTSW : Nat × Nat := (77231910038915839990, 77231912925132893885)

noncomputable def GGR : ℝ := (GGZ : ℝ) / SR
noncomputable def BBR : ℝ := (BBZ : ℝ) / SR
noncomputable def RBOXR : ℝ := (RBOXZ : ℝ) / SR
noncomputable def RTIGHTR : ℝ := (RTIGHTZ : ℝ) / SR
def g0Iv : Iv := Iv.ofIntScaled GGZ
def b0Iv : Iv := Iv.ofIntScaled BBZ
def gBIv : Iv := ⟨GGZ - RBOXZ, GGZ + RBOXZ⟩
def bBIv : Iv := ⟨BBZ - RBOXZ, BBZ + RBOXZ⟩
def gTIv : Iv := ⟨GGZ - RTIGHTZ, GGZ + RTIGHTZ⟩
def bTIv : Iv := ⟨BBZ - RTIGHTZ, BBZ + RTIGHTZ⟩

/-! ### 4.1 `wPowCeil`, Dottie `X`, 中央初值 `x₀` 内核检验 -/

def wPowCheck : Bool :=
  (wPowCeil.length == 2 * DEG + 1) &&
  (List.range (2 * DEG + 1)).all (fun k =>
    let v := wPowCeil.getD k 0
    (0 ≤ v) && (segWZ ^ k ≤ v * S ^ (k - 1) * (if k = 0 then S else 1)))

-- Note: clean check matching exact inequality (w/S)^k <= v/S <=> w^k <= v * S^(k-1) (for k >= 1), S <= v (for k = 0)
def wPowCheckExact : Bool :=
  (wPowCeil.length == 2 * DEG + 1) &&
  (List.range (2 * DEG + 1)).all (fun k =>
    let v := wPowCeil.getD k 0
    (0 ≤ v) && (if k = 0 then S ≤ v else segWZ ^ k ≤ v * S ^ (k - 1)))

theorem wPowCheckExact_true : wPowCheckExact = true := by decide

theorem wPowCeil_ok : TM.WPowOk segWZ wPowCeil := by
  have h := wPowCheckExact_true
  simp only [wPowCheckExact, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  refine ⟨h.1, fun k hk => ?_⟩
  have hk' := h.2 k (by omega)
  simp only [decide_eq_true_eq] at hk'
  refine ⟨hk'.1, ?_⟩
  by_cases h0 : k = 0
  · subst h0; simp only [ite_true] at hk'
    have h0v : S ≤ wPowCeil.getD 0 0 := of_decide_eq_true hk'.2
    rw [pow_zero]
    rw [show (1 : ℝ) = SR / SR by exact (div_self SR_ne).symm]
    exact div_le_div_of_nonneg_right (by change (S : ℝ) ≤ (wPowCeil.getD 0 0 : ℝ); exact_mod_cast h0v) SR_pos.le
  · rw [ite_eq_right h0] at hk'
    have hkv : segWZ ^ k ≤ wPowCeil.getD k 0 * S ^ (k - 1) := of_decide_eq_true hk'.2
    have h1 : (segWZ : ℝ) ^ k ≤ ((wPowCeil.getD k 0 : ℤ) : ℝ) * SR ^ (k - 1) := by
      have := (Int.cast_le (R := ℝ)).mpr hkv
      simpa [SR] using this
    rw [div_pow, div_le_div_iff₀ (pow_pos SR_pos k) SR_pos]
    have hpow : SR ^ k = SR ^ (k - 1) * SR := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hpow]
    nlinarith [SR_pos]

def dottieCheck : Bool :=
  (0 < XLoZ) && (XHiZ < S) &&
  (XLoZ < (Iv.cosMac (Iv.ofIntScaled XLoZ)).lo) &&
  ((Iv.cosMac (Iv.ofIntScaled XHiZ)).hi < XHiZ)

theorem dottieCheck_true : dottieCheck = true := by decide

/-- **Dottie 常数紧包围（零公理依赖核检 + 初等单调性）**：
    `X ∈ [73908513321516064155/10²⁰, 73908513321516064176/10²⁰]`（宽 `2.1×10⁻¹⁹`）。 -/
theorem dottie_X_tight {X : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X) :
    XIv.mem X := by
  have h0lo : (0 : ℤ) < XLoZ := by decide
  have hhiS : XHiZ < S := by decide
  have hlo_c : XLoZ < (Iv.cosMac (Iv.ofIntScaled XLoZ)).lo := by
    have hc := dottieCheck_true
    unfold dottieCheck at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.1.2
  have hhi_c : (Iv.cosMac (Iv.ofIntScaled XHiZ)).hi < XHiZ := by
    have hc := dottieCheck_true
    unfold dottieCheck at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hc.2
  have hlo_gt : 0 < Real.cos ((XLoZ : ℝ) / SR) - (XLoZ : ℝ) / SR := by
    have hm := Iv.mem_cosMac (Iv.mem_ofIntScaled XLoZ)
    have h1 : (XLoZ : ℝ) / SR < ((Iv.cosMac (Iv.ofIntScaled XLoZ)).lo : ℝ) / SR :=
      div_lt_div_of_pos_right (by exact_mod_cast hlo_c) SR_pos
    linarith [hm.1]
  have hhi_lt : Real.cos ((XHiZ : ℝ) / SR) - (XHiZ : ℝ) / SR < 0 := by
    have hm := Iv.mem_cosMac (Iv.mem_ofIntScaled XHiZ)
    have h1 : ((Iv.cosMac (Iv.ofIntScaled XHiZ)).hi : ℝ) / SR < (XHiZ : ℝ) / SR :=
      div_lt_div_of_pos_right (by exact_mod_cast hhi_c) SR_pos
    linarith [hm.2]
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
  have hanti : StrictAntiOn (fun t => Real.cos t - t) (Icc 0 1) := by
    intro a ha b hb hab
    have := Real.strictAntiOn_cos ⟨ha.1, by linarith [ha.2]⟩ ⟨hb.1, by linarith [hb.2]⟩ hab
    linarith
  have hXLo_mem : (XLoZ : ℝ) / SR ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by exact_mod_cast h0lo.le) SR_pos.le, ?_⟩
    rw [div_le_one SR_pos]
    have hle : XLoZ ≤ S := le_trans (by decide : XLoZ ≤ XHiZ) hhiS.le
    change (XLoZ : ℝ) ≤ (S : ℝ); exact_mod_cast hle
  have hXHi_mem : (XHiZ : ℝ) / SR ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by
      have hle : 0 ≤ XHiZ := le_trans h0lo.le (by decide : XLoZ ≤ XHiZ)
      exact_mod_cast hle) SR_pos.le, ?_⟩
    rw [div_le_one SR_pos]; change (XHiZ : ℝ) ≤ (S : ℝ); exact_mod_cast hhiS.le
  have hX0 : Real.cos X - X = 0 := by linarith
  constructor
  · by_contra hlt; push Not at hlt
    have := hanti.antitoneOn (Ioo_subset_Icc_self hX) hXLo_mem hlt.le
    linarith
  · by_contra hgt; push Not at hgt
    have := hanti.antitoneOn hXHi_mem (Ioo_subset_Icc_self hX) hgt.le
    linarith

/-- 中央初值 `odeK0 U (-X) x - (U * sin X - 1)` 分子差区间检验。 -/
def k0DiffIv (xVal : ℤ) (sw : Nat × Nat) : Iv :=
  let nx := Iv.neg XIv
  let c_nx := Iv.cosMac nx
  let s_nx := Iv.sinMacNeg nx
  let s_X := Iv.neg s_nx
  let x := Iv.ofIntScaled xVal
  let x2 := Iv.sq x
  let x3 := Iv.mul x2 x
  let omx2 := Iv.sub (Iv.ofIntScaled S) x2
  let rt : Iv := ⟨sw.1, sw.2⟩
  let rt3 := Iv.mul rt (Iv.mul rt rt)
  let num := Iv.add
    (Iv.sub (Iv.ofIntScaled S) (Iv.mul (Iv.ofIntScaled (2 * S)) x2))
    (Iv.mul UIv (Iv.add (Iv.mul x3 c_nx) (Iv.mul omx2 s_nx)))
  let rhs := Iv.sub (Iv.mul UIv s_X) (Iv.ofIntScaled S)
  Iv.sub num (Iv.mul rhs rt3)

def k0SWOk (xVal : ℤ) (sw : Nat × Nat) : Bool :=
  let omx2 := Iv.sub (Iv.ofIntScaled S) (Iv.sq (Iv.ofIntScaled xVal))
  (0 ≤ omx2.lo) &&
  ((sw.1 : ℤ) * (sw.1 : ℤ) ≤ omx2.lo * S) &&
  (omx2.hi * S ≤ (sw.2 : ℤ) * (sw.2 : ℤ))

def x0Check : Bool :=
  k0SWOk x0LoZ x0LoSW && k0SWOk x0HiZ x0HiSW &&
  (87500000000000000000 < x0LoZ) && (x0HiZ < 87900000000000000000) &&
  ((k0DiffIv x0LoZ x0LoSW).hi < 0) && (0 < (k0DiffIv x0HiZ x0HiSW).lo)

theorem x0Check_true : x0Check = true := by decide

private theorem mem_k0DiffIv {U X : ℝ} {xVal : ℤ} {sw : Nat × Nat}
    (hU : UIv.mem U) (hX : XIv.mem X) (hX_nn : 0 ≤ X)
    (hsw : k0SWOk xVal sw = true) :
    (k0DiffIv xVal sw).mem
      ((1 - 2 * ((xVal : ℝ) / SR) ^ 2 +
          U * (((xVal : ℝ) / SR) ^ 3 * Real.cos (-X) + (1 - ((xVal : ℝ) / SR) ^ 2) * Real.sin (-X))) -
        (U * Real.sin X - 1) * (Real.sqrt (1 - ((xVal : ℝ) / SR) ^ 2)) ^ 3) := by
  simp only [k0SWOk, Bool.and_eq_true, decide_eq_true_eq] at hsw
  have h1 : (Iv.ofIntScaled S).mem (1 : ℝ) := by
    have heq : (S : ℝ) / SR = 1 := by change SR / SR = 1; exact div_self SR_ne
    exact ⟨by change (S : ℝ) / SR ≤ 1; linarith, by change 1 ≤ (S : ℝ) / SR; linarith⟩
  have h2 : (Iv.ofIntScaled (2 * S)).mem (2 : ℝ) := by
    have heq : ((2 * S : ℤ) : ℝ) / SR = 2 := by rw [Int.cast_mul]; change 2 * SR / SR = 2; field_simp [SR_ne]
    exact ⟨by change ((2 * S : ℤ) : ℝ) / SR ≤ 2; linarith, by change 2 ≤ ((2 * S : ℤ) : ℝ) / SR; linarith⟩
  have hnx := Iv.mem_neg hX
  have hcnx := Iv.mem_cosMac hnx
  have hsnx := Iv.mem_sinMacNeg (by linarith) hnx
  have hsX : (Iv.neg (Iv.sinMacNeg (Iv.neg XIv))).mem (Real.sin X) := by
    have := Iv.mem_neg hsnx; rwa [Real.sin_neg, neg_neg] at this
  have hx := Iv.mem_ofIntScaled xVal
  have hx2 := Iv.mem_sq hx
  have hx3 : (Iv.mul (Iv.sq (Iv.ofIntScaled xVal)) (Iv.ofIntScaled xVal)).mem (((xVal : ℝ) / SR) ^ 3) := by
    have := Iv.mem_mul hx2 hx; rwa [show ((xVal : ℝ) / SR) ^ 2 * ((xVal : ℝ) / SR) = ((xVal : ℝ) / SR) ^ 3 by ring] at this
  have homx2 := Iv.mem_sub h1 hx2
  have hrt := Iv.mem_sqrtWith sw hsw.1.1 hsw.1.2 hsw.2 homx2
  have hrt3 : (Iv.mul ⟨sw.1, sw.2⟩ (Iv.mul ⟨sw.1, sw.2⟩ ⟨sw.1, sw.2⟩)).mem
      ((Real.sqrt (1 - ((xVal : ℝ) / SR) ^ 2)) ^ 3) := by
    have := Iv.mem_mul hrt (Iv.mem_mul hrt hrt)
    rwa [show Real.sqrt (1 - ((xVal : ℝ) / SR) ^ 2) *
      (Real.sqrt (1 - ((xVal : ℝ) / SR) ^ 2) * Real.sqrt (1 - ((xVal : ℝ) / SR) ^ 2)) =
      (Real.sqrt (1 - ((xVal : ℝ) / SR) ^ 2)) ^ 3 by ring] at this
  exact Iv.mem_sub
    (Iv.mem_add (Iv.mem_sub h1 (Iv.mem_mul h2 hx2))
      (Iv.mem_mul hU (Iv.mem_add (Iv.mem_mul hx3 hcnx) (Iv.mem_mul homx2 hsnx))))
    (Iv.mem_mul (Iv.mem_sub (Iv.mem_mul hU hsX) h1) hrt3)

/-- **中央初值 `x₀` 紧包围（零公理核检 + `odeK0` 严格单调性）**：
    `x₀ ∈ [87683692369486871575/10²⁰, 87683692369486891575/10²⁰]`（宽 `2.0×10⁻¹⁶`）。 -/
theorem central_x0_tight {U X x₀ : ℝ}
    (hU : UIv.mem U)
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hx₀ : x₀ ∈ Ioo (0.875 : ℝ) 0.879)
    (heq : odeK0 U (-X) x₀ = U * Real.sin X - 1) :
    (⟨x0LoZ, x0HiZ⟩ : Iv).mem x₀ := by
  have hc := x0Check_true
  simp only [x0Check, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hXt := dottie_X_tight hX hcosX
  have hXb := dottie_X_bounds hX hcosX
  have hU_wide : U ∈ Icc (1.593 : ℝ) 1.594 := by
    have hU1 : (ULoZ : ℝ) / SR ≤ U := hU.1
    have hU2 : U ≤ (UHiZ : ℝ) / SR := hU.2
    refine ⟨?_, ?_⟩
    · have : (1.593 : ℝ) ≤ (ULoZ : ℝ) / SR := by unfold ULoZ SR S; norm_num
      linarith
    · have : (UHiZ : ℝ) / SR ≤ (1.594 : ℝ) := by unfold UHiZ SR S; norm_num
      linarith
  have hg_mem : -X ∈ Icc (-0.742 : ℝ) (-0.736) := ⟨by linarith [hXb.2], by linarith [hXb.1]⟩
  have hderiv_pos : ∀ x ∈ Icc (0.875 : ℝ) 0.879,
      HasDerivAt (odeK0 U (-X)) (odeK0Dx U (-X) x) x ∧ 0 < odeK0Dx U (-X) x := by
    intro x hx
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hden := (central_local_box_bounds hU_wide hg_mem (x := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
    refine ⟨hasDerivAt_odeK0_x h1x, ?_⟩
    unfold odeK0Dx
    exact div_pos (by nlinarith [hx.1, hden]) (mul_pos (pow_pos h1x 2) (Real.sqrt_pos.mpr h1x))
  have hmono : StrictMonoOn (odeK0 U (-X)) (Icc 0.875 0.879) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0.875 0.879)
      (fun x hx => (hderiv_pos x hx).1.continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro x hx; rw [(hderiv_pos x (Ioo_subset_Icc_self hx)).1.deriv]
    exact (hderiv_pos x (Ioo_subset_Icc_self hx)).2
  have hlo_lt : odeK0 U (-X) ((x0LoZ : ℝ) / SR) < U * Real.sin X - 1 := by
    have hm := mem_k0DiffIv hU hXt hX.1.le hc.1.1.1.1.1
    have hneg : (k0DiffIv x0LoZ x0LoSW).hi / SR < (0 : ℝ) := by
      exact div_neg_of_neg_of_pos (by exact_mod_cast hc.1.2) SR_pos
    have hdiff : ((1 - 2 * ((x0LoZ : ℝ) / SR) ^ 2 +
          U * (((x0LoZ : ℝ) / SR) ^ 3 * Real.cos (-X) + (1 - ((x0LoZ : ℝ) / SR) ^ 2) * Real.sin (-X))) -
        (U * Real.sin X - 1) * (Real.sqrt (1 - ((x0LoZ : ℝ) / SR) ^ 2)) ^ 3) < 0 := by linarith [hm.2]
    have h1x : 0 < 1 - ((x0LoZ : ℝ) / SR) ^ 2 := by
      have : (0.875 : ℝ) < (x0LoZ : ℝ) / SR := by unfold x0LoZ SR S; norm_num
      have : (x0LoZ : ℝ) / SR < (0.879 : ℝ) := by unfold x0LoZ SR S; norm_num
      nlinarith
    unfold odeK0; rw [div_lt_iff₀ (pow_pos (Real.sqrt_pos.mpr h1x) 3)]; linarith
  have hhi_gt : U * Real.sin X - 1 < odeK0 U (-X) ((x0HiZ : ℝ) / SR) := by
    have hm := mem_k0DiffIv hU hXt hX.1.le hc.1.1.1.1.2
    have hpos : (0 : ℝ) < (k0DiffIv x0HiZ x0HiSW).lo / SR :=
      div_pos (by exact_mod_cast hc.2) SR_pos
    have hdiff : 0 < ((1 - 2 * ((x0HiZ : ℝ) / SR) ^ 2 +
          U * (((x0HiZ : ℝ) / SR) ^ 3 * Real.cos (-X) + (1 - ((x0HiZ : ℝ) / SR) ^ 2) * Real.sin (-X))) -
        (U * Real.sin X - 1) * (Real.sqrt (1 - ((x0HiZ : ℝ) / SR) ^ 2)) ^ 3) := by linarith [hm.1]
    have h1x : 0 < 1 - ((x0HiZ : ℝ) / SR) ^ 2 := by
      have : (0.875 : ℝ) < (x0HiZ : ℝ) / SR := by unfold x0HiZ SR S; norm_num
      have : (x0HiZ : ℝ) / SR < (0.879 : ℝ) := by unfold x0HiZ SR S; norm_num
      nlinarith
    unfold odeK0; rw [lt_div_iff₀ (pow_pos (Real.sqrt_pos.mpr h1x) 3)]; linarith
  have hlo_mem : (x0LoZ : ℝ) / SR ∈ Icc (0.875 : ℝ) 0.879 := by
    constructor <;> (unfold x0LoZ SR S; norm_num)
  have hhi_mem : (x0HiZ : ℝ) / SR ∈ Icc (0.875 : ℝ) 0.879 := by
    constructor <;> (unfold x0HiZ SR S; norm_num)
  constructor
  · by_contra hlt; push Not at hlt
    have := hmono.monotoneOn (Ioo_subset_Icc_self hx₀) hlo_mem hlt.le
    linarith
  · by_contra hgt; push Not at hgt
    have := hmono.monotoneOn hhi_mem (Ioo_subset_Icc_self hx₀) hgt.le
    linarith

/-! ### 4.2 16 段 Taylor 模型 ODE 严格验证（零外部假设） -/

def odeCheckDenF (sc : SegCert) (pcs : List ℤ) : TM × TM :=
  let (ct, st) := TM.cosSinShift wPowCeil sc.cm sc.sm
  let Ut := TM.constIv UIv
  let one := TM.const S
  let two := TM.const (2 * S)
  let three := TM.const (3 * S)
  let p : TM := ⟨pcs, 0⟩
  let dp := TM.deriv pcs
  let p2 := TM.mul wPowCeil p p
  let omp2 := TM.sub one p2
  let den := TM.sub
    (TM.add one (TM.mul wPowCeil two p2))
    (TM.mul wPowCeil Ut
      (TM.add (TM.mul wPowCeil (TM.mul wPowCeil three p) ct)
              (TM.mul wPowCeil omp2 st)))
  let num := TM.mul wPowCeil omp2
    (TM.sub one (TM.mul wPowCeil Ut (TM.add (TM.mul wPowCeil p ct) st)))
  (den, TM.sub (TM.mul wPowCeil dp den) num)

def checkSegBool (sc : SegCert) : Bool :=
  let (denLo, FLo) := odeCheckDenF sc sc.pLo
  let (denHi, FHi) := odeCheckDenF sc sc.pHi
  let cmOk := (sc.cm.lo ≤ (Iv.cosMac (Iv.ofIntScaled sc.m)).lo) &&
              ((Iv.cosMac (Iv.ofIntScaled sc.m)).hi ≤ sc.cm.hi)
  let smOk := (sc.sm.lo ≤ (Iv.sinMacNeg (Iv.ofIntScaled sc.m)).lo) &&
              ((Iv.sinMacNeg (Iv.ofIntScaled sc.m)).hi ≤ sc.sm.hi)
  (sc.pLo.length == DEG + 1) && (sc.pHi.length == DEG + 1) &&
  cmOk && smOk && (sc.m ≤ 0) &&
  (TM.upperBound wPowCeil denLo < 0) &&
  (TM.upperBound wPowCeil denHi < 0) &&
  (0 < TM.lowerBound wPowCeil FLo) &&
  (TM.upperBound wPowCeil FHi < 0)

def checkSegIdx (i : ℕ) : Bool :=
  match segs[i]? with
  | some sc => checkSegBool sc
  | none => false

def segChainOk : Bool :=
  (segs.length == 16) &&
  (match segs[0]? with
   | some s0 =>
     (s0.m - segWZ < -XHiZ) && (-XLoZ < s0.m + segWZ) &&
     ((evalZIv s0.pLo ⟨-XHiZ - s0.m, -XLoZ - s0.m⟩).hi < x0LoZ) &&
     (x0HiZ < (evalZIv s0.pHi ⟨-XHiZ - s0.m, -XLoZ - s0.m⟩).lo)
   | none => false) &&
  (List.range 15).all (fun i =>
    match segs[i]?, segs[i + 1]? with
    | some a, some b =>
      (a.m + segWZ == b.m - segWZ) &&
      ((evalZIv b.pLo ⟨-segWZ, -segWZ⟩).hi ≤ (evalZIv a.pLo ⟨segWZ, segWZ⟩).lo) &&
      ((evalZIv a.pHi ⟨segWZ, segWZ⟩).hi ≤ (evalZIv b.pHi ⟨-segWZ, -segWZ⟩).lo)
    | _, _ => false) &&
  (match segs[15]? with
   | some s15 => -28300000000000000000 ≤ s15.m + segWZ
   | none => false)

private theorem segChain_len_ok : segs.length = 16 := by rfl
set_option maxRecDepth 4096 in
private theorem segChain_0_ok :
    (match segs[0]? with
     | some s0 =>
       (s0.m - segWZ < -XHiZ) && (-XLoZ < s0.m + segWZ) &&
       ((evalZIv s0.pLo ⟨-XHiZ - s0.m, -XLoZ - s0.m⟩).hi < x0LoZ) &&
       (x0HiZ < (evalZIv s0.pHi ⟨-XHiZ - s0.m, -XLoZ - s0.m⟩).lo)
     | none => false) = true := by decide
private theorem segChain_15_ok :
    (match segs[15]? with
     | some s15 => -28300000000000000000 ≤ s15.m + segWZ
     | none => false) = true := by decide
private def segLinkOk (i : ℕ) : Bool :=
  match segs[i]?, segs[i + 1]? with
  | some a, some b =>
    (a.m + segWZ == b.m - segWZ) &&
    ((evalZIv b.pLo ⟨-segWZ, -segWZ⟩).hi ≤ (evalZIv a.pLo ⟨segWZ, segWZ⟩).lo) &&
    ((evalZIv a.pHi ⟨segWZ, segWZ⟩).hi ≤ (evalZIv b.pHi ⟨-segWZ, -segWZ⟩).lo)
  | _, _ => false

set_option maxRecDepth 4096 in
private theorem segLink_0 : segLinkOk 0 = true := by decide
set_option maxRecDepth 4096 in
private theorem segLink_1 : segLinkOk 1 = true := by decide
set_option maxRecDepth 4096 in
private theorem segLink_2 : segLinkOk 2 = true := by decide
set_option maxRecDepth 4096 in
private theorem segLink_3 : segLinkOk 3 = true := by decide
set_option maxRecDepth 4096 in
private theorem segLink_4 : segLinkOk 4 = true := by decide
set_option maxRecDepth 4096 in
private theorem segLink_5 : segLinkOk 5 = true := by decide
set_option maxRecDepth 4096 in
private theorem segLink_6 : segLinkOk 6 = true := by decide
set_option maxRecDepth 4096 in
private theorem segLink_7 : segLinkOk 7 = true := by decide
set_option maxRecDepth 4096 in
private theorem segLink_8 : segLinkOk 8 = true := by decide
set_option maxRecDepth 4096 in
private theorem segLink_9 : segLinkOk 9 = true := by decide
set_option maxRecDepth 4096 in
private theorem segLink_10 : segLinkOk 10 = true := by decide
set_option maxRecDepth 4096 in
private theorem segLink_11 : segLinkOk 11 = true := by decide
set_option maxRecDepth 4096 in
private theorem segLink_12 : segLinkOk 12 = true := by decide
set_option maxRecDepth 4096 in
private theorem segLink_13 : segLinkOk 13 = true := by decide
set_option maxRecDepth 4096 in
private theorem segLink_14 : segLinkOk 14 = true := by decide

theorem segChainOk_true : segChainOk = true := by
  have hall : (List.range 15).all segLinkOk = true := by
    rw [List.all_eq_true]
    intro i hi
    have hi' : i < 15 := List.mem_range.mp hi
    interval_cases i
    · exact segLink_0
    · exact segLink_1
    · exact segLink_2
    · exact segLink_3
    · exact segLink_4
    · exact segLink_5
    · exact segLink_6
    · exact segLink_7
    · exact segLink_8
    · exact segLink_9
    · exact segLink_10
    · exact segLink_11
    · exact segLink_12
    · exact segLink_13
    · exact segLink_14
  unfold segChainOk
  have h1 : (segs.length == 16) = true := beq_iff_eq.mpr segChain_len_ok
  rw [h1, segChain_0_ok, segChain_15_ok]
  simp only [Bool.true_and, Bool.and_true]
  exact hall
theorem seg0_ok : checkSegIdx 0 = true := by rfl
theorem seg1_ok : checkSegIdx 1 = true := by rfl
theorem seg2_ok : checkSegIdx 2 = true := by rfl
theorem seg3_ok : checkSegIdx 3 = true := by rfl
theorem seg4_ok : checkSegIdx 4 = true := by rfl
theorem seg5_ok : checkSegIdx 5 = true := by rfl
theorem seg6_ok : checkSegIdx 6 = true := by rfl
theorem seg7_ok : checkSegIdx 7 = true := by rfl
theorem seg8_ok : checkSegIdx 8 = true := by rfl
theorem seg9_ok : checkSegIdx 9 = true := by rfl
theorem seg10_ok : checkSegIdx 10 = true := by rfl
theorem seg11_ok : checkSegIdx 11 = true := by rfl
theorem seg12_ok : checkSegIdx 12 = true := by rfl
theorem seg13_ok : checkSegIdx 13 = true := by rfl
theorem seg14_ok : checkSegIdx 14 = true := by rfl
theorem seg15_ok : checkSegIdx 15 = true := by rfl

theorem all_segs_ok : ∀ i : ℕ, i < 16 → checkSegIdx i = true := by
  intro i hi
  interval_cases i
  · exact seg0_ok
  · exact seg1_ok
  · exact seg2_ok
  · exact seg3_ok
  · exact seg4_ok
  · exact seg5_ok
  · exact seg6_ok
  · exact seg7_ok
  · exact seg8_ok
  · exact seg9_ok
  · exact seg10_ok
  · exact seg11_ok
  · exact seg12_ok
  · exact seg13_ok
  · exact seg14_ok
  · exact seg15_ok

private theorem denotes_odeCheckDenF {U : ℝ} (hU : UIv.mem U)
    {sc : SegCert} {pcs : List ℤ} (hplen : pcs.length = DEG + 1)
    (hcm : sc.cm.mem (Real.cos ((sc.m : ℝ) / SR)))
    (hsm : sc.sm.mem (Real.sin ((sc.m : ℝ) / SR))) :
    let mR := (sc.m : ℝ) / SR
    let WR := (segWZ : ℝ) / SR
    let (den, F) := odeCheckDenF sc pcs
    den.Denotes WR (fun u => odeDen U (mR + u) (evalZ pcs u)) ∧
    F.Denotes WR (fun u => evalZ (derivZ pcs) u * odeDen U (mR + u) (evalZ pcs u) -
      odeNum U (mR + u) (evalZ pcs u)) ∧
    den.cs.length ≤ DEG + 1 ∧ F.cs.length ≤ DEG + 1 := by
  have hwp := wPowCeil_ok
  have hw_nn : (0 : ℤ) ≤ segWZ := by decide
  have hw_sm : (segWZ : ℝ) / SR ≤ 0.02 := by unfold segWZ SR S; norm_num
  have hcs := TM.denotes_cosSinShift hwp hw_nn hw_sm hcm hsm
  set ct := (TM.cosSinShift wPowCeil sc.cm sc.sm).1
  set st := (TM.cosSinShift wPowCeil sc.cm sc.sm).2
  have hctL : ct.cs.length ≤ DEG + 1 := by
    simp [ct, TM.cosSinShift, TM.sub, TM.pad]
  have hstL : st.cs.length ≤ DEG + 1 := by
    simp [st, TM.cosSinShift, TM.add, TM.pad]
  have h1 : (TM.const S).Denotes ((segWZ : ℝ) / SR) (fun _ => (1 : ℝ)) := by
    have := TM.denotes_const ((segWZ : ℝ) / SR) S
    have heq : (S : ℝ) / SR = 1 := by change SR / SR = 1; exact div_self SR_ne
    simpa [heq] using this
  have h2 : (TM.const (2 * S)).Denotes ((segWZ : ℝ) / SR) (fun _ => (2 : ℝ)) := by
    have := TM.denotes_const ((segWZ : ℝ) / SR) (2 * S)
    have heq : ((2 * S : ℤ) : ℝ) / SR = 2 := by rw [Int.cast_mul]; change (2 : ℝ) * SR / SR = 2; field_simp [SR_ne]
    exact heq ▸ this
  have h3 : (TM.const (3 * S)).Denotes ((segWZ : ℝ) / SR) (fun _ => (3 : ℝ)) := by
    have := TM.denotes_const ((segWZ : ℝ) / SR) (3 * S)
    have heq : ((3 * S : ℤ) : ℝ) / SR = 3 := by rw [Int.cast_mul]; change (3 : ℝ) * SR / SR = 3; field_simp [SR_ne]
    exact heq ▸ this
  have hUt := TM.denotes_constIv ((segWZ : ℝ) / SR) hU
  have h1L : (TM.const S).cs.length ≤ DEG + 1 := by simp [TM.const, TM.pad]
  have h2L : (TM.const (2 * S)).cs.length ≤ DEG + 1 := by simp [TM.const, TM.pad]
  have h3L : (TM.const (3 * S)).cs.length ≤ DEG + 1 := by simp [TM.const, TM.pad]
  have hUtL : (TM.constIv UIv).cs.length ≤ DEG + 1 := by simp [TM.constIv, TM.pad]
  have hp : (⟨pcs, 0⟩ : TM).Denotes ((segWZ : ℝ) / SR) (evalZ pcs) := ⟨le_rfl, fun u _ => by simp⟩
  have hdp := TM.denotes_deriv ((segWZ : ℝ) / SR) pcs hplen.le
  have hdpL : (TM.deriv pcs).cs.length ≤ DEG + 1 := by simp [TM.deriv, TM.pad]
  have hp2 := TM.denotes_mul hwp hw_nn hplen.le hplen.le hp hp
  have hp2L : (TM.mul wPowCeil ⟨pcs, 0⟩ ⟨pcs, 0⟩).cs.length ≤ DEG + 1 := (TM.mul_length _ _ _).le
  have homp2 := TM.denotes_sub h1L hp2L h1 hp2
  have homp2L : (TM.sub (TM.const S) (TM.mul wPowCeil ⟨pcs, 0⟩ ⟨pcs, 0⟩)).cs.length ≤ DEG + 1 := by
    simp [TM.sub, TM.pad]
  have h3p := TM.denotes_mul hwp hw_nn h3L hplen.le h3 hp
  have h3p_ct := TM.denotes_mul hwp hw_nn (TM.mul_length _ _ _).le hctL h3p hcs.1
  have homp2_st := TM.denotes_mul hwp hw_nn homp2L hstL homp2 hcs.2
  have hden_sum := TM.denotes_add (TM.mul_length _ _ _).le (TM.mul_length _ _ _).le h3p_ct homp2_st
  have hden_sumL : (TM.add (TM.mul wPowCeil (TM.mul wPowCeil (TM.const (3 * S)) ⟨pcs, 0⟩) ct)
      (TM.mul wPowCeil (TM.sub (TM.const S) (TM.mul wPowCeil ⟨pcs, 0⟩ ⟨pcs, 0⟩)) st)).cs.length ≤ DEG + 1 := by
    simp [TM.add, TM.pad]
  have hU_sum := TM.denotes_mul hwp hw_nn hUtL hden_sumL hUt hden_sum
  have h2p2 := TM.denotes_mul hwp hw_nn h2L hp2L h2 hp2
  have h1_2p2 := TM.denotes_add h1L (TM.mul_length _ _ _).le h1 h2p2
  have h1_2p2L : (TM.add (TM.const S) (TM.mul wPowCeil (TM.const (2 * S)) (TM.mul wPowCeil ⟨pcs, 0⟩ ⟨pcs, 0⟩))).cs.length ≤ DEG + 1 := by
    simp [TM.add, TM.pad]
  have hden_tm := TM.denotes_sub h1_2p2L (TM.mul_length _ _ _).le h1_2p2 hU_sum
  have hden_fn : (fun u => (1 + 2 * (evalZ pcs u * evalZ pcs u)) -
      U * (3 * evalZ pcs u * Real.cos ((sc.m : ℝ) / SR + u) +
        (1 - evalZ pcs u * evalZ pcs u) * Real.sin ((sc.m : ℝ) / SR + u))) =
      (fun u => odeDen U ((sc.m : ℝ) / SR + u) (evalZ pcs u)) := by
    ext u; unfold odeDen; ring
  have hden : (odeCheckDenF sc pcs).1.Denotes ((segWZ : ℝ) / SR)
      (fun u => odeDen U ((sc.m : ℝ) / SR + u) (evalZ pcs u)) := by
    rw [← hden_fn]; exact hden_tm
  have hdenL : (odeCheckDenF sc pcs).1.cs.length ≤ DEG + 1 := by
    simp [odeCheckDenF, TM.sub, TM.pad]
  have hpct := TM.denotes_mul hwp hw_nn hplen.le hctL hp hcs.1
  have hpct_st := TM.denotes_add (TM.mul_length _ _ _).le hstL hpct hcs.2
  have hpct_stL : (TM.add (TM.mul wPowCeil ⟨pcs, 0⟩ ct) st).cs.length ≤ DEG + 1 := by
    simp [TM.add, TM.pad]
  have hU_ps := TM.denotes_mul hwp hw_nn hUtL hpct_stL hUt hpct_st
  have h1_Ups := TM.denotes_sub h1L (TM.mul_length _ _ _).le h1 hU_ps
  have h1_UpsL : (TM.sub (TM.const S) (TM.mul wPowCeil (TM.constIv UIv) (TM.add (TM.mul wPowCeil ⟨pcs, 0⟩ ct) st))).cs.length ≤ DEG + 1 := by
    simp [TM.sub, TM.pad]
  have hnum_tm := TM.denotes_mul hwp hw_nn homp2L h1_UpsL homp2 h1_Ups
  have hnum_fn : (fun u => (1 - evalZ pcs u * evalZ pcs u) *
      (1 - U * (evalZ pcs u * Real.cos ((sc.m : ℝ) / SR + u) + Real.sin ((sc.m : ℝ) / SR + u)))) =
      (fun u => odeNum U ((sc.m : ℝ) / SR + u) (evalZ pcs u)) := by
    ext u; unfold odeNum; ring
  have hnum : (TM.mul wPowCeil (TM.sub (TM.const S) (TM.mul wPowCeil ⟨pcs, 0⟩ ⟨pcs, 0⟩))
      (TM.sub (TM.const S) (TM.mul wPowCeil (TM.constIv UIv) (TM.add (TM.mul wPowCeil ⟨pcs, 0⟩ ct) st)))).Denotes
      ((segWZ : ℝ) / SR) (fun u => odeNum U ((sc.m : ℝ) / SR + u) (evalZ pcs u)) := by
    rw [← hnum_fn]; exact hnum_tm
  have hdp_den := TM.denotes_mul hwp hw_nn hdpL hdenL hdp hden
  have hF := TM.denotes_sub (TM.mul_length _ _ _).le (TM.mul_length _ _ _).le hdp_den hnum
  have hFL : (odeCheckDenF sc pcs).2.cs.length ≤ DEG + 1 := by
    simp [odeCheckDenF, TM.sub, TM.pad]
  exact ⟨hden, hF, hdenL, hFL⟩

private theorem seg_bracket {U : ℝ} (hU : UIv.mem U) {sc : SegCert}
    (hok : checkSegBool sc = true) {x : ℝ → ℝ} {a b : ℝ}
    (ha_ge : ((sc.m - segWZ : ℤ) : ℝ) / SR ≤ a)
    (hb_le : b ≤ ((sc.m + segWZ : ℤ) : ℝ) / SR)
    (hinitLo : evalZ sc.pLo (a - (sc.m : ℝ) / SR) ≤ x a)
    (hinitHi : x a ≤ evalZ sc.pHi (a - (sc.m : ℝ) / SR))
    (hx : ∀ g ∈ Icc a b, HasDerivAt x (odeR U g (x g)) g) :
    ∀ g ∈ Icc a b,
      evalZ sc.pLo (g - (sc.m : ℝ) / SR) ≤ x g ∧
      x g ≤ evalZ sc.pHi (g - (sc.m : ℝ) / SR) := by
  simp only [checkSegBool, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨hpl, hph⟩, ⟨hcml, hcmh⟩⟩, ⟨hsml, hsmh⟩⟩, hm0⟩, hdl⟩, hdh⟩, hfl⟩, hfh⟩
  have hm_np : (sc.m : ℝ) / SR ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm0) SR_pos.le
  have hcm := Iv.mem_mono (Iv.mem_cosMac (Iv.mem_ofIntScaled sc.m)) hcml hcmh
  have hsm := Iv.mem_mono (Iv.mem_sinMacNeg hm_np (Iv.mem_ofIntScaled sc.m)) hsml hsmh
  have hLo := denotes_odeCheckDenF hU hpl hcm hsm
  have hHi := denotes_odeCheckDenF hU hph hcm hsm
  dsimp only at hLo hHi
  have hwp := wPowCeil_ok
  have hu_bound : ∀ g ∈ Icc a b, |g - (sc.m : ℝ) / SR| ≤ (segWZ : ℝ) / SR := by
    intro g hg
    have h1 : ((sc.m - segWZ : ℤ) : ℝ) / SR = (sc.m : ℝ) / SR - (segWZ : ℝ) / SR := by push_cast; ring
    have h2 : ((sc.m + segWZ : ℤ) : ℝ) / SR = (sc.m : ℝ) / SR + (segWZ : ℝ) / SR := by push_cast; ring
    rw [abs_le]; constructor <;> linarith [hg.1, hg.2]
  have hlo_ineq : ∀ g ∈ Icc a b,
      evalZ (derivZ sc.pLo) (g - (sc.m : ℝ) / SR) < odeR U g (evalZ sc.pLo (g - (sc.m : ℝ) / SR)) := by
    intro g hg
    set u := g - (sc.m : ℝ) / SR
    have hu := hu_bound g hg
    have hgu : (sc.m : ℝ) / SR + u = g := by dsimp [u]; ring
    have hden_neg : odeDen U g (evalZ sc.pLo u) < 0 := by
      have hub := TM.le_upperBound hwp hLo.2.2.1 hLo.1 hu
      rw [hgu] at hub
      change odeDen U g (evalZ sc.pLo u) ≤ ((TM.upperBound wPowCeil (odeCheckDenF sc sc.pLo).1 : ℤ) : ℝ) / SR at hub
      have : ((TM.upperBound wPowCeil (odeCheckDenF sc sc.pLo).1 : ℤ) : ℝ) / SR < 0 :=
        div_neg_of_neg_of_pos (by exact_mod_cast hdl) SR_pos
      linarith
    have hF_pos : 0 < evalZ (derivZ sc.pLo) u * odeDen U g (evalZ sc.pLo u) - odeNum U g (evalZ sc.pLo u) := by
      have hlb := TM.lowerBound_le hwp hLo.2.2.2 hLo.2.1 hu
      rw [hgu] at hlb
      change ((TM.lowerBound wPowCeil (odeCheckDenF sc sc.pLo).2 : ℤ) : ℝ) / SR ≤
        evalZ (derivZ sc.pLo) u * odeDen U g (evalZ sc.pLo u) - odeNum U g (evalZ sc.pLo u) at hlb
      have : 0 < ((TM.lowerBound wPowCeil (odeCheckDenF sc sc.pLo).2 : ℤ) : ℝ) / SR :=
        div_pos (by exact_mod_cast hfl) SR_pos
      linarith
    unfold odeR; exact (lt_div_iff_of_neg hden_neg).mpr (by linarith)
  have hhi_ineq : ∀ g ∈ Icc a b,
      odeR U g (evalZ sc.pHi (g - (sc.m : ℝ) / SR)) < evalZ (derivZ sc.pHi) (g - (sc.m : ℝ) / SR) := by
    intro g hg
    set u := g - (sc.m : ℝ) / SR
    have hu := hu_bound g hg
    have hgu : (sc.m : ℝ) / SR + u = g := by dsimp [u]; ring
    have hden_neg : odeDen U g (evalZ sc.pHi u) < 0 := by
      have hub := TM.le_upperBound hwp hHi.2.2.1 hHi.1 hu
      rw [hgu] at hub
      change odeDen U g (evalZ sc.pHi u) ≤ ((TM.upperBound wPowCeil (odeCheckDenF sc sc.pHi).1 : ℤ) : ℝ) / SR at hub
      have : ((TM.upperBound wPowCeil (odeCheckDenF sc sc.pHi).1 : ℤ) : ℝ) / SR < 0 :=
        div_neg_of_neg_of_pos (by exact_mod_cast hdh) SR_pos
      linarith
    have hF_neg : evalZ (derivZ sc.pHi) u * odeDen U g (evalZ sc.pHi u) - odeNum U g (evalZ sc.pHi u) < 0 := by
      have hub := TM.le_upperBound hwp hHi.2.2.2 hHi.2.1 hu
      rw [hgu] at hub
      change evalZ (derivZ sc.pHi) u * odeDen U g (evalZ sc.pHi u) - odeNum U g (evalZ sc.pHi u) ≤
        ((TM.upperBound wPowCeil (odeCheckDenF sc sc.pHi).2 : ℤ) : ℝ) / SR at hub
      have : ((TM.upperBound wPowCeil (odeCheckDenF sc sc.pHi).2 : ℤ) : ℝ) / SR < 0 :=
        div_neg_of_neg_of_pos (by exact_mod_cast hfh) SR_pos
      linarith
    unfold odeR; exact (div_lt_iff_of_neg hden_neg).mpr (by linarith)
  have hpLo_d : ∀ g ∈ Icc a b, HasDerivAt (fun t => evalZ sc.pLo (t - (sc.m : ℝ) / SR))
      (evalZ (derivZ sc.pLo) (g - (sc.m : ℝ) / SR)) g := fun g _ => by
    have hsub : HasDerivAt (fun t => t - (sc.m : ℝ) / SR) 1 g :=
      ((hasDerivAt_id g).sub (hasDerivAt_const g _)).congr_deriv (by ring)
    exact (HasDerivAt.comp (h := fun t => t - (sc.m : ℝ) / SR) (h₂ := evalZ sc.pLo) g
      (hasDerivAt_evalZ sc.pLo (g - (sc.m : ℝ) / SR)) hsub).congr_deriv (by ring)
  have hpHi_d : ∀ g ∈ Icc a b, HasDerivAt (fun t => evalZ sc.pHi (t - (sc.m : ℝ) / SR))
      (evalZ (derivZ sc.pHi) (g - (sc.m : ℝ) / SR)) g := fun g _ => by
    have hsub : HasDerivAt (fun t => t - (sc.m : ℝ) / SR) 1 g :=
      ((hasDerivAt_id g).sub (hasDerivAt_const g _)).congr_deriv (by ring)
    exact (HasDerivAt.comp (h := fun t => t - (sc.m : ℝ) / SR) (h₂ := evalZ sc.pHi) g
      (hasDerivAt_evalZ sc.pHi (g - (sc.m : ℝ) / SR)) hsub).congr_deriv (by ring)
  intro g hg
  exact ⟨ode_lower_strict_Icc hinitLo hx hpLo_d hlo_ineq g hg,
         ode_upper_strict_Icc hinitHi hx hpHi_d hhi_ineq g hg⟩

/-- **核心定理 A（16 段 ODE 紧包围，适用于任意真实 ODE 解 `x`）**：
    对 `U ∈ [ULo, UHi]`、Dottie `X`、中央初值 `x₀` 与任意满足 `x(-X) = x₀`、
    `x' = odeR U g (x g)` 于 `[-X, -0.283]` 的函数 `x`，
    `x` 处处落入 16 段 `10` 阶上下解多项式 `[pLo, pHi]` 之间（末端宽 `≤ 1.07×10⁻¹¹`）！ -/
theorem ode_x_tight_enclosure {U X x₀ : ℝ} {x : ℝ → ℝ}
    (hU : UIv.mem U)
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hx₀ : x₀ ∈ Ioo (0.875 : ℝ) 0.879)
    (hx₀_eq : odeK0 U (-X) x₀ = U * Real.sin X - 1)
    (hx_init : x (-X) = x₀)
    (hx_ode : ∀ g ∈ Icc (-X) (-0.283 : ℝ), HasDerivAt x (odeR U g (x g)) g) :
    ∀ (i : ℕ) (sc : SegCert), segs[i]? = some sc →
      ∀ g ∈ Icc (max (-X) (((sc.m - segWZ : ℤ) : ℝ) / SR))
                (min (-0.283 : ℝ) (((sc.m + segWZ : ℤ) : ℝ) / SR)),
        evalZ sc.pLo (g - (sc.m : ℝ) / SR) ≤ x g ∧
        x g ≤ evalZ sc.pHi (g - (sc.m : ℝ) / SR) := by
  have hXt := dottie_X_tight hX hcosX
  have hx0t := central_x0_tight hU hX hcosX hx₀ hx₀_eq
  have hchain := segChainOk_true
  simp only [segChainOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at hchain
  -- Helper: prove segment i bracket assuming right endpoint of i-1 (or -X for i=0) is bracketed
  have hseg_ind : ∀ i : ℕ, i < 16 → ∀ sc : SegCert, segs[i]? = some sc →
      ∀ g ∈ Icc (max (-X) (((sc.m - segWZ : ℤ) : ℝ) / SR))
                (min (-0.283 : ℝ) (((sc.m + segWZ : ℤ) : ℝ) / SR)),
        evalZ sc.pLo (g - (sc.m : ℝ) / SR) ≤ x g ∧
        x g ≤ evalZ sc.pHi (g - (sc.m : ℝ) / SR) := by
    intro i
    induction i with
    | zero =>
      intro _ sc hsc g hg
      have hs0 := hchain.1.1.2
      rw [hsc] at hs0; dsimp only at hs0
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs0
      have hstart_le : ((sc.m - segWZ : ℤ) : ℝ) / SR ≤ -X := by
        have : ((sc.m - segWZ : ℤ) : ℝ) / SR < ((-XHiZ : ℤ) : ℝ) / SR :=
          div_lt_div_of_pos_right (by exact_mod_cast hs0.1.1.1) SR_pos
        rw [Int.cast_neg, neg_div] at this
        have hX2 : X ≤ (XHiZ : ℝ) / SR := hXt.2
        linarith
      have hmax_eq : max (-X) (((sc.m - segWZ : ℤ) : ℝ) / SR) = -X := max_eq_left hstart_le
      have hu_init : (⟨-XHiZ - sc.m, -XLoZ - sc.m⟩ : Iv).mem (-X - (sc.m : ℝ) / SR) := by
        have hX1 : (XLoZ : ℝ) / SR ≤ X := hXt.1
        have hX2 : X ≤ (XHiZ : ℝ) / SR := hXt.2
        constructor <;> (push_cast; rw [sub_div, neg_div]; linarith)
      have hinitLo : evalZ sc.pLo (-X - (sc.m : ℝ) / SR) ≤ x (-X) := by
        have hm := mem_evalZIv sc.pLo _ hu_init
        have hlt : ((evalZIv sc.pLo ⟨-XHiZ - sc.m, -XLoZ - sc.m⟩).hi : ℝ) / SR < (x0LoZ : ℝ) / SR :=
          div_lt_div_of_pos_right (by exact_mod_cast hs0.1.2) SR_pos
        rw [hx_init]; linarith [hm.2, hx0t.1]
      have hinitHi : x (-X) ≤ evalZ sc.pHi (-X - (sc.m : ℝ) / SR) := by
        have hm := mem_evalZIv sc.pHi _ hu_init
        have hlt : (x0HiZ : ℝ) / SR < ((evalZIv sc.pHi ⟨-XHiZ - sc.m, -XLoZ - sc.m⟩).lo : ℝ) / SR :=
          div_lt_div_of_pos_right (by exact_mod_cast hs0.2) SR_pos
        rw [hx_init]; linarith [hm.1, hx0t.2]
      have hok : checkSegBool sc = true := by
        have := all_segs_ok 0 (by decide); unfold checkSegIdx at this; rwa [hsc] at this
      have hb := seg_bracket hU hok hstart_le (min_le_right _ _) hinitLo hinitHi
        (fun t ht => hx_ode t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩)
      rw [hmax_eq] at hg
      exact hb g hg
    | succ i ih =>
      intro hi sc hsc g hg
      have hilen : i < segs.length := by rw [hchain.1.1.1]; omega
      obtain ⟨prev, hprev⟩ : ∃ prev, segs[i]? = some prev := ⟨segs[i], List.getElem?_eq_getElem hilen⟩
      have hlink := hchain.1.2 i (by omega)
      rw [hprev, hsc] at hlink; dsimp only at hlink
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlink
      have hpt_eq : ((prev.m + segWZ : ℤ) : ℝ) / SR = ((sc.m - segWZ : ℤ) : ℝ) / SR := by
        rw [hlink.1.1]
      have hX_le_pt : -X ≤ ((prev.m + segWZ : ℤ) : ℝ) / SR := by
        have hs0_len : 0 < segs.length := by rw [hchain.1.1.1]; omega
        have hle_j : ∀ j : ℕ, j < 16 →
            ∀ s0 sj, segs[0]? = some s0 → segs[j]? = some sj → s0.m + segWZ ≤ sj.m + segWZ := by
          intro j; induction j with
          | zero => intro _ s0 sj h0 hj; rw [h0] at hj; cases hj; exact le_rfl
          | succ j ihj =>
            intro hj_lt s0 sj h0 hjj
            have hjl : j < segs.length := by rw [hchain.1.1.1]; omega
            obtain ⟨sm, hsm⟩ : ∃ sm, segs[j]? = some sm := ⟨segs[j], List.getElem?_eq_getElem hjl⟩
            have hl := hchain.1.2 j (by omega); rw [hsm, hjj] at hl; dsimp only at hl
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
            have hw : 0 ≤ segWZ := by decide
            linarith [ihj (by omega) s0 sm h0 hsm, hl.1.1]
        obtain ⟨s0, hs0⟩ : ∃ s0, segs[0]? = some s0 := ⟨segs[0], List.getElem?_eq_getElem hs0_len⟩
        have h0c := hchain.1.1.2; rw [hs0] at h0c; dsimp only at h0c
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h0c
        have h1 : -X < ((s0.m + segWZ : ℤ) : ℝ) / SR := by
          have : ((-XLoZ : ℤ) : ℝ) / SR < ((s0.m + segWZ : ℤ) : ℝ) / SR :=
            div_lt_div_of_pos_right (by exact_mod_cast h0c.1.1.2) SR_pos
          rw [Int.cast_neg, neg_div] at this
          have hX1 : (XLoZ : ℝ) / SR ≤ X := hXt.1
          linarith
        have h2 : s0.m + segWZ ≤ prev.m + segWZ := hle_j i (by omega) s0 prev hs0 hprev
        exact h1.le.trans (div_le_div_of_nonneg_right (by exact_mod_cast h2) SR_pos.le)
      have hpt_le_end : ((sc.m - segWZ : ℤ) : ℝ) / SR ≤ (-0.283 : ℝ) := by
        have h1 : ((sc.m - segWZ : ℤ) : ℝ) / SR ≤ g := (le_max_right _ _).trans hg.1
        have h2 : g ≤ -0.283 := hg.2.trans (min_le_left _ _)
        exact h1.trans h2
      have hpt_in_prev : ((prev.m + segWZ : ℤ) : ℝ) / SR ∈
          Icc (max (-X) (((prev.m - segWZ : ℤ) : ℝ) / SR))
              (min (-0.283 : ℝ) (((prev.m + segWZ : ℤ) : ℝ) / SR)) := by
        refine ⟨max_le hX_le_pt ?_, le_min (hpt_eq.symm ▸ hpt_le_end) le_rfl⟩
        have hw0 : 0 ≤ segWZ := by decide
        exact div_le_div_of_nonneg_right (Int.cast_le.mpr (by linarith)) SR_pos.le
      have hprev_pt := ih (by omega) prev hprev _ hpt_in_prev
      have hup : ((prev.m + segWZ : ℤ) : ℝ) / SR - (prev.m : ℝ) / SR = (segWZ : ℝ) / SR := by
        push_cast; ring
      have hun : ((sc.m - segWZ : ℤ) : ℝ) / SR - (sc.m : ℝ) / SR = -((segWZ : ℝ) / SR) := by
        push_cast; ring
      have hlo_w : (evalZIv prev.pLo ⟨segWZ, segWZ⟩).mem (evalZ prev.pLo ((segWZ : ℝ) / SR)) :=
        mem_evalZIv prev.pLo _ ⟨le_rfl, le_rfl⟩
      have hhi_w : (evalZIv prev.pHi ⟨segWZ, segWZ⟩).mem (evalZ prev.pHi ((segWZ : ℝ) / SR)) :=
        mem_evalZIv prev.pHi _ ⟨le_rfl, le_rfl⟩
      have hlo_nw : (evalZIv sc.pLo ⟨-segWZ, -segWZ⟩).mem (evalZ sc.pLo (-((segWZ : ℝ) / SR))) :=
        mem_evalZIv sc.pLo _ ⟨by simp [neg_div], by simp [neg_div]⟩
      have hhi_nw : (evalZIv sc.pHi ⟨-segWZ, -segWZ⟩).mem (evalZ sc.pHi (-((segWZ : ℝ) / SR))) :=
        mem_evalZIv sc.pHi _ ⟨by simp [neg_div], by simp [neg_div]⟩
      have hinitLo : evalZ sc.pLo (((sc.m - segWZ : ℤ) : ℝ) / SR - (sc.m : ℝ) / SR) ≤
          x (((sc.m - segWZ : ℤ) : ℝ) / SR) := by
        rw [hun, ← hpt_eq]
        rw [hup] at hprev_pt
        have hch : ((evalZIv sc.pLo ⟨-segWZ, -segWZ⟩).hi : ℝ) / SR ≤
            ((evalZIv prev.pLo ⟨segWZ, segWZ⟩).lo : ℝ) / SR :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlink.1.2) SR_pos.le
        linarith [hlo_nw.2, hch, hlo_w.1, hprev_pt.1]
      have hinitHi : x (((sc.m - segWZ : ℤ) : ℝ) / SR) ≤
          evalZ sc.pHi (((sc.m - segWZ : ℤ) : ℝ) / SR - (sc.m : ℝ) / SR) := by
        rw [hun, ← hpt_eq]
        rw [hup] at hprev_pt
        have hch : ((evalZIv prev.pHi ⟨segWZ, segWZ⟩).hi : ℝ) / SR ≤
            ((evalZIv sc.pHi ⟨-segWZ, -segWZ⟩).lo : ℝ) / SR :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlink.2) SR_pos.le
        linarith [hhi_nw.1, hch, hhi_w.2, hprev_pt.2]
      have hok : checkSegBool sc = true := by
        have := all_segs_ok (i + 1) hi; unfold checkSegIdx at this; rwa [hsc] at this
      have hmax_eq : max (-X) (((sc.m - segWZ : ℤ) : ℝ) / SR) = ((sc.m - segWZ : ℤ) : ℝ) / SR :=
        max_eq_right (hpt_eq ▸ hX_le_pt)
      have hb := seg_bracket hU hok le_rfl (min_le_right _ _) hinitLo hinitHi
        (fun t ht => hx_ode t ⟨(hpt_eq ▸ hX_le_pt).trans ht.1, ht.2.trans (min_le_left _ _)⟩)
      rw [hmax_eq] at hg
      exact hb g hg
  intro i sc hsc
  have hi : i < 16 := by
    have : i < segs.length := by
      by_contra hge; push Not at hge
      have := List.getElem?_eq_none hge; rw [this] at hsc; cases hsc
    rw [hchain.1.1.1] at this; exact this
  exact hseg_ind i hi sc hsc

/-- 直接从第 `i` 段读取 `g ∈ gI ⊆ [m_i - w, m_i + w]` 上的 `x(g)` 区间（零 foldl，3 行证明！）。 -/
def evalXAt (i : ℕ) (gI : Iv) : Iv :=
  match segs[i]? with
  | some sc =>
    let uI : Iv := ⟨gI.lo - sc.m, gI.hi - sc.m⟩
    ⟨(evalZIv sc.pLo uI).lo, (evalZIv sc.pHi uI).hi⟩
  | none => ⟨0, 0⟩

theorem mem_evalXAt {U X x₀ : ℝ} {x : ℝ → ℝ}
    (hU : UIv.mem U)
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hx₀ : x₀ ∈ Ioo (0.875 : ℝ) 0.879)
    (hx₀_eq : odeK0 U (-X) x₀ = U * Real.sin X - 1)
    (hx_init : x (-X) = x₀)
    (hx_ode : ∀ g ∈ Icc (-X) (-0.283 : ℝ), HasDerivAt x (odeR U g (x g)) g)
    {i : ℕ} {sc : SegCert} (hsc : segs[i]? = some sc)
    {gI : Iv} {g : ℝ}
    (hlo : sc.m - segWZ ≤ gI.lo)
    (hhi : gI.hi ≤ sc.m + segWZ)
    (hhi_end : gI.hi ≤ -28300000000000000000)
    (hg : gI.mem g) (hg_ge : -X ≤ g) :
    (evalXAt i gI).mem (x g) := by
  have hg_lo : ((sc.m - segWZ : ℤ) : ℝ) / SR ≤ g :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hlo) SR_pos.le).trans hg.1
  have hg_hi : g ≤ ((sc.m + segWZ : ℤ) : ℝ) / SR :=
    hg.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hhi) SR_pos.le)
  have hg_end : g ≤ (-0.283 : ℝ) := by
    have h1 : (gI.hi : ℝ) / SR ≤ ((-28300000000000000000 : ℤ) : ℝ) / SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast hhi_end) SR_pos.le
    have h2 : ((-28300000000000000000 : ℤ) : ℝ) / SR = (-0.283 : ℝ) := by unfold SR S; norm_num
    linarith [hg.2]
  have hb := ode_x_tight_enclosure hU hX hcosX hx₀ hx₀_eq hx_init hx_ode i sc hsc g
    ⟨max_le hg_ge hg_lo, le_min hg_end hg_hi⟩
  have hu : (⟨gI.lo - sc.m, gI.hi - sc.m⟩ : Iv).mem (g - (sc.m : ℝ) / SR) := by
    constructor <;> (push_cast; rw [sub_div]; linarith [hg.1, hg.2])
  unfold evalXAt; rw [hsc]; dsimp only
  exact ⟨(mem_evalZIv sc.pLo _ hu).1.trans hb.1, hb.2.trans (mem_evalZIv sc.pHi _ hu).2⟩

/-- **端到端无条件实例（对接 `BarrierCert.global_central_stripData_wide`）**：
    仅需 `U ∈ [ULo, UHi]`，零外部 ODE 假设，直接产出真实 `StripData` 实例及 16 段 `≤ 5.4×10⁻¹²` 紧包围！ -/
theorem ode_x_tight_enclosure_from_barrier {U : ℝ} (hU : UIv.mem U) :
    ∃ (X x₀ : ℝ) (S : StripData),
      X ∈ Ioo (0 : ℝ) 1 ∧ Real.cos X = X ∧ XIv.mem X ∧
      x₀ ∈ Ioo (0.875 : ℝ) 0.879 ∧ odeK0 U (-X) x₀ = U * Real.sin X - 1 ∧
      (⟨x0LoZ, x0HiZ⟩ : Iv).mem x₀ ∧
      S.lo = -X - 0.001 ∧ S.hi = -0.282 ∧
      S.x (-X) = x₀ ∧
      (∀ g ∈ Icc S.lo S.hi, HasDerivAt S.x (odeR U g (S.x g)) g) ∧
      (∀ g ∈ Icc S.lo S.hi, S.x' g = odeR U g (S.x g)) ∧
      (∀ g ∈ Icc (-X) (-0.283 : ℝ), Lean16J.barrierP g < S.x g ∧ S.x g ≤ x₀) ∧
      S.rail 1 (-X) = centralC X ∧ S.rail (-1) (-X) = centralZ ∧
      (∀ (i : ℕ) (sc : SegCert), segs[i]? = some sc →
        ∀ g ∈ Icc (max (-X) (((sc.m - segWZ : ℤ) : ℝ) / SR))
                  (min (-0.283 : ℝ) (((sc.m + segWZ : ℤ) : ℝ) / SR)),
          evalZ sc.pLo (g - (sc.m : ℝ) / SR) ≤ S.x g ∧
          S.x g ≤ evalZ sc.pHi (g - (sc.m : ℝ) / SR)) := by
  have hU_wide : U ∈ Icc (1.5934 : ℝ) 1.5936 := by
    have hU1 : (ULoZ : ℝ) / SR ≤ U := hU.1
    have hU2 : U ≤ (UHiZ : ℝ) / SR := hU.2
    constructor
    · have : (1.5934 : ℝ) ≤ (ULoZ : ℝ) / SR := by unfold ULoZ SR S; norm_num
      linarith
    · have : (UHiZ : ℝ) / SR ≤ (1.5936 : ℝ) := by unfold UHiZ SR S; norm_num
      linarith
  obtain ⟨X, ⟨hX_ioo, hcosX⟩, _⟩ := existsUnique_dottie_X
  have hXt := dottie_X_tight hX_ioo hcosX
  have hX_lb : (0.739 : ℝ) < X := by
    have hX1 : (XLoZ : ℝ) / SR ≤ X := hXt.1
    have : (0.739 : ℝ) < (XLoZ : ℝ) / SR := by unfold XLoZ SR S; norm_num
    linarith
  obtain ⟨x₀, ⟨hx₀_ioo, hx₀_eq⟩, _⟩ := existsUnique_central_x0 hU_wide hX_ioo hcosX
  have hx0t := central_x0_tight hU hX_ioo hcosX hx₀_ioo hx₀_eq
  have hx₀_ico : x₀ ∈ Ico (0.87682 : ℝ) 0.879 := by
    refine ⟨?_, hx₀_ioo.2⟩
    have : (0.87682 : ℝ) ≤ (x0LoZ : ℝ) / SR := by unfold x0LoZ SR S; norm_num
    linarith [hx0t.1]
  obtain ⟨Sd, hlo, hhi, hinit, hxp, hbar, hC, hZ⟩ :=
    Lean16J.global_central_stripData_wide hU_wide hX_ioo hcosX hx₀_ico
      (G := -0.283) (by linarith) (by norm_num)
  have hhi' : Sd.hi = -0.282 := by rw [hhi]; norm_num
  have hd_ode : ∀ g ∈ Icc Sd.lo Sd.hi, HasDerivAt Sd.x (odeR U g (Sd.x g)) g := fun g hg => by
    have := Sd.hd_x g hg
    rwa [hxp g hg] at this
  have hode_sub : ∀ g ∈ Icc (-X) (-0.283 : ℝ), HasDerivAt Sd.x (odeR U g (Sd.x g)) g := fun g hg =>
    hd_ode g ⟨by rw [hlo]; linarith [hg.1], by rw [hhi']; linarith [hg.2]⟩
  exact ⟨X, x₀, Sd, hX_ioo, hcosX, hXt, hx₀_ioo, hx₀_eq, hx0t, hlo, hhi', hinit, hd_ode, hxp, hbar, hC, hZ,
    ode_x_tight_enclosure hU hX_ioo hcosX hx₀_ioo hx₀_eq hinit hode_sub⟩

/-! ## 5. 精确微积分：`dK/dg = D`、`dD/dg = H`、换向角 `switchA` 及 `M` 的梯度/Hessian -/

/-- `D(U, g, x) = (U (cos g + x (1 - x²) sin g) - x) / (1 - x²)^(3/2)`（`arbproof.py` L27）。 -/
noncomputable def odeD0 (U g x : ℝ) : ℝ :=
  (U * (Real.cos g + x * (1 - x ^ 2) * Real.sin g) - x) / (Real.sqrt (1 - x ^ 2)) ^ 3

/-- `H(U, g, x) = ((2 - x²) U x cos g - 1) / (1 - x²)^(3/2)`（`arbproof.py` L27）。 -/
noncomputable def odeH0 (U g x : ℝ) : ℝ :=
  ((2 - x ^ 2) * U * x * Real.cos g - 1) / (Real.sqrt (1 - x ^ 2)) ^ 3

/-- 沿原文 ODE `x' = odeR U g x`，精确成立 **`d/dg K₀(U, g, x(g)) = D₀(U, g, x(g))`**。 -/
theorem hasDerivAt_odeK0_along_ODE {U g : ℝ} {x : ℝ → ℝ}
    (hx_lt : 0 < 1 - (x g) ^ 2)
    (hden : odeDen U g (x g) ≠ 0)
    (hd_x : HasDerivAt x (odeR U g (x g)) g) :
    HasDerivAt (fun t => odeK0 U t (x t)) (odeD0 U g (x g)) g := by
  set y := x g
  have hsq_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hx_lt
  have hsq_ne : Real.sqrt (1 - y ^ 2) ≠ 0 := hsq_pos.ne'
  have hsq_sq : (Real.sqrt (1 - y ^ 2)) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hx_lt.le
  have h1y : HasDerivAt (fun t => 1 - (x t) ^ 2) (-2 * y * odeR U g y) g := by
    have h := (hasDerivAt_const g (1 : ℝ)).sub (hd_x.pow 2)
    exact h.congr_deriv (by change 0 - ((2 : ℕ) : ℝ) * y ^ (2 - 1) * odeR U g y = _; norm_num)
  have hsqrt : HasDerivAt (fun t => Real.sqrt (1 - (x t) ^ 2))
      ((-2 * y * odeR U g y) / (2 * Real.sqrt (1 - y ^ 2))) g :=
    h1y.sqrt hx_lt.ne'
  have hden_d : HasDerivAt (fun t => (Real.sqrt (1 - (x t) ^ 2)) ^ 3)
      (3 * (Real.sqrt (1 - y ^ 2)) ^ 2 * ((-2 * y * odeR U g y) / (2 * Real.sqrt (1 - y ^ 2)))) g := by
    have h := hsqrt.pow 3
    exact h.congr_deriv (by change ((3 : ℕ) : ℝ) * (Real.sqrt (1 - y ^ 2)) ^ (3 - 1) * _ = _; norm_num)
  have hnum_d : HasDerivAt
      (fun t => 1 - 2 * (x t) ^ 2 + U * ((x t) ^ 3 * Real.cos t + (1 - (x t) ^ 2) * Real.sin t))
      (-4 * y * odeR U g y +
        U * ((3 * y ^ 2 * odeR U g y * Real.cos g - y ^ 3 * Real.sin g) +
          (-2 * y * odeR U g y * Real.sin g + (1 - y ^ 2) * Real.cos g))) g := by
    have ha := (hasDerivAt_const g (1 : ℝ)).sub ((hd_x.pow 2).const_mul 2)
    have hb1 := (hd_x.pow 3).mul (Real.hasDerivAt_cos g)
    have hb2 := h1y.mul (Real.hasDerivAt_sin g)
    exact (ha.add ((hb1.add hb2).const_mul U)).congr_deriv
      (by change (0 - 2 * (((2 : ℕ) : ℝ) * y ^ (2 - 1) * odeR U g y)) + _ = _; norm_num; ring)
  have hdiv := hnum_d.div hden_d (pow_ne_zero 3 hsq_ne)
  refine hdiv.congr_deriv ?_
  have hy_eq : x g = y := rfl
  rw [hy_eq]
  unfold odeD0 odeR odeNum
  have hden' : odeDen U g y ≠ 0 := hden
  unfold odeDen at hden' ⊢
  have hpow3 : Real.sqrt (1 - y ^ 2) ^ 3 = (1 - y ^ 2) * Real.sqrt (1 - y ^ 2) := by
    calc Real.sqrt (1 - y ^ 2) ^ 3 = Real.sqrt (1 - y ^ 2) ^ 2 * Real.sqrt (1 - y ^ 2) := by ring
      _ = (1 - y ^ 2) * Real.sqrt (1 - y ^ 2) := by rw [hsq_sq]
  have hpow6 : (Real.sqrt (1 - y ^ 2) ^ 3) ^ 2 = (1 - y ^ 2) ^ 3 := by
    calc (Real.sqrt (1 - y ^ 2) ^ 3) ^ 2 = (Real.sqrt (1 - y ^ 2) ^ 2) ^ 3 := by ring
      _ = (1 - y ^ 2) ^ 3 := by rw [hsq_sq]
  have hy_ne : 1 - y ^ 2 ≠ 0 := hx_lt.ne'
  simp only [hpow3, hsq_sq]
  generalize hD : 1 + 2 * y ^ 2 - U * (3 * y * Real.cos g + (1 - y ^ 2) * Real.sin g) = D at hden' ⊢
  field_simp [hsq_ne, hy_ne, hden']
  rw [← hD]
  simp only [hsq_sq]
  ring

/-- 沿原文 ODE `x' = odeR U g x`，精确成立 **`d/dg D₀(U, g, x(g)) = H₀(U, g, x(g))`**。 -/
theorem hasDerivAt_odeD0_along_ODE {U g : ℝ} {x : ℝ → ℝ}
    (hx_lt : 0 < 1 - (x g) ^ 2)
    (hden : odeDen U g (x g) ≠ 0)
    (hd_x : HasDerivAt x (odeR U g (x g)) g) :
    HasDerivAt (fun t => odeD0 U t (x t)) (odeH0 U g (x g)) g := by
  set y := x g
  have hsq_pos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr hx_lt
  have hsq_ne : Real.sqrt (1 - y ^ 2) ≠ 0 := hsq_pos.ne'
  have hsq_sq : (Real.sqrt (1 - y ^ 2)) ^ 2 = 1 - y ^ 2 := Real.sq_sqrt hx_lt.le
  have h1y : HasDerivAt (fun t => 1 - (x t) ^ 2) (-2 * y * odeR U g y) g :=
    ((hasDerivAt_const g (1 : ℝ)).sub (hd_x.pow 2)).congr_deriv
      (by change 0 - ((2 : ℕ) : ℝ) * y ^ (2 - 1) * odeR U g y = _; norm_num)
  have hsqrt : HasDerivAt (fun t => Real.sqrt (1 - (x t) ^ 2))
      ((-2 * y * odeR U g y) / (2 * Real.sqrt (1 - y ^ 2))) g :=
    h1y.sqrt hx_lt.ne'
  have hden_d : HasDerivAt (fun t => (Real.sqrt (1 - (x t) ^ 2)) ^ 3)
      (3 * (Real.sqrt (1 - y ^ 2)) ^ 2 * ((-2 * y * odeR U g y) / (2 * Real.sqrt (1 - y ^ 2)))) g :=
    (hsqrt.pow 3).congr_deriv (by change ((3 : ℕ) : ℝ) * (Real.sqrt (1 - y ^ 2)) ^ (3 - 1) * _ = _; norm_num)
  have hnum_d : HasDerivAt
      (fun t => U * (Real.cos t + x t * (1 - (x t) ^ 2) * Real.sin t) - x t)
      (U * (-Real.sin g +
          ((odeR U g y * (1 - y ^ 2) + y * (-2 * y * odeR U g y)) * Real.sin g +
            y * (1 - y ^ 2) * Real.cos g)) - odeR U g y) g := by
    have hprod := (hd_x.mul h1y).mul (Real.hasDerivAt_sin g)
    have hsum := (Real.hasDerivAt_cos g).add hprod
    exact ((hsum.const_mul U).sub hd_x).congr_deriv
      (by change U * (-Real.sin g + ((odeR U g y * (1 - y ^ 2) + y * (-2 * y * odeR U g y)) * Real.sin g +
        y * (1 - y ^ 2) * Real.cos g)) - odeR U g y = _; ring)
  have hdiv := hnum_d.div hden_d (pow_ne_zero 3 hsq_ne)
  refine hdiv.congr_deriv ?_
  have hy_eq : x g = y := rfl
  rw [hy_eq]
  unfold odeH0 odeR odeNum
  have hden' : odeDen U g y ≠ 0 := hden
  unfold odeDen at hden' ⊢
  have hpow3 : Real.sqrt (1 - y ^ 2) ^ 3 = (1 - y ^ 2) * Real.sqrt (1 - y ^ 2) := by
    calc Real.sqrt (1 - y ^ 2) ^ 3 = Real.sqrt (1 - y ^ 2) ^ 2 * Real.sqrt (1 - y ^ 2) := by ring
      _ = (1 - y ^ 2) * Real.sqrt (1 - y ^ 2) := by rw [hsq_sq]
  have hpow6 : (Real.sqrt (1 - y ^ 2) ^ 3) ^ 2 = (1 - y ^ 2) ^ 3 := by
    calc (Real.sqrt (1 - y ^ 2) ^ 3) ^ 2 = (Real.sqrt (1 - y ^ 2) ^ 2) ^ 3 := by ring
      _ = (1 - y ^ 2) ^ 3 := by rw [hsq_sq]
  have hy_ne : 1 - y ^ 2 ≠ 0 := hx_lt.ne'
  simp only [hpow3, hsq_sq]
  generalize hD : 1 + 2 * y ^ 2 - U * (3 * y * Real.cos g + (1 - y ^ 2) * Real.sin g) = D at hden' ⊢
  field_simp [hsq_ne, hy_ne, hden']
  rw [← hD]
  simp only [hsq_sq]
  ring

/-- 换向角方程 `a + sin a = b - sin b` 在 `b ∈ [0.70, 0.72]` 上有唯一解 `a ∈ [0, 0.5]`。 -/
theorem existsUnique_switchA {b : ℝ} (hb : b ∈ Icc (0.70 : ℝ) 0.72) :
    ∃! a : ℝ, a ∈ Icc (0 : ℝ) 0.5 ∧ a + Real.sin a = b - Real.sin b := by
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
  have hmono_lhs : StrictMonoOn (fun t => t + Real.sin t) (Icc (0 : ℝ) 0.5) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 0.5)
      (continuous_id.add Real.continuous_sin).continuousOn ?_
    rw [interior_Icc]
    intro t ht
    have hd : HasDerivAt (fun s => s + Real.sin s) (1 + Real.cos t) t :=
      (hasDerivAt_id t).add (Real.hasDerivAt_sin t)
    rw [hd.deriv]
    have hlt_pi : t < π / 2 := by linarith [ht.2, Real.pi_gt_three]
    linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], hlt_pi⟩]
  have hmono_rhs : StrictMonoOn (fun t => t - Real.sin t) (Icc (0 : ℝ) 0.72) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 0.72)
      (continuous_id.sub Real.continuous_sin).continuousOn ?_
    rw [interior_Icc]
    intro t ht
    have hd : HasDerivAt (fun s => s - Real.sin s) (1 - Real.cos t) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
    rw [hd.deriv]
    have hlt1 : Real.cos t < 1 := by
      have := Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨ht.1.le, by linarith [ht.2]⟩ ht.1
      simpa [Real.cos_zero] using this
    linarith
  have h0_le : (0 : ℝ) + Real.sin 0 ≤ b - Real.sin b := by
    have := hmono_rhs.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨by linarith [hb.1], hb.2⟩ (by linarith [hb.1])
    simpa [Real.sin_zero] using this
  have hle_half : b - Real.sin b ≤ (0.5 : ℝ) + Real.sin 0.5 := by
    have h1 : b - Real.sin b ≤ 0.72 - Real.sin 0.72 :=
      hmono_rhs.monotoneOn ⟨by linarith [hb.1], hb.2⟩ ⟨by norm_num, le_rfl⟩ hb.2
    have h2 : (0.72 : ℝ) - Real.sin 0.72 ≤ 0.5 + Real.sin 0.5 := by
      have hs1 : (0.65 : ℝ) ≤ Real.sin 0.72 := by
        have := Iv.sinPS9_le_sin (x := 0.72) (by norm_num)
        have hnum : (0.65 : ℝ) ≤ Iv.sinPS 9 0.72 := by
          simp only [Iv.sinPS]; norm_num [Nat.factorial]
        linarith
      have hs2 : (0.47 : ℝ) ≤ Real.sin 0.5 := by
        have := Iv.sinPS9_le_sin (x := 0.5) (by norm_num)
        have hnum : (0.47 : ℝ) ≤ Iv.sinPS 9 0.5 := by
          simp only [Iv.sinPS]; norm_num [Nat.factorial]
        linarith
      linarith
    linarith
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 0.5)
    (continuous_id.add Real.continuous_sin).continuousOn ⟨h0_le, hle_half⟩
  refine ⟨a, ⟨ha_mem, ha_eq⟩, ?_⟩
  intro y ⟨hy_mem, hy_eq⟩
  exact hmono_lhs.injOn hy_mem ha_mem (hy_eq.trans ha_eq.symm)

/-- 换向角函数 `switchA b`（在 `[0.70, 0.72]` 上满足 `a + sin a = b - sin b`）。 -/
noncomputable def switchA (b : ℝ) : ℝ :=
  if h : b ∈ Icc (0.70 : ℝ) 0.72 then (existsUnique_switchA h).exists.choose else 0

theorem switchA_spec {b : ℝ} (hb : b ∈ Icc (0.70 : ℝ) 0.72) :
    switchA b ∈ Icc (0 : ℝ) 0.5 ∧ switchA b + Real.sin (switchA b) = b - Real.sin b := by
  unfold switchA; rw [dite_eq_left hb]; exact (existsUnique_switchA hb).exists.choose_spec

theorem switchA_unique {b a : ℝ} (hb : b ∈ Icc (0.70 : ℝ) 0.72)
    (ha : a ∈ Icc (0 : ℝ) 0.5) (heq : a + Real.sin a = b - Real.sin b) :
    a = switchA b := by
  obtain ⟨_, _, huniq⟩ := existsUnique_switchA hb
  exact (huniq a ⟨ha, heq⟩).trans (huniq (switchA b) (switchA_spec hb)).symm

theorem switchA_mem_iv {b : ℝ} {bI aI : Iv}
    (hb_sub : bI.mem b)
    (hb_in : (0.70 : ℝ) ≤ (bI.lo : ℝ) / SR ∧ (bI.hi : ℝ) / SR ≤ 0.72)
    (ha_in : 0 ≤ aI.lo ∧ (aI.hi : ℝ) / SR ≤ 0.5)
    (ha_le : aI.lo ≤ aI.hi)
    (hlo_ok : ((Iv.add (Iv.ofIntScaled aI.lo) (Iv.sinMacPos (Iv.ofIntScaled aI.lo))).hi) <
              ((Iv.sub (Iv.ofIntScaled bI.lo) (Iv.sinMacPos (Iv.ofIntScaled bI.lo))).lo))
    (hhi_ok : ((Iv.sub (Iv.ofIntScaled bI.hi) (Iv.sinMacPos (Iv.ofIntScaled bI.hi))).hi) <
              ((Iv.add (Iv.ofIntScaled aI.hi) (Iv.sinMacPos (Iv.ofIntScaled aI.hi))).lo)) :
    aI.mem (switchA b) := by
  have hb_icc : b ∈ Icc (0.70 : ℝ) 0.72 := ⟨hb_in.1.trans hb_sub.1, hb_sub.2.trans hb_in.2⟩
  have hspec := switchA_spec hb_icc
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
  have hmono_lhs : StrictMonoOn (fun t => t + Real.sin t) (Icc (0 : ℝ) 0.5) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 0.5)
      (continuous_id.add Real.continuous_sin).continuousOn ?_
    rw [interior_Icc]; intro t ht
    have hd : HasDerivAt (fun s => s + Real.sin s) (1 + Real.cos t) t :=
      (hasDerivAt_id t).add (Real.hasDerivAt_sin t)
    rw [hd.deriv]
    have hlt_pi : t < π / 2 := by linarith [ht.2, Real.pi_gt_three]
    linarith [Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], hlt_pi⟩]
  have hmono_rhs : StrictMonoOn (fun t => t - Real.sin t) (Icc (0 : ℝ) 0.72) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 0.72)
      (continuous_id.sub Real.continuous_sin).continuousOn ?_
    rw [interior_Icc]; intro t ht
    have hd : HasDerivAt (fun s => s - Real.sin s) (1 - Real.cos t) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
    rw [hd.deriv]
    have := Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨ht.1.le, by linarith [ht.2]⟩ ht.1
    rw [Real.cos_zero] at this; linarith
  have haLo_nn : 0 ≤ (aI.lo : ℝ) / SR := div_nonneg (by exact_mod_cast ha_in.1) SR_pos.le
  have ha_lo_icc : (aI.lo : ℝ) / SR ∈ Icc (0 : ℝ) 0.5 :=
    ⟨haLo_nn, (div_le_div_of_nonneg_right (by exact_mod_cast ha_le) SR_pos.le).trans ha_in.2⟩
  have ha_hi_icc : (aI.hi : ℝ) / SR ∈ Icc (0 : ℝ) 0.5 :=
    ⟨haLo_nn.trans (div_le_div_of_nonneg_right (by exact_mod_cast ha_le) SR_pos.le), ha_in.2⟩
  have hb_lo_icc : (bI.lo : ℝ) / SR ∈ Icc (0 : ℝ) 0.72 := ⟨by linarith [hb_in.1], (hb_sub.1.trans hb_sub.2).trans hb_in.2⟩
  have hb_hi_icc : (bI.hi : ℝ) / SR ∈ Icc (0 : ℝ) 0.72 := ⟨by linarith [hb_in.1, hb_sub.1, hb_sub.2], hb_in.2⟩
  have hl1 : (aI.lo : ℝ) / SR + Real.sin ((aI.lo : ℝ) / SR) < b - Real.sin b := by
    have h1 := Iv.mem_add (Iv.mem_ofIntScaled aI.lo) (Iv.mem_sinMacPos haLo_nn (Iv.mem_ofIntScaled aI.lo))
    have h2 := Iv.mem_sub (Iv.mem_ofIntScaled bI.lo) (Iv.mem_sinMacPos (by linarith [hb_in.1]) (Iv.mem_ofIntScaled bI.lo))
    have hlt := div_lt_div_of_pos_right (by exact_mod_cast hlo_ok : ((Iv.add (Iv.ofIntScaled aI.lo) (Iv.sinMacPos (Iv.ofIntScaled aI.lo))).hi : ℝ) <
      (Iv.sub (Iv.ofIntScaled bI.lo) (Iv.sinMacPos (Iv.ofIntScaled bI.lo))).lo) SR_pos
    have hmr := hmono_rhs.monotoneOn hb_lo_icc ⟨by linarith [hb_icc.1], hb_icc.2⟩ hb_sub.1
    linarith [h1.2, h2.1, hlt, hmr]
  have hr1 : b - Real.sin b < (aI.hi : ℝ) / SR + Real.sin ((aI.hi : ℝ) / SR) := by
    have h1 := Iv.mem_sub (Iv.mem_ofIntScaled bI.hi) (Iv.mem_sinMacPos (by linarith [hb_hi_icc.1]) (Iv.mem_ofIntScaled bI.hi))
    have h2 := Iv.mem_add (Iv.mem_ofIntScaled aI.hi) (Iv.mem_sinMacPos ha_hi_icc.1 (Iv.mem_ofIntScaled aI.hi))
    have hlt := div_lt_div_of_pos_right (by exact_mod_cast hhi_ok : ((Iv.sub (Iv.ofIntScaled bI.hi) (Iv.sinMacPos (Iv.ofIntScaled bI.hi))).hi : ℝ) <
      (Iv.add (Iv.ofIntScaled aI.hi) (Iv.sinMacPos (Iv.ofIntScaled aI.hi))).lo) SR_pos
    have hmr := hmono_rhs.monotoneOn ⟨by linarith [hb_icc.1], hb_icc.2⟩ hb_hi_icc hb_sub.2
    linarith [h1.2, h2.1, hlt, hmr]
  constructor
  · by_contra hlt; push Not at hlt
    have := hmono_lhs.monotoneOn hspec.1 ha_lo_icc hlt.le
    linarith [hspec.2]
  · by_contra hgt; push Not at hgt
    have := hmono_lhs.monotoneOn ha_hi_icc hspec.1 hgt.le
    linarith [hspec.2]

theorem switchA_continuousAt {b : ℝ} (hb : b ∈ Ioo (0.70 : ℝ) 0.72) :
    ContinuousAt switchA b := by
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
  have hspec := switchA_spec (Ioo_subset_Icc_self hb)
  have hmono_lhs : StrictMonoOn (fun t => t + Real.sin t) (Icc (0 : ℝ) 0.5) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 0.5)
      (continuous_id.add Real.continuous_sin).continuousOn ?_
    rw [interior_Icc]; intro t ht
    have hd : HasDerivAt (fun s => s + Real.sin s) (1 + Real.cos t) t :=
      (hasDerivAt_id t).add (Real.hasDerivAt_sin t)
    rw [hd.deriv]
    linarith [Real.cos_pos_of_mem_Ioo (x := t) ⟨by linarith [ht.1, Real.pi_gt_three], by linarith [ht.2, Real.pi_gt_three]⟩]
  have hcos_pos : 0 < Real.cos (switchA b) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hspec.1.1], by linarith [hspec.1.2, Real.pi_gt_three]⟩
  have hderiv_pos : 0 < 1 + Real.cos (switchA b) := by linarith
  -- Use Lipschitz bound: |a1 - a2| <= |b1 - b2| / (1 + cos 0.5)
  rw [Metric.continuousAt_iff]
  intro ε hε
  set δ := min (min (b - 0.70) (0.72 - b)) (ε / 2)
  have hδ : 0 < δ := lt_min (lt_min (by linarith [hb.1]) (by linarith [hb.2])) (by linarith)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  have hy_icc : y ∈ Icc (0.70 : ℝ) 0.72 := by
    have h1 := (abs_lt.mp hy).1; have h2 := (abs_lt.mp hy).2
    have h3 : δ ≤ b - 0.70 := (min_le_left _ _).trans (min_le_left _ _)
    have h4 : δ ≤ 0.72 - b := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have hsy := switchA_spec hy_icc
  -- MVT on g(t) = t + sin t between switchA y and switchA b
  have hdiff_rhs : |(y - Real.sin y) - (b - Real.sin b)| ≤ 2 * |y - b| := by
    have hsin_lip : |Real.sin y - Real.sin b| ≤ |y - b| := by
      have := Real.lipschitzWith_sin.dist_le_mul y b
      simpa [Real.dist_eq] using this
    calc |(y - Real.sin y) - (b - Real.sin b)|
        = |(y - b) - (Real.sin y - Real.sin b)| := by congr 1; ring
      _ ≤ |y - b| + |Real.sin y - Real.sin b| := abs_sub _ _
      _ ≤ 2 * |y - b| := by linarith
  have hdiff_lhs : |switchA y - switchA b| ≤ |(switchA y + Real.sin (switchA y)) - (switchA b + Real.sin (switchA b))| := by
    rcases le_total (switchA y) (switchA b) with hle | hle
    · have : 0 ≤ Real.sin (switchA b) - Real.sin (switchA y) := by
        have hmb := Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [hsy.1.1], by linarith [hsy.1.2]⟩
          ⟨by linarith [hspec.1.1], by linarith [hspec.1.2]⟩ hle
        linarith
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    · have : 0 ≤ Real.sin (switchA y) - Real.sin (switchA b) := by
        have hmb := Real.strictMonoOn_sin.monotoneOn
          ⟨by linarith [hspec.1.1], by linarith [hspec.1.2]⟩
          ⟨by linarith [hsy.1.1], by linarith [hsy.1.2]⟩ hle
        linarith
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  have hε_le : δ ≤ ε / 2 := min_le_right _ _
  rw [hsy.2, hspec.2] at hdiff_lhs
  linarith

noncomputable def switchAP (b : ℝ) : ℝ :=
  (1 - Real.cos b) / (1 + Real.cos (switchA b))

noncomputable def switchAR (b : ℝ) : ℝ :=
  (Real.sin b + Real.sin (switchA b) * (switchAP b) ^ 2) / (1 + Real.cos (switchA b))

theorem hasDerivAt_switchA {b : ℝ} (hb : b ∈ Ioo (0.70 : ℝ) 0.72) :
    HasDerivAt switchA (switchAP b) b := by
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
  have hspec := switchA_spec (Ioo_subset_Icc_self hb)
  have hden_pos : 0 < 1 + Real.cos (switchA b) := by
    have := Real.cos_pos_of_mem_Ioo (x := switchA b)
      ⟨by linarith [hspec.1.1, Real.pi_gt_three], by linarith [hspec.1.2, Real.pi_gt_three]⟩
    linarith
  have hcont := switchA_continuousAt hb
  have hd_lhs : HasDerivAt (fun t => t + Real.sin t) (1 + Real.cos (switchA b)) (switchA b) :=
    (hasDerivAt_id _).add (Real.hasDerivAt_sin _)
  have hd_rhs : HasDerivAt (fun t => t - Real.sin t) (1 - Real.cos b) b :=
    (hasDerivAt_id _).sub (Real.hasDerivAt_sin _)
  have hmono_rhs : StrictMonoOn (fun t => t - Real.sin t) (Icc (0 : ℝ) 0.72) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 0.72)
      (continuous_id.sub Real.continuous_sin).continuousOn ?_
    rw [interior_Icc]; intro t ht
    have hd : HasDerivAt (fun s => s - Real.sin s) (1 - Real.cos t) t :=
      (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
    rw [hd.deriv]
    have := Real.strictAntiOn_cos ⟨le_rfl, by linarith⟩ ⟨ht.1.le, by linarith [ht.2]⟩ ht.1
    rw [Real.cos_zero] at this; linarith
  have hG_sl : Tendsto (fun y => ((switchA y + Real.sin (switchA y)) - (switchA b + Real.sin (switchA b))) /
      (switchA y - switchA b)) (𝓝[≠] b) (𝓝 (1 + Real.cos (switchA b))) := by
    have h1 := hasDerivAt_iff_tendsto_slope.mp hd_lhs
    rw [Metric.tendsto_nhdsWithin_nhds] at h1 ⊢
    intro ε hε
    obtain ⟨η, hη, hη_ok⟩ := h1 ε hε
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hδ_ok⟩ := hcont η hη
    refine ⟨min δ (min (b - 0.70) (0.72 - b)),
      lt_min hδ (lt_min (by linarith [hb.1]) (by linarith [hb.2])), fun y hne hy => ?_⟩
    have hy_δ : dist y b < δ := lt_of_lt_of_le hy (min_le_left _ _)
    have hya_η : dist (switchA y) (switchA b) < η := hδ_ok hy_δ
    have hy_icc : y ∈ Icc (0.70 : ℝ) 0.72 := by
      rw [Real.dist_eq] at hy
      have h1' := (abs_lt.mp hy).1; have h2' := (abs_lt.mp hy).2
      have h3' : min δ (min (b - 0.70) (0.72 - b)) ≤ b - 0.70 := (min_le_right _ _).trans (min_le_left _ _)
      have h4' : min δ (min (b - 0.70) (0.72 - b)) ≤ 0.72 - b := (min_le_right _ _).trans (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    have hsy := switchA_spec hy_icc
    have ha_ne : switchA y ≠ switchA b := by
      intro heq
      have hreq : y - Real.sin y = b - Real.sin b := by rw [← hsy.2, ← hspec.2, heq]
      exact hne (hmono_rhs.injOn ⟨by linarith [hy_icc.1], hy_icc.2⟩ ⟨by linarith [hb.1], hb.2.le⟩ hreq)
    have := hη_ok ha_ne hya_η
    rwa [slope_def_field] at this
  have hR_sl : Tendsto (fun y => ((y - Real.sin y) - (b - Real.sin b)) / (y - b))
      (𝓝[≠] b) (𝓝 (1 - Real.cos b)) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hd_rhs
    exact h.congr fun y => slope_def_field _ _ _
  rw [hasDerivAt_iff_tendsto_slope]
  have hev_eq : ∀ᶠ y in 𝓝[≠] b,
      slope switchA b y =
      (((y - Real.sin y) - (b - Real.sin b)) / (y - b)) /
      (((switchA y + Real.sin (switchA y)) - (switchA b + Real.sin (switchA b))) / (switchA y - switchA b)) := by
    have hmem : Ioo (0.70 : ℝ) 0.72 ∈ 𝓝 b := Ioo_mem_nhds hb.1 hb.2
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with y hy hne
    have hsy := switchA_spec (Ioo_subset_Icc_self hy)
    have hnum_eq : (y - Real.sin y) - (b - Real.sin b) =
        (switchA y + Real.sin (switchA y)) - (switchA b + Real.sin (switchA b)) := by
      rw [hsy.2, hspec.2]
    have hne_lhs : (y - Real.sin y) - (b - Real.sin b) ≠ 0 := by
      intro hz; apply hne
      exact hmono_rhs.injOn ⟨by linarith [hy.1], hy.2.le⟩ ⟨by linarith [hb.1], hb.2.le⟩ (by linarith)
    have ha_ne : switchA y - switchA b ≠ 0 := by
      intro hz; apply hne_lhs; rw [hnum_eq, show switchA y = switchA b by linarith]; ring
    rw [slope_def_field, hnum_eq]
    field_simp [sub_ne_zero.mpr hne, ha_ne, hnum_eq ▸ hne_lhs]
  have hlim := (hR_sl.div hG_sl hden_pos.ne')
  exact hlim.congr' (hev_eq.mono fun y hy => hy.symm)

theorem hasDerivAt_switchAP {b : ℝ} (hb : b ∈ Ioo (0.70 : ℝ) 0.72) :
    HasDerivAt switchAP (switchAR b) b := by
  have hspec := switchA_spec (Ioo_subset_Icc_self hb)
  have hden_pos : 0 < 1 + Real.cos (switchA b) := by
    have := Real.cos_pos_of_mem_Ioo (x := switchA b)
      ⟨by linarith [hspec.1.1, Real.pi_gt_three], by linarith [hspec.1.2, Real.pi_gt_three]⟩
    linarith
  have hda := hasDerivAt_switchA hb
  have hnum_d : HasDerivAt (fun t => 1 - Real.cos t) (Real.sin b) b :=
    ((hasDerivAt_const b (1 : ℝ)).sub (Real.hasDerivAt_cos b)).congr_deriv (by ring)
  have hden_d : HasDerivAt (fun t => 1 + Real.cos (switchA t)) (-Real.sin (switchA b) * switchAP b) b :=
    ((hasDerivAt_const b (1 : ℝ)).add ((Real.hasDerivAt_cos (switchA b)).comp b hda)).congr_deriv (by ring)
  refine (hnum_d.div hden_d hden_pos.ne').congr_deriv ?_
  unfold switchAR switchAP at *
  field_simp [hden_pos.ne']
  ring

/-! ### 5.1 `F` 与 `M` 的精确定义与 6 条偏导恒等式（严格匹配 `arbproof.py` L115–129） -/

noncomputable def F0 (U g b K : ℝ) : ℝ := -b - U * Real.cos b * Real.cos g + Real.sin b * K
noncomputable def F1 (U g b K : ℝ) : ℝ := -1 + U * Real.sin b * Real.cos g + Real.cos b * K
noncomputable def F2 (U g b D : ℝ) : ℝ := U * Real.cos b * Real.sin g + Real.sin b * D
noncomputable def F3 (U g b K : ℝ) : ℝ := U * Real.cos b * Real.cos g - Real.sin b * K
noncomputable def F4 (U g b D : ℝ) : ℝ := -U * Real.sin b * Real.sin g + Real.cos b * D
noncomputable def F5 (U g b H : ℝ) : ℝ := U * Real.cos b * Real.cos g + Real.sin b * H

noncomputable def hOf (g b : ℝ) : ℝ := -g - b + switchA b

noncomputable def mgFn (U : ℝ) (x : ℝ → ℝ) (g b : ℝ) : ℝ :=
  let h := hOf g b; let a := switchA b
  F2 U g b (odeD0 U g (x g)) + F2 U h a (odeD0 U h (x h))

noncomputable def mbFn (U : ℝ) (x : ℝ → ℝ) (g b : ℝ) : ℝ :=
  let h := hOf g b; let a := switchA b
  let p := switchAP b; let q := p - 1
  F1 U g b (odeK0 U g (x g)) - p * F1 U h a (odeK0 U h (x h)) - q * F2 U h a (odeD0 U h (x h))

noncomputable def mggFn (U : ℝ) (x : ℝ → ℝ) (g b : ℝ) : ℝ :=
  let h := hOf g b; let a := switchA b
  F5 U g b (odeH0 U g (x g)) - F5 U h a (odeH0 U h (x h))

noncomputable def mgbFn (U : ℝ) (x : ℝ → ℝ) (g b : ℝ) : ℝ :=
  let h := hOf g b; let a := switchA b
  let p := switchAP b; let q := p - 1
  F4 U g b (odeD0 U g (x g)) + p * F4 U h a (odeD0 U h (x h)) + q * F5 U h a (odeH0 U h (x h))

noncomputable def mbbFn (U : ℝ) (x : ℝ → ℝ) (g b : ℝ) : ℝ :=
  let h := hOf g b; let a := switchA b
  let p := switchAP b; let q := p - 1; let r := switchAR b
  F3 U g b (odeK0 U g (x g)) -
    p ^ 2 * F3 U h a (odeK0 U h (x h)) -
    2 * p * q * F4 U h a (odeD0 U h (x h)) -
    q ^ 2 * F5 U h a (odeH0 U h (x h)) -
    r * (F1 U h a (odeK0 U h (x h)) + F2 U h a (odeD0 U h (x h)))

theorem hasDerivAt_mgFn_g {U g b : ℝ} {x : ℝ → ℝ}
    (hxg : 0 < 1 - (x g) ^ 2) (hdg : odeDen U g (x g) ≠ 0) (hdxg : HasDerivAt x (odeR U g (x g)) g)
    (hxh : 0 < 1 - (x (hOf g b)) ^ 2) (hdh : odeDen U (hOf g b) (x (hOf g b)) ≠ 0)
    (hdxh : HasDerivAt x (odeR U (hOf g b) (x (hOf g b))) (hOf g b)) :
    HasDerivAt (fun t => mgFn U x t b) (mggFn U x g b) g := by
  have hd_h : HasDerivAt (fun t => hOf t b) (-1) g := by
    unfold hOf; exact (((hasDerivAt_id g).neg.sub (hasDerivAt_const g b)).add (hasDerivAt_const g _)).congr_deriv (by ring)
  have hd_Dg := hasDerivAt_odeD0_along_ODE hxg hdg hdxg
  have hd_Dh : HasDerivAt (fun t => odeD0 U (hOf t b) (x (hOf t b))) (-odeH0 U (hOf g b) (x (hOf g b))) g :=
    (HasDerivAt.comp (h := fun t => hOf t b) (h₂ := fun s => odeD0 U s (x s)) g
      (hasDerivAt_odeD0_along_ODE hxh hdh hdxh) hd_h).congr_deriv (by ring)
  have h1 : HasDerivAt (fun t => F2 U t b (odeD0 U t (x t))) (F5 U g b (odeH0 U g (x g))) g := by
    unfold F2 F5
    exact (((Real.hasDerivAt_sin g).const_mul (U * Real.cos b)).add (hd_Dg.const_mul (Real.sin b))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t => F2 U (hOf t b) (switchA b) (odeD0 U (hOf t b) (x (hOf t b))))
      (-F5 U (hOf g b) (switchA b) (odeH0 U (hOf g b) (x (hOf g b)))) g := by
    unfold F2 F5
    have hsin : HasDerivAt (fun t => Real.sin (hOf t b)) (-Real.cos (hOf g b)) g :=
      (HasDerivAt.comp (h := fun t => hOf t b) (h₂ := Real.sin) g (Real.hasDerivAt_sin (hOf g b)) hd_h).congr_deriv (by ring)
    exact ((hsin.const_mul (U * Real.cos (switchA b))).add (hd_Dh.const_mul (Real.sin (switchA b)))).congr_deriv (by ring)
  exact (h1.add h2).congr_deriv (by unfold mggFn; ring)

theorem hasDerivAt_mgFn_b {U g b : ℝ} {x : ℝ → ℝ}
    (hb : b ∈ Ioo (0.70 : ℝ) 0.72)
    (hxh : 0 < 1 - (x (hOf g b)) ^ 2) (hdh : odeDen U (hOf g b) (x (hOf g b)) ≠ 0)
    (hdxh : HasDerivAt x (odeR U (hOf g b) (x (hOf g b))) (hOf g b)) :
    HasDerivAt (fun s => mgFn U x g s) (mgbFn U x g b) b := by
  have hda := hasDerivAt_switchA hb
  have hd_h : HasDerivAt (fun s => hOf g s) (switchAP b - 1) b := by
    unfold hOf; exact (((hasDerivAt_const b (-g)).sub (hasDerivAt_id b)).add hda).congr_deriv (by ring)
  have hd_Dh : HasDerivAt (fun s => odeD0 U (hOf g s) (x (hOf g s)))
      (odeH0 U (hOf g b) (x (hOf g b)) * (switchAP b - 1)) b :=
    ((hasDerivAt_odeD0_along_ODE hxh hdh hdxh).comp b hd_h).congr_deriv (by ring)
  have h1 : HasDerivAt (fun s => F2 U g s (odeD0 U g (x g))) (F4 U g b (odeD0 U g (x g))) b := by
    unfold F2 F4
    exact (((Real.hasDerivAt_cos b).const_mul U).mul_const (Real.sin g) |>.add
      ((Real.hasDerivAt_sin b).mul_const (odeD0 U g (x g)))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s => F2 U (hOf g s) (switchA s) (odeD0 U (hOf g s) (x (hOf g s))))
      (switchAP b * F4 U (hOf g b) (switchA b) (odeD0 U (hOf g b) (x (hOf g b))) +
       (switchAP b - 1) * F5 U (hOf g b) (switchA b) (odeH0 U (hOf g b) (x (hOf g b)))) b := by
    unfold F2 F4 F5
    have hca : HasDerivAt (fun s => Real.cos (switchA s)) (-Real.sin (switchA b) * switchAP b) b :=
      ((Real.hasDerivAt_cos (switchA b)).comp b hda).congr_deriv (by ring)
    have hsa : HasDerivAt (fun s => Real.sin (switchA s)) (Real.cos (switchA b) * switchAP b) b :=
      ((Real.hasDerivAt_sin (switchA b)).comp b hda).congr_deriv (by ring)
    have hsh : HasDerivAt (fun s => Real.sin (hOf g s)) (Real.cos (hOf g b) * (switchAP b - 1)) b :=
      ((Real.hasDerivAt_sin (hOf g b)).comp b hd_h).congr_deriv (by ring)
    exact (((hca.const_mul U).mul hsh).add (hsa.mul hd_Dh)).congr_deriv (by ring)
  exact (h1.add h2).congr_deriv (by unfold mgbFn; ring)

theorem hasDerivAt_mbFn_g {U g b : ℝ} {x : ℝ → ℝ}
    (hxg : 0 < 1 - (x g) ^ 2) (hdg : odeDen U g (x g) ≠ 0) (hdxg : HasDerivAt x (odeR U g (x g)) g)
    (hxh : 0 < 1 - (x (hOf g b)) ^ 2) (hdh : odeDen U (hOf g b) (x (hOf g b)) ≠ 0)
    (hdxh : HasDerivAt x (odeR U (hOf g b) (x (hOf g b))) (hOf g b)) :
    HasDerivAt (fun t => mbFn U x t b) (mgbFn U x g b) g := by
  have hd_h : HasDerivAt (fun t => hOf t b) (-1) g := by
    unfold hOf; exact (((hasDerivAt_id g).neg.sub (hasDerivAt_const g b)).add (hasDerivAt_const g _)).congr_deriv (by ring)
  have hd_Kg := hasDerivAt_odeK0_along_ODE hxg hdg hdxg
  have hd_Kh : HasDerivAt (fun t => odeK0 U (hOf t b) (x (hOf t b))) (-odeD0 U (hOf g b) (x (hOf g b))) g :=
    (HasDerivAt.comp (h := fun t => hOf t b) (h₂ := fun s => odeK0 U s (x s)) g
      (hasDerivAt_odeK0_along_ODE hxh hdh hdxh) hd_h).congr_deriv (by ring)
  have hd_Dh : HasDerivAt (fun t => odeD0 U (hOf t b) (x (hOf t b))) (-odeH0 U (hOf g b) (x (hOf g b))) g :=
    (HasDerivAt.comp (h := fun t => hOf t b) (h₂ := fun s => odeD0 U s (x s)) g
      (hasDerivAt_odeD0_along_ODE hxh hdh hdxh) hd_h).congr_deriv (by ring)
  have h1 : HasDerivAt (fun t => F1 U t b (odeK0 U t (x t))) (F4 U g b (odeD0 U g (x g))) g := by
    unfold F1 F4
    exact ((hasDerivAt_const g (-1 : ℝ)).add ((Real.hasDerivAt_cos g).const_mul (U * Real.sin b)) |>.add
      (hd_Kg.const_mul (Real.cos b))).congr_deriv (by ring)
  have hch : HasDerivAt (fun t => Real.cos (hOf t b)) (Real.sin (hOf g b)) g :=
    (HasDerivAt.comp (h := fun t => hOf t b) (h₂ := Real.cos) g (Real.hasDerivAt_cos (hOf g b)) hd_h).congr_deriv (by ring)
  have hsh : HasDerivAt (fun t => Real.sin (hOf t b)) (-Real.cos (hOf g b)) g :=
    (HasDerivAt.comp (h := fun t => hOf t b) (h₂ := Real.sin) g (Real.hasDerivAt_sin (hOf g b)) hd_h).congr_deriv (by ring)
  have h2 : HasDerivAt (fun t => F1 U (hOf t b) (switchA b) (odeK0 U (hOf t b) (x (hOf t b))))
      (-F4 U (hOf g b) (switchA b) (odeD0 U (hOf g b) (x (hOf g b)))) g := by
    unfold F1 F4
    exact ((hasDerivAt_const g (-1 : ℝ)).add (hch.const_mul (U * Real.sin (switchA b))) |>.add
      (hd_Kh.const_mul (Real.cos (switchA b)))).congr_deriv (by ring)
  have h3 : HasDerivAt (fun t => F2 U (hOf t b) (switchA b) (odeD0 U (hOf t b) (x (hOf t b))))
      (-F5 U (hOf g b) (switchA b) (odeH0 U (hOf g b) (x (hOf g b)))) g := by
    unfold F2 F5
    exact ((hsh.const_mul (U * Real.cos (switchA b))).add (hd_Dh.const_mul (Real.sin (switchA b)))).congr_deriv (by ring)
  exact ((h1.sub (h2.const_mul (switchAP b))).sub (h3.const_mul (switchAP b - 1))).congr_deriv (by unfold mgbFn; ring)

theorem hasDerivAt_mbFn_b {U g b : ℝ} {x : ℝ → ℝ}
    (hb : b ∈ Ioo (0.70 : ℝ) 0.72)
    (hxh : 0 < 1 - (x (hOf g b)) ^ 2) (hdh : odeDen U (hOf g b) (x (hOf g b)) ≠ 0)
    (hdxh : HasDerivAt x (odeR U (hOf g b) (x (hOf g b))) (hOf g b)) :
    HasDerivAt (fun s => mbFn U x g s) (mbbFn U x g b) b := by
  have hda := hasDerivAt_switchA hb
  have hdp := hasDerivAt_switchAP hb
  have hd_h : HasDerivAt (fun s => hOf g s) (switchAP b - 1) b := by
    unfold hOf; exact (((hasDerivAt_const b (-g)).sub (hasDerivAt_id b)).add hda).congr_deriv (by ring)
  have hd_Kh : HasDerivAt (fun s => odeK0 U (hOf g s) (x (hOf g s)))
      (odeD0 U (hOf g b) (x (hOf g b)) * (switchAP b - 1)) b :=
    ((hasDerivAt_odeK0_along_ODE hxh hdh hdxh).comp b hd_h).congr_deriv (by ring)
  have hd_Dh : HasDerivAt (fun s => odeD0 U (hOf g s) (x (hOf g s)))
      (odeH0 U (hOf g b) (x (hOf g b)) * (switchAP b - 1)) b :=
    ((hasDerivAt_odeD0_along_ODE hxh hdh hdxh).comp b hd_h).congr_deriv (by ring)
  have hca : HasDerivAt (fun s => Real.cos (switchA s)) (-Real.sin (switchA b) * switchAP b) b :=
    ((Real.hasDerivAt_cos (switchA b)).comp b hda).congr_deriv (by ring)
  have hsa : HasDerivAt (fun s => Real.sin (switchA s)) (Real.cos (switchA b) * switchAP b) b :=
    ((Real.hasDerivAt_sin (switchA b)).comp b hda).congr_deriv (by ring)
  have hch : HasDerivAt (fun s => Real.cos (hOf g s)) (-Real.sin (hOf g b) * (switchAP b - 1)) b :=
    ((Real.hasDerivAt_cos (hOf g b)).comp b hd_h).congr_deriv (by ring)
  have hsh : HasDerivAt (fun s => Real.sin (hOf g s)) (Real.cos (hOf g b) * (switchAP b - 1)) b :=
    ((Real.hasDerivAt_sin (hOf g b)).comp b hd_h).congr_deriv (by ring)
  have h1 : HasDerivAt (fun s => F1 U g s (odeK0 U g (x g))) (F3 U g b (odeK0 U g (x g))) b := by
    unfold F1 F3
    exact ((hasDerivAt_const b (-1 : ℝ)).add (((Real.hasDerivAt_sin b).const_mul U).mul_const (Real.cos g)) |>.add
      ((Real.hasDerivAt_cos b).mul_const (odeK0 U g (x g)))).congr_deriv (by ring)
  have h2 : HasDerivAt (fun s => F1 U (hOf g s) (switchA s) (odeK0 U (hOf g s) (x (hOf g s))))
      (switchAP b * F3 U (hOf g b) (switchA b) (odeK0 U (hOf g b) (x (hOf g b))) +
       (switchAP b - 1) * F4 U (hOf g b) (switchA b) (odeD0 U (hOf g b) (x (hOf g b)))) b := by
    unfold F1 F3 F4
    exact ((hasDerivAt_const b (-1 : ℝ)).add ((hsa.const_mul U).mul hch) |>.add (hca.mul hd_Kh)).congr_deriv (by ring)
  have h3 : HasDerivAt (fun s => F2 U (hOf g s) (switchA s) (odeD0 U (hOf g s) (x (hOf g s))))
      (switchAP b * F4 U (hOf g b) (switchA b) (odeD0 U (hOf g b) (x (hOf g b))) +
       (switchAP b - 1) * F5 U (hOf g b) (switchA b) (odeH0 U (hOf g b) (x (hOf g b)))) b := by
    unfold F2 F4 F5
    exact (((hca.const_mul U).mul hsh).add (hsa.mul hd_Dh)).congr_deriv (by ring)
  have hdq : HasDerivAt (fun s => switchAP s - 1) (switchAR b) b :=
    (hdp.sub (hasDerivAt_const b (1 : ℝ))).congr_deriv (by ring)
  exact ((h1.sub (hdp.mul h2)).sub (hdq.mul h3)).congr_deriv (by unfold mbbFn; ring)

/-! ## 6. 2D Krawczyk / Banach 压缩验证 `root(table)` 存在唯一性与紧包围 -/

/-- 区间版 `(K, D, H)`。 -/
def ivKDH (xI gI : Iv) (sw : Nat × Nat) : Iv × Iv × Iv × Iv × Iv :=
  let cg := Iv.cosMac gI
  let sg := Iv.sinMacNeg gI
  let x2 := Iv.sq xI
  let x3 := Iv.mul x2 xI
  let omx2 := Iv.sub (Iv.ofIntScaled S) x2
  let c : Iv := ⟨sw.1, sw.2⟩
  let c3 := Iv.mul c (Iv.mul c c)
  let K := Iv.div
    (Iv.add (Iv.sub (Iv.ofIntScaled S) (Iv.mul (Iv.ofIntScaled (2 * S)) x2))
      (Iv.mul UIv (Iv.add (Iv.mul x3 cg) (Iv.mul omx2 sg)))) c3
  let D := Iv.div
    (Iv.sub (Iv.mul UIv (Iv.add cg (Iv.mul (Iv.mul xI omx2) sg))) xI) c3
  let H := Iv.div
    (Iv.sub (Iv.mul (Iv.mul (Iv.sub (Iv.ofIntScaled (2 * S)) x2) UIv) (Iv.mul xI cg))
      (Iv.ofIntScaled S)) c3
  (K, D, H, cg, sg)

structure MBox where
  m : Iv
  mg : Iv
  mb : Iv
  mgg : Iv
  mgb : Iv
  mbb : Iv
deriving Repr, DecidableEq

/-- 区间版 `M(table, g, b)`（严格对齐 `arbproof.py` L119–129）。 -/
def ivM (gI bI aI xgI xhI : Iv) (swg swh : Nat × Nat) : MBox :=
  let (Kg, Dg, Hg, cg, sg) := ivKDH xgI gI swg
  let cb := Iv.cosMac bI; let sb := Iv.sinMacPos bI
  let ca := Iv.cosMac aI; let sa := Iv.sinMacPos aI
  let hI := Iv.add (Iv.sub (Iv.neg gI) bI) aI
  let (Kh, Dh, Hh, ch, sh) := ivKDH xhI hI swh
  let one := Iv.ofIntScaled S
  let f0 := Iv.add (Iv.sub (Iv.neg bI) (Iv.mul UIv (Iv.mul cb cg))) (Iv.mul sb Kg)
  let f1 := Iv.add (Iv.add (Iv.neg one) (Iv.mul UIv (Iv.mul sb cg))) (Iv.mul cb Kg)
  let f2 := Iv.add (Iv.mul UIv (Iv.mul cb sg)) (Iv.mul sb Dg)
  let f3 := Iv.sub (Iv.mul UIv (Iv.mul cb cg)) (Iv.mul sb Kg)
  let f4 := Iv.add (Iv.neg (Iv.mul UIv (Iv.mul sb sg))) (Iv.mul cb Dg)
  let f5 := Iv.add (Iv.mul UIv (Iv.mul cb cg)) (Iv.mul sb Hg)
  let j0 := Iv.add (Iv.sub (Iv.neg aI) (Iv.mul UIv (Iv.mul ca ch))) (Iv.mul sa Kh)
  let j1 := Iv.add (Iv.add (Iv.neg one) (Iv.mul UIv (Iv.mul sa ch))) (Iv.mul ca Kh)
  let j2 := Iv.add (Iv.mul UIv (Iv.mul ca sh)) (Iv.mul sa Dh)
  let j3 := Iv.sub (Iv.mul UIv (Iv.mul ca ch)) (Iv.mul sa Kh)
  let j4 := Iv.add (Iv.neg (Iv.mul UIv (Iv.mul sa sh))) (Iv.mul ca Dh)
  let j5 := Iv.add (Iv.mul UIv (Iv.mul ca ch)) (Iv.mul sa Hh)
  let p := Iv.div (Iv.sub one cb) (Iv.add one ca)
  let q := Iv.sub p one
  let r := Iv.div (Iv.add sb (Iv.mul sa (Iv.sq p))) (Iv.add one ca)
  let m := Iv.sub f0 j0
  let mg := Iv.add f2 j2
  let mb := Iv.sub (Iv.sub f1 (Iv.mul p j1)) (Iv.mul q j2)
  let mgg := Iv.sub f5 j5
  let mgb := Iv.add (Iv.add f4 (Iv.mul p j4)) (Iv.mul q j5)
  let mbb := Iv.sub
    (Iv.sub (Iv.sub (Iv.sub f3 (Iv.mul (Iv.sq p) j3))
      (Iv.mul (Iv.ofIntScaled (2 * S)) (Iv.mul (Iv.mul p q) j4)))
      (Iv.mul (Iv.sq q) j5))
    (Iv.mul r (Iv.add j1 j2))
  ⟨m, mg, mb, mgg, mgb, mbb⟩

def kdhPremOk (xI : Iv) (sw : Nat × Nat) : Bool :=
  let omx2 := Iv.sub (Iv.ofIntScaled S) (Iv.sq xI)
  let c : Iv := ⟨sw.1, sw.2⟩
  (0 < omx2.lo) && (0 < sw.1) &&
  ((sw.1 : ℤ) * (sw.1 : ℤ) ≤ omx2.lo * S) &&
  (omx2.hi * S ≤ (sw.2 : ℤ) * (sw.2 : ℤ)) &&
  (0 < (Iv.mul c (Iv.mul c c)).lo)

def aBoxCheck (bI aI : Iv) : Bool :=
  (70000000000000000000 ≤ bI.lo) && (bI.hi ≤ 72000000000000000000) &&
  (0 ≤ aI.lo) && (aI.hi ≤ 50000000000000000000) &&
  ((Iv.add (Iv.ofIntScaled aI.lo) (Iv.sinMacPos (Iv.ofIntScaled aI.lo))).hi <
   (Iv.sub (Iv.ofIntScaled bI.lo) (Iv.sinMacPos (Iv.ofIntScaled bI.lo))).lo) &&
  ((Iv.sub (Iv.ofIntScaled bI.hi) (Iv.sinMacPos (Iv.ofIntScaled bI.hi))).hi <
   (Iv.add (Iv.ofIntScaled aI.hi) (Iv.sinMacPos (Iv.ofIntScaled aI.hi))).lo)

def m0Box : MBox := ivM g0Iv b0Iv a0Iv xg0Iv xh0Iv xg0SW xh0SW
def mBBox : MBox := ivM gBIv bBIv aBIv xgBIv xhBIv xgBSW xhBSW

def rootCertOk : Bool :=
  -- 1. Switch angle and segment bounds for center (g0, b0) and box B_{2e-5} and tight box B_{1.2e-8}
  aBoxCheck b0Iv a0Iv && aBoxCheck bBIv aBIv && aBoxCheck bTIv aTIv &&
  -- h enclosures
  (h0Iv.lo ≤ (Iv.add (Iv.sub (Iv.neg g0Iv) b0Iv) a0Iv).lo) &&
  ((Iv.add (Iv.sub (Iv.neg g0Iv) b0Iv) a0Iv).hi ≤ h0Iv.hi) &&
  (hBIv.lo ≤ (Iv.add (Iv.sub (Iv.neg gBIv) bBIv) aBIv).lo) &&
  ((Iv.add (Iv.sub (Iv.neg gBIv) bBIv) aBIv).hi ≤ hBIv.hi) &&
  (hTIv.lo ≤ (Iv.add (Iv.sub (Iv.neg gTIv) bTIv) aTIv).lo) &&
  ((Iv.add (Iv.sub (Iv.neg gTIv) bTIv) aTIv).hi ≤ hTIv.hi) &&
  -- x(g) from seg 15, x(h) from seg 11
  (xg0Iv.lo ≤ (evalXAt 15 g0Iv).lo) && ((evalXAt 15 g0Iv).hi ≤ xg0Iv.hi) &&
  (xh0Iv.lo ≤ (evalXAt 11 h0Iv).lo) && ((evalXAt 11 h0Iv).hi ≤ xh0Iv.hi) &&
  (xgBIv.lo ≤ (evalXAt 15 gBIv).lo) && ((evalXAt 15 gBIv).hi ≤ xgBIv.hi) &&
  (xhBIv.lo ≤ (evalXAt 11 hBIv).lo) && ((evalXAt 11 hBIv).hi ≤ xhBIv.hi) &&
  (xgTIv.lo ≤ (evalXAt 15 gTIv).lo) && ((evalXAt 15 gTIv).hi ≤ xgTIv.hi) &&
  (xhTIv.lo ≤ (evalXAt 11 hTIv).lo) && ((evalXAt 11 hTIv).hi ≤ xhTIv.hi) &&
  -- sqrt witnesses & positivity of 1 + cos a
  kdhPremOk xg0Iv xg0SW && kdhPremOk xh0Iv xh0SW &&
  kdhPremOk xgBIv xgBSW && kdhPremOk xhBIv xhBSW &&
  kdhPremOk xgTIv xgTSW && kdhPremOk xhTIv xhTSW &&
  (0 < (Iv.add (Iv.ofIntScaled S) (Iv.cosMac a0Iv)).lo) &&
  (0 < (Iv.add (Iv.ofIntScaled S) (Iv.cosMac aBIv)).lo) &&
  -- h <= 0, g <= 0, h, g within seg 11/15
  (hBIv.hi ≤ 0) && (gBIv.hi ≤ -28300000000000000000) &&
  -- 2. Hessian positive definiteness & good(Hess, 0.0005) on B_{2e-5}
  (0 < mBBox.mgg.lo) && (0 < mBBox.mbb.lo) &&
  (50000000000000000 < mBBox.mgg.lo) && -- > 0.0005
  (0 < (Iv.sub (Iv.mul (Iv.sub mBBox.mgg (Iv.ofIntScaled 50000000000000000))
                       (Iv.sub mBBox.mbb (Iv.ofIntScaled 50000000000000000)))
               (Iv.sq mBBox.mgb)).lo) &&
  -- 3. J0 invertibility: det(J0) > 0
  (0 < J00Z * J11Z - J01Z * J01Z) &&
  -- 4. Krawczyk contraction L <= 1/4 on B_{2e-5}
  let one := Iv.ofIntScaled S
  let j00 := Iv.ofIntScaled J00Z; let j01 := Iv.ofIntScaled J01Z; let j11 := Iv.ofIntScaled J11Z
  let e00 := Iv.sub one (Iv.add (Iv.mul j00 mBBox.mgg) (Iv.mul j01 mBBox.mgb))
  let e01 := Iv.neg (Iv.add (Iv.mul j00 mBBox.mgb) (Iv.mul j01 mBBox.mbb))
  let e10 := Iv.neg (Iv.add (Iv.mul j01 mBBox.mgg) (Iv.mul j11 mBBox.mgb))
  let e11 := Iv.sub one (Iv.add (Iv.mul j01 mBBox.mgb) (Iv.mul j11 mBBox.mbb))
  let L_inf := max (e00.absMax + e01.absMax) (e10.absMax + e11.absMax)
  let d0 := Iv.add (Iv.mul j00 m0Box.mg) (Iv.mul j01 m0Box.mb)
  let d1 := Iv.add (Iv.mul j01 m0Box.mg) (Iv.mul j11 m0Box.mb)
  let delta := max d0.absMax d1.absMax
  (L_inf ≤ S / 4) &&
  (delta + RBOXZ / 4 ≤ RBOXZ) &&
  (4 * delta ≤ 3 * RTIGHTZ)

private theorem rCert_a0 : aBoxCheck b0Iv a0Iv = true := by rfl
private theorem rCert_aB : aBoxCheck bBIv aBIv = true := by rfl
private theorem rCert_aT : aBoxCheck bTIv aTIv = true := by rfl
private theorem rCert_h :
    ((h0Iv.lo ≤ (Iv.add (Iv.sub (Iv.neg g0Iv) b0Iv) a0Iv).lo) &&
     ((Iv.add (Iv.sub (Iv.neg g0Iv) b0Iv) a0Iv).hi ≤ h0Iv.hi) &&
     (hBIv.lo ≤ (Iv.add (Iv.sub (Iv.neg gBIv) bBIv) aBIv).lo) &&
     ((Iv.add (Iv.sub (Iv.neg gBIv) bBIv) aBIv).hi ≤ hBIv.hi) &&
     (hTIv.lo ≤ (Iv.add (Iv.sub (Iv.neg gTIv) bTIv) aTIv).lo) &&
     ((Iv.add (Iv.sub (Iv.neg gTIv) bTIv) aTIv).hi ≤ hTIv.hi)) = true := by rfl
set_option maxRecDepth 4096 in
private theorem rCert_x :
    ((xg0Iv.lo ≤ (evalXAt 15 g0Iv).lo) && ((evalXAt 15 g0Iv).hi ≤ xg0Iv.hi) &&
     (xh0Iv.lo ≤ (evalXAt 11 h0Iv).lo) && ((evalXAt 11 h0Iv).hi ≤ xh0Iv.hi) &&
     (xgBIv.lo ≤ (evalXAt 15 gBIv).lo) && ((evalXAt 15 gBIv).hi ≤ xgBIv.hi) &&
     (xhBIv.lo ≤ (evalXAt 11 hBIv).lo) && ((evalXAt 11 hBIv).hi ≤ xhBIv.hi) &&
     (xgTIv.lo ≤ (evalXAt 15 gTIv).lo) && ((evalXAt 15 gTIv).hi ≤ xgTIv.hi) &&
     (xhTIv.lo ≤ (evalXAt 11 hTIv).lo) && ((evalXAt 11 hTIv).hi ≤ xhTIv.hi)) = true := by decide
private theorem rCert_sw :
    (kdhPremOk xg0Iv xg0SW && kdhPremOk xh0Iv xh0SW &&
     kdhPremOk xgBIv xgBSW && kdhPremOk xhBIv xhBSW &&
     kdhPremOk xgTIv xgTSW && kdhPremOk xhTIv xhTSW) = true := by rfl
private theorem rCert_dom :
    ((0 < (Iv.add (Iv.ofIntScaled S) (Iv.cosMac a0Iv)).lo) &&
     (0 < (Iv.add (Iv.ofIntScaled S) (Iv.cosMac aBIv)).lo) &&
     (hBIv.hi ≤ 0) && (gBIv.hi ≤ -28300000000000000000)) = true := by rfl
set_option maxRecDepth 4096 in
private theorem rCert_hess :
    ((0 < mBBox.mgg.lo) && (0 < mBBox.mbb.lo) &&
     (50000000000000000 < mBBox.mgg.lo) &&
     (0 < (Iv.sub (Iv.mul (Iv.sub mBBox.mgg (Iv.ofIntScaled 50000000000000000))
                          (Iv.sub mBBox.mbb (Iv.ofIntScaled 50000000000000000)))
                  (Iv.sq mBBox.mgb)).lo) &&
     (0 < J00Z * J11Z - J01Z * J01Z)) = true := by decide
set_option maxRecDepth 4096 in
private theorem rCert_kraw :
    (let one := Iv.ofIntScaled S
     let j00 := Iv.ofIntScaled J00Z; let j01 := Iv.ofIntScaled J01Z; let j11 := Iv.ofIntScaled J11Z
     let e00 := Iv.sub one (Iv.add (Iv.mul j00 mBBox.mgg) (Iv.mul j01 mBBox.mgb))
     let e01 := Iv.neg (Iv.add (Iv.mul j00 mBBox.mgb) (Iv.mul j01 mBBox.mbb))
     let e10 := Iv.neg (Iv.add (Iv.mul j01 mBBox.mgg) (Iv.mul j11 mBBox.mgb))
     let e11 := Iv.sub one (Iv.add (Iv.mul j01 mBBox.mgb) (Iv.mul j11 mBBox.mbb))
     let L_inf := max (e00.absMax + e01.absMax) (e10.absMax + e11.absMax)
     let d0 := Iv.add (Iv.mul j00 m0Box.mg) (Iv.mul j01 m0Box.mb)
     let d1 := Iv.add (Iv.mul j01 m0Box.mg) (Iv.mul j11 m0Box.mb)
     let delta := max d0.absMax d1.absMax
     (L_inf ≤ S / 4) &&
     (delta + RBOXZ / 4 ≤ RBOXZ) &&
     (4 * delta ≤ 3 * RTIGHTZ)) = true := by decide

theorem rootCertOk_true : rootCertOk = true := by
  unfold rootCertOk
  simp only [Bool.and_eq_true]
  have h1 := rCert_h; simp only [Bool.and_eq_true] at h1
  have h2 := rCert_x; simp only [Bool.and_eq_true] at h2
  have h3 := rCert_sw; simp only [Bool.and_eq_true] at h3
  have h4 := rCert_dom; simp only [Bool.and_eq_true] at h4
  have h5 := rCert_hess; simp only [Bool.and_eq_true] at h5
  have h6 := rCert_kraw; simp only [Bool.and_eq_true] at h6
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rCert_a0, rCert_aB⟩, rCert_aT⟩,
    h1.1.1.1.1.1⟩, h1.1.1.1.1.2⟩, h1.1.1.1.2⟩, h1.1.1.2⟩, h1.1.2⟩, h1.2⟩,
    h2.1.1.1.1.1.1.1.1.1.1.1⟩, h2.1.1.1.1.1.1.1.1.1.1.2⟩, h2.1.1.1.1.1.1.1.1.1.2⟩, h2.1.1.1.1.1.1.1.1.2⟩,
    h2.1.1.1.1.1.1.1.2⟩, h2.1.1.1.1.1.1.2⟩, h2.1.1.1.1.1.2⟩, h2.1.1.1.1.2⟩,
    h2.1.1.1.2⟩, h2.1.1.2⟩, h2.1.2⟩, h2.2⟩,
    h3.1.1.1.1.1⟩, h3.1.1.1.1.2⟩, h3.1.1.1.2⟩, h3.1.1.2⟩, h3.1.2⟩, h3.2⟩,
    h4.1.1.1⟩, h4.1.1.2⟩, h4.1.2⟩, h4.2⟩,
    h5.1.1.1.1⟩, h5.1.1.1.2⟩, h5.1.1.2⟩, h5.1.2⟩, h5.2⟩,
    ⟨⟨h6.1.1, h6.1.2⟩, h6.2⟩⟩

private lemma mem_one_iv : (Iv.ofIntScaled S).mem (1 : ℝ) := by
  have heq : (S : ℝ) / SR = 1 := by change SR / SR = 1; exact div_self SR_ne
  exact ⟨by change (S : ℝ) / SR ≤ 1; linarith, by change 1 ≤ (S : ℝ) / SR; linarith⟩

private lemma mem_two_iv : (Iv.ofIntScaled (2 * S)).mem (2 : ℝ) := by
  have heq : ((2 * S : ℤ) : ℝ) / SR = 2 := by rw [Int.cast_mul]; change (2 : ℝ) * SR / SR = 2; field_simp [SR_ne]
  exact ⟨by change ((2 * S : ℤ) : ℝ) / SR ≤ 2; linarith, by change 2 ≤ ((2 * S : ℤ) : ℝ) / SR; linarith⟩

private theorem mem_ivKDH {U g : ℝ} {xI gI : Iv} {sw : Nat × Nat} {xv : ℝ}
    (hU : UIv.mem U) (hg_np : g ≤ 0) (hg : gI.mem g) (hx : xI.mem xv)
    (hsw : kdhPremOk xI sw = true) :
    let (K, D, H, cg, sg) := ivKDH xI gI sw
    K.mem (odeK0 U g xv) ∧ D.mem (odeD0 U g xv) ∧ H.mem (odeH0 U g xv) ∧
    cg.mem (Real.cos g) ∧ sg.mem (Real.sin g) := by
  simp only [kdhPremOk, Bool.and_eq_true, decide_eq_true_eq] at hsw
  rcases hsw with ⟨⟨⟨⟨homx_pos, _⟩, hsw1⟩, hsw2⟩, hc3_pos⟩
  have h1 := mem_one_iv
  have h2 := mem_two_iv
  have hcg := Iv.mem_cosMac hg
  have hsg := Iv.mem_sinMacNeg hg_np hg
  have hx2 := Iv.mem_sq hx
  have hx3 : (Iv.mul (Iv.sq xI) xI).mem (xv ^ 3) := by
    have := Iv.mem_mul hx2 hx; rwa [show xv ^ 2 * xv = xv ^ 3 by ring] at this
  have homx2 := Iv.mem_sub h1 hx2
  have hc := Iv.mem_sqrtWith sw homx_pos.le hsw1 hsw2 homx2
  have hc3 : (Iv.mul ⟨sw.1, sw.2⟩ (Iv.mul ⟨sw.1, sw.2⟩ ⟨sw.1, sw.2⟩)).mem
      ((Real.sqrt (1 - xv ^ 2)) ^ 3) := by
    have := Iv.mem_mul hc (Iv.mem_mul hc hc)
    rwa [show Real.sqrt (1 - xv ^ 2) * (Real.sqrt (1 - xv ^ 2) * Real.sqrt (1 - xv ^ 2)) =
      (Real.sqrt (1 - xv ^ 2)) ^ 3 by ring] at this
  have hnumK := Iv.mem_add (Iv.mem_sub h1 (Iv.mem_mul h2 hx2))
    (Iv.mem_mul hU (Iv.mem_add (Iv.mem_mul hx3 hcg) (Iv.mem_mul homx2 hsg)))
  have hnumD := Iv.mem_sub
    (Iv.mem_mul hU (Iv.mem_add hcg (Iv.mem_mul (Iv.mem_mul hx homx2) hsg))) hx
  have hnumH := Iv.mem_sub (Iv.mem_mul (Iv.mem_mul (Iv.mem_sub h2 hx2) hU) (Iv.mem_mul hx hcg)) h1
  rw [show (2 - xv ^ 2) * U * (xv * Real.cos g) - 1 = (2 - xv ^ 2) * U * xv * Real.cos g - 1 by ring] at hnumH
  refine ⟨?_, ?_, ?_, hcg, hsg⟩
  · exact Iv.mem_div_of_pos hc3_pos hnumK hc3
  · exact Iv.mem_div_of_pos hc3_pos hnumD hc3
  · exact Iv.mem_div_of_pos hc3_pos hnumH hc3

private theorem mem_ivM {U g b : ℝ} {x : ℝ → ℝ}
    {gI bI aI xgI xhI : Iv} {swg swh : Nat × Nat}
    (hU : UIv.mem U)
    (hg_np : g ≤ 0) (hh_np : hOf g b ≤ 0)
    (hb_nn : 0 ≤ b) (ha_nn : 0 ≤ switchA b)
    (hg : gI.mem g) (hb : bI.mem b) (ha : aI.mem (switchA b))
    (hxg : xgI.mem (x g)) (hxh : xhI.mem (x (hOf g b)))
    (hswg : kdhPremOk xgI swg = true) (hswh : kdhPremOk xhI swh = true)
    (h1pca : 0 < (Iv.add (Iv.ofIntScaled S) (Iv.cosMac aI)).lo) :
    let mb := ivM gI bI aI xgI xhI swg swh
    mb.mg.mem (mgFn U x g b) ∧
    mb.mb.mem (mbFn U x g b) ∧
    mb.mgg.mem (mggFn U x g b) ∧
    mb.mgb.mem (mgbFn U x g b) ∧
    mb.mbb.mem (mbbFn U x g b) := by
  have h1 := mem_one_iv
  have h2 := mem_two_iv
  have hKDHg := mem_ivKDH hU hg_np hg hxg hswg
  have hh_mem : (Iv.add (Iv.sub (Iv.neg gI) bI) aI).mem (hOf g b) :=
    Iv.mem_add (Iv.mem_sub (Iv.mem_neg hg) hb) ha
  have hKDHh := mem_ivKDH hU hh_np hh_mem hxh hswh
  have hcb := Iv.mem_cosMac hb
  have hsb := Iv.mem_sinMacPos hb_nn hb
  have hca := Iv.mem_cosMac ha
  have hsa := Iv.mem_sinMacPos ha_nn ha
  have hKg := hKDHg.1; have hDg := hKDHg.2.1; have hHg := hKDHg.2.2.1
  have hcg := hKDHg.2.2.2.1; have hsg := hKDHg.2.2.2.2
  have hKh := hKDHh.1; have hDh := hKDHh.2.1; have hHh := hKDHh.2.2.1
  have hch := hKDHh.2.2.2.1; have hsh := hKDHh.2.2.2.2
  have hf1 := Iv.mem_add (Iv.mem_add (Iv.mem_neg h1) (Iv.mem_mul hU (Iv.mem_mul hsb hcg))) (Iv.mem_mul hcb hKg)
  rw [show -1 + U * (Real.sin b * Real.cos g) + Real.cos b * odeK0 U g (x g) = F1 U g b (odeK0 U g (x g)) by unfold F1; ring] at hf1
  have hf2 := Iv.mem_add (Iv.mem_mul hU (Iv.mem_mul hcb hsg)) (Iv.mem_mul hsb hDg)
  rw [show U * (Real.cos b * Real.sin g) + Real.sin b * odeD0 U g (x g) = F2 U g b (odeD0 U g (x g)) by unfold F2; ring] at hf2
  have hf3 := Iv.mem_sub (Iv.mem_mul hU (Iv.mem_mul hcb hcg)) (Iv.mem_mul hsb hKg)
  rw [show U * (Real.cos b * Real.cos g) - Real.sin b * odeK0 U g (x g) = F3 U g b (odeK0 U g (x g)) by unfold F3; ring] at hf3
  have hf4 := Iv.mem_add (Iv.mem_neg (Iv.mem_mul hU (Iv.mem_mul hsb hsg))) (Iv.mem_mul hcb hDg)
  rw [show -(U * (Real.sin b * Real.sin g)) + Real.cos b * odeD0 U g (x g) = F4 U g b (odeD0 U g (x g)) by unfold F4; ring] at hf4
  have hf5 := Iv.mem_add (Iv.mem_mul hU (Iv.mem_mul hcb hcg)) (Iv.mem_mul hsb hHg)
  rw [show U * (Real.cos b * Real.cos g) + Real.sin b * odeH0 U g (x g) = F5 U g b (odeH0 U g (x g)) by unfold F5; ring] at hf5
  have hj1 := Iv.mem_add (Iv.mem_add (Iv.mem_neg h1) (Iv.mem_mul hU (Iv.mem_mul hsa hch))) (Iv.mem_mul hca hKh)
  rw [show -1 + U * (Real.sin (switchA b) * Real.cos (hOf g b)) + Real.cos (switchA b) * odeK0 U (hOf g b) (x (hOf g b)) =
    F1 U (hOf g b) (switchA b) (odeK0 U (hOf g b) (x (hOf g b))) by unfold F1; ring] at hj1
  have hj2 := Iv.mem_add (Iv.mem_mul hU (Iv.mem_mul hca hsh)) (Iv.mem_mul hsa hDh)
  rw [show U * (Real.cos (switchA b) * Real.sin (hOf g b)) + Real.sin (switchA b) * odeD0 U (hOf g b) (x (hOf g b)) =
    F2 U (hOf g b) (switchA b) (odeD0 U (hOf g b) (x (hOf g b))) by unfold F2; ring] at hj2
  have hj3 := Iv.mem_sub (Iv.mem_mul hU (Iv.mem_mul hca hch)) (Iv.mem_mul hsa hKh)
  rw [show U * (Real.cos (switchA b) * Real.cos (hOf g b)) - Real.sin (switchA b) * odeK0 U (hOf g b) (x (hOf g b)) =
    F3 U (hOf g b) (switchA b) (odeK0 U (hOf g b) (x (hOf g b))) by unfold F3; ring] at hj3
  have hj4 := Iv.mem_add (Iv.mem_neg (Iv.mem_mul hU (Iv.mem_mul hsa hsh))) (Iv.mem_mul hca hDh)
  rw [show -(U * (Real.sin (switchA b) * Real.sin (hOf g b))) + Real.cos (switchA b) * odeD0 U (hOf g b) (x (hOf g b)) =
    F4 U (hOf g b) (switchA b) (odeD0 U (hOf g b) (x (hOf g b))) by unfold F4; ring] at hj4
  have hj5 := Iv.mem_add (Iv.mem_mul hU (Iv.mem_mul hca hch)) (Iv.mem_mul hsa hHh)
  rw [show U * (Real.cos (switchA b) * Real.cos (hOf g b)) + Real.sin (switchA b) * odeH0 U (hOf g b) (x (hOf g b)) =
    F5 U (hOf g b) (switchA b) (odeH0 U (hOf g b) (x (hOf g b))) by unfold F5; ring] at hj5
  have hp := Iv.mem_div_of_pos h1pca (Iv.mem_sub h1 hcb) (Iv.mem_add h1 hca)
  have hq := Iv.mem_sub hp h1
  have hr := Iv.mem_div_of_pos h1pca (Iv.mem_add hsb (Iv.mem_mul hsa (Iv.mem_sq hp))) (Iv.mem_add h1 hca)
  refine ⟨Iv.mem_add hf2 hj2,
    Iv.mem_sub (Iv.mem_sub hf1 (Iv.mem_mul hp hj1)) (Iv.mem_mul hq hj2),
    Iv.mem_sub hf5 hj5,
    Iv.mem_add (Iv.mem_add hf4 (Iv.mem_mul hp hj4)) (Iv.mem_mul hq hj5),
    ?_⟩
  have hres := Iv.mem_sub
    (Iv.mem_sub (Iv.mem_sub (Iv.mem_sub hf3 (Iv.mem_mul (Iv.mem_sq hp) hj3))
      (Iv.mem_mul h2 (Iv.mem_mul (Iv.mem_mul hp hq) hj4)))
      (Iv.mem_mul (Iv.mem_sq hq) hj5))
    (Iv.mem_mul hr (Iv.mem_add hj1 hj2))
  have heq :
      F3 U g b (odeK0 U g (x g)) -
        ((1 - Real.cos b) / (1 + Real.cos (switchA b))) ^ 2 * F3 U (hOf g b) (switchA b) (odeK0 U (hOf g b) (x (hOf g b))) -
        2 * ((1 - Real.cos b) / (1 + Real.cos (switchA b)) * ((1 - Real.cos b) / (1 + Real.cos (switchA b)) - 1) *
          F4 U (hOf g b) (switchA b) (odeD0 U (hOf g b) (x (hOf g b)))) -
        ((1 - Real.cos b) / (1 + Real.cos (switchA b)) - 1) ^ 2 * F5 U (hOf g b) (switchA b) (odeH0 U (hOf g b) (x (hOf g b))) -
        (Real.sin b + Real.sin (switchA b) * ((1 - Real.cos b) / (1 + Real.cos (switchA b))) ^ 2) / (1 + Real.cos (switchA b)) *
          (F1 U (hOf g b) (switchA b) (odeK0 U (hOf g b) (x (hOf g b))) + F2 U (hOf g b) (switchA b) (odeD0 U (hOf g b) (x (hOf g b)))) =
      mbbFn U x g b := by
    unfold mbbFn switchAR; unfold switchAP; ring
  rw [heq] at hres
  exact hres

private lemma aBoxCheck_sound {b : ℝ} {bI aI : Iv} (hb : bI.mem b) (ha_le : aI.lo ≤ aI.hi)
    (hok : aBoxCheck bI aI = true) : aI.mem (switchA b) := by
  simp only [aBoxCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hb1, hb2⟩, ha1⟩, ha2⟩, hlo⟩, hhi⟩
  refine switchA_mem_iv hb ⟨?_, ?_⟩ ⟨ha1, ?_⟩ ha_le hlo hhi
  · have : (0.70 : ℝ) = (70000000000000000000 : ℝ) / SR := by unfold SR S; norm_num
    rw [this]; exact div_le_div_of_nonneg_right (by exact_mod_cast hb1) SR_pos.le
  · have : (0.72 : ℝ) = (72000000000000000000 : ℝ) / SR := by unfold SR S; norm_num
    rw [this]; exact div_le_div_of_nonneg_right (by exact_mod_cast hb2) SR_pos.le
  · have : (0.5 : ℝ) = (50000000000000000000 : ℝ) / SR := by unfold SR S; norm_num
    rw [this]; exact div_le_div_of_nonneg_right (by exact_mod_cast ha2) SR_pos.le

private lemma seg15_get : ∃ sc, segs[15]? = some sc ∧
    sc.m - segWZ ≤ gBIv.lo ∧ gBIv.hi ≤ sc.m + segWZ ∧ gBIv.hi ≤ -28300000000000000000 ∧
    sc.m - segWZ ≤ g0Iv.lo ∧ g0Iv.hi ≤ sc.m + segWZ ∧ g0Iv.hi ≤ -28300000000000000000 ∧
    sc.m - segWZ ≤ gTIv.lo ∧ gTIv.hi ≤ sc.m + segWZ ∧ gTIv.hi ≤ -28300000000000000000 := by
  refine ⟨segs[15]'(by decide), List.getElem?_eq_getElem (by decide),
    by decide, by decide, by decide,
    by decide, by decide, by decide,
    by decide, by decide, by decide⟩

private lemma seg11_get : ∃ sc, segs[11]? = some sc ∧
    sc.m - segWZ ≤ hBIv.lo ∧ hBIv.hi ≤ sc.m + segWZ ∧ hBIv.hi ≤ -28300000000000000000 ∧
    sc.m - segWZ ≤ h0Iv.lo ∧ h0Iv.hi ≤ sc.m + segWZ ∧ h0Iv.hi ≤ -28300000000000000000 ∧
    sc.m - segWZ ≤ hTIv.lo ∧ hTIv.hi ≤ sc.m + segWZ ∧ hTIv.hi ≤ -28300000000000000000 := by
  refine ⟨segs[11]'(by decide), List.getElem?_eq_getElem (by decide),
    by decide, by decide, by decide,
    by decide, by decide, by decide,
    by decide, by decide, by decide⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
/-- **主定理（`chart.py` L28–50 `root(table)` 存在唯一性与紧根包围 + `#49` 参数包围）**：
    对任意 `U ∈ [159349860184618149760/10²⁰, 159349860184618149764/10²⁰]`：
    1. 存在唯一 Dottie 常数 `X ∈ (0, 1)` 与唯一中央初值 `x₀ ∈ (0.875, 0.879)` 及紧包围；
    2. 存在真实条带解 `Sd : StripData`（由 `BarrierCert.global_central_stripData_wide` 无条件产出），
       在 `[-X, -0.283]` 上被 16 段 `10` 阶 Taylor 模型包围（末端宽 `≤ 1.07×10⁻¹¹`）；
    3. 在 `chart.py` 完整局部盒 `B_{2×10⁻⁵} = [GG ± 2×10⁻⁵] × [BB ± 2×10⁻⁵]` 内，
       `Hess(m)` 处处严格正定且满足 `good(Hess, 0.0005)`（`cert.py` L93）；
    4. `∇m(g, b) = (0, 0)` 在 `B_{2×10⁻⁵}` 内存在**唯一**解 `(g*, b*)`，
       并满足紧包围 **`|g* - GG| ≤ 1.25×10⁻⁸ ∧ |b* - BB| ≤ 1.25×10⁻⁸`**；
    5. `#49` 上游量 `switchA b*`, `hOf g* b*`, `Sd.x g*`, `Sd.x (hOf g* b*)` 全部落入内核验证区间！ -/
theorem root_table_existsUnique_and_tight {U : ℝ} (hU : UIv.mem U) :
    ∃ (X x₀ : ℝ) (Sd : StripData) (g_star b_star : ℝ),
      X ∈ Ioo (0 : ℝ) 1 ∧ Real.cos X = X ∧ XIv.mem X ∧
      x₀ ∈ Ioo (0.875 : ℝ) 0.879 ∧ odeK0 U (-X) x₀ = U * Real.sin X - 1 ∧
      (⟨x0LoZ, x0HiZ⟩ : Iv).mem x₀ ∧
      Sd.lo = -X - 0.001 ∧ Sd.hi = -0.282 ∧ Sd.x (-X) = x₀ ∧
      (∀ g ∈ Icc Sd.lo Sd.hi, HasDerivAt Sd.x (odeR U g (Sd.x g)) g) ∧
      (∀ g ∈ Icc Sd.lo Sd.hi, Sd.x' g = odeR U g (Sd.x g)) ∧
      (∀ g ∈ Icc (-X) (-0.283 : ℝ), Lean16J.barrierP g < Sd.x g ∧ Sd.x g ≤ x₀) ∧
      Sd.rail 1 (-X) = centralC X ∧ Sd.rail (-1) (-X) = centralZ ∧
      gBIv.mem g_star ∧ bBIv.mem b_star ∧
      mgFn U Sd.x g_star b_star = 0 ∧ mbFn U Sd.x g_star b_star = 0 ∧
      (∀ g b : ℝ, gBIv.mem g → bBIv.mem b →
        mgFn U Sd.x g b = 0 → mbFn U Sd.x g b = 0 → g = g_star ∧ b = b_star) ∧
      |g_star - GGR| ≤ RTIGHTR ∧ |b_star - BBR| ≤ RTIGHTR ∧
      (∀ g b : ℝ, gBIv.mem g → bBIv.mem b →
        0.0005 < mggFn U Sd.x g b ∧
        0 < (mggFn U Sd.x g b - 0.0005) * (mbbFn U Sd.x g b - 0.0005) - (mgbFn U Sd.x g b) ^ 2) ∧
      aTIv.mem (switchA b_star) ∧ hTIv.mem (hOf g_star b_star) ∧
      xgTIv.mem (Sd.x g_star) ∧ xhTIv.mem (Sd.x (hOf g_star b_star)) := by
  obtain ⟨X, x₀, Sd, hX_ioo, hcosX, hXt, hx₀_ioo, hx₀_eq, hx0t, hlo, hhi, hinit, hd_ode, hxp, hbar, hC, hZ, env⟩ :=
    ode_x_tight_enclosure_from_barrier hU
  have hode_sub : ∀ g ∈ Icc (-X) (-0.283 : ℝ), HasDerivAt Sd.x (odeR U g (Sd.x g)) g := fun g hg =>
    hd_ode g ⟨by rw [hlo]; linarith [hg.1], by rw [hhi]; linarith [hg.2]⟩
  have hX_lb : (0.739 : ℝ) < X := by
    have hX1 : (XLoZ : ℝ) / SR ≤ X := hXt.1
    have : (0.739 : ℝ) < (XLoZ : ℝ) / SR := by unfold XLoZ SR S; norm_num
    linarith
  have hrc := rootCertOk_true
  unfold rootCertOk at hrc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrc
  rcases hrc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0ok, haBok⟩, haTok⟩, hh0l⟩, hh0h⟩, hhBl⟩, hhBh⟩, hhTl⟩, hhTh⟩,
    hxg0l⟩, hxg0h⟩, hxh0l⟩, hxh0h⟩, hxgBl⟩, hxgBh⟩, hxhBl⟩, hxhBh⟩, hxgTl⟩, hxgTh⟩, hxhTl⟩, hxhTh⟩,
    hswg0⟩, hswh0⟩, hswgB⟩, hswhB⟩, hswgT⟩, hswhT⟩, h1pca0⟩, h1pcaB⟩, hhB_np⟩, hgB_end⟩,
    hmgg_pos⟩, hmbb_pos⟩, hmgg_mu⟩, hdet_mu⟩, hdetJ_pos⟩, ⟨⟨hL_ok, hself_ok⟩, htight_ok⟩⟩
  obtain ⟨sc15, hsc15, h15lo, h15hi, h15end, h15g0l, h15g0h, h15g0e, h15gTl, h15gTh, h15gTe⟩ := seg15_get
  obtain ⟨sc11, hsc11, h11lo, h11hi, h11end, h11h0l, h11h0h, h11h0e, h11hTl, h11hTh, h11hTe⟩ := seg11_get
  have hB_eval : ∀ g b : ℝ, gBIv.mem g → bBIv.mem b →
      aBIv.mem (switchA b) ∧ hBIv.mem (hOf g b) ∧
      xgBIv.mem (Sd.x g) ∧ xhBIv.mem (Sd.x (hOf g b)) ∧
      mBBox.mg.mem (mgFn U Sd.x g b) ∧ mBBox.mb.mem (mbFn U Sd.x g b) ∧
      mBBox.mgg.mem (mggFn U Sd.x g b) ∧ mBBox.mgb.mem (mgbFn U Sd.x g b) ∧ mBBox.mbb.mem (mbbFn U Sd.x g b) := by
    intro g b hg hb
    have ha := aBoxCheck_sound hb (by decide) haBok
    have hh_raw := Iv.mem_add (Iv.mem_sub (Iv.mem_neg hg) hb) ha
    have hh := Iv.mem_mono hh_raw hhBl hhBh
    have hg_geX : -X ≤ g := by
      have h1 : (-0.284 : ℝ) ≤ (gBIv.lo : ℝ) / SR := by unfold gBIv GGZ RBOXZ SR S; norm_num
      linarith [hg.1]
    have hh_geX : -X ≤ hOf g b := by
      have h1 : (-0.40 : ℝ) ≤ (hBIv.lo : ℝ) / SR := by unfold hBIv SR S; norm_num
      have h2 : (hBIv.lo : ℝ) / SR ≤ hOf g b := hh.1
      linarith
    have hxg := Iv.mem_mono (mem_evalXAt hU hX_ioo hcosX hx₀_ioo hx₀_eq hinit hode_sub hsc15 h15lo h15hi h15end hg hg_geX) hxgBl hxgBh
    have hxh := Iv.mem_mono (mem_evalXAt hU hX_ioo hcosX hx₀_ioo hx₀_eq hinit hode_sub hsc11 h11lo h11hi h11end hh hh_geX) hxhBl hxhBh
    have hg_np : g ≤ 0 := hg.2.trans (by unfold gBIv GGZ RBOXZ SR S; norm_num)
    have hh_np : hOf g b ≤ 0 := hh.2.trans (by unfold hBIv SR S; norm_num)
    have hb_nn : 0 ≤ b := (by unfold bBIv BBZ RBOXZ SR S; norm_num : (0 : ℝ) ≤ (bBIv.lo : ℝ) / SR).trans hb.1
    have ha_nn : 0 ≤ switchA b := (by unfold aBIv SR S; norm_num : (0 : ℝ) ≤ (aBIv.lo : ℝ) / SR).trans ha.1
    have hM := mem_ivM hU hg_np hh_np hb_nn ha_nn hg hb ha hxg hxh hswgB hswhB h1pcaB
    exact ⟨ha, hh, hxg, hxh, hM.1, hM.2.1, hM.2.2.1, hM.2.2.2.1, hM.2.2.2.2⟩
  have h0_eval : m0Box.mg.mem (mgFn U Sd.x GGR BBR) ∧ m0Box.mb.mem (mbFn U Sd.x GGR BBR) := by
    have hg0 : g0Iv.mem GGR := Iv.mem_ofIntScaled GGZ
    have hb0 : b0Iv.mem BBR := Iv.mem_ofIntScaled BBZ
    have ha0 := aBoxCheck_sound hb0 (by decide) ha0ok
    have hh0 := Iv.mem_mono (Iv.mem_add (Iv.mem_sub (Iv.mem_neg hg0) hb0) ha0) hh0l hh0h
    have hg_geX : -X ≤ GGR := by
      have : (-0.284 : ℝ) ≤ GGR := by unfold GGR GGZ SR S; norm_num
      linarith
    have hh_geX : -X ≤ hOf GGR BBR := by
      have h1 : (-0.40 : ℝ) ≤ (h0Iv.lo : ℝ) / SR := by unfold h0Iv SR S; norm_num
      have h2 : (h0Iv.lo : ℝ) / SR ≤ hOf GGR BBR := hh0.1
      linarith
    have hxg0 := Iv.mem_mono (mem_evalXAt hU hX_ioo hcosX hx₀_ioo hx₀_eq hinit hode_sub hsc15
      h15g0l h15g0h h15g0e hg0 hg_geX) hxg0l hxg0h
    have hxh0 := Iv.mem_mono (mem_evalXAt hU hX_ioo hcosX hx₀_ioo hx₀_eq hinit hode_sub hsc11
      h11h0l h11h0h h11h0e hh0 hh_geX) hxh0l hxh0h
    have hg_np : GGR ≤ 0 := by unfold GGR GGZ SR S; norm_num
    have hh_np : hOf GGR BBR ≤ 0 := hh0.2.trans (by unfold h0Iv SR S; norm_num)
    have hb_nn : 0 ≤ BBR := by unfold BBR BBZ SR S; norm_num
    have ha_nn : 0 ≤ switchA BBR := (by unfold a0Iv SR S; norm_num : (0 : ℝ) ≤ (a0Iv.lo : ℝ) / SR).trans ha0.1
    have hM := mem_ivM hU hg_np hh_np hb_nn ha_nn hg0 hb0 ha0 hxg0 hxh0 hswg0 hswh0 h1pca0
    exact ⟨hM.1, hM.2.1⟩
  have hU_wide : U ∈ Icc (1.59 : ℝ) 1.60 := by
    have h1 : (ULoZ : ℝ) / SR ≤ U := hU.1; have h2 : U ≤ (UHiZ : ℝ) / SR := hU.2
    exact ⟨by linarith [show (1.59 : ℝ) ≤ (ULoZ : ℝ) / SR by unfold ULoZ SR S; norm_num],
           by linarith [show (UHiZ : ℝ) / SR ≤ (1.60 : ℝ) by unfold UHiZ SR S; norm_num]⟩
  -- Define Krawczyk operator T(g, b) = (g, b) - J0 * grad m(g, b)
  let J00R : ℝ := (J00Z : ℝ) / SR
  let J01R : ℝ := (J01Z : ℝ) / SR
  let J11R : ℝ := (J11Z : ℝ) / SR
  let T : ℝ × ℝ → ℝ × ℝ := fun z =>
    (z.1 - (J00R * mgFn U Sd.x z.1 z.2 + J01R * mbFn U Sd.x z.1 z.2),
     z.2 - (J01R * mgFn U Sd.x z.1 z.2 + J11R * mbFn U Sd.x z.1 z.2))
  let B : Set (ℝ × ℝ) := {z | gBIv.mem z.1 ∧ bBIv.mem z.2}
  have hB_closed : IsClosed B :=
    ((isClosed_le continuous_const continuous_fst).inter (isClosed_le continuous_fst continuous_const)).inter
    ((isClosed_le continuous_const continuous_snd).inter (isClosed_le continuous_snd continuous_const))
  have hB_complete : IsComplete B := hB_closed.isComplete
  have h0_mem : (GGR, BBR) ∈ B := by
    change gBIv.mem GGR ∧ bBIv.mem BBR
    exact ⟨⟨by unfold GGR gBIv GGZ RBOXZ SR S; norm_num,
            by unfold GGR gBIv GGZ RBOXZ SR S; norm_num⟩,
           ⟨by unfold BBR bBIv BBZ RBOXZ SR S; norm_num,
            by unfold BBR bBIv BBZ RBOXZ SR S; norm_num⟩⟩
  -- Contraction bound L <= 1/4 on B via 1D MVT along segment t ↦ z + t • (w - z)
  have hlip : ∀ z ∈ B, ∀ w ∈ B, dist (T z) (T w) ≤ (1 / 4 : ℝ) * dist z w := by
    intro z hz w hw
    let γ : ℝ → ℝ × ℝ := fun t => (z.1 + t * (w.1 - z.1), z.2 + t * (w.2 - z.2))
    let φ1 : ℝ → ℝ := fun t => (T (γ t)).1
    let φ2 : ℝ → ℝ := fun t => (T (γ t)).2
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ B := fun t ht => by
      have h1m : 0 ≤ 1 - t := by linarith [ht.2]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · change (gBIv.lo : ℝ) / SR ≤ z.1 + t * (w.1 - z.1); nlinarith [hz.1.1, hw.1.1, ht.1]
      · change z.1 + t * (w.1 - z.1) ≤ (gBIv.hi : ℝ) / SR; nlinarith [hz.1.2, hw.1.2, ht.1]
      · change (bBIv.lo : ℝ) / SR ≤ z.2 + t * (w.2 - z.2); nlinarith [hz.2.1, hw.2.1, ht.1]
      · change z.2 + t * (w.2 - z.2) ≤ (bBIv.hi : ℝ) / SR; nlinarith [hz.2.2, hw.2.2, ht.1]
    have hE_bound : ∀ g b : ℝ, gBIv.mem g → bBIv.mem b →
        |1 - (J00R * mggFn U Sd.x g b + J01R * mgbFn U Sd.x g b)| +
          |-(J00R * mgbFn U Sd.x g b + J01R * mbbFn U Sd.x g b)| ≤ (1 / 4 : ℝ) ∧
        |-(J01R * mggFn U Sd.x g b + J11R * mgbFn U Sd.x g b)| +
          |1 - (J01R * mgbFn U Sd.x g b + J11R * mbbFn U Sd.x g b)| ≤ (1 / 4 : ℝ) := by
      intro g b hg hb
      have hM := hB_eval g b hg hb
      have hmgg := hM.2.2.2.2.2.2.1
      have hmgb := hM.2.2.2.2.2.2.2.1
      have hmbb := hM.2.2.2.2.2.2.2.2
      have h1 := mem_one_iv
      have hj00 := Iv.mem_ofIntScaled J00Z
      have hj01 := Iv.mem_ofIntScaled J01Z
      have hj11 := Iv.mem_ofIntScaled J11Z
      have he00 := Iv.abs_le_absMax (Iv.mem_sub h1 (Iv.mem_add (Iv.mem_mul hj00 hmgg) (Iv.mem_mul hj01 hmgb)))
      have he01 := Iv.abs_le_absMax (Iv.mem_neg (Iv.mem_add (Iv.mem_mul hj00 hmgb) (Iv.mem_mul hj01 hmbb)))
      have he10 := Iv.abs_le_absMax (Iv.mem_neg (Iv.mem_add (Iv.mem_mul hj01 hmgg) (Iv.mem_mul hj11 hmgb)))
      have he11 := Iv.abs_le_absMax (Iv.mem_sub h1 (Iv.mem_add (Iv.mem_mul hj01 hmgb) (Iv.mem_mul hj11 hmbb)))
      have hq_le : ((S / 4 : ℤ) : ℝ) / SR ≤ (1 / 4 : ℝ) := by unfold SR S; norm_num
      constructor
      · have hle := div_le_div_of_nonneg_right (Int.cast_le.mpr ((le_max_left _ _).trans hL_ok)) SR_pos.le
        rw [Int.cast_add, add_div] at hle; linarith
      · have hle := div_le_div_of_nonneg_right (Int.cast_le.mpr ((le_max_right _ _).trans hL_ok)) SR_pos.le
        rw [Int.cast_add, add_div] at hle; linarith
    -- For each t ∈ [0,1], differentiate φ1 and φ2 using chain rule + exact partial derivatives
    have hMVT_coord : ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ d1 d2 : ℝ, HasDerivAt φ1 d1 t ∧ HasDerivAt φ2 d2 t ∧
          |d1| ≤ (1 / 4 : ℝ) * dist z w ∧ |d2| ≤ (1 / 4 : ℝ) * dist z w := by
      intro t ht
      have hγt := hγ_mem t ht
      set gt := (γ t).1; set bt := (γ t).2
      have hbt_ioo : bt ∈ Ioo (0.70 : ℝ) 0.72 := by
        constructor
        · linarith [hγt.2.1, show (0.70 : ℝ) < (bBIv.lo : ℝ) / SR by unfold bBIv BBZ RBOXZ SR S; norm_num]
        · linarith [hγt.2.2, show (bBIv.hi : ℝ) / SR < (0.72 : ℝ) by unfold bBIv BBZ RBOXZ SR S; norm_num]
      have hMt := hB_eval gt bt hγt.1 hγt.2
      have hgt_in_Sd : gt ∈ Icc Sd.lo Sd.hi := by
        rw [hlo, hhi]
        exact ⟨by linarith [hX_lb, show (-0.284 : ℝ) ≤ (gBIv.lo : ℝ) / SR by unfold gBIv GGZ RBOXZ SR S; norm_num, hγt.1.1],
               by linarith [show (gBIv.hi : ℝ) / SR ≤ (-0.283 : ℝ) by unfold gBIv GGZ RBOXZ SR S; norm_num, hγt.1.2]⟩
      have hht_in_Sd : hOf gt bt ∈ Icc Sd.lo Sd.hi := by
        rw [hlo, hhi]
        exact ⟨by linarith [hX_lb, show (-0.40 : ℝ) ≤ (hBIv.lo : ℝ) / SR by unfold hBIv SR S; norm_num, hMt.2.1.1],
               by linarith [show (hBIv.hi : ℝ) / SR ≤ (-0.39 : ℝ) by unfold hBIv SR S; norm_num, hMt.2.1.2]⟩
      have hxg_lt : 0 < 1 - (Sd.x gt) ^ 2 := by
        have h1 := hMt.2.2.1.1; have h2 := hMt.2.2.1.2
        have : (0.5 : ℝ) < (xgBIv.lo : ℝ) / SR := by unfold xgBIv SR S; norm_num
        have : (xgBIv.hi : ℝ) / SR < (0.6 : ℝ) := by unfold xgBIv SR S; norm_num
        nlinarith
      have hxh_lt : 0 < 1 - (Sd.x (hOf gt bt)) ^ 2 := by
        have h1 := hMt.2.2.2.1.1; have h2 := hMt.2.2.2.1.2
        have : (0.6 : ℝ) < (xhBIv.lo : ℝ) / SR := by unfold xhBIv SR S; norm_num
        have : (xhBIv.hi : ℝ) / SR < (0.7 : ℝ) := by unfold xhBIv SR S; norm_num
        nlinarith
      have hdg_ne : odeDen U gt (Sd.x gt) ≠ 0 := by
        have h1 := hMt.2.2.1.1; have h2 := hMt.2.2.1.2
        have hgt_t : gt ∈ Icc (-0.75 : ℝ) (-0.28) :=
          ⟨by linarith [show (-0.284 : ℝ) ≤ (gBIv.lo : ℝ) / SR by unfold gBIv GGZ RBOXZ SR S; norm_num, hγt.1.1],
           by linarith [show (gBIv.hi : ℝ) / SR ≤ (-0.283 : ℝ) by unfold gBIv GGZ RBOXZ SR S; norm_num, hγt.1.2]⟩
        have hxt_t : Sd.x gt ∈ admissibleSlice gt := by
          refine ⟨max_le ?_ ?_, ?_⟩
          · linarith [show (0.55 : ℝ) < (xgBIv.lo : ℝ) / SR by unfold xgBIv SR S; norm_num]
          · linarith [show (-0.284 : ℝ) ≤ (gBIv.lo : ℝ) / SR by unfold gBIv GGZ RBOXZ SR S; norm_num, hγt.1.1,
                      show (0.55 : ℝ) < (xgBIv.lo : ℝ) / SR by unfold xgBIv SR S; norm_num]
          · linarith [show (xgBIv.hi : ℝ) / SR < (0.6 : ℝ) by unfold xgBIv SR S; norm_num]
        exact odeDen_ne_zero_on_admissibleTube hU_wide hgt_t hxt_t
      have hdh_ne : odeDen U (hOf gt bt) (Sd.x (hOf gt bt)) ≠ 0 := by
        have h1 := hMt.2.2.2.1.1; have h2 := hMt.2.2.2.1.2
        have hht_t : hOf gt bt ∈ Icc (-0.75 : ℝ) (-0.28) :=
          ⟨by linarith [show (-0.40 : ℝ) ≤ (hBIv.lo : ℝ) / SR by unfold hBIv SR S; norm_num, hMt.2.1.1],
           by linarith [show (hBIv.hi : ℝ) / SR ≤ (-0.39 : ℝ) by unfold hBIv SR S; norm_num, hMt.2.1.2]⟩
        have hxt_t : Sd.x (hOf gt bt) ∈ admissibleSlice (hOf gt bt) := by
          refine ⟨max_le ?_ ?_, ?_⟩
          · linarith [show (0.6 : ℝ) < (xhBIv.lo : ℝ) / SR by unfold xhBIv SR S; norm_num]
          · linarith [show (-0.40 : ℝ) ≤ (hBIv.lo : ℝ) / SR by unfold hBIv SR S; norm_num, hMt.2.1.1,
                      show (0.6 : ℝ) < (xhBIv.lo : ℝ) / SR by unfold xhBIv SR S; norm_num]
          · linarith [show (xhBIv.hi : ℝ) / SR < (0.7 : ℝ) by unfold xhBIv SR S; norm_num]
        exact odeDen_ne_zero_on_admissibleTube hU_wide hht_t hxt_t
      -- Directional derivatives along γ(t) using `HasDerivAt` of `s ↦ mgFn U Sd.x (γ s).1 (γ s).2`
      let dg := w.1 - z.1; let db := w.2 - z.2
      have hd_g : HasDerivAt (fun s => (γ s).1) dg t :=
        ((hasDerivAt_const t z.1).add ((hasDerivAt_id t).mul_const dg)).congr_deriv (by ring)
      have hd_b : HasDerivAt (fun s => (γ s).2) db t :=
        ((hasDerivAt_const t z.2).add ((hasDerivAt_id t).mul_const db)).congr_deriv (by ring)
      have hd_a : HasDerivAt (fun s => switchA (γ s).2) (switchAP bt * db) t :=
        HasDerivAt.comp (h := fun s => (γ s).2) (h₂ := switchA) t (hasDerivAt_switchA hbt_ioo) hd_b
      have hd_p : HasDerivAt (fun s => switchAP (γ s).2) (switchAR bt * db) t :=
        HasDerivAt.comp (h := fun s => (γ s).2) (h₂ := switchAP) t (hasDerivAt_switchAP hbt_ioo) hd_b
      have hd_h : HasDerivAt (fun s => hOf (γ s).1 (γ s).2) (-dg + (switchAP bt - 1) * db) t :=
        ((hd_g.neg.sub hd_b).add hd_a).congr_deriv (by ring)
      have hd_Kg : HasDerivAt (fun s => odeK0 U (γ s).1 (Sd.x (γ s).1)) (odeD0 U gt (Sd.x gt) * dg) t :=
        HasDerivAt.comp (h := fun s => (γ s).1) (h₂ := fun u => odeK0 U u (Sd.x u)) t
          (hasDerivAt_odeK0_along_ODE hxg_lt hdg_ne (hd_ode gt hgt_in_Sd)) hd_g
      have hd_Dg : HasDerivAt (fun s => odeD0 U (γ s).1 (Sd.x (γ s).1)) (odeH0 U gt (Sd.x gt) * dg) t :=
        HasDerivAt.comp (h := fun s => (γ s).1) (h₂ := fun u => odeD0 U u (Sd.x u)) t
          (hasDerivAt_odeD0_along_ODE hxg_lt hdg_ne (hd_ode gt hgt_in_Sd)) hd_g
      have hd_Kh : HasDerivAt (fun s => odeK0 U (hOf (γ s).1 (γ s).2) (Sd.x (hOf (γ s).1 (γ s).2)))
          (odeD0 U (hOf gt bt) (Sd.x (hOf gt bt)) * (-dg + (switchAP bt - 1) * db)) t :=
        HasDerivAt.comp (h := fun s => hOf (γ s).1 (γ s).2) (h₂ := fun u => odeK0 U u (Sd.x u)) t
          (hasDerivAt_odeK0_along_ODE hxh_lt hdh_ne (hd_ode (hOf gt bt) hht_in_Sd)) hd_h
      have hd_Dh : HasDerivAt (fun s => odeD0 U (hOf (γ s).1 (γ s).2) (Sd.x (hOf (γ s).1 (γ s).2)))
          (odeH0 U (hOf gt bt) (Sd.x (hOf gt bt)) * (-dg + (switchAP bt - 1) * db)) t :=
        HasDerivAt.comp (h := fun s => hOf (γ s).1 (γ s).2) (h₂ := fun u => odeD0 U u (Sd.x u)) t
          (hasDerivAt_odeD0_along_ODE hxh_lt hdh_ne (hd_ode (hOf gt bt) hht_in_Sd)) hd_h
      have hd_cg : HasDerivAt (fun s => Real.cos (γ s).1) (-Real.sin gt * dg) t :=
        HasDerivAt.comp (h := fun s => (γ s).1) (h₂ := Real.cos) t (Real.hasDerivAt_cos gt) hd_g
      have hd_sg : HasDerivAt (fun s => Real.sin (γ s).1) (Real.cos gt * dg) t :=
        HasDerivAt.comp (h := fun s => (γ s).1) (h₂ := Real.sin) t (Real.hasDerivAt_sin gt) hd_g
      have hd_cb : HasDerivAt (fun s => Real.cos (γ s).2) (-Real.sin bt * db) t :=
        HasDerivAt.comp (h := fun s => (γ s).2) (h₂ := Real.cos) t (Real.hasDerivAt_cos bt) hd_b
      have hd_sb : HasDerivAt (fun s => Real.sin (γ s).2) (Real.cos bt * db) t :=
        HasDerivAt.comp (h := fun s => (γ s).2) (h₂ := Real.sin) t (Real.hasDerivAt_sin bt) hd_b
      have hd_ca : HasDerivAt (fun s => Real.cos (switchA (γ s).2)) (-Real.sin (switchA bt) * (switchAP bt * db)) t :=
        HasDerivAt.comp (h := fun s => switchA (γ s).2) (h₂ := Real.cos) t (Real.hasDerivAt_cos (switchA bt)) hd_a
      have hd_sa : HasDerivAt (fun s => Real.sin (switchA (γ s).2)) (Real.cos (switchA bt) * (switchAP bt * db)) t :=
        HasDerivAt.comp (h := fun s => switchA (γ s).2) (h₂ := Real.sin) t (Real.hasDerivAt_sin (switchA bt)) hd_a
      have hd_ch : HasDerivAt (fun s => Real.cos (hOf (γ s).1 (γ s).2))
          (-Real.sin (hOf gt bt) * (-dg + (switchAP bt - 1) * db)) t :=
        HasDerivAt.comp (h := fun s => hOf (γ s).1 (γ s).2) (h₂ := Real.cos) t (Real.hasDerivAt_cos _) hd_h
      have hd_sh : HasDerivAt (fun s => Real.sin (hOf (γ s).1 (γ s).2))
          (Real.cos (hOf gt bt) * (-dg + (switchAP bt - 1) * db)) t :=
        HasDerivAt.comp (h := fun s => hOf (γ s).1 (γ s).2) (h₂ := Real.sin) t (Real.hasDerivAt_sin _) hd_h
      have hd_mg : HasDerivAt (fun s => mgFn U Sd.x (γ s).1 (γ s).2)
          (mggFn U Sd.x gt bt * dg + mgbFn U Sd.x gt bt * db) t := by
        have hf2g := ((hd_cb.const_mul U).mul hd_sg).add (hd_sb.mul hd_Dg)
        have hf2h := ((hd_ca.const_mul U).mul hd_sh).add (hd_sa.mul hd_Dh)
        exact (hf2g.add hf2h).congr_deriv (by unfold mggFn mgbFn F4 F5; ring)
      have hd_mb : HasDerivAt (fun s => mbFn U Sd.x (γ s).1 (γ s).2)
          (mgbFn U Sd.x gt bt * dg + mbbFn U Sd.x gt bt * db) t := by
        have hf1g := ((hasDerivAt_const t (-1 : ℝ)).add ((hd_sb.const_mul U).mul hd_cg)).add (hd_cb.mul hd_Kg)
        have hf1h := ((hasDerivAt_const t (-1 : ℝ)).add ((hd_sa.const_mul U).mul hd_ch)).add (hd_ca.mul hd_Kh)
        have hf2h := ((hd_ca.const_mul U).mul hd_sh).add (hd_sa.mul hd_Dh)
        have hdq : HasDerivAt (fun s => switchAP (γ s).2 - 1) (switchAR bt * db) t :=
          (hd_p.sub (hasDerivAt_const t (1 : ℝ))).congr_deriv (by ring)
        exact ((hf1g.sub (hd_p.mul hf1h)).sub (hdq.mul hf2h)).congr_deriv
          (by dsimp only [Pi.add_apply, Pi.mul_apply, gt, bt]; unfold mgbFn mbbFn F1 F2 F3 F4 F5; ring)
      let e00 := 1 - (J00R * mggFn U Sd.x gt bt + J01R * mgbFn U Sd.x gt bt)
      let e01 := -(J00R * mgbFn U Sd.x gt bt + J01R * mbbFn U Sd.x gt bt)
      let e10 := -(J01R * mggFn U Sd.x gt bt + J11R * mgbFn U Sd.x gt bt)
      let e11 := 1 - (J01R * mgbFn U Sd.x gt bt + J11R * mbbFn U Sd.x gt bt)
      have hφ1 : HasDerivAt φ1 (e00 * dg + e01 * db) t :=
        (hd_g.sub ((hd_mg.const_mul J00R).add (hd_mb.const_mul J01R))).congr_deriv (by dsimp [e00, e01]; ring)
      have hφ2 : HasDerivAt φ2 (e10 * dg + e11 * db) t :=
        (hd_b.sub ((hd_mg.const_mul J01R).add (hd_mb.const_mul J11R))).congr_deriv (by dsimp [e10, e11]; ring)
      have hEb := hE_bound gt bt hγt.1 hγt.2
      have hdg_le : |dg| ≤ dist z w := by
        rw [Prod.dist_eq]; exact (by rw [Real.dist_eq, abs_sub_comm] : |dg| = dist z.1 w.1) ▸ le_max_left _ _
      have hdb_le : |db| ≤ dist z w := by
        rw [Prod.dist_eq]; exact (by rw [Real.dist_eq, abs_sub_comm] : |db| = dist z.2 w.2) ▸ le_max_right _ _
      have hd1_le : |e00 * dg + e01 * db| ≤ (1 / 4 : ℝ) * dist z w :=
        (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul]
          have ha := add_le_add (mul_le_mul_of_nonneg_left hdg_le (abs_nonneg e00))
                                (mul_le_mul_of_nonneg_left hdb_le (abs_nonneg e01))
          have hb := mul_le_mul_of_nonneg_right hEb.1 (dist_nonneg (x := z) (y := w))
          linarith)
      have hd2_le : |e10 * dg + e11 * db| ≤ (1 / 4 : ℝ) * dist z w :=
        (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul]
          have ha := add_le_add (mul_le_mul_of_nonneg_left hdg_le (abs_nonneg e10))
                                (mul_le_mul_of_nonneg_left hdb_le (abs_nonneg e11))
          have hb := mul_le_mul_of_nonneg_right hEb.2 (dist_nonneg (x := z) (y := w))
          linarith)
      exact ⟨_, _, hφ1, hφ2, hd1_le, hd2_le⟩
    have h1 : |φ1 1 - φ1 0| ≤ (1 / 4 : ℝ) * dist z w := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ1) (f' := deriv φ1)
        (C := (1 / 4 : ℝ) * dist z w) (s := Icc (0 : ℝ) 1) (x := 0) (y := 1)
        (fun t ht => by
          obtain ⟨d1, _, hd1, _, _, _⟩ := hMVT_coord t ht
          simpa [hd1.deriv] using hd1.hasDerivWithinAt)
        (fun t ht => by
          obtain ⟨d1, _, hd1, _, hb1, _⟩ := hMVT_coord t ht
          simpa [hd1.deriv, Real.norm_eq_abs] using hb1)
        (convex_Icc 0 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
      simpa [Real.norm_eq_abs] using h
    have h2 : |φ2 1 - φ2 0| ≤ (1 / 4 : ℝ) * dist z w := by
      have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ2) (f' := deriv φ2)
        (C := (1 / 4 : ℝ) * dist z w) (s := Icc (0 : ℝ) 1) (x := 0) (y := 1)
        (fun t ht => by
          obtain ⟨_, d2, _, hd2, _, _⟩ := hMVT_coord t ht
          simpa [hd2.deriv] using hd2.hasDerivWithinAt)
        (fun t ht => by
          obtain ⟨_, d2, _, hd2, _, hb2⟩ := hMVT_coord t ht
          simpa [hd2.deriv, Real.norm_eq_abs] using hb2)
        (convex_Icc 0 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
      simpa [Real.norm_eq_abs] using h
    have hγ0 : γ 0 = z := by ext <;> simp [γ]
    have hγ1 : γ 1 = w := by ext <;> simp [γ]
    rw [Prod.dist_eq, max_le_iff]
    constructor
    · rw [Real.dist_eq, abs_sub_comm]; simpa [φ1, hγ0, hγ1] using h1
    · rw [Real.dist_eq, abs_sub_comm]; simpa [φ2, hγ0, hγ1] using h2
  -- Center step bound: dist (T (GGR, BBR)) (GGR, BBR) ≤ delta / SR
  have hdelta_le : dist (T (GGR, BBR)) (GGR, BBR) ≤ (3 / 4 : ℝ) * RTIGHTR ∧
      dist (T (GGR, BBR)) (GGR, BBR) + (1 / 4 : ℝ) * RBOXR ≤ RBOXR := by
    have hj00 := Iv.mem_ofIntScaled J00Z
    have hj01 := Iv.mem_ofIntScaled J01Z
    have hj11 := Iv.mem_ofIntScaled J11Z
    have hd0 := Iv.abs_le_absMax (Iv.mem_add (Iv.mem_mul hj00 h0_eval.1) (Iv.mem_mul hj01 h0_eval.2))
    have hd1 := Iv.abs_le_absMax (Iv.mem_add (Iv.mem_mul hj01 h0_eval.1) (Iv.mem_mul hj11 h0_eval.2))
    set delta := max (Iv.add (Iv.mul (Iv.ofIntScaled J00Z) m0Box.mg) (Iv.mul (Iv.ofIntScaled J01Z) m0Box.mb)).absMax
                     (Iv.add (Iv.mul (Iv.ofIntScaled J01Z) m0Box.mg) (Iv.mul (Iv.ofIntScaled J11Z) m0Box.mb)).absMax
    have hdist_le : dist (T (GGR, BBR)) (GGR, BBR) ≤ (delta : ℝ) / SR := by
      rw [Prod.dist_eq, max_le_iff]
      constructor
      · rw [Real.dist_eq]; dsimp only [T]
        rw [show GGR - (J00R * mgFn U Sd.x GGR BBR + J01R * mbFn U Sd.x GGR BBR) - GGR =
          -(J00R * mgFn U Sd.x GGR BBR + J01R * mbFn U Sd.x GGR BBR) by ring, abs_neg]
        exact hd0.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) SR_pos.le)
      · rw [Real.dist_eq]; dsimp only [T]
        rw [show BBR - (J01R * mgFn U Sd.x GGR BBR + J11R * mbFn U Sd.x GGR BBR) - BBR =
          -(J01R * mgFn U Sd.x GGR BBR + J11R * mbFn U Sd.x GGR BBR) by ring, abs_neg]
        exact hd1.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) SR_pos.le)
    have ht1 : (delta : ℝ) / SR ≤ (3 / 4 : ℝ) * RTIGHTR := by
      have : 4 * (delta : ℝ) ≤ 3 * (RTIGHTZ : ℝ) := by exact_mod_cast htight_ok
      unfold RTIGHTR; rw [div_le_iff₀ SR_pos]; field_simp [SR_ne]; linarith
    have ht2 : (delta : ℝ) / SR + (1 / 4 : ℝ) * RBOXR ≤ RBOXR := by
      have : (delta : ℝ) + ((RBOXZ / 4 : ℤ) : ℝ) ≤ (RBOXZ : ℝ) := by exact_mod_cast hself_ok
      have h2 := div_le_div_of_nonneg_right this SR_pos.le
      rw [add_div] at h2
      have heq_rbox : ((RBOXZ / 4 : ℤ) : ℝ) / SR = (1 / 4 : ℝ) * RBOXR := by
        unfold RBOXR RBOXZ SR S; norm_num
      have h_rhs : (RBOXZ : ℝ) / SR = RBOXR := rfl
      rw [heq_rbox, h_rhs] at h2
      exact h2
    exact ⟨hdist_le.trans ht1, by linarith [hdist_le, ht2]⟩
  have hself : MapsTo T B B := by
    intro z hz
    have hdz : dist z (GGR, BBR) ≤ RBOXR := by
      rw [Prod.dist_eq, max_le_iff]
      constructor
      · rw [Real.dist_eq, abs_le]
        have h1 : (gBIv.lo : ℝ) / SR = GGR - RBOXR := by
          change ((GGZ - RBOXZ : ℤ) : ℝ) / SR = _; rw [Int.cast_sub, sub_div]; rfl
        have h2 : (gBIv.hi : ℝ) / SR = GGR + RBOXR := by
          change ((GGZ + RBOXZ : ℤ) : ℝ) / SR = _; rw [Int.cast_add, add_div]; rfl
        exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
      · rw [Real.dist_eq, abs_le]
        have h1 : (bBIv.lo : ℝ) / SR = BBR - RBOXR := by
          change ((BBZ - RBOXZ : ℤ) : ℝ) / SR = _; rw [Int.cast_sub, sub_div]; rfl
        have h2 : (bBIv.hi : ℝ) / SR = BBR + RBOXR := by
          change ((BBZ + RBOXZ : ℤ) : ℝ) / SR = _; rw [Int.cast_add, add_div]; rfl
        exact ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have hdT : dist (T z) (GGR, BBR) ≤ RBOXR :=
      (dist_triangle _ (T (GGR, BBR)) _).trans
        (by linarith [hlip z hz (GGR, BBR) h0_mem, hdelta_le.2])
    rw [Prod.dist_eq, max_le_iff] at hdT
    constructor
    · have hdT1 := hdT.1; rw [Real.dist_eq, abs_le] at hdT1
      have h1 : (gBIv.lo : ℝ) / SR = GGR - RBOXR := by
        change ((GGZ - RBOXZ : ℤ) : ℝ) / SR = _; rw [Int.cast_sub, sub_div]; rfl
      have h2 : (gBIv.hi : ℝ) / SR = GGR + RBOXR := by
        change ((GGZ + RBOXZ : ℤ) : ℝ) / SR = _; rw [Int.cast_add, add_div]; rfl
      exact ⟨by linarith [hdT1.1], by linarith [hdT1.2]⟩
    · have hdT2 := hdT.2; rw [Real.dist_eq, abs_le] at hdT2
      have h1 : (bBIv.lo : ℝ) / SR = BBR - RBOXR := by
        change ((BBZ - RBOXZ : ℤ) : ℝ) / SR = _; rw [Int.cast_sub, sub_div]; rfl
      have h2 : (bBIv.hi : ℝ) / SR = BBR + RBOXR := by
        change ((BBZ + RBOXZ : ℤ) : ℝ) / SR = _; rw [Int.cast_add, add_div]; rfl
      exact ⟨by linarith [hdT2.1], by linarith [hdT2.2]⟩
  -- Apply Banach fixed-point theorem on complete subspace B!
  have : CompleteSpace B := hB_complete.completeSpace_coe
  have : Nonempty B := ⟨⟨(GGR, BBR), h0_mem⟩⟩
  have hcontr : ContractingWith (⟨1 / 4, by norm_num⟩ : NNReal) (hself.restrict T B B) := by
    refine ⟨by change (1 / 4 : ℝ) < 1; norm_num, ?_⟩
    exact LipschitzWith.of_dist_le_mul fun x y => by
      change dist (T x.1) (T y.1) ≤ (1 / 4 : ℝ) * dist x.1 y.1
      exact hlip x.1 x.2 y.1 y.2
  set z_star_sub := ContractingWith.fixedPoint (hself.restrict T B B) hcontr
  set z_star := z_star_sub.1
  have hz_mem : z_star ∈ B := z_star_sub.2
  have hz_fix : T z_star = z_star := congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hcontr)
  have hz_uniq : ∀ z ∈ B, T z = z → z = z_star := fun z hz hTz =>
    congrArg Subtype.val (ContractingWith.fixedPoint_unique hcontr (x := ⟨z, hz⟩) (Subtype.ext hTz))
  have hdet_ne : J00R * J11R - J01R * J01R ≠ 0 := by
    have : 0 < J00R * J11R - J01R * J01R := by
      have h1 : (0 : ℝ) < ((J00Z * J11Z - J01Z * J01Z : ℤ) : ℝ) := by exact_mod_cast hdetJ_pos
      have heq : J00R * J11R - J01R * J01R = ((J00Z * J11Z - J01Z * J01Z : ℤ) : ℝ) / (SR * SR) := by
        dsimp [J00R, J01R, J11R]; push_cast; ring
      rw [heq]; exact div_pos h1 (mul_pos SR_pos SR_pos)
    exact this.ne'
  have hgrad_iff : ∀ g b : ℝ, T (g, b) = (g, b) ↔ mgFn U Sd.x g b = 0 ∧ mbFn U Sd.x g b = 0 := by
    intro g b; constructor
    · intro hfix
      have h1 : J00R * mgFn U Sd.x g b + J01R * mbFn U Sd.x g b = 0 := by
        have := congrArg Prod.fst hfix; dsimp only [T] at this; linarith
      have h2 : J01R * mgFn U Sd.x g b + J11R * mbFn U Sd.x g b = 0 := by
        have := congrArg Prod.snd hfix; dsimp only [T] at this; linarith
      have hdet_g : (J00R * J11R - J01R * J01R) * mgFn U Sd.x g b = 0 := by linarith [mul_eq_zero_of_left h1 J11R, mul_eq_zero_of_left h2 J01R]
      have hdet_b : (J00R * J11R - J01R * J01R) * mbFn U Sd.x g b = 0 := by linarith [mul_eq_zero_of_left h2 J00R, mul_eq_zero_of_left h1 J01R]
      exact ⟨(mul_eq_zero.mp hdet_g).resolve_left hdet_ne, (mul_eq_zero.mp hdet_b).resolve_left hdet_ne⟩
    · intro ⟨hg0, hb0⟩; ext <;> simp [T, hg0, hb0]
  have hstar_zero := (hgrad_iff z_star.1 z_star.2).mp hz_fix
  -- Tight root enclosure: dist z* z0 ≤ dist (T z0) z0 / (1 - 1/4) ≤ RTIGHTR
  have htight : dist z_star (GGR, BBR) ≤ RTIGHTR := by
    have htri := dist_triangle z_star (T (GGR, BBR)) (GGR, BBR)
    have hL := hlip z_star hz_mem (GGR, BBR) h0_mem
    rw [hz_fix] at hL
    linarith [hdelta_le.1]
  have hg_tight : |z_star.1 - GGR| ≤ RTIGHTR := by
    rw [Prod.dist_eq, max_le_iff] at htight
    have := htight.1; rwa [Real.dist_eq] at this
  have hb_tight : |z_star.2 - BBR| ≤ RTIGHTR := by
    rw [Prod.dist_eq, max_le_iff] at htight
    have := htight.2; rwa [Real.dist_eq] at this
  -- #49 upstream enclosures at (g*, b*)
  have hgT_mem : gTIv.mem z_star.1 := by
    have h := abs_le.mp hg_tight
    constructor
    · change ((GGZ - RTIGHTZ : ℤ) : ℝ) / SR ≤ z_star.1; rw [Int.cast_sub, sub_div]; unfold GGR RTIGHTR at h; linarith
    · change z_star.1 ≤ ((GGZ + RTIGHTZ : ℤ) : ℝ) / SR; rw [Int.cast_add, add_div]; unfold GGR RTIGHTR at h; linarith
  have hbT_mem : bTIv.mem z_star.2 := by
    have h := abs_le.mp hb_tight
    constructor
    · change ((BBZ - RTIGHTZ : ℤ) : ℝ) / SR ≤ z_star.2; rw [Int.cast_sub, sub_div]; unfold BBR RTIGHTR at h; linarith
    · change z_star.2 ≤ ((BBZ + RTIGHTZ : ℤ) : ℝ) / SR; rw [Int.cast_add, add_div]; unfold BBR RTIGHTR at h; linarith
  have haT_mem := aBoxCheck_sound hbT_mem (by decide) haTok
  have hhT_mem := Iv.mem_mono (Iv.mem_add (Iv.mem_sub (Iv.mem_neg hgT_mem) hbT_mem) haT_mem) hhTl hhTh
  have hxgT_mem := Iv.mem_mono (mem_evalXAt hU hX_ioo hcosX hx₀_ioo hx₀_eq hinit hode_sub hsc15
    h15gTl h15gTh h15gTe hgT_mem
    (by linarith [hgT_mem.1, show (-0.284 : ℝ) ≤ (gTIv.lo : ℝ) / SR by unfold gTIv GGZ RTIGHTZ SR S; norm_num])) hxgTl hxgTh
  have hxhT_mem := Iv.mem_mono (mem_evalXAt hU hX_ioo hcosX hx₀_ioo hx₀_eq hinit hode_sub hsc11
    h11hTl h11hTh h11hTe hhT_mem
    (by linarith [hhT_mem.1, show (-0.40 : ℝ) ≤ (hTIv.lo : ℝ) / SR by unfold hTIv SR S; norm_num])) hxhTl hxhTh
  -- Hessian positive definiteness & good(Hess, 0.0005) on full B_{2e-5}
  have hhess_pd : ∀ g b : ℝ, gBIv.mem g → bBIv.mem b →
      0.0005 < mggFn U Sd.x g b ∧
      0 < (mggFn U Sd.x g b - 0.0005) * (mbbFn U Sd.x g b - 0.0005) - (mgbFn U Sd.x g b) ^ 2 := by
    intro g b hg hb
    have hM := hB_eval g b hg hb
    have hmgg := hM.2.2.2.2.2.2.1; have hmgb := hM.2.2.2.2.2.2.2.1; have hmbb := hM.2.2.2.2.2.2.2.2
    have hmu : (Iv.ofIntScaled 50000000000000000).mem (0.0005 : ℝ) := by
      have : (50000000000000000 : ℝ) / SR = 0.0005 := by unfold SR S; norm_num
      exact ⟨by change (50000000000000000 : ℝ) / SR ≤ 0.0005; linarith,
             by change 0.0005 ≤ (50000000000000000 : ℝ) / SR; linarith⟩
    have hdet_iv := Iv.mem_sub (Iv.mem_mul (Iv.mem_sub hmgg hmu) (Iv.mem_sub hmbb hmu)) (Iv.mem_sq hmgb)
    exact ⟨lt_of_lt_of_le (show (0.0005 : ℝ) < (mBBox.mgg.lo : ℝ) / SR by
            have h : (50000000000000000 : ℝ) < (mBBox.mgg.lo : ℝ) := by exact_mod_cast hmgg_mu
            rw [lt_div_iff₀ SR_pos]
            unfold SR S
            norm_num
            linarith) hmgg.1,
           (div_pos (by exact_mod_cast hdet_mu) SR_pos).trans_le hdet_iv.1⟩
  refine ⟨X, x₀, Sd, z_star.1, z_star.2, hX_ioo, hcosX, hXt, hx₀_ioo, hx₀_eq, hx0t,
    hlo, hhi, hinit, hd_ode, hxp, hbar, hC, hZ, hz_mem.1, hz_mem.2, hstar_zero.1, hstar_zero.2,
    fun g b hg hb hmg hmb => by
      have := hz_uniq (g, b) ⟨hg, hb⟩ ((hgrad_iff g b).mpr ⟨hmg, hmb⟩)
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩,
    hg_tight, hb_tight, hhess_pd, haT_mem, hhT_mem, hxgT_mem, hxhT_mem⟩

/-! ## 7. 公理审计 -/

#print axioms wPowCheckExact_true
#print axioms dottieCheck_true
#print axioms x0Check_true
#print axioms segChainOk_true
#print axioms all_segs_ok
#print axioms rootCertOk_true
#print axioms dottie_X_tight
#print axioms central_x0_tight
#print axioms ode_lower_strict_Icc
#print axioms ode_upper_strict_Icc
#print axioms ode_x_tight_enclosure
#print axioms ode_x_tight_enclosure_from_barrier
#print axioms hasDerivAt_odeK0_along_ODE
#print axioms hasDerivAt_odeD0_along_ODE
#print axioms existsUnique_switchA
#print axioms hasDerivAt_switchA
#print axioms hasDerivAt_switchAP
#print axioms hasDerivAt_mgFn_g
#print axioms hasDerivAt_mgFn_b
#print axioms hasDerivAt_mbFn_g
#print axioms hasDerivAt_mbFn_b
#print axioms root_table_existsUnique_and_tight

end Anchored19
end DT


