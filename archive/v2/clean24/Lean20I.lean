import Selection19

/-!
# Lean20I: `Selection19` 端点符号判定路线 — $S = 10^{40}$ 极窄初值/常数内核证书与单调端点归约

独立命名空间：`DT.Lean20I`

本模块按 `outputs/Lean19/endpoints19.py` 的路线，面向 `DT.Path19.left_sign` 与
`DT.Path19.right_sign`（`Selection19.lean`），**完全在 Lean 4 内核中**（零 `sorry`、
零 `admit`、零 `native_decide`、零自定义公理、零外部数值假设）完成：

1. **高精度缩放整数区间引擎 (`Iv40`, `S40 = 10⁴⁰`)**：
   - 精确向下/向上整除（严格对齐 `Int.ediv` 语义），支持 `add`/`sub`/`neg`/`mul`/`sq`/`inv`/`div`/`divPosNat`/`sqrtWith`。
   - 复用 `DT.Anchored19.cosPS`/`sinPS`，证明任意阶交错 Maclaurin 三角上下界；
     采用 `n = 17, 18`（`[-1, 1]` 截断误差 `< 2.7×10⁻⁴²`）。
2. **极窄常数与左右两端中央初值包围（目标 `10⁻³⁴`，实际宽 `≤ 2×10⁻³⁸`）**：
   - `ULoR`, `UHiR`, `GGR`, `BBR` 的精确单点区间表示（宽 `0`）。
   - `dottie_X_tight40`：Dottie 常数 `X ∈ XIv40`（宽 **`1.00×10⁻³⁸`**）。
   - `switchA_BBR_tight40`：换向角 `switchA BBR ∈ aIv40`（宽 **`1.00×10⁻³⁸`**）。
   - `hOf_GGR_BBR_tight40`：配对点 `hOf GGR BBR ∈ hIv40`（宽 **`1.00×10⁻³⁸`**）。
   - `central_x0_ULo_tight40`：左端 `ULoR` 处 `x₀ ∈ x0LoIv40`（宽 **`2.00×10⁻³⁸`**）。
   - `central_x0_UHi_tight40`：右端 `UHiR` 处 `x₀ ∈ x0HiIv40`（宽 **`2.00×10⁻³⁸`**）。
   - `x0_endpoints_disjoint40`：`x0HiIv40.hi < x0LoIv40.lo`（两端严格分离，间隙 **`9.04×10⁻²¹`**）。
   - 导出的预认证三角函数与斜率包围：`cos/sin` 于 `X, GGR, BBR, switchA BBR, hOf GGR BBR` 及 `switchAP BBR`（均宽 `≤ 1.5×10⁻³⁸`）。
3. **无相关性放大的单调端点判定归约（直接对接 `Selection19.left_sign / right_sign`）**：
   - 证明在工作盒 `GGR: [0.55, 0.57]`、`hOf GGR BBR: [0.63, 0.64]` 上 `odeK0`、`odeD0` 关于 `x` 严格单调递增。
   - 通用定理 `left_sign_of_mono_check` 与 `right_sign_of_mono_check`：只需 J 组提供满足
     `checkLeftMono` / `checkRightMono` 的 `(xgIv, xhIv)`，即可无条件推出 `DT.Path19.left_sign X` / `DT.Path19.right_sign X`。
   - **三组参考盒内核实测**（以 `endpoints19.py` / 80 位 Decimal 为参考中心，仅作**显式前提示例**，不作公理）：
     - J 组目标精度 `±10⁻²⁶`（`xgLo26/xhLo26/xgHi26/xhHi26`）
     - 统一误差预算 `±5×10⁻²⁰`（`xgLo5e20/xhLo5e20/xgHi5e20/xhHi5e20`）
     - 非对称误差预算 `±2×10⁻²⁰ / ±2×10⁻¹⁹`（`xgLoAsym/xhLoAsym/xgHiAsym/xhHiAsym`）
-/

open Set Real Filter Topology DT.Anchored19 DT.Path19 DT.Turn DelaunayLean.ExactUpper
open DT.Anchored19.Iv (cosPS sinPS)

namespace DT.Lean20I

/-! ## 1. 缩放因子 `S40 = 10⁴⁰` 精确整数区间引擎 (`Iv40`) -/

def S40 : ℤ := 10000000000000000000000000000000000000000
noncomputable def SR40 : ℝ := (S40 : ℝ)

lemma S40_pos : (0 : ℤ) < S40 := by decide
lemma SR40_pos : (0 : ℝ) < SR40 := by unfold SR40 S40; norm_num
lemma SR40_ne : SR40 ≠ 0 := SR40_pos.ne'

def fdivBy (a b : ℤ) : ℤ := a / b
def cdivBy (a b : ℤ) : ℤ := -((-a) / b)
def fdiv (a : ℤ) : ℤ := a / S40
def cdiv (a : ℤ) : ℤ := -((-a) / S40)

theorem fdivBy_le {a b : ℤ} (hb : 0 < b) : ((fdivBy a b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  unfold fdivBy
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbr]
  exact_mod_cast Int.ediv_mul_le a (ne_of_gt hb)

theorem le_cdivBy {a b : ℤ} (hb : 0 < b) : (a : ℝ) / (b : ℝ) ≤ ((cdivBy a b : ℤ) : ℝ) := by
  unfold cdivBy
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbr]
  have hz : (-a) / b * b ≤ -a := Int.ediv_mul_le (-a) (ne_of_gt hb)
  have hz' : a ≤ -((-a) / b) * b := by linarith
  exact_mod_cast hz'

theorem fdiv_le (a : ℤ) : ((fdiv a : ℤ) : ℝ) ≤ (a : ℝ) / SR40 := fdivBy_le S40_pos
theorem le_cdiv (a : ℤ) : (a : ℝ) / SR40 ≤ ((cdiv a : ℤ) : ℝ) := le_cdivBy S40_pos

/-- 尺度 `S40 = 10⁴⁰` 的闭整数区间 `[lo / S40, hi / S40]`。 -/
structure Iv40 where
  lo : ℤ
  hi : ℤ
deriving Repr, DecidableEq

namespace Iv40

def mem (I : Iv40) (x : ℝ) : Prop :=
  (I.lo : ℝ) / SR40 ≤ x ∧ x ≤ (I.hi : ℝ) / SR40

def ofIntScaled (c : ℤ) : Iv40 := ⟨c, c⟩
def add (I J : Iv40) : Iv40 := ⟨I.lo + J.lo, I.hi + J.hi⟩
def sub (I J : Iv40) : Iv40 := ⟨I.lo - J.hi, I.hi - J.lo⟩
def neg (I : Iv40) : Iv40 := ⟨-I.hi, -I.lo⟩

def mul (I J : Iv40) : Iv40 :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  ⟨fdiv (min (min p1 p2) (min p3 p4)), cdiv (max (max p1 p2) (max p3 p4))⟩

def sq (I : Iv40) : Iv40 :=
  if 0 ≤ I.lo then ⟨fdiv (I.lo * I.lo), cdiv (I.hi * I.hi)⟩
  else if I.hi ≤ 0 then ⟨fdiv (I.hi * I.hi), cdiv (I.lo * I.lo)⟩
  else ⟨0, cdiv (max (I.lo * I.lo) (I.hi * I.hi))⟩

def inv (I : Iv40) : Iv40 :=
  if 0 < I.lo then ⟨fdivBy (S40 * S40) I.hi, cdivBy (S40 * S40) I.lo⟩
  else if I.hi < 0 then
    let nx := neg I
    neg ⟨fdivBy (S40 * S40) nx.hi, cdivBy (S40 * S40) nx.lo⟩
  else ⟨0, 0⟩

def div (I J : Iv40) : Iv40 := mul I (inv J)
def divPosNat (I : Iv40) (n : ℕ) : Iv40 := ⟨fdivBy I.lo (n : ℤ), cdivBy I.hi (n : ℤ)⟩

theorem mem_mono {I J : Iv40} {x : ℝ} (hx : I.mem x) (hlo : J.lo ≤ I.lo) (hhi : I.hi ≤ J.hi) :
    J.mem x :=
  ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hlo) SR40_pos.le).trans hx.1,
   hx.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hhi) SR40_pos.le)⟩

theorem mem_ofIntScaled (c : ℤ) : (ofIntScaled c).mem ((c : ℝ) / SR40) := ⟨le_rfl, le_rfl⟩

theorem mem_one : (ofIntScaled S40).mem (1 : ℝ) := by
  have heq : (S40 : ℝ) / SR40 = 1 := div_self SR40_ne
  exact ⟨by change (S40 : ℝ) / SR40 ≤ 1; linarith, by change 1 ≤ (S40 : ℝ) / SR40; linarith⟩

theorem mem_int (n : ℤ) : (ofIntScaled (n * S40)).mem (n : ℝ) := by
  have heq : ((n * S40 : ℤ) : ℝ) / SR40 = (n : ℝ) := by
    rw [Int.cast_mul]; change (n : ℝ) * SR40 / SR40 = (n : ℝ); field_simp [SR40_ne]
  exact ⟨by change ((n * S40 : ℤ) : ℝ) / SR40 ≤ (n : ℝ); linarith,
         by change (n : ℝ) ≤ ((n * S40 : ℤ) : ℝ) / SR40; linarith⟩

theorem mem_add {I J : Iv40} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) : (add I J).mem (x + y) := by
  constructor
  · change ((I.lo + J.lo : ℤ) : ℝ) / SR40 ≤ x + y; rw [Int.cast_add, add_div]; linarith [hx.1, hy.1]
  · change x + y ≤ ((I.hi + J.hi : ℤ) : ℝ) / SR40; rw [Int.cast_add, add_div]; linarith [hx.2, hy.2]

theorem mem_sub {I J : Iv40} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) : (sub I J).mem (x - y) := by
  constructor
  · change ((I.lo - J.hi : ℤ) : ℝ) / SR40 ≤ x - y; rw [Int.cast_sub, sub_div]; linarith [hx.1, hy.2]
  · change x - y ≤ ((I.hi - J.lo : ℤ) : ℝ) / SR40; rw [Int.cast_sub, sub_div]; linarith [hx.2, hy.1]

theorem mem_neg {I : Iv40} {x : ℝ} (hx : I.mem x) : (neg I).mem (-x) := by
  constructor
  · change ((-I.hi : ℤ) : ℝ) / SR40 ≤ -x; rw [Int.cast_neg, neg_div]; linarith [hx.2]
  · change -x ≤ ((-I.lo : ℤ) : ℝ) / SR40; rw [Int.cast_neg, neg_div]; linarith [hx.1]

theorem mem_mul {I J : Iv40} {x y : ℝ} (hx : I.mem x) (hy : J.mem y) : (mul I J).mem (x * y) := by
  have hx1 : (I.lo : ℝ) ≤ x * SR40 := by
    have := mul_le_mul_of_nonneg_right hx.1 SR40_pos.le; rwa [div_mul_cancel₀ _ SR40_ne] at this
  have hx2 : x * SR40 ≤ (I.hi : ℝ) := by
    have := mul_le_mul_of_nonneg_right hx.2 SR40_pos.le; rwa [div_mul_cancel₀ _ SR40_ne] at this
  have hy1 : (J.lo : ℝ) ≤ y * SR40 := by
    have := mul_le_mul_of_nonneg_right hy.1 SR40_pos.le; rwa [div_mul_cancel₀ _ SR40_ne] at this
  have hy2 : y * SR40 ≤ (J.hi : ℝ) := by
    have := mul_le_mul_of_nonneg_right hy.2 SR40_pos.le; rwa [div_mul_cancel₀ _ SR40_ne] at this
  set a : ℝ := (I.lo : ℝ); set b : ℝ := (I.hi : ℝ)
  set c : ℝ := (J.lo : ℝ); set d : ℝ := (J.hi : ℝ)
  set X : ℝ := x * SR40; set Y : ℝ := y * SR40
  have hloR : min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ X * Y := by
    by_cases hY : 0 ≤ Y
    · have h1 : a * Y ≤ X * Y := mul_le_mul_of_nonneg_right hx1 hY
      have h2 : min (a * c) (a * d) ≤ a * Y := by
        by_cases ha : 0 ≤ a
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 ha)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge ha))
      exact (min_le_left _ _).trans (h2.trans h1)
    · have hYn : Y ≤ 0 := le_of_not_ge hY
      have h1 : b * Y ≤ X * Y := mul_le_mul_of_nonpos_right hx2 hYn
      have h2 : min (b * c) (b * d) ≤ b * Y := by
        by_cases hb : 0 ≤ b
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hy1 hb)
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hy2 (le_of_not_ge hb))
      exact (min_le_right _ _).trans (h2.trans h1)
  have hhiR : X * Y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
    by_cases hY : 0 ≤ Y
    · have h1 : X * Y ≤ b * Y := mul_le_mul_of_nonneg_right hx2 hY
      have h2 : b * Y ≤ max (b * c) (b * d) := by
        by_cases hb : 0 ≤ b
        · exact (mul_le_mul_of_nonneg_left hy2 hb).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge hb)).trans (le_max_left _ _)
      exact (h1.trans h2).trans (le_max_right _ _)
    · have hYn : Y ≤ 0 := le_of_not_ge hY
      have h1 : X * Y ≤ a * Y := mul_le_mul_of_nonpos_right hx1 hYn
      have h2 : a * Y ≤ max (a * c) (a * d) := by
        by_cases ha : 0 ≤ a
        · exact (mul_le_mul_of_nonneg_left hy2 ha).trans (le_max_right _ _)
        · exact (mul_le_mul_of_nonpos_left hy1 (le_of_not_ge ha)).trans (le_max_left _ _)
      exact (h1.trans h2).trans (le_max_left _ _)
  have hXY : X * Y = x * y * (SR40 * SR40) := by dsimp [X, Y]; ring
  constructor
  · change ((fdiv (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))) : ℤ) : ℝ) / SR40 ≤ x * y
    refine (div_le_div_of_nonneg_right (fdiv_le _) SR40_pos.le).trans ?_
    rw [div_div, div_le_iff₀ (mul_pos SR40_pos SR40_pos), ← hXY]
    push_cast; exact hloR
  · change x * y ≤ ((cdiv (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))) : ℤ) : ℝ) / SR40
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdiv _) SR40_pos.le)
    rw [div_div, le_div_iff₀ (mul_pos SR40_pos SR40_pos), ← hXY]
    push_cast; exact hhiR

theorem mem_sq {I : Iv40} {x : ℝ} (hx : I.mem x) : (sq I).mem (x ^ 2) := by
  have hx1 : (I.lo : ℝ) ≤ x * SR40 := by
    have := mul_le_mul_of_nonneg_right hx.1 SR40_pos.le; rwa [div_mul_cancel₀ _ SR40_ne] at this
  have hx2 : x * SR40 ≤ (I.hi : ℝ) := by
    have := mul_le_mul_of_nonneg_right hx.2 SR40_pos.le; rwa [div_mul_cancel₀ _ SR40_ne] at this
  have hsq_eq : (x * SR40) ^ 2 / SR40 / SR40 = x ^ 2 := by field_simp [SR40_ne]
  unfold sq
  split_ifs with h1 h2
  · have hlo0 : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast h1
    constructor
    · have ha := div_le_div_of_nonneg_right (fdiv_le (I.lo * I.lo)) SR40_pos.le
      have hb : ((I.lo * I.lo : ℤ) : ℝ) / SR40 / SR40 ≤ (x * SR40) ^ 2 / SR40 / SR40 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by push_cast; nlinarith) SR40_pos.le) SR40_pos.le
      linarith
    · have ha := div_le_div_of_nonneg_right (le_cdiv (I.hi * I.hi)) SR40_pos.le
      have hb : (x * SR40) ^ 2 / SR40 / SR40 ≤ ((I.hi * I.hi : ℤ) : ℝ) / SR40 / SR40 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by push_cast; nlinarith) SR40_pos.le) SR40_pos.le
      linarith
  · have hhi0 : (I.hi : ℝ) ≤ 0 := by exact_mod_cast h2
    constructor
    · have ha := div_le_div_of_nonneg_right (fdiv_le (I.hi * I.hi)) SR40_pos.le
      have hb : ((I.hi * I.hi : ℤ) : ℝ) / SR40 / SR40 ≤ (x * SR40) ^ 2 / SR40 / SR40 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by push_cast; nlinarith) SR40_pos.le) SR40_pos.le
      linarith
    · have ha := div_le_div_of_nonneg_right (le_cdiv (I.lo * I.lo)) SR40_pos.le
      have hb : (x * SR40) ^ 2 / SR40 / SR40 ≤ ((I.lo * I.lo : ℤ) : ℝ) / SR40 / SR40 :=
        div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by push_cast; nlinarith) SR40_pos.le) SR40_pos.le
      linarith
  · constructor
    · change (0 : ℝ) / SR40 ≤ x ^ 2; rw [zero_div]; exact sq_nonneg x
    · have ha := div_le_div_of_nonneg_right (le_cdiv (max (I.lo * I.lo) (I.hi * I.hi))) SR40_pos.le
      have hmax : (x * SR40) ^ 2 ≤ ((max (I.lo * I.lo) (I.hi * I.hi) : ℤ) : ℝ) := by
        push_cast
        by_cases hx0 : 0 ≤ x * SR40
        · exact (by nlinarith : (x * SR40) ^ 2 ≤ (I.hi : ℝ) * (I.hi : ℝ)).trans (le_max_right _ _)
        · exact (by nlinarith : (x * SR40) ^ 2 ≤ (I.lo : ℝ) * (I.lo : ℝ)).trans (le_max_left _ _)
      have hb := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hmax SR40_pos.le) SR40_pos.le
      linarith

private theorem mem_inv_pos {I : Iv40} {x : ℝ} (hpos : 0 < I.lo) (hx : I.mem x) :
    (⟨fdivBy (S40 * S40) I.hi, cdivBy (S40 * S40) I.lo⟩ : Iv40).mem x⁻¹ := by
  have hlo : (I.lo : ℝ) ≤ x * SR40 := by
    have := mul_le_mul_of_nonneg_right hx.1 SR40_pos.le; rwa [div_mul_cancel₀ _ SR40_ne] at this
  have hhi : x * SR40 ≤ (I.hi : ℝ) := by
    have := mul_le_mul_of_nonneg_right hx.2 SR40_pos.le; rwa [div_mul_cancel₀ _ SR40_ne] at this
  have hlo_pos : (0 : ℝ) < (I.lo : ℝ) := by exact_mod_cast hpos
  have hhi_pos_z : 0 < I.hi := by exact_mod_cast (hlo_pos.trans_le (hlo.trans hhi))
  have hhi_pos : (0 : ℝ) < (I.hi : ℝ) := by exact_mod_cast hhi_pos_z
  have hx_pos : 0 < x := by nlinarith [SR40_pos]
  constructor
  · refine (div_le_div_of_nonneg_right (fdivBy_le hhi_pos_z) SR40_pos.le).trans ?_
    rw [div_div, div_le_iff₀ (mul_pos hhi_pos SR40_pos)]
    have : ((S40 * S40 : ℤ) : ℝ) = SR40 * SR40 := by push_cast [SR40]; ring
    rw [this]
    have hmul := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hx_pos.le)
    rw [show x⁻¹ * (x * SR40) = SR40 by field_simp [hx_pos.ne']] at hmul
    nlinarith [SR40_pos]
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdivBy hpos) SR40_pos.le)
    rw [div_div, le_div_iff₀ (mul_pos hlo_pos SR40_pos)]
    have : ((S40 * S40 : ℤ) : ℝ) = SR40 * SR40 := by push_cast [SR40]; ring
    rw [this]
    have hmul := mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hx_pos.le)
    rw [show x⁻¹ * (x * SR40) = SR40 by field_simp [hx_pos.ne']] at hmul
    nlinarith [SR40_pos]

theorem mem_inv_of_pos {I : Iv40} {x : ℝ} (hpos : 0 < I.lo) (hx : I.mem x) :
    (inv I).mem x⁻¹ := by
  unfold inv; rw [ite_eq_left hpos]; exact mem_inv_pos hpos hx

theorem mem_div_of_pos {I J : Iv40} {x y : ℝ} (hpos : 0 < J.lo) (hx : I.mem x) (hy : J.mem y) :
    (div I J).mem (x / y) := by
  rw [div_eq_mul_inv]; exact mem_mul hx (mem_inv_of_pos hpos hy)

theorem mem_divPosNat {I : Iv40} {x : ℝ} {n : ℕ} (hn : 0 < n) (hx : I.mem x) :
    (divPosNat I n).mem (x / (n : ℝ)) := by
  have hnz : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  constructor
  · refine (div_le_div_of_nonneg_right (fdivBy_le hnz) SR40_pos.le).trans ?_
    rw [div_div, show ((n : ℤ) : ℝ) * SR40 = SR40 * (n : ℝ) by push_cast; ring, ← div_div]
    exact div_le_div_of_nonneg_right hx.1 hnr.le
  · refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdivBy hnz) SR40_pos.le)
    rw [div_div, show ((n : ℤ) : ℝ) * SR40 = SR40 * (n : ℝ) by push_cast; ring, ← div_div]
    exact div_le_div_of_nonneg_right hx.2 hnr.le

theorem mem_sqrtWith {I : Iv40} {x : ℝ} (sw : Nat × Nat)
    (hlo_nn : 0 ≤ I.lo)
    (hlo_ok : (sw.1 : ℤ) * (sw.1 : ℤ) ≤ I.lo * S40)
    (hhi_ok : I.hi * S40 ≤ (sw.2 : ℤ) * (sw.2 : ℤ))
    (hx : I.mem x) :
    (⟨sw.1, sw.2⟩ : Iv40).mem (Real.sqrt x) := by
  have hx_nn : 0 ≤ x := (div_nonneg (by exact_mod_cast hlo_nn) SR40_pos.le).trans hx.1
  have hsqrt_sq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx_nn
  have hsqrt_nn : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
  constructor
  · have h1 : ((sw.1 : ℤ) : ℝ) ^ 2 ≤ (Real.sqrt x * SR40) ^ 2 := by
      have ha : ((sw.1 : ℤ) : ℝ) * ((sw.1 : ℤ) : ℝ) ≤ (I.lo : ℝ) * SR40 := by
        have := (Int.cast_le (R := ℝ)).mpr hlo_ok; simpa [SR40] using this
      have hb : (I.lo : ℝ) * SR40 ≤ x * (SR40 * SR40) := by
        have := mul_le_mul_of_nonneg_right hx.1 (mul_pos SR40_pos SR40_pos).le
        have heq : (I.lo : ℝ) / SR40 * (SR40 * SR40) = (I.lo : ℝ) * SR40 := by field_simp [SR40_ne]
        rwa [heq] at this
      nlinarith [hsqrt_sq]
    have hsw1_nn : (0 : ℝ) ≤ ((sw.1 : ℤ) : ℝ) := by positivity
    change ((sw.1 : ℤ) : ℝ) / SR40 ≤ Real.sqrt x
    rw [div_le_iff₀ SR40_pos]
    have hprod_nn : 0 ≤ Real.sqrt x * SR40 := mul_nonneg hsqrt_nn SR40_pos.le
    nlinarith [mul_self_nonneg (Real.sqrt x * SR40 - ((sw.1 : ℤ) : ℝ))]
  · have h2 : (Real.sqrt x * SR40) ^ 2 ≤ ((sw.2 : ℤ) : ℝ) ^ 2 := by
      have ha : (I.hi : ℝ) * SR40 ≤ ((sw.2 : ℤ) : ℝ) * ((sw.2 : ℤ) : ℝ) := by
        have := (Int.cast_le (R := ℝ)).mpr hhi_ok; simpa [SR40] using this
      have hb : x * (SR40 * SR40) ≤ (I.hi : ℝ) * SR40 := by
        have := mul_le_mul_of_nonneg_right hx.2 (mul_pos SR40_pos SR40_pos).le
        have heq : (I.hi : ℝ) / SR40 * (SR40 * SR40) = (I.hi : ℝ) * SR40 := by field_simp [SR40_ne]
        rwa [heq] at this
      nlinarith [hsqrt_sq]
    have hsw2_nn : (0 : ℝ) ≤ ((sw.2 : ℤ) : ℝ) := by positivity
    change Real.sqrt x ≤ ((sw.2 : ℤ) : ℝ) / SR40
    rw [le_div_iff₀ SR40_pos]; nlinarith [hsqrt_nn, SR40_pos]

end Iv40

/-! ## 2. 任意阶交错 Maclaurin 三角上下界（复用 `Anchored19.cosPS/sinPS`，`n = 17, 18`） -/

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

theorem trig_maclaurin_bounds (n : ℕ) :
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
    have : (-x) ^ (2 * (n + 1)) = x ^ (2 * (n + 1)) := by rw [pow_mul, pow_mul]; norm_num
    rw [this]

theorem cosPS17_le_cos (x : ℝ) : cosPS 17 x ≤ Real.cos x := by
  rcases le_total 0 x with hx | hx
  · have h := (trig_maclaurin_bounds 17).1 x hx; norm_num at h; exact h
  · have h := (trig_maclaurin_bounds 17).1 (-x) (by linarith); norm_num at h
    simpa [Real.cos_neg, cosPS_neg] using h

theorem cos_le_cosPS18 (x : ℝ) : Real.cos x ≤ cosPS 18 x := by
  rcases le_total 0 x with hx | hx
  · have h := (trig_maclaurin_bounds 18).1 x hx; norm_num at h; exact h
  · have h := (trig_maclaurin_bounds 18).1 (-x) (by linarith); norm_num at h
    simpa [Real.cos_neg, cosPS_neg] using h

theorem sinPS17_le_sin {x : ℝ} (hx : 0 ≤ x) : sinPS 17 x ≤ Real.sin x := by
  have h := (trig_maclaurin_bounds 17).2 x hx; norm_num at h; exact h

theorem sin_le_sinPS18 {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ sinPS 18 x := by
  have h := (trig_maclaurin_bounds 18).2 x hx; norm_num at h; exact h

private noncomputable def cosTerm (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * x ^ (2 * k) / ((2 * k).factorial : ℝ)

private noncomputable def sinTerm (k : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ k * x ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)

private theorem cosTerm_step (k : ℕ) (x : ℝ) :
    cosTerm (k + 1) x = -(cosTerm k x * x ^ 2) / (((2 * (k + 1) - 1) * (2 * (k + 1)) : ℕ) : ℝ) := by
  unfold cosTerm
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  have hfac : ((2 * (k + 1)).factorial : ℝ) =
      (((2 * k + 1) * (2 * (k + 1)) : ℕ) : ℝ) * ((2 * k).factorial : ℝ) := by
    rw [h1, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hpow : x ^ (2 * (k + 1)) = x ^ (2 * k) * x ^ 2 := by rw [← pow_add, show 2 * (k + 1) = 2 * k + 2 by ring]
  have hsign : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by ring
  have hne1 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
  have hne2 : (((2 * k + 1) * (2 * (k + 1)) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [h2, hfac, hpow, hsign]
  field_simp [hne1, hne2]

private theorem sinTerm_step (k : ℕ) (x : ℝ) :
    sinTerm (k + 1) x = -(sinTerm k x * x ^ 2) / (((2 * (k + 1)) * (2 * (k + 1) + 1) : ℕ) : ℝ) := by
  unfold sinTerm
  have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
  have hfac : ((2 * (k + 1) + 1).factorial : ℝ) =
      (((2 * (k + 1)) * (2 * (k + 1) + 1) : ℕ) : ℝ) * ((2 * k + 1).factorial : ℝ) := by
    rw [h1, Nat.factorial_succ, show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ]
    push_cast; ring
  have hpow : x ^ (2 * (k + 1) + 1) = x ^ (2 * k + 1) * x ^ 2 := by rw [← pow_add, show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring]
  have hsign : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by ring
  have hne1 : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
  have hne2 : (((2 * (k + 1)) * (2 * (k + 1) + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfac, hpow, hsign]
  field_simp [hne1, hne2]

def cosPSAux (x2 : Iv40) : ℕ → ℕ → Iv40 → Iv40 → Iv40
  | 0, _, acc, _ => acc
  | rem + 1, k, acc, term =>
    let k1 := k + 1
    let term' := Iv40.divPosNat (Iv40.neg (Iv40.mul term x2)) ((2 * k1 - 1) * (2 * k1))
    cosPSAux x2 rem k1 (Iv40.add acc term') term'

def sinPSAux (x2 : Iv40) : ℕ → ℕ → Iv40 → Iv40 → Iv40
  | 0, _, acc, _ => acc
  | rem + 1, k, acc, term =>
    let k1 := k + 1
    let term' := Iv40.divPosNat (Iv40.neg (Iv40.mul term x2)) ((2 * k1) * (2 * k1 + 1))
    sinPSAux x2 rem k1 (Iv40.add acc term') term'

def cosPSIv (I : Iv40) (n : ℕ) : Iv40 :=
  cosPSAux (Iv40.sq I) n 0 (Iv40.ofIntScaled S40) (Iv40.ofIntScaled S40)

def sinPSIv (I : Iv40) (n : ℕ) : Iv40 :=
  sinPSAux (Iv40.sq I) n 0 I I

private theorem mem_cosPSAux {x2I : Iv40} {x : ℝ} (hx2 : x2I.mem (x ^ 2)) :
    ∀ rem k acc term, acc.mem (cosPS k x) → term.mem (cosTerm k x) →
      (cosPSAux x2I rem k acc term).mem (cosPS (k + rem) x) := by
  intro rem
  induction rem with
  | zero => intro k acc term ha _; simpa [cosPSAux] using ha
  | succ rem ih =>
    intro k acc term ha ht
    unfold cosPSAux
    have hpos : 0 < (2 * (k + 1) - 1) * (2 * (k + 1)) := Nat.mul_pos (by omega) (by omega)
    have ht' : (Iv40.divPosNat (Iv40.neg (Iv40.mul term x2I)) ((2 * (k + 1) - 1) * (2 * (k + 1)))).mem
        (cosTerm (k + 1) x) := by
      rw [cosTerm_step]
      exact Iv40.mem_divPosNat hpos (Iv40.mem_neg (Iv40.mem_mul ht hx2))
    have ha' : (Iv40.add acc (Iv40.divPosNat (Iv40.neg (Iv40.mul term x2I)) ((2 * (k + 1) - 1) * (2 * (k + 1))))).mem
        (cosPS (k + 1) x) := by
      have : cosPS (k + 1) x = cosPS k x + cosTerm (k + 1) x := rfl
      rw [this]; exact Iv40.mem_add ha ht'
    simpa [Nat.add_assoc, Nat.add_comm 1 rem] using ih (k + 1) _ _ ha' ht'

private theorem mem_sinPSAux {x2I : Iv40} {x : ℝ} (hx2 : x2I.mem (x ^ 2)) :
    ∀ rem k acc term, acc.mem (sinPS k x) → term.mem (sinTerm k x) →
      (sinPSAux x2I rem k acc term).mem (sinPS (k + rem) x) := by
  intro rem
  induction rem with
  | zero => intro k acc term ha _; simpa [sinPSAux] using ha
  | succ rem ih =>
    intro k acc term ha ht
    unfold sinPSAux
    have hpos : 0 < (2 * (k + 1)) * (2 * (k + 1) + 1) := Nat.mul_pos (by omega) (by omega)
    have ht' : (Iv40.divPosNat (Iv40.neg (Iv40.mul term x2I)) ((2 * (k + 1)) * (2 * (k + 1) + 1))).mem
        (sinTerm (k + 1) x) := by
      rw [sinTerm_step]
      exact Iv40.mem_divPosNat hpos (Iv40.mem_neg (Iv40.mem_mul ht hx2))
    have ha' : (Iv40.add acc (Iv40.divPosNat (Iv40.neg (Iv40.mul term x2I)) ((2 * (k + 1)) * (2 * (k + 1) + 1)))).mem
        (sinPS (k + 1) x) := by
      have : sinPS (k + 1) x = sinPS k x + sinTerm (k + 1) x := rfl
      rw [this]; exact Iv40.mem_add ha ht'
    simpa [Nat.add_assoc, Nat.add_comm 1 rem] using ih (k + 1) _ _ ha' ht'

def cosMac (I : Iv40) : Iv40 := ⟨(cosPSIv I 17).lo, (cosPSIv I 18).hi⟩
def sinMacPos (I : Iv40) : Iv40 := ⟨(sinPSIv I 17).lo, (sinPSIv I 18).hi⟩
def sinMacNeg (I : Iv40) : Iv40 := Iv40.neg (sinMacPos (Iv40.neg I))

theorem mem_cosMac {I : Iv40} {x : ℝ} (hx : I.mem x) : (cosMac I).mem (Real.cos x) := by
  have h1 : (cosPSIv I 17).mem (cosPS 17 x) := by
    unfold cosPSIv
    simpa using mem_cosPSAux (Iv40.mem_sq hx) 17 0 _ _
      (by simpa [cosPS] using Iv40.mem_one) (by simpa [cosTerm] using Iv40.mem_one)
  have h2 : (cosPSIv I 18).mem (cosPS 18 x) := by
    unfold cosPSIv
    simpa using mem_cosPSAux (Iv40.mem_sq hx) 18 0 _ _
      (by simpa [cosPS] using Iv40.mem_one) (by simpa [cosTerm] using Iv40.mem_one)
  exact ⟨h1.1.trans (cosPS17_le_cos x), (cos_le_cosPS18 x).trans h2.2⟩

theorem mem_sinMacPos {I : Iv40} {x : ℝ} (hx_nn : 0 ≤ x) (hx : I.mem x) :
    (sinMacPos I).mem (Real.sin x) := by
  have h1 : (sinPSIv I 17).mem (sinPS 17 x) := by
    unfold sinPSIv
    simpa using mem_sinPSAux (Iv40.mem_sq hx) 17 0 _ _
      (by simpa [sinPS] using hx) (by simpa [sinTerm] using hx)
  have h2 : (sinPSIv I 18).mem (sinPS 18 x) := by
    unfold sinPSIv
    simpa using mem_sinPSAux (Iv40.mem_sq hx) 18 0 _ _
      (by simpa [sinPS] using hx) (by simpa [sinTerm] using hx)
  exact ⟨h1.1.trans (sinPS17_le_sin hx_nn), (sin_le_sinPS18 hx_nn).trans h2.2⟩

theorem mem_sinMacNeg {I : Iv40} {x : ℝ} (hx_np : x ≤ 0) (hx : I.mem x) :
    (sinMacNeg I).mem (Real.sin x) := by
  have h := Iv40.mem_neg (mem_sinMacPos (by linarith) (Iv40.mem_neg hx))
  simpa [sinMacNeg, Real.sin_neg] using h

/-! ## 3. 精确参数、`10⁻³⁸` 级极窄常数与左右两端初值包围 -/

def ULoZ40 : ℤ := 15934986018461814976000000000000000000000
def UHiZ40 : ℤ := 15934986018461814976400000000000000000000
def GGZ40 : ℤ := -2839076245450000000000000000000000000000
def BBZ40 : ℤ := 7122531658850000000000000000000000000000

theorem ULoR_mem40 : (Iv40.ofIntScaled ULoZ40).mem ULoR := by
  have heq : (ULoZ40 : ℝ) / SR40 = ULoR := by unfold ULoZ40 ULoR ULoZ SR40 S40 SR S; norm_num
  exact ⟨heq.le, heq.symm.le⟩

theorem UHiR_mem40 : (Iv40.ofIntScaled UHiZ40).mem UHiR := by
  have heq : (UHiZ40 : ℝ) / SR40 = UHiR := by unfold UHiZ40 UHiR UHiZ SR40 S40 SR S; norm_num
  exact ⟨heq.le, heq.symm.le⟩

theorem GGR_mem40 : (Iv40.ofIntScaled GGZ40).mem GGR := by
  have heq : (GGZ40 : ℝ) / SR40 = GGR := by unfold GGZ40 GGR GGZ SR40 S40 SR S; norm_num
  exact ⟨heq.le, heq.symm.le⟩

theorem BBR_mem40 : (Iv40.ofIntScaled BBZ40).mem BBR := by
  have heq : (BBZ40 : ℝ) / SR40 = BBR := by unfold BBZ40 BBR BBZ SR40 S40 SR S; norm_num
  exact ⟨heq.le, heq.symm.le⟩

def XIv40 : Iv40 := ⟨7390851332151606416553120876738734040084, 7390851332151606416553120876738734040184⟩
def aIv40 : Iv40 := ⟨293582764887599663302305149125407956876, 293582764887599663302305149125407956976⟩
def hIv40 : Iv40 := ⟨-3989872648512400336697694850874592043124, -3989872648512400336697694850874592043024⟩

def x0LoIv40 : Iv40 := ⟨8768369236948688157622431914509463716543, 8768369236948688157622431914509463716743⟩
def x0LoSWLo : Nat × Nat := (4807879046370850643405969615826896030617, 4807879046370850643405969615826896030619)
def x0LoSWHi : Nat × Nat := (4807879046370850643405969615826896030252, 4807879046370850643405969615826896030254)

def x0HiIv40 : Iv40 := ⟨8768369236948688157532025776818504235044, 8768369236948688157532025776818504235244⟩
def x0HiSWLo : Nat × Nat := (4807879046370850643570847806171373187023, 4807879046370850643570847806171373187025)
def x0HiSWHi : Nat × Nat := (4807879046370850643570847806171373186658, 4807879046370850643570847806171373186660)

-- 预认证三角值与斜率 p = switchAP BBR 的紧区间
def cGIv40 : Iv40 := ⟨9599682095206488673642320445179182070118, 9599682095206488673642320445179182070135⟩
def sGIv40 : Iv40 := ⟨-2801089729189688012588549401278318569549, -2801089729189688012588549401278318569531⟩
def cBIv40 : Iv40 := ⟨7568912626091685528292563523655869732285, 7568912626091685528292563523655869732302⟩
def sBIv40 : Iv40 := ⟨6535408300832463261543159448038672247147, 6535408300832463261543159448038672247165⟩
def cAIv40 : Iv40 := ⟨9995690767535024376945582308998934266179, 9995690767535024376945582308998934266200⟩
def sAIv40 : Iv40 := ⟨293540593129937075154535402835919795860, 293540593129937075154535402835919795978⟩
def cHIv40 : Iv40 := ⟨9214548992433023853841109836979035156074, 9214548992433023853841109836979035156133⟩
def sHIv40 : Iv40 := ⟨-3884853519252887468380944933814319740989, -3884853519252887468380944933814319740863⟩
def cXIv40 : Iv40 := ⟨7390851332151606416553120876738734040085, 7390851332151606416553120876738734040184⟩
def sXIv40 : Iv40 := ⟨6736120291832148153427459656985231089969, 6736120291832148153427459656985231090115⟩
def pIv40 : Iv40 := ⟨1215805646412288261139806277909537717527, 1215805646412288261139806277909537717538⟩

/-! ### 3.1 Dottie 常数 `X`（宽 `1.00×10⁻³⁸`） -/

def dottieCheck40 : Bool :=
  (0 < XIv40.lo) && (XIv40.hi < S40) &&
  (XIv40.lo < (cosMac (Iv40.ofIntScaled XIv40.lo)).lo) &&
  ((cosMac (Iv40.ofIntScaled XIv40.hi)).hi < XIv40.hi)

theorem dottieCheck40_true : dottieCheck40 = true := by decide

theorem dottie_X_tight40 {X : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X) :
    XIv40.mem X := by
  have hc := dottieCheck40_true
  simp only [dottieCheck40, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hlo_gt : 0 < Real.cos ((XIv40.lo : ℝ) / SR40) - (XIv40.lo : ℝ) / SR40 := by
    have hm := mem_cosMac (Iv40.mem_ofIntScaled XIv40.lo)
    have h1 : (XIv40.lo : ℝ) / SR40 < ((cosMac (Iv40.ofIntScaled XIv40.lo)).lo : ℝ) / SR40 :=
      div_lt_div_of_pos_right (by exact_mod_cast hc.1.2) SR40_pos
    linarith [hm.1]
  have hhi_lt : Real.cos ((XIv40.hi : ℝ) / SR40) - (XIv40.hi : ℝ) / SR40 < 0 := by
    have hm := mem_cosMac (Iv40.mem_ofIntScaled XIv40.hi)
    have h1 : ((cosMac (Iv40.ofIntScaled XIv40.hi)).hi : ℝ) / SR40 < (XIv40.hi : ℝ) / SR40 :=
      div_lt_div_of_pos_right (by exact_mod_cast hc.2) SR40_pos
    linarith [hm.2]
  have hpi : (2 : ℝ) ≤ π := Real.two_le_pi
  have hanti : StrictAntiOn (fun t => Real.cos t - t) (Icc 0 1) := by
    intro a ha b hb hab
    have := Real.strictAntiOn_cos ⟨ha.1, by linarith [ha.2]⟩ ⟨hb.1, by linarith [hb.2]⟩ hab
    linarith
  have hlo_mem : (XIv40.lo : ℝ) / SR40 ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by exact_mod_cast hc.1.1.1.le) SR40_pos.le, ?_⟩
    rw [div_le_one SR40_pos]
    change (XIv40.lo : ℝ) ≤ (S40 : ℝ)
    exact_mod_cast le_trans (by decide : XIv40.lo ≤ XIv40.hi) hc.1.1.2.le
  have hhi_mem : (XIv40.hi : ℝ) / SR40 ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by
      exact_mod_cast le_trans hc.1.1.1.le (by decide : XIv40.lo ≤ XIv40.hi)) SR40_pos.le, ?_⟩
    rw [div_le_one SR40_pos]; change (XIv40.hi : ℝ) ≤ (S40 : ℝ); exact_mod_cast hc.1.1.2.le
  have hX0 : Real.cos X - X = 0 := by linarith
  constructor
  · by_contra hlt; push Not at hlt
    have := hanti.antitoneOn (Ioo_subset_Icc_self hX) hlo_mem hlt.le
    linarith
  · by_contra hgt; push Not at hgt
    have := hanti.antitoneOn hhi_mem (Ioo_subset_Icc_self hX) hgt.le
    linarith

/-! ### 3.2 换向角 `alpha = switchA BBR` 与 `H = hOf GGR BBR`（均宽 `1.00×10⁻³⁸`） -/

def alphaCheck40 : Bool :=
  (0 ≤ aIv40.lo) && (aIv40.hi ≤ 5000000000000000000000000000000000000000) &&
  ((Iv40.add (Iv40.ofIntScaled aIv40.lo) (sinMacPos (Iv40.ofIntScaled aIv40.lo))).hi <
   (Iv40.sub (Iv40.ofIntScaled BBZ40) (sinMacPos (Iv40.ofIntScaled BBZ40))).lo) &&
  ((Iv40.sub (Iv40.ofIntScaled BBZ40) (sinMacPos (Iv40.ofIntScaled BBZ40))).hi <
   (Iv40.add (Iv40.ofIntScaled aIv40.hi) (sinMacPos (Iv40.ofIntScaled aIv40.hi))).lo)

theorem alphaCheck40_true : alphaCheck40 = true := by decide

theorem BBR_mem_Icc : BBR ∈ Icc (0.70 : ℝ) 0.72 := by
  unfold BBR BBZ SR S; norm_num

theorem switchA_BBR_tight40 : aIv40.mem (switchA BBR) := by
  have hc := alphaCheck40_true
  simp only [alphaCheck40, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hspec := switchA_spec BBR_mem_Icc
  have hmono : StrictMonoOn (fun t => t + Real.sin t) (Icc (0 : ℝ) 0.5) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 0.5)
      (continuous_id.add Real.continuous_sin).continuousOn ?_
    rw [interior_Icc]; intro t ht
    have hd : HasDerivAt (fun s : ℝ => s + Real.sin s) (1 + Real.cos t) t :=
      (hasDerivAt_id t).add (Real.hasDerivAt_sin t)
    rw [hd.deriv]
    have hpos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_gt_three],
      by linarith [ht.2, Real.pi_gt_three]⟩
    linarith
  have haLo_nn : 0 ≤ (aIv40.lo : ℝ) / SR40 := div_nonneg (by exact_mod_cast hc.1.1.1) SR40_pos.le
  have haHi_le : (aIv40.hi : ℝ) / SR40 ≤ 0.5 := by
    have h1 := div_le_div_of_nonneg_right (by exact_mod_cast hc.1.1.2 : (aIv40.hi : ℝ) ≤ 5000000000000000000000000000000000000000) SR40_pos.le
    have h2 : (5000000000000000000000000000000000000000 : ℝ) / SR40 = 0.5 := by unfold SR40 S40; norm_num
    linarith
  have ha_le : (aIv40.lo : ℝ) / SR40 ≤ (aIv40.hi : ℝ) / SR40 :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by decide : aIv40.lo ≤ aIv40.hi)) SR40_pos.le
  have haLo_mem : (aIv40.lo : ℝ) / SR40 ∈ Icc (0 : ℝ) 0.5 := ⟨haLo_nn, ha_le.trans haHi_le⟩
  have haHi_mem : (aIv40.hi : ℝ) / SR40 ∈ Icc (0 : ℝ) 0.5 := ⟨haLo_nn.trans ha_le, haHi_le⟩
  have hB_nn : 0 ≤ BBR := by linarith [BBR_mem_Icc.1]
  have hB_rhs := Iv40.mem_sub BBR_mem40 (mem_sinMacPos hB_nn BBR_mem40)
  have hl1 : (aIv40.lo : ℝ) / SR40 + Real.sin ((aIv40.lo : ℝ) / SR40) < BBR - Real.sin BBR := by
    have ha_lhs := Iv40.mem_add (Iv40.mem_ofIntScaled aIv40.lo) (mem_sinMacPos haLo_nn (Iv40.mem_ofIntScaled aIv40.lo))
    have hlt := div_lt_div_of_pos_right (by exact_mod_cast hc.1.2 :
      ((Iv40.add (Iv40.ofIntScaled aIv40.lo) (sinMacPos (Iv40.ofIntScaled aIv40.lo))).hi : ℝ) <
      (Iv40.sub (Iv40.ofIntScaled BBZ40) (sinMacPos (Iv40.ofIntScaled BBZ40))).lo) SR40_pos
    linarith [ha_lhs.2, hB_rhs.1, hlt]
  have hr1 : BBR - Real.sin BBR < (aIv40.hi : ℝ) / SR40 + Real.sin ((aIv40.hi : ℝ) / SR40) := by
    have ha_lhs := Iv40.mem_add (Iv40.mem_ofIntScaled aIv40.hi) (mem_sinMacPos haHi_mem.1 (Iv40.mem_ofIntScaled aIv40.hi))
    have hlt := div_lt_div_of_pos_right (by exact_mod_cast hc.2 :
      ((Iv40.sub (Iv40.ofIntScaled BBZ40) (sinMacPos (Iv40.ofIntScaled BBZ40))).hi : ℝ) <
      (Iv40.add (Iv40.ofIntScaled aIv40.hi) (sinMacPos (Iv40.ofIntScaled aIv40.hi))).lo) SR40_pos
    linarith [hB_rhs.2, ha_lhs.1, hlt]
  constructor
  · by_contra hlt; push Not at hlt
    have := hmono.monotoneOn hspec.1 haLo_mem hlt.le
    linarith [hspec.2]
  · by_contra hgt; push Not at hgt
    have := hmono.monotoneOn haHi_mem hspec.1 hgt.le
    linarith [hspec.2]

private lemma hIv40_eq_check :
    hIv40.lo ≤ (Iv40.add (Iv40.sub (Iv40.neg (Iv40.ofIntScaled GGZ40)) (Iv40.ofIntScaled BBZ40)) aIv40).lo ∧
    (Iv40.add (Iv40.sub (Iv40.neg (Iv40.ofIntScaled GGZ40)) (Iv40.ofIntScaled BBZ40)) aIv40).hi ≤ hIv40.hi := by
  decide

theorem hOf_GGR_BBR_tight40 : hIv40.mem (hOf GGR BBR) := by
  unfold hOf
  have hraw := Iv40.mem_add (Iv40.mem_sub (Iv40.mem_neg GGR_mem40) BBR_mem40) switchA_BBR_tight40
  exact Iv40.mem_mono hraw hIv40_eq_check.1 hIv40_eq_check.2

/-! ### 3.3 预认证三角与斜率 `p = switchAP BBR` 包围 -/

def trigExportCheck40 : Bool :=
  let cG := cosMac (Iv40.ofIntScaled GGZ40)
  let sG := sinMacNeg (Iv40.ofIntScaled GGZ40)
  let cB := cosMac (Iv40.ofIntScaled BBZ40)
  let sB := sinMacPos (Iv40.ofIntScaled BBZ40)
  let cA := cosMac aIv40
  let sA := sinMacPos aIv40
  let cH := cosMac hIv40
  let sH := sinMacNeg hIv40
  let cX := cosMac XIv40
  let sX := sinMacPos XIv40
  let p := Iv40.div (Iv40.sub (Iv40.ofIntScaled S40) cBIv40) (Iv40.add (Iv40.ofIntScaled S40) cAIv40)
  (cGIv40.lo ≤ cG.lo) && (cG.hi ≤ cGIv40.hi) &&
  (sGIv40.lo ≤ sG.lo) && (sG.hi ≤ sGIv40.hi) &&
  (cBIv40.lo ≤ cB.lo) && (cB.hi ≤ cBIv40.hi) &&
  (sBIv40.lo ≤ sB.lo) && (sB.hi ≤ sBIv40.hi) &&
  (cAIv40.lo ≤ cA.lo) && (cA.hi ≤ cAIv40.hi) &&
  (sAIv40.lo ≤ sA.lo) && (sA.hi ≤ sAIv40.hi) &&
  (cHIv40.lo ≤ cH.lo) && (cH.hi ≤ cHIv40.hi) &&
  (sHIv40.lo ≤ sH.lo) && (sH.hi ≤ sHIv40.hi) &&
  (cXIv40.lo ≤ cX.lo) && (cX.hi ≤ cXIv40.hi) &&
  (sXIv40.lo ≤ sX.lo) && (sX.hi ≤ sXIv40.hi) &&
  (0 < (Iv40.add (Iv40.ofIntScaled S40) cAIv40).lo) &&
  (pIv40.lo ≤ p.lo) && (p.hi ≤ pIv40.hi)

theorem trigExportCheck40_true : trigExportCheck40 = true := by decide

theorem trig_and_slope_tight40 :
    cGIv40.mem (Real.cos GGR) ∧ sGIv40.mem (Real.sin GGR) ∧
    cBIv40.mem (Real.cos BBR) ∧ sBIv40.mem (Real.sin BBR) ∧
    cAIv40.mem (Real.cos (switchA BBR)) ∧ sAIv40.mem (Real.sin (switchA BBR)) ∧
    cHIv40.mem (Real.cos (hOf GGR BBR)) ∧ sHIv40.mem (Real.sin (hOf GGR BBR)) ∧
    pIv40.mem (switchAP BBR) := by
  have hc := trigExportCheck40_true
  simp only [trigExportCheck40, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hG_np : GGR ≤ 0 := by unfold GGR GGZ SR S; norm_num
  have hB_nn : 0 ≤ BBR := by linarith [BBR_mem_Icc.1]
  have hA_nn : 0 ≤ switchA BBR := (switchA_spec BBR_mem_Icc).1.1
  have hH_np : hOf GGR BBR ≤ 0 :=
    hOf_GGR_BBR_tight40.2.trans (by unfold hIv40 SR40 S40; norm_num)
  have hcG := Iv40.mem_mono (mem_cosMac GGR_mem40) hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hsG := Iv40.mem_mono (mem_sinMacNeg hG_np GGR_mem40) hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hcB := Iv40.mem_mono (mem_cosMac BBR_mem40) hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hsB := Iv40.mem_mono (mem_sinMacPos hB_nn BBR_mem40) hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hcA := Iv40.mem_mono (mem_cosMac switchA_BBR_tight40) hc.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hsA := Iv40.mem_mono (mem_sinMacPos hA_nn switchA_BBR_tight40) hc.1.1.1.1.1.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.1.1.1.1.1.1.2
  have hcH := Iv40.mem_mono (mem_cosMac hOf_GGR_BBR_tight40) hc.1.1.1.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.1.1.1.1.2
  have hsH := Iv40.mem_mono (mem_sinMacNeg hH_np hOf_GGR_BBR_tight40) hc.1.1.1.1.1.1.1.1.2 hc.1.1.1.1.1.1.1.2
  have hp_raw : (Iv40.div (Iv40.sub (Iv40.ofIntScaled S40) cBIv40) (Iv40.add (Iv40.ofIntScaled S40) cAIv40)).mem (switchAP BBR) := by
    unfold switchAP
    exact Iv40.mem_div_of_pos hc.1.1.2 (Iv40.mem_sub Iv40.mem_one hcB) (Iv40.mem_add Iv40.mem_one hcA)
  exact ⟨hcG, hsG, hcB, hsB, hcA, hsA, hcH, hsH, Iv40.mem_mono hp_raw hc.1.2 hc.2⟩

theorem dottie_trig_tight40 {X : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X) :
    cXIv40.mem (Real.cos X) ∧ sXIv40.mem (Real.sin X) := by
  have hc := trigExportCheck40_true
  simp only [trigExportCheck40, Bool.and_eq_true, decide_eq_true_eq] at hc
  have hXt := dottie_X_tight40 hX hcosX
  exact ⟨Iv40.mem_mono (mem_cosMac hXt) hc.1.1.1.1.1.1.2 hc.1.1.1.1.1.2,
         Iv40.mem_mono (mem_sinMacPos hX.1.le hXt) hc.1.1.1.1.2 hc.1.1.1.2⟩

/-! ### 3.4 左右两端 `ULoR`、`UHiR` 处中央初值 `x₀` 极窄包围（宽 `2.00×10⁻³⁸`） -/

def k0SWOk40 (xVal : ℤ) (sw : Nat × Nat) : Bool :=
  let omx2 := Iv40.sub (Iv40.ofIntScaled S40) (Iv40.sq (Iv40.ofIntScaled xVal))
  (0 ≤ omx2.lo) &&
  ((sw.1 : ℤ) * (sw.1 : ℤ) ≤ omx2.lo * S40) &&
  (omx2.hi * S40 ≤ (sw.2 : ℤ) * (sw.2 : ℤ))

def k0DiffIv40 (Uz : ℤ) (xVal : ℤ) (sw : Nat × Nat) : Iv40 :=
  let U_iv := Iv40.ofIntScaled Uz
  let c_nx := cXIv40
  let s_nx := Iv40.neg sXIv40
  let s_X := sXIv40
  let x := Iv40.ofIntScaled xVal
  let x2 := Iv40.sq x
  let x3 := Iv40.mul x2 x
  let omx2 := Iv40.sub (Iv40.ofIntScaled S40) x2
  let rt : Iv40 := ⟨sw.1, sw.2⟩
  let rt3 := Iv40.mul rt (Iv40.mul rt rt)
  let num := Iv40.add
    (Iv40.sub (Iv40.ofIntScaled S40) (Iv40.mul (Iv40.ofIntScaled (2 * S40)) x2))
    (Iv40.mul U_iv (Iv40.add (Iv40.mul x3 c_nx) (Iv40.mul omx2 s_nx)))
  let rhs := Iv40.sub (Iv40.mul U_iv s_X) (Iv40.ofIntScaled S40)
  Iv40.sub num (Iv40.mul rhs rt3)

def x0Check40 (Uz : ℤ) (xIv : Iv40) (swLo swHi : Nat × Nat) : Bool :=
  k0SWOk40 xIv.lo swLo && k0SWOk40 xIv.hi swHi &&
  (8750000000000000000000000000000000000000 < xIv.lo) &&
  (xIv.lo ≤ xIv.hi) &&
  (xIv.hi < 8790000000000000000000000000000000000000) &&
  ((k0DiffIv40 Uz xIv.lo swLo).hi < 0) &&
  (0 < (k0DiffIv40 Uz xIv.hi swHi).lo)

theorem x0LoCheck40_true : x0Check40 ULoZ40 x0LoIv40 x0LoSWLo x0LoSWHi = true := by decide
theorem x0HiCheck40_true : x0Check40 UHiZ40 x0HiIv40 x0HiSWLo x0HiSWHi = true := by decide

private theorem mem_k0DiffIv40 {U X : ℝ} {Uz xVal : ℤ} {sw : Nat × Nat}
    (hU : (Iv40.ofIntScaled Uz).mem U)
    (hcX : cXIv40.mem (Real.cos X)) (hsX : sXIv40.mem (Real.sin X))
    (hsw : k0SWOk40 xVal sw = true) :
    (k0DiffIv40 Uz xVal sw).mem
      ((1 - 2 * ((xVal : ℝ) / SR40) ^ 2 +
          U * (((xVal : ℝ) / SR40) ^ 3 * Real.cos (-X) + (1 - ((xVal : ℝ) / SR40) ^ 2) * Real.sin (-X))) -
        (U * Real.sin X - 1) * (Real.sqrt (1 - ((xVal : ℝ) / SR40) ^ 2)) ^ 3) := by
  simp only [k0SWOk40, Bool.and_eq_true, decide_eq_true_eq] at hsw
  have h1 : (Iv40.ofIntScaled S40).mem (1 : ℝ) := Iv40.mem_one
  have h2 : (Iv40.ofIntScaled (2 * S40)).mem (2 : ℝ) := by exact_mod_cast Iv40.mem_int 2
  have hcnx : cXIv40.mem (Real.cos (-X)) := by rwa [Real.cos_neg]
  have hsnx : (Iv40.neg sXIv40).mem (Real.sin (-X)) := by
    have := Iv40.mem_neg hsX; rwa [Real.sin_neg]
  have hx := Iv40.mem_ofIntScaled xVal
  have hx2 := Iv40.mem_sq hx
  have hx3 : (Iv40.mul (Iv40.sq (Iv40.ofIntScaled xVal)) (Iv40.ofIntScaled xVal)).mem (((xVal : ℝ) / SR40) ^ 3) := by
    have := Iv40.mem_mul hx2 hx
    rwa [show ((xVal : ℝ) / SR40) ^ 2 * ((xVal : ℝ) / SR40) = ((xVal : ℝ) / SR40) ^ 3 by ring] at this
  have homx2 := Iv40.mem_sub h1 hx2
  have hrt := Iv40.mem_sqrtWith sw hsw.1.1 hsw.1.2 hsw.2 homx2
  have hrt3 : (Iv40.mul ⟨sw.1, sw.2⟩ (Iv40.mul ⟨sw.1, sw.2⟩ ⟨sw.1, sw.2⟩)).mem
      ((Real.sqrt (1 - ((xVal : ℝ) / SR40) ^ 2)) ^ 3) := by
    have := Iv40.mem_mul hrt (Iv40.mem_mul hrt hrt)
    rwa [show Real.sqrt (1 - ((xVal : ℝ) / SR40) ^ 2) *
      (Real.sqrt (1 - ((xVal : ℝ) / SR40) ^ 2) * Real.sqrt (1 - ((xVal : ℝ) / SR40) ^ 2)) =
      (Real.sqrt (1 - ((xVal : ℝ) / SR40) ^ 2)) ^ 3 by ring] at this
  exact Iv40.mem_sub
    (Iv40.mem_add (Iv40.mem_sub h1 (Iv40.mem_mul h2 hx2))
      (Iv40.mem_mul hU (Iv40.mem_add (Iv40.mem_mul hx3 hcnx) (Iv40.mem_mul homx2 hsnx))))
    (Iv40.mem_mul (Iv40.mem_sub (Iv40.mem_mul hU hsX) h1) hrt3)

private theorem central_x0_tight40_aux {U X x₀ : ℝ} {Uz : ℤ} {xIv : Iv40} {swLo swHi : Nat × Nat}
    (hU : (Iv40.ofIntScaled Uz).mem U)
    (hU_wide : U ∈ Icc (1.593 : ℝ) 1.594)
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hx₀ : x₀ ∈ Ioo (0.875 : ℝ) 0.879)
    (heq : odeK0 U (-X) x₀ = U * Real.sin X - 1)
    (hchk : x0Check40 Uz xIv swLo swHi = true) :
    xIv.mem x₀ := by
  simp only [x0Check40, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨hswL, hswH⟩, h875⟩, hlohi⟩, h879⟩, hneg⟩, hpos⟩
  obtain ⟨hcX, hsX⟩ := dottie_trig_tight40 hX hcosX
  have hXb := DT.dottie_X_bounds hX hcosX
  have hg_mem : -X ∈ Icc (-0.742 : ℝ) (-0.736) := ⟨by linarith [hXb.2], by linarith [hXb.1]⟩
  have hderiv_pos : ∀ x ∈ Icc (0.875 : ℝ) 0.879,
      HasDerivAt (odeK0 U (-X)) (odeK0Dx U (-X) x) x ∧ 0 < odeK0Dx U (-X) x := by
    intro x hx
    have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hden := (DT.central_local_box_bounds hU_wide hg_mem (x := x) ⟨by linarith [hx.1], by linarith [hx.2]⟩).1
    refine ⟨hasDerivAt_odeK0_x h1x, ?_⟩
    unfold odeK0Dx
    exact div_pos (by nlinarith [hx.1, hden]) (mul_pos (pow_pos h1x 2) (Real.sqrt_pos.mpr h1x))
  have hmono : StrictMonoOn (odeK0 U (-X)) (Icc 0.875 0.879) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0.875 0.879)
      (fun x hx => (hderiv_pos x hx).1.continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]
    intro x hx; rw [(hderiv_pos x (Ioo_subset_Icc_self hx)).1.deriv]
    exact (hderiv_pos x (Ioo_subset_Icc_self hx)).2
  have h875_r : (0.875 : ℝ) < (xIv.lo : ℝ) / SR40 := by
    have h1 := div_lt_div_of_pos_right (by exact_mod_cast h875 :
      (8750000000000000000000000000000000000000 : ℝ) < xIv.lo) SR40_pos
    have h2 : (8750000000000000000000000000000000000000 : ℝ) / SR40 = 0.875 := by unfold SR40 S40; norm_num
    linarith
  have h879_r : (xIv.hi : ℝ) / SR40 < (0.879 : ℝ) := by
    have h1 := div_lt_div_of_pos_right (by exact_mod_cast h879 :
      (xIv.hi : ℝ) < 8790000000000000000000000000000000000000) SR40_pos
    have h2 : (8790000000000000000000000000000000000000 : ℝ) / SR40 = 0.879 := by unfold SR40 S40; norm_num
    linarith
  have hlohi_r : (xIv.lo : ℝ) / SR40 ≤ (xIv.hi : ℝ) / SR40 :=
    div_le_div_of_nonneg_right (by exact_mod_cast hlohi) SR40_pos.le
  have hlo_lt : odeK0 U (-X) ((xIv.lo : ℝ) / SR40) < U * Real.sin X - 1 := by
    have hm := mem_k0DiffIv40 hU hcX hsX hswL
    have hneg_r : ((k0DiffIv40 Uz xIv.lo swLo).hi : ℝ) / SR40 < 0 :=
      div_neg_of_neg_of_pos (by exact_mod_cast hneg) SR40_pos
    have hdiff := hm.2.trans_lt hneg_r
    have h1x : 0 < 1 - ((xIv.lo : ℝ) / SR40) ^ 2 := by nlinarith [h875_r, hlohi_r, h879_r]
    unfold odeK0; rw [div_lt_iff₀ (pow_pos (Real.sqrt_pos.mpr h1x) 3)]; linarith
  have hhi_gt : U * Real.sin X - 1 < odeK0 U (-X) ((xIv.hi : ℝ) / SR40) := by
    have hm := mem_k0DiffIv40 hU hcX hsX hswH
    have hpos_r : 0 < ((k0DiffIv40 Uz xIv.hi swHi).lo : ℝ) / SR40 :=
      div_pos (by exact_mod_cast hpos) SR40_pos
    have hdiff := hpos_r.trans_le hm.1
    have h1x : 0 < 1 - ((xIv.hi : ℝ) / SR40) ^ 2 := by nlinarith [h875_r, hlohi_r, h879_r]
    unfold odeK0; rw [lt_div_iff₀ (pow_pos (Real.sqrt_pos.mpr h1x) 3)]; linarith
  have hxLo_icc : (xIv.lo : ℝ) / SR40 ∈ Icc (0.875 : ℝ) 0.879 := ⟨h875_r.le, by linarith [hlohi_r, h879_r]⟩
  have hxHi_icc : (xIv.hi : ℝ) / SR40 ∈ Icc (0.875 : ℝ) 0.879 := ⟨by linarith [h875_r, hlohi_r], h879_r.le⟩
  constructor
  · by_contra hlt; push Not at hlt
    have := hmono.monotoneOn (Ioo_subset_Icc_self hx₀) hxLo_icc hlt.le
    linarith
  · by_contra hgt; push Not at hgt
    have := hmono.monotoneOn hxHi_icc (Ioo_subset_Icc_self hx₀) hgt.le
    linarith

/-- **左端 `ULoR` 中央初值极窄包围（宽 `2.00×10⁻³⁸`）**。 -/
theorem central_x0_ULo_tight40 {X x₀ : ℝ}
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hx₀ : x₀ ∈ Ioo (0.875 : ℝ) 0.879)
    (heq : odeK0 ULoR (-X) x₀ = ULoR * Real.sin X - 1) :
    x0LoIv40.mem x₀ :=
  central_x0_tight40_aux ULoR_mem40
    (by unfold ULoR ULoZ SR S; norm_num) hX hcosX hx₀ heq x0LoCheck40_true

/-- **右端 `UHiR` 中央初值极窄包围（宽 `2.00×10⁻³⁸`）**。 -/
theorem central_x0_UHi_tight40 {X x₀ : ℝ}
    (hX : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hx₀ : x₀ ∈ Ioo (0.875 : ℝ) 0.879)
    (heq : odeK0 UHiR (-X) x₀ = UHiR * Real.sin X - 1) :
    x0HiIv40.mem x₀ :=
  central_x0_tight40_aux UHiR_mem40
    (by unfold UHiR UHiZ SR S; norm_num) hX hcosX hx₀ heq x0HiCheck40_true

/-- 左右两端中央初值严格不相交（间隙 `9.04×10⁻²¹`）。 -/
theorem x0_endpoints_disjoint40 : x0HiIv40.hi < x0LoIv40.lo := by decide

/-- 与 `Anchored19` 既有区间严格嵌套兼容性验证（收紧约 19~22 个数量级）。 -/
theorem tight40_subset_anchored19 :
    (∀ X : ℝ, XIv40.mem X → XIv.mem X) ∧
    (∀ x₀ : ℝ, x0LoIv40.mem x₀ → (⟨x0LoZ, x0HiZ⟩ : DT.Anchored19.Iv).mem x₀) ∧
    (∀ x₀ : ℝ, x0HiIv40.mem x₀ → (⟨x0LoZ, x0HiZ⟩ : DT.Anchored19.Iv).mem x₀) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    change (XLoZ : ℝ) / SR ≤ X ∧ X ≤ (XHiZ : ℝ) / SR
    exact ⟨by linarith [hX.1, (show (XLoZ : ℝ) / SR ≤ (XIv40.lo : ℝ) / SR40 by unfold XLoZ XIv40 SR S SR40 S40; norm_num)],
           by linarith [hX.2, (show (XIv40.hi : ℝ) / SR40 ≤ (XHiZ : ℝ) / SR by unfold XHiZ XIv40 SR S SR40 S40; norm_num)]⟩
  · intro x₀ hx
    exact ⟨by linarith [hx.1, (show (x0LoZ : ℝ) / SR ≤ (x0LoIv40.lo : ℝ) / SR40 by unfold x0LoZ x0LoIv40 SR S SR40 S40; norm_num)],
           by linarith [hx.2, (show (x0LoIv40.hi : ℝ) / SR40 ≤ (x0HiZ : ℝ) / SR by unfold x0HiZ x0LoIv40 SR S SR40 S40; norm_num)]⟩
  · intro x₀ hx
    exact ⟨by linarith [hx.1, (show (x0LoZ : ℝ) / SR ≤ (x0HiIv40.lo : ℝ) / SR40 by unfold x0LoZ x0HiIv40 SR S SR40 S40; norm_num)],
           by linarith [hx.2, (show (x0HiIv40.hi : ℝ) / SR40 ≤ (x0HiZ : ℝ) / SR by unfold x0HiZ x0HiIv40 SR S SR40 S40; norm_num)]⟩

/-! ## 4. 无相关性放大的单调端点判定归约（对接 `Selection19.left_sign / right_sign`） -/

/-- `d/dx odeD0 U g x` 的显式分子公式。 -/
private theorem hasDerivAt_odeD0_x {U g x : ℝ} (h1x : 0 < 1 - x ^ 2) :
    HasDerivAt (odeD0 U g)
      (((U * (1 - 3 * x ^ 2) * Real.sin g - 1) * (1 - x ^ 2) +
        3 * x * (U * (Real.cos g + x * (1 - x ^ 2) * Real.sin g) - x)) /
       ((1 - x ^ 2) ^ 2 * Real.sqrt (1 - x ^ 2))) x := by
  have hsq_pos : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr h1x
  have hden_ne : (Real.sqrt (1 - x ^ 2)) ^ 3 ≠ 0 := pow_ne_zero 3 hsq_pos.ne'
  have h1x_d : HasDerivAt (fun t => 1 - t ^ 2) (-2 * x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x) using 1; ring
  have hsq_d : HasDerivAt (fun t => Real.sqrt (1 - t ^ 2)) (-x / Real.sqrt (1 - x ^ 2)) x := by
    convert h1x_d.sqrt h1x.ne' using 1; field_simp [hsq_pos.ne']
  have hden_d : HasDerivAt (fun t => (Real.sqrt (1 - t ^ 2)) ^ 3)
      (-3 * x * Real.sqrt (1 - x ^ 2)) x := by
    convert hsq_d.pow 3 using 1
    have hsq2 : (Real.sqrt (1 - x ^ 2)) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x.le
    norm_num
    field_simp [hsq_pos.ne']
  have hnum_d : HasDerivAt (fun t => U * (Real.cos g + t * (1 - t ^ 2) * Real.sin g) - t)
      (U * (1 - 3 * x ^ 2) * Real.sin g - 1) x := by
    have ht : HasDerivAt (fun t => t * (1 - t ^ 2)) (1 - 3 * x ^ 2) x := by
      convert (hasDerivAt_id' x).mul h1x_d using 1; ring
    convert (((ht.mul_const (Real.sin g)).const_add (Real.cos g)).const_mul U).sub (hasDerivAt_id' x) using 1
    ring
  unfold odeD0
  refine (hnum_d.div hden_d hden_ne).congr_deriv ?_
  have hsq2 : (Real.sqrt (1 - x ^ 2)) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1x.le
  have hsq4 : (Real.sqrt (1 - x ^ 2)) ^ 4 = (1 - x ^ 2) ^ 2 := by
    calc (Real.sqrt (1 - x ^ 2)) ^ 4 = ((Real.sqrt (1 - x ^ 2)) ^ 2) ^ 2 := by ring
      _ = (1 - x ^ 2) ^ 2 := by rw [hsq2]
  field_simp [hsq_pos.ne', h1x.ne']
  rw [hsq2, hsq4]
  ring

/-- 在 `[0.55, 0.57]`（`g = GGR`）与 `[0.63, 0.64]`（`g = hOf GGR BBR`）上 `odeK0`、`odeD0` 关于 `x` 严格单调。 -/
private def checkMonoBox (Uz : ℤ) (c s : Iv40) (loZ hiZ : ℤ) : Bool :=
  let x : Iv40 := ⟨loZ, hiZ⟩
  let U := Iv40.ofIntScaled Uz
  let one := Iv40.ofIntScaled S40
  let x2 := Iv40.sq x
  let omx2 := Iv40.sub one x2
  let den := Iv40.sub (Iv40.add one (Iv40.mul (Iv40.ofIntScaled (2 * S40)) x2))
    (Iv40.mul U (Iv40.add (Iv40.mul (Iv40.mul (Iv40.ofIntScaled (3 * S40)) x) c) (Iv40.mul omx2 s)))
  let t1 := Iv40.mul (Iv40.sub (Iv40.mul U (Iv40.mul (Iv40.sub one (Iv40.mul (Iv40.ofIntScaled (3 * S40)) x2)) s)) one) omx2
  let t2 := Iv40.mul (Iv40.mul (Iv40.ofIntScaled (3 * S40)) x)
    (Iv40.sub (Iv40.mul U (Iv40.add c (Iv40.mul (Iv40.mul x omx2) s))) x)
  (0 < loZ) && (hiZ < S40) && (0 < omx2.lo) && (den.hi < 0) && (0 < (Iv40.add t1 t2).lo)

private def gWorkLoZ : ℤ := 5500000000000000000000000000000000000000
private def gWorkHiZ : ℤ := 5700000000000000000000000000000000000000
private def hWorkLoZ : ℤ := 6300000000000000000000000000000000000000
private def hWorkHiZ : ℤ := 6400000000000000000000000000000000000000

private lemma monoBoxes_ok :
    checkMonoBox ULoZ40 cGIv40 sGIv40 gWorkLoZ gWorkHiZ = true ∧
    checkMonoBox UHiZ40 cGIv40 sGIv40 gWorkLoZ gWorkHiZ = true ∧
    checkMonoBox ULoZ40 cHIv40 sHIv40 hWorkLoZ hWorkHiZ = true ∧
    checkMonoBox UHiZ40 cHIv40 sHIv40 hWorkLoZ hWorkHiZ = true := by decide

private theorem mono_of_checkMonoBox {U g : ℝ} {Uz loZ hiZ : ℤ} {c s : Iv40}
    (hU : (Iv40.ofIntScaled Uz).mem U)
    (hc : c.mem (Real.cos g)) (hs : s.mem (Real.sin g))
    (hchk : checkMonoBox Uz c s loZ hiZ = true) :
    StrictMonoOn (odeK0 U g) (Icc ((loZ : ℝ) / SR40) ((hiZ : ℝ) / SR40)) ∧
    StrictMonoOn (odeD0 U g) (Icc ((loZ : ℝ) / SR40) ((hiZ : ℝ) / SR40)) := by
  simp only [checkMonoBox, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hlo0, hhi1⟩, _⟩, hden⟩, hdD⟩
  have h1x_mem : ∀ x ∈ Icc ((loZ : ℝ) / SR40) ((hiZ : ℝ) / SR40), 0 < x ∧ 0 < 1 - x ^ 2 := by
    intro x hx
    have hx_pos : 0 < x := (div_pos (by exact_mod_cast hlo0) SR40_pos).trans_le hx.1
    have hx_lt1 : x < 1 := hx.2.trans_lt (by rw [div_lt_one SR40_pos]; change (hiZ : ℝ) < (S40 : ℝ); exact_mod_cast hhi1)
    exact ⟨hx_pos, by nlinarith⟩
  have htwo : (Iv40.ofIntScaled (2 * S40)).mem (2 : ℝ) := by exact_mod_cast Iv40.mem_int 2
  have hthree : (Iv40.ofIntScaled (3 * S40)).mem (3 : ℝ) := by exact_mod_cast Iv40.mem_int 3
  have hden_r : ∀ x : ℝ, (⟨loZ, hiZ⟩ : Iv40).mem x → DT.odeDen U g x < 0 := by
    intro x hx
    have hx2 := Iv40.mem_sq hx
    have homx2 := Iv40.mem_sub Iv40.mem_one hx2
    have hden_iv := Iv40.mem_sub (Iv40.mem_add Iv40.mem_one (Iv40.mem_mul htwo hx2))
      (Iv40.mem_mul hU (Iv40.mem_add (Iv40.mem_mul (Iv40.mem_mul hthree hx) hc) (Iv40.mem_mul homx2 hs)))
    have hden' : (((Iv40.sub (Iv40.add (Iv40.ofIntScaled S40) (Iv40.mul (Iv40.ofIntScaled (2 * S40)) (Iv40.sq ⟨loZ, hiZ⟩)))
        (Iv40.mul (Iv40.ofIntScaled Uz) (Iv40.add (Iv40.mul (Iv40.mul (Iv40.ofIntScaled (3 * S40)) ⟨loZ, hiZ⟩) c)
          (Iv40.mul (Iv40.sub (Iv40.ofIntScaled S40) (Iv40.sq ⟨loZ, hiZ⟩)) s)))).hi : ℤ) : ℝ) < 0 := by
      exact_mod_cast hden
    unfold DT.odeDen
    exact hden_iv.2.trans_lt (div_neg_of_neg_of_pos hden' SR40_pos)
  have hdD_r : ∀ x : ℝ, (⟨loZ, hiZ⟩ : Iv40).mem x →
      0 < (U * (1 - 3 * x ^ 2) * Real.sin g - 1) * (1 - x ^ 2) +
          3 * x * (U * (Real.cos g + x * (1 - x ^ 2) * Real.sin g) - x) := by
    intro x hx
    have hx2 := Iv40.mem_sq hx
    have homx2 := Iv40.mem_sub Iv40.mem_one hx2
    have ht1 := Iv40.mem_mul (Iv40.mem_sub (Iv40.mem_mul hU (Iv40.mem_mul (Iv40.mem_sub Iv40.mem_one (Iv40.mem_mul hthree hx2)) hs)) Iv40.mem_one) homx2
    have ht2 := Iv40.mem_mul (Iv40.mem_mul hthree hx) (Iv40.mem_sub (Iv40.mem_mul hU (Iv40.mem_add hc (Iv40.mem_mul (Iv40.mem_mul hx homx2) hs))) hx)
    have hnum_iv := Iv40.mem_add ht1 ht2
    have hnum_lo : 0 < ((Iv40.add
        (Iv40.mul (Iv40.sub (Iv40.mul (Iv40.ofIntScaled Uz) (Iv40.mul (Iv40.sub (Iv40.ofIntScaled S40) (Iv40.mul (Iv40.ofIntScaled (3 * S40)) (Iv40.sq ⟨loZ, hiZ⟩))) s)) (Iv40.ofIntScaled S40)) (Iv40.sub (Iv40.ofIntScaled S40) (Iv40.sq ⟨loZ, hiZ⟩)))
        (Iv40.mul (Iv40.mul (Iv40.ofIntScaled (3 * S40)) ⟨loZ, hiZ⟩) (Iv40.sub (Iv40.mul (Iv40.ofIntScaled Uz) (Iv40.add c (Iv40.mul (Iv40.mul ⟨loZ, hiZ⟩ (Iv40.sub (Iv40.ofIntScaled S40) (Iv40.sq ⟨loZ, hiZ⟩))) s))) ⟨loZ, hiZ⟩))).lo : ℤ) := hdD
    have hdD' := div_pos (Int.cast_pos.mpr hnum_lo : (0 : ℝ) < _) SR40_pos
    have hpos_expr := hdD'.trans_le hnum_iv.1
    linarith
  have hK_deriv : ∀ x ∈ Icc ((loZ : ℝ) / SR40) ((hiZ : ℝ) / SR40),
      HasDerivAt (odeK0 U g) (odeK0Dx U g x) x ∧ 0 < odeK0Dx U g x := by
    intro x hx
    obtain ⟨hxp, h1x⟩ := h1x_mem x hx
    have hden_neg := hden_r x hx
    refine ⟨hasDerivAt_odeK0_x h1x, ?_⟩
    unfold odeK0Dx
    exact div_pos (by nlinarith [hxp, hden_neg]) (mul_pos (pow_pos h1x 2) (Real.sqrt_pos.mpr h1x))
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (hK_deriv x hx).1.continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]; intro x hx
    rw [(hK_deriv x (Ioo_subset_Icc_self hx)).1.deriv]
    exact (hK_deriv x (Ioo_subset_Icc_self hx)).2
  · refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun x hx => (hasDerivAt_odeD0_x (h1x_mem x hx).2).continuousAt.continuousWithinAt) ?_
    rw [interior_Icc]; intro x hx
    have hxi := Ioo_subset_Icc_self hx
    obtain ⟨_, h1x⟩ := h1x_mem x hxi
    rw [(hasDerivAt_odeD0_x h1x).deriv]
    exact div_pos (hdD_r x hxi) (mul_pos (pow_pos h1x 2) (Real.sqrt_pos.mpr h1x))

/-- 单点 `odeK0`、`odeD0` 区间求值（使用预认证三角区间 `c, s` 与 `isqrt` 凭证 `sw`）。 -/
def odeK0PtIv (Uz : ℤ) (c s : Iv40) (xZ : ℤ) (sw : Nat × Nat) : Iv40 :=
  let U := Iv40.ofIntScaled Uz
  let x := Iv40.ofIntScaled xZ
  let x2 := Iv40.sq x
  let x3 := Iv40.mul x2 x
  let omx2 := Iv40.sub (Iv40.ofIntScaled S40) x2
  let rt : Iv40 := ⟨sw.1, sw.2⟩
  let rt3 := Iv40.mul rt (Iv40.mul rt rt)
  let num := Iv40.add (Iv40.sub (Iv40.ofIntScaled S40) (Iv40.mul (Iv40.ofIntScaled (2 * S40)) x2))
    (Iv40.mul U (Iv40.add (Iv40.mul x3 c) (Iv40.mul omx2 s)))
  Iv40.div num rt3

def odeD0PtIv (Uz : ℤ) (c s : Iv40) (xZ : ℤ) (sw : Nat × Nat) : Iv40 :=
  let U := Iv40.ofIntScaled Uz
  let x := Iv40.ofIntScaled xZ
  let x2 := Iv40.sq x
  let omx2 := Iv40.sub (Iv40.ofIntScaled S40) x2
  let rt : Iv40 := ⟨sw.1, sw.2⟩
  let rt3 := Iv40.mul rt (Iv40.mul rt rt)
  let num := Iv40.sub (Iv40.mul U (Iv40.add c (Iv40.mul (Iv40.mul x omx2) s))) x
  Iv40.div num rt3

def swPosOk (xZ : ℤ) (sw : Nat × Nat) : Bool :=
  let rt : Iv40 := ⟨sw.1, sw.2⟩
  let rt3 := Iv40.mul rt (Iv40.mul rt rt)
  k0SWOk40 xZ sw && (0 < rt3.lo)

private theorem mem_odeK0PtIv' {U g : ℝ} {Uz xZ : ℤ} {c s : Iv40} {sw : Nat × Nat}
    (hU : (Iv40.ofIntScaled Uz).mem U) (hc : c.mem (Real.cos g)) (hs : s.mem (Real.sin g))
    (hsw : swPosOk xZ sw = true) :
    (odeK0PtIv Uz c s xZ sw).mem (odeK0 U g ((xZ : ℝ) / SR40)) := by
  simp only [swPosOk, Bool.and_eq_true, decide_eq_true_eq] at hsw
  rcases hsw with ⟨hsw, hden_pos⟩
  simp only [k0SWOk40, Bool.and_eq_true, decide_eq_true_eq] at hsw
  have h2 : (Iv40.ofIntScaled (2 * S40)).mem (2 : ℝ) := by exact_mod_cast Iv40.mem_int 2
  have hx := Iv40.mem_ofIntScaled xZ
  have hx2 := Iv40.mem_sq hx
  have hx3 : (Iv40.mul (Iv40.sq (Iv40.ofIntScaled xZ)) (Iv40.ofIntScaled xZ)).mem (((xZ : ℝ) / SR40) ^ 3) := by
    have := Iv40.mem_mul hx2 hx
    rwa [show ((xZ : ℝ) / SR40) ^ 2 * ((xZ : ℝ) / SR40) = ((xZ : ℝ) / SR40) ^ 3 by ring] at this
  have homx2 := Iv40.mem_sub Iv40.mem_one hx2
  have hrt := Iv40.mem_sqrtWith sw hsw.1.1 hsw.1.2 hsw.2 homx2
  have hrt3 : (Iv40.mul ⟨sw.1, sw.2⟩ (Iv40.mul ⟨sw.1, sw.2⟩ ⟨sw.1, sw.2⟩)).mem
      ((Real.sqrt (1 - ((xZ : ℝ) / SR40) ^ 2)) ^ 3) := by
    have := Iv40.mem_mul hrt (Iv40.mem_mul hrt hrt)
    rwa [show Real.sqrt (1 - ((xZ : ℝ) / SR40) ^ 2) *
      (Real.sqrt (1 - ((xZ : ℝ) / SR40) ^ 2) * Real.sqrt (1 - ((xZ : ℝ) / SR40) ^ 2)) =
      (Real.sqrt (1 - ((xZ : ℝ) / SR40) ^ 2)) ^ 3 by ring] at this
  have hnum := Iv40.mem_add (Iv40.mem_sub Iv40.mem_one (Iv40.mem_mul h2 hx2))
    (Iv40.mem_mul hU (Iv40.mem_add (Iv40.mem_mul hx3 hc) (Iv40.mem_mul homx2 hs)))
  unfold odeK0PtIv odeK0
  exact Iv40.mem_div_of_pos hden_pos hnum hrt3

private theorem mem_odeD0PtIv' {U g : ℝ} {Uz xZ : ℤ} {c s : Iv40} {sw : Nat × Nat}
    (hU : (Iv40.ofIntScaled Uz).mem U) (hc : c.mem (Real.cos g)) (hs : s.mem (Real.sin g))
    (hsw : swPosOk xZ sw = true) :
    (odeD0PtIv Uz c s xZ sw).mem (odeD0 U g ((xZ : ℝ) / SR40)) := by
  simp only [swPosOk, Bool.and_eq_true, decide_eq_true_eq] at hsw
  rcases hsw with ⟨hsw, hden_pos⟩
  simp only [k0SWOk40, Bool.and_eq_true, decide_eq_true_eq] at hsw
  have hx := Iv40.mem_ofIntScaled xZ
  have hx2 := Iv40.mem_sq hx
  have homx2 := Iv40.mem_sub Iv40.mem_one hx2
  have hrt := Iv40.mem_sqrtWith sw hsw.1.1 hsw.1.2 hsw.2 homx2
  have hrt3 : (Iv40.mul ⟨sw.1, sw.2⟩ (Iv40.mul ⟨sw.1, sw.2⟩ ⟨sw.1, sw.2⟩)).mem
      ((Real.sqrt (1 - ((xZ : ℝ) / SR40) ^ 2)) ^ 3) := by
    have := Iv40.mem_mul hrt (Iv40.mem_mul hrt hrt)
    rwa [show Real.sqrt (1 - ((xZ : ℝ) / SR40) ^ 2) *
      (Real.sqrt (1 - ((xZ : ℝ) / SR40) ^ 2) * Real.sqrt (1 - ((xZ : ℝ) / SR40) ^ 2)) =
      (Real.sqrt (1 - ((xZ : ℝ) / SR40) ^ 2)) ^ 3 by ring] at this
  have hnum := Iv40.mem_sub (Iv40.mem_mul hU (Iv40.mem_add hc (Iv40.mem_mul (Iv40.mem_mul hx homx2) hs))) hx
  unfold odeD0PtIv odeD0
  exact Iv40.mem_div_of_pos hden_pos hnum hrt3

def evalMMonoIv (Uz : ℤ) (xgIv xhIv : Iv40) (swgL swgH swhL swhH : Nat × Nat) : Iv40 :=
  let U := Iv40.ofIntScaled Uz
  let B := Iv40.ofIntScaled BBZ40
  let Kg : Iv40 := ⟨(odeK0PtIv Uz cGIv40 sGIv40 xgIv.lo swgL).lo, (odeK0PtIv Uz cGIv40 sGIv40 xgIv.hi swgH).hi⟩
  let Kh : Iv40 := ⟨(odeK0PtIv Uz cHIv40 sHIv40 xhIv.lo swhL).lo, (odeK0PtIv Uz cHIv40 sHIv40 xhIv.hi swhH).hi⟩
  let A0 := Iv40.add (Iv40.sub (Iv40.neg B) (Iv40.mul U (Iv40.mul cBIv40 cGIv40))) (Iv40.mul sBIv40 Kg)
  let B0 := Iv40.add (Iv40.sub (Iv40.neg aIv40) (Iv40.mul U (Iv40.mul cAIv40 cHIv40))) (Iv40.mul sAIv40 Kh)
  Iv40.sub A0 B0

def evalAdjMonoIv (Uz : ℤ) (xgIv xhIv : Iv40) (swgL swgH swhL swhH : Nat × Nat) : Iv40 :=
  let U := Iv40.ofIntScaled Uz
  let one := Iv40.ofIntScaled S40
  let Kg : Iv40 := ⟨(odeK0PtIv Uz cGIv40 sGIv40 xgIv.lo swgL).lo, (odeK0PtIv Uz cGIv40 sGIv40 xgIv.hi swgH).hi⟩
  let Kh : Iv40 := ⟨(odeK0PtIv Uz cHIv40 sHIv40 xhIv.lo swhL).lo, (odeK0PtIv Uz cHIv40 sHIv40 xhIv.hi swhH).hi⟩
  let Dg : Iv40 := ⟨(odeD0PtIv Uz cGIv40 sGIv40 xgIv.lo swgL).lo, (odeD0PtIv Uz cGIv40 sGIv40 xgIv.hi swgH).hi⟩
  let Dh : Iv40 := ⟨(odeD0PtIv Uz cHIv40 sHIv40 xhIv.lo swhL).lo, (odeD0PtIv Uz cHIv40 sHIv40 xhIv.hi swhH).hi⟩
  let M_iv := evalMMonoIv Uz xgIv xhIv swgL swgH swhL swhH
  let A1 := Iv40.add (Iv40.mul U (Iv40.mul cBIv40 sGIv40)) (Iv40.mul sBIv40 Dg)
  let B1 := Iv40.add (Iv40.mul U (Iv40.mul cAIv40 sHIv40)) (Iv40.mul sAIv40 Dh)
  let A2 := Iv40.add (Iv40.sub (Iv40.mul U (Iv40.mul sBIv40 cGIv40)) one) (Iv40.mul cBIv40 Kg)
  let B2 := Iv40.add (Iv40.sub (Iv40.mul U (Iv40.mul sAIv40 cHIv40)) one) (Iv40.mul cAIv40 Kh)
  let q_iv := Iv40.sub pIv40 one
  let Mg_iv := Iv40.add A1 B1
  let Mb_iv := Iv40.sub (Iv40.sub A2 (Iv40.mul pIv40 B2)) (Iv40.mul q_iv B1)
  let pen_iv := Iv40.mul (Iv40.ofIntScaled (1000 * S40)) (Iv40.add (Iv40.sq Mg_iv) (Iv40.sq Mb_iv))
  Iv40.sub M_iv pen_iv

def checkLeftMono (xgIv xhIv : Iv40) (swgL swgH swhL swhH : Nat × Nat) : Bool :=
  (gWorkLoZ ≤ xgIv.lo) && (xgIv.lo ≤ xgIv.hi) && (xgIv.hi ≤ gWorkHiZ) &&
  (hWorkLoZ ≤ xhIv.lo) && (xhIv.lo ≤ xhIv.hi) && (xhIv.hi ≤ hWorkHiZ) &&
  swPosOk xgIv.lo swgL && swPosOk xgIv.hi swgH &&
  swPosOk xhIv.lo swhL && swPosOk xhIv.hi swhH &&
  ((evalMMonoIv ULoZ40 xgIv xhIv swgL swgH swhL swhH).hi < 0)

def checkRightMono (xgIv xhIv : Iv40) (swgL swgH swhL swhH : Nat × Nat) : Bool :=
  (gWorkLoZ ≤ xgIv.lo) && (xgIv.lo ≤ xgIv.hi) && (xgIv.hi ≤ gWorkHiZ) &&
  (hWorkLoZ ≤ xhIv.lo) && (xhIv.lo ≤ xhIv.hi) && (xhIv.hi ≤ hWorkHiZ) &&
  swPosOk xgIv.lo swgL && swPosOk xgIv.hi swgH &&
  swPosOk xhIv.lo swhL && swPosOk xhIv.hi swhH &&
  (0 < (evalAdjMonoIv UHiZ40 xgIv xhIv swgL swgH swhL swhH).lo)

/-- **左端符号归约定理（直接对接 `Selection19.left_sign`）**：
    任何满足 `checkLeftMono` 且覆盖 `ULoR` 中央轨线端点 `x(GGR), x(hOf GGR BBR)` 的区间盒，
    无条件导出 `DT.Path19.left_sign X`。 -/
theorem left_sign_of_mono_check {X : ℝ} {xgIv xhIv : Iv40} {swgL swgH swhL swhH : Nat × Nat}
    (hchk : checkLeftMono xgIv xhIv swgL swgH swhL swhH = true)
    (hbd : ∀ x, Central ULoR X x → xgIv.mem (x GGR) ∧ xhIv.mem (x (hOf GGR BBR))) :
    left_sign X := by
  simp only [checkLeftMono, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg1, hg2⟩, hg3⟩, hh1⟩, hh2⟩, hh3⟩, hswgL⟩, hswgH⟩, hswhL⟩, hswhH⟩, hneg⟩
  obtain ⟨hcG, hsG, hcB, hsB, hcA, hsA, hcH, hsH, _⟩ := trig_and_slope_tight40
  obtain ⟨hmG, _⟩ := mono_of_checkMonoBox ULoR_mem40 hcG hsG monoBoxes_ok.1
  obtain ⟨hmH, _⟩ := mono_of_checkMonoBox ULoR_mem40 hcH hsH monoBoxes_ok.2.2.1
  intro x hx
  obtain ⟨hxg, hxh⟩ := hbd x hx
  have hgx_icc : x GGR ∈ Icc ((gWorkLoZ : ℝ) / SR40) ((gWorkHiZ : ℝ) / SR40) :=
    ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hg1) SR40_pos.le).trans hxg.1,
     hxg.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hg3) SR40_pos.le)⟩
  have hhx_icc : x (hOf GGR BBR) ∈ Icc ((hWorkLoZ : ℝ) / SR40) ((hWorkHiZ : ℝ) / SR40) :=
    ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hh1) SR40_pos.le).trans hxh.1,
     hxh.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hh3) SR40_pos.le)⟩
  have hgl_icc : (xgIv.lo : ℝ) / SR40 ∈ Icc ((gWorkLoZ : ℝ) / SR40) ((gWorkHiZ : ℝ) / SR40) :=
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast hg1) SR40_pos.le,
     div_le_div_of_nonneg_right (by exact_mod_cast hg2.trans hg3) SR40_pos.le⟩
  have hgh_icc : (xgIv.hi : ℝ) / SR40 ∈ Icc ((gWorkLoZ : ℝ) / SR40) ((gWorkHiZ : ℝ) / SR40) :=
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast hg1.trans hg2) SR40_pos.le,
     div_le_div_of_nonneg_right (by exact_mod_cast hg3) SR40_pos.le⟩
  have hhl_icc : (xhIv.lo : ℝ) / SR40 ∈ Icc ((hWorkLoZ : ℝ) / SR40) ((hWorkHiZ : ℝ) / SR40) :=
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast hh1) SR40_pos.le,
     div_le_div_of_nonneg_right (by exact_mod_cast hh2.trans hh3) SR40_pos.le⟩
  have hhh_icc : (xhIv.hi : ℝ) / SR40 ∈ Icc ((hWorkLoZ : ℝ) / SR40) ((hWorkHiZ : ℝ) / SR40) :=
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast hh1.trans hh2) SR40_pos.le,
     div_le_div_of_nonneg_right (by exact_mod_cast hh3) SR40_pos.le⟩
  have hKg : (⟨(odeK0PtIv ULoZ40 cGIv40 sGIv40 xgIv.lo swgL).lo,
               (odeK0PtIv ULoZ40 cGIv40 sGIv40 xgIv.hi swgH).hi⟩ : Iv40).mem (odeK0 ULoR GGR (x GGR)) :=
    ⟨(mem_odeK0PtIv' ULoR_mem40 hcG hsG hswgL).1.trans (hmG.monotoneOn hgl_icc hgx_icc hxg.1),
     (hmG.monotoneOn hgx_icc hgh_icc hxg.2).trans (mem_odeK0PtIv' ULoR_mem40 hcG hsG hswgH).2⟩
  have hKh : (⟨(odeK0PtIv ULoZ40 cHIv40 sHIv40 xhIv.lo swhL).lo,
               (odeK0PtIv ULoZ40 cHIv40 sHIv40 xhIv.hi swhH).hi⟩ : Iv40).mem (odeK0 ULoR (hOf GGR BBR) (x (hOf GGR BBR))) :=
    ⟨(mem_odeK0PtIv' ULoR_mem40 hcH hsH hswhL).1.trans (hmH.monotoneOn hhl_icc hhx_icc hxh.1),
     (hmH.monotoneOn hhx_icc hhh_icc hxh.2).trans (mem_odeK0PtIv' ULoR_mem40 hcH hsH hswhH).2⟩
  have hA0 := Iv40.mem_add (Iv40.mem_sub (Iv40.mem_neg BBR_mem40) (Iv40.mem_mul ULoR_mem40 (Iv40.mem_mul hcB hcG))) (Iv40.mem_mul hsB hKg)
  have hB0 := Iv40.mem_add (Iv40.mem_sub (Iv40.mem_neg switchA_BBR_tight40) (Iv40.mem_mul ULoR_mem40 (Iv40.mem_mul hcA hcH))) (Iv40.mem_mul hsA hKh)
  have hM := Iv40.mem_sub hA0 hB0
  have hneg_r : ((evalMMonoIv ULoZ40 xgIv xhIv swgL swgH swhL swhH).hi : ℝ) / SR40 < 0 :=
    div_neg_of_neg_of_pos (by exact_mod_cast hneg) SR40_pos
  have hlt : ((-BBR - ULoR * (Real.cos BBR * Real.cos GGR) + Real.sin BBR * odeK0 ULoR GGR (x GGR)) -
              (-switchA BBR - ULoR * (Real.cos (switchA BBR) * Real.cos (hOf GGR BBR)) +
               Real.sin (switchA BBR) * odeK0 ULoR (hOf GGR BBR) (x (hOf GGR BBR)))) < 0 :=
    hM.2.trans_lt hneg_r
  unfold M KF F_0 profile
  linarith

/-- **右端符号归约定理（直接对接 `Selection19.right_sign`）**：
    任何满足 `checkRightMono` 且覆盖 `UHiR` 中央轨线端点 `x(GGR), x(hOf GGR BBR)` 的区间盒，
    无条件导出 `DT.Path19.right_sign X`。 -/
theorem right_sign_of_mono_check {X : ℝ} {xgIv xhIv : Iv40} {swgL swgH swhL swhH : Nat × Nat}
    (hchk : checkRightMono xgIv xhIv swgL swgH swhL swhH = true)
    (hbd : ∀ x, Central UHiR X x → xgIv.mem (x GGR) ∧ xhIv.mem (x (hOf GGR BBR))) :
    right_sign X := by
  simp only [checkRightMono, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg1, hg2⟩, hg3⟩, hh1⟩, hh2⟩, hh3⟩, hswgL⟩, hswgH⟩, hswhL⟩, hswhH⟩, hpos⟩
  obtain ⟨hcG, hsG, hcB, hsB, hcA, hsA, hcH, hsH, hp⟩ := trig_and_slope_tight40
  obtain ⟨hmKG, hmDG⟩ := mono_of_checkMonoBox UHiR_mem40 hcG hsG monoBoxes_ok.2.1
  obtain ⟨hmKH, hmDH⟩ := mono_of_checkMonoBox UHiR_mem40 hcH hsH monoBoxes_ok.2.2.2
  intro x hx
  obtain ⟨hxg, hxh⟩ := hbd x hx
  have hgx_icc : x GGR ∈ Icc ((gWorkLoZ : ℝ) / SR40) ((gWorkHiZ : ℝ) / SR40) :=
    ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hg1) SR40_pos.le).trans hxg.1,
     hxg.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hg3) SR40_pos.le)⟩
  have hhx_icc : x (hOf GGR BBR) ∈ Icc ((hWorkLoZ : ℝ) / SR40) ((hWorkHiZ : ℝ) / SR40) :=
    ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hh1) SR40_pos.le).trans hxh.1,
     hxh.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hh3) SR40_pos.le)⟩
  have hgl_icc : (xgIv.lo : ℝ) / SR40 ∈ Icc ((gWorkLoZ : ℝ) / SR40) ((gWorkHiZ : ℝ) / SR40) :=
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast hg1) SR40_pos.le,
     div_le_div_of_nonneg_right (by exact_mod_cast hg2.trans hg3) SR40_pos.le⟩
  have hgh_icc : (xgIv.hi : ℝ) / SR40 ∈ Icc ((gWorkLoZ : ℝ) / SR40) ((gWorkHiZ : ℝ) / SR40) :=
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast hg1.trans hg2) SR40_pos.le,
     div_le_div_of_nonneg_right (by exact_mod_cast hg3) SR40_pos.le⟩
  have hhl_icc : (xhIv.lo : ℝ) / SR40 ∈ Icc ((hWorkLoZ : ℝ) / SR40) ((hWorkHiZ : ℝ) / SR40) :=
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast hh1) SR40_pos.le,
     div_le_div_of_nonneg_right (by exact_mod_cast hh2.trans hh3) SR40_pos.le⟩
  have hhh_icc : (xhIv.hi : ℝ) / SR40 ∈ Icc ((hWorkLoZ : ℝ) / SR40) ((hWorkHiZ : ℝ) / SR40) :=
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast hh1.trans hh2) SR40_pos.le,
     div_le_div_of_nonneg_right (by exact_mod_cast hh3) SR40_pos.le⟩
  have hKg : (⟨(odeK0PtIv UHiZ40 cGIv40 sGIv40 xgIv.lo swgL).lo,
               (odeK0PtIv UHiZ40 cGIv40 sGIv40 xgIv.hi swgH).hi⟩ : Iv40).mem (odeK0 UHiR GGR (x GGR)) :=
    ⟨(mem_odeK0PtIv' UHiR_mem40 hcG hsG hswgL).1.trans (hmKG.monotoneOn hgl_icc hgx_icc hxg.1),
     (hmKG.monotoneOn hgx_icc hgh_icc hxg.2).trans (mem_odeK0PtIv' UHiR_mem40 hcG hsG hswgH).2⟩
  have hKh : (⟨(odeK0PtIv UHiZ40 cHIv40 sHIv40 xhIv.lo swhL).lo,
               (odeK0PtIv UHiZ40 cHIv40 sHIv40 xhIv.hi swhH).hi⟩ : Iv40).mem (odeK0 UHiR (hOf GGR BBR) (x (hOf GGR BBR))) :=
    ⟨(mem_odeK0PtIv' UHiR_mem40 hcH hsH hswhL).1.trans (hmKH.monotoneOn hhl_icc hhx_icc hxh.1),
     (hmKH.monotoneOn hhx_icc hhh_icc hxh.2).trans (mem_odeK0PtIv' UHiR_mem40 hcH hsH hswhH).2⟩
  have hDg : (⟨(odeD0PtIv UHiZ40 cGIv40 sGIv40 xgIv.lo swgL).lo,
               (odeD0PtIv UHiZ40 cGIv40 sGIv40 xgIv.hi swgH).hi⟩ : Iv40).mem (odeD0 UHiR GGR (x GGR)) :=
    ⟨(mem_odeD0PtIv' UHiR_mem40 hcG hsG hswgL).1.trans (hmDG.monotoneOn hgl_icc hgx_icc hxg.1),
     (hmDG.monotoneOn hgx_icc hgh_icc hxg.2).trans (mem_odeD0PtIv' UHiR_mem40 hcG hsG hswgH).2⟩
  have hDh : (⟨(odeD0PtIv UHiZ40 cHIv40 sHIv40 xhIv.lo swhL).lo,
               (odeD0PtIv UHiZ40 cHIv40 sHIv40 xhIv.hi swhH).hi⟩ : Iv40).mem (odeD0 UHiR (hOf GGR BBR) (x (hOf GGR BBR))) :=
    ⟨(mem_odeD0PtIv' UHiR_mem40 hcH hsH hswhL).1.trans (hmDH.monotoneOn hhl_icc hhx_icc hxh.1),
     (hmDH.monotoneOn hhx_icc hhh_icc hxh.2).trans (mem_odeD0PtIv' UHiR_mem40 hcH hsH hswhH).2⟩
  have hA0 := Iv40.mem_add (Iv40.mem_sub (Iv40.mem_neg BBR_mem40) (Iv40.mem_mul UHiR_mem40 (Iv40.mem_mul hcB hcG))) (Iv40.mem_mul hsB hKg)
  have hB0 := Iv40.mem_add (Iv40.mem_sub (Iv40.mem_neg switchA_BBR_tight40) (Iv40.mem_mul UHiR_mem40 (Iv40.mem_mul hcA hcH))) (Iv40.mem_mul hsA hKh)
  have hM := Iv40.mem_sub hA0 hB0
  have hA1 := Iv40.mem_add (Iv40.mem_mul UHiR_mem40 (Iv40.mem_mul hcB hsG)) (Iv40.mem_mul hsB hDg)
  have hB1 := Iv40.mem_add (Iv40.mem_mul UHiR_mem40 (Iv40.mem_mul hcA hsH)) (Iv40.mem_mul hsA hDh)
  have hA2 := Iv40.mem_add (Iv40.mem_sub (Iv40.mem_mul UHiR_mem40 (Iv40.mem_mul hsB hcG)) Iv40.mem_one) (Iv40.mem_mul hcB hKg)
  have hB2 := Iv40.mem_add (Iv40.mem_sub (Iv40.mem_mul UHiR_mem40 (Iv40.mem_mul hsA hcH)) Iv40.mem_one) (Iv40.mem_mul hcA hKh)
  have hq := Iv40.mem_sub hp Iv40.mem_one
  have hMg := Iv40.mem_add hA1 hB1
  have hMb := Iv40.mem_sub (Iv40.mem_sub hA2 (Iv40.mem_mul hp hB2)) (Iv40.mem_mul hq hB1)
  have h1000 : (Iv40.ofIntScaled (1000 * S40)).mem (1000 : ℝ) := by exact_mod_cast Iv40.mem_int 1000
  have hpen := Iv40.mem_mul h1000 (Iv40.mem_add (Iv40.mem_sq hMg) (Iv40.mem_sq hMb))
  have hadj := Iv40.mem_sub hM hpen
  have hpos_r : 0 < ((evalAdjMonoIv UHiZ40 xgIv xhIv swgL swgH swhL swhH).lo : ℝ) / SR40 :=
    div_pos (by exact_mod_cast hpos) SR40_pos
  have hgt := hpos_r.trans_le hadj.1
  have hMeq : M UHiR x GGR BBR =
      ((-BBR - UHiR * (Real.cos BBR * Real.cos GGR) + Real.sin BBR * odeK0 UHiR GGR (x GGR)) -
       (-switchA BBR - UHiR * (Real.cos (switchA BBR) * Real.cos (hOf GGR BBR)) +
        Real.sin (switchA BBR) * odeK0 UHiR (hOf GGR BBR) (x (hOf GGR BBR)))) := by
    unfold M KF F_0 profile; ring
  have hMgeq : mgFn UHiR x GGR BBR =
      ((UHiR * (Real.cos BBR * Real.sin GGR) + Real.sin BBR * odeD0 UHiR GGR (x GGR)) +
       (UHiR * (Real.cos (switchA BBR) * Real.sin (hOf GGR BBR)) + Real.sin (switchA BBR) * odeD0 UHiR (hOf GGR BBR) (x (hOf GGR BBR)))) := by
    unfold mgFn F2; ring
  have hMbeq : mbFn UHiR x GGR BBR =
      (((UHiR * (Real.sin BBR * Real.cos GGR) - 1 + Real.cos BBR * odeK0 UHiR GGR (x GGR)) -
        switchAP BBR * (UHiR * (Real.sin (switchA BBR) * Real.cos (hOf GGR BBR)) - 1 + Real.cos (switchA BBR) * odeK0 UHiR (hOf GGR BBR) (x (hOf GGR BBR)))) -
       (switchAP BBR - 1) * (UHiR * (Real.cos (switchA BBR) * Real.sin (hOf GGR BBR)) + Real.sin (switchA BBR) * odeD0 UHiR (hOf GGR BBR) (x (hOf GGR BBR)))) := by
    unfold mbFn F1 F2; ring
  rw [hMeq, hMgeq, hMbeq]
  linarith

/-! ### 4.1 三组参考目标盒的内核验证实例（供 J 组直接对接，不作为数值公理） -/

-- (1) J 组目标精度 ±10⁻²⁶
def xgLo26Iv40 : Iv40 := ⟨5611609710734613623088097293228922801296, 5611609710734613623088097493228922801296⟩
def xgLo26SWLo : Nat × Nat := (8277066899233628039060196730440971710038, 8277066899233628039060196730440971710040)
def xgLo26SWHi : Nat × Nat := (8277066899233628039060196594846810661172, 8277066899233628039060196594846810661173)
def xhLo26Iv40 : Iv40 := ⟨6352347478556843717414603508879402800584, 6352347478556843717414603708879402800584⟩
def xhLo26SWLo : Nat × Nat := (7723191148202439120294277411360420876349, 7723191148202439120294277411360420876350)
def xhLo26SWHi : Nat × Nat := (7723191148202439120294277246859831504419, 7723191148202439120294277246859831504421)
def xgHi26Iv40 : Iv40 := ⟨5611609710734613624156639046719095936744, 5611609710734613624156639246719095936744⟩
def xgHi26SWLo : Nat × Nat := (8277066899233628038335756617390050510371, 8277066899233628038335756617390050510373)
def xgHi26SWHi : Nat × Nat := (8277066899233628038335756481795889461506, 8277066899233628038335756481795889461507)
def xhHi26Iv40 : Iv40 := ⟨6352347478556843717921807710821087296862, 6352347478556843717921807910821087296862⟩
def xhHi26SWLo : Nat × Nat := (7723191148202439119877100460603790095158, 7723191148202439119877100460603790095159)
def xhHi26SWHi : Nat × Nat := (7723191148202439119877100296103200723228, 7723191148202439119877100296103200723230)

-- (2) 统一极限预算 ±5×10⁻²⁰
def xgLo5e20Iv40 : Iv40 := ⟨5611609710734613622588097393228922801296, 5611609710734613623588097393228922801296⟩
def xgLo5e20SWLo : Nat × Nat := (8277066899233628039399182065266056257039, 8277066899233628039399182065266056257041)
def xgLo5e20SWHi : Nat × Nat := (8277066899233628038721211260021726114127, 8277066899233628038721211260021726114129)
def xhLo5e20Iv40 : Iv40 := ⟨6352347478556843716914603608879402800584, 6352347478556843717914603608879402800584⟩
def xhLo5e20SWLo : Nat × Nat := (7723191148202439120705528802539949485494, 7723191148202439120705528802539949485496)
def xhLo5e20SWHi : Nat × Nat := (7723191148202439119883025855680302895220, 7723191148202439119883025855680302895222)
def xgHi5e20Iv40 : Iv40 := ⟨5611609710734613623656639146719095936744, 5611609710734613624656639146719095936744⟩
def xgHi5e20SWLo : Nat × Nat := (8277066899233628038674741952215135057467, 8277066899233628038674741952215135057468)
def xgHi5e20SWHi : Nat × Nat := (8277066899233628037996771146970804914366, 8277066899233628037996771146970804914368)
def xhHi5e20Iv40 : Iv40 := ⟨6352347478556843717421807810821087296862, 6352347478556843718421807810821087296862⟩
def xhHi5e20SWLo : Nat × Nat := (7723191148202439120288351851783318704358, 7723191148202439120288351851783318704359)
def xhHi5e20SWHi : Nat × Nat := (7723191148202439119465848904923672113974, 7723191148202439119465848904923672113976)

-- (3) 非对称安全预算 ±2×10⁻²⁰ / ±2×10⁻¹⁹
def xgLoAsymIv40 : Iv40 := ⟨5611609710734613622888097393228922801296, 5611609710734613623288097393228922801296⟩
def xgLoAsymSWLo : Nat × Nat := (8277066899233628039195790823692757214184, 8277066899233628039195790823692757214185)
def xgLoAsymSWHi : Nat × Nat := (8277066899233628038924602501595025157019, 8277066899233628038924602501595025157021)
def xhLoAsymIv40 : Iv40 := ⟨6352347478556843715414603608879402800584, 6352347478556843719414603608879402800584⟩
def xhLoAsymSWLo : Nat × Nat := (7723191148202439121939283222829419370498, 7723191148202439121939283222829419370500)
def xhLoAsymSWHi : Nat × Nat := (7723191148202439118649271435390833009402, 7723191148202439118649271435390833009403)
def xgHiAsymIv40 : Iv40 := ⟨5611609710734613623956639146719095936744, 5611609710734613624356639146719095936744⟩
def xgHiAsymSWLo : Nat × Nat := (8277066899233628038471350710641836014555, 8277066899233628038471350710641836014556)
def xgHiAsymSWHi : Nat × Nat := (8277066899233628038200162388544103957315, 8277066899233628038200162388544103957317)
def xhHiAsymIv40 : Iv40 := ⟨6352347478556843715921807810821087296862, 6352347478556843719921807810821087296862⟩
def xhHiAsymSWLo : Nat × Nat := (7723191148202439121522106272072788589527, 7723191148202439121522106272072788589529)
def xhHiAsymSWHi : Nat × Nat := (7723191148202439118232094484634202227991, 7723191148202439118232094484634202227993)

theorem checkLeft26_true : checkLeftMono xgLo26Iv40 xhLo26Iv40 xgLo26SWLo xgLo26SWHi xhLo26SWLo xhLo26SWHi = true := by decide
theorem checkRight26_true : checkRightMono xgHi26Iv40 xhHi26Iv40 xgHi26SWLo xgHi26SWHi xhHi26SWLo xhHi26SWHi = true := by decide
theorem checkLeft5e20_true : checkLeftMono xgLo5e20Iv40 xhLo5e20Iv40 xgLo5e20SWLo xgLo5e20SWHi xhLo5e20SWLo xhLo5e20SWHi = true := by decide
theorem checkRight5e20_true : checkRightMono xgHi5e20Iv40 xhHi5e20Iv40 xgHi5e20SWLo xgHi5e20SWHi xhHi5e20SWLo xhHi5e20SWHi = true := by decide
theorem checkLeftAsym_true : checkLeftMono xgLoAsymIv40 xhLoAsymIv40 xgLoAsymSWLo xgLoAsymSWHi xhLoAsymSWLo xhLoAsymSWHi = true := by decide
theorem checkRightAsym_true : checkRightMono xgHiAsymIv40 xhHiAsymIv40 xgHiAsymSWLo xgHiAsymSWHi xhHiAsymSWLo xhHiAsymSWHi = true := by decide

/-- J 组直接调用接口（目标精度 `±10⁻²⁶`）。 -/
theorem left_sign_of_j26 {X : ℝ}
    (hbd : ∀ x, Central ULoR X x → xgLo26Iv40.mem (x GGR) ∧ xhLo26Iv40.mem (x (hOf GGR BBR))) :
    left_sign X :=
  left_sign_of_mono_check checkLeft26_true hbd

theorem right_sign_of_j26 {X : ℝ}
    (hbd : ∀ x, Central UHiR X x → xgHi26Iv40.mem (x GGR) ∧ xhHi26Iv40.mem (x (hOf GGR BBR))) :
    right_sign X :=
  right_sign_of_mono_check checkRight26_true hbd

/-- 统一极限预算接口（`±5×10⁻²⁰`）。 -/
theorem left_sign_of_budget5e20 {X : ℝ}
    (hbd : ∀ x, Central ULoR X x → xgLo5e20Iv40.mem (x GGR) ∧ xhLo5e20Iv40.mem (x (hOf GGR BBR))) :
    left_sign X :=
  left_sign_of_mono_check checkLeft5e20_true hbd

theorem right_sign_of_budget5e20 {X : ℝ}
    (hbd : ∀ x, Central UHiR X x → xgHi5e20Iv40.mem (x GGR) ∧ xhHi5e20Iv40.mem (x (hOf GGR BBR))) :
    right_sign X :=
  right_sign_of_mono_check checkRight5e20_true hbd

/-- 非对称安全预算接口（`±2×10⁻²⁰ / ±2×10⁻¹⁹`）。 -/
theorem left_sign_of_budgetAsym {X : ℝ}
    (hbd : ∀ x, Central ULoR X x → xgLoAsymIv40.mem (x GGR) ∧ xhLoAsymIv40.mem (x (hOf GGR BBR))) :
    left_sign X :=
  left_sign_of_mono_check checkLeftAsym_true hbd

theorem right_sign_of_budgetAsym {X : ℝ}
    (hbd : ∀ x, Central UHiR X x → xgHiAsymIv40.mem (x GGR) ∧ xhHiAsymIv40.mem (x (hOf GGR BBR))) :
    right_sign X :=
  right_sign_of_mono_check checkRightAsym_true hbd

#print axioms dottieCheck40_true
#print axioms alphaCheck40_true
#print axioms trigExportCheck40_true
#print axioms x0LoCheck40_true
#print axioms x0HiCheck40_true
#print axioms dottie_X_tight40
#print axioms switchA_BBR_tight40
#print axioms hOf_GGR_BBR_tight40
#print axioms trig_and_slope_tight40
#print axioms dottie_trig_tight40
#print axioms central_x0_ULo_tight40
#print axioms central_x0_UHi_tight40
#print axioms x0_endpoints_disjoint40
#print axioms tight40_subset_anchored19
#print axioms left_sign_of_mono_check
#print axioms right_sign_of_mono_check
#print axioms left_sign_of_j26
#print axioms right_sign_of_j26
#print axioms left_sign_of_budget5e20
#print axioms right_sign_of_budget5e20
#print axioms left_sign_of_budgetAsym
#print axioms right_sign_of_budgetAsym

end DT.Lean20I
