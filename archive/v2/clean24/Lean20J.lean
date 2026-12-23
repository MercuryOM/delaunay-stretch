import Anchored19

/-!
# Lean20J: 通用归一化高阶 Taylor Model ODE 验证器与 `10⁻²⁶` 级端点紧包围

独立命名空间：`DT.Lean20J`

本模块针对 `Selection19` 中 `left_sign` / `right_sign` 所需的精确 ODE 端点包围，
复用 `Anchored19` 的 `ode_lower_strict_Icc`、`ode_upper_strict_Icc` 及
`StripODE` 的 `DT.odeDen`、`DT.odeNum`、`DT.odeR`，提供：

1. **通用正整数尺度 `S : ℤ` (`0 < S`) 的精确整数区间引擎 (`Iv`)**：
   - `fdivBy`/`cdivBy` 严格向下/向上舍入，支持 `add`/`sub`/`neg`/`mul`/`sq`/`divPosNat`。
   - 对任意 `n : ℕ` 的交错 Maclaurin 三角上下界 `trig_maclaurin_bounds`。
   - 高精度区间三角函数 `cosMacN`/`sinMacPosN`/`sinMacNegN`（默认 `nLo = 17, nHi = 18`，
     即 34/35 次 Maclaurin，在 `[-1, 1]` 上余项 `< 2 × 10⁻⁴⁰`）。
2. **归一化域 `v ∈ [-1, 1]` 的高阶 Taylor Model 引擎 (`TM`)**：
   - 彻底消除 `wPowCeil` 在 `w^k < 1/S` 时向上取整为 `1` 造成的灾难性放大！
   - 缩放多项式 `p̃(v) = p(m + w·v)` 全部在 `[-1, 1]` 上运算，系数保持温和量级，
     无须 `wPowCeil` 列表，`TM.mul` 的截断尾项直接为 `∑_{k>deg} |conv_k|`。
   - 完整实数可靠性证明：`denotes_add`/`sub`/`const`/`constIv`/`deriv`/`mul`、
     `lowerBound_le`/`le_upperBound`、`denotes_trigScaledTM`/`denotes_cosSinShift`。
3. **通用分段 ODE 验证器（支持任意变步长/任意 `U` 盒/任意阶数 `deg`）**：
   - `checkSegBool` 验证分母严格为负且 `p̃Lo'·den - w·num > 0`、`p̃Hi'·den - w·num < 0`。
   - `seg_bracket_sound`：对任意满足 `HasDerivAt x (DT.odeR U g (x g)) g` 的真实解，
     在 `[a, b] ⊆ [m - w, m + w]` 上证明 `pLo ≤ x ≤ pHi`（同时给出 `odeDen < 0`）。
   - `chain_bracket_sound`：对任意有限段列表（变步长或等距）自动链接整条轨迹。
   - `eval_bracket_on_iv_sound`：将超窄目标角区间 `[zLo, zHi]` 转为 `x(z)` 的严格有理上下界。
4. **真实证书内核验证**（零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理）：
   - `ULo = 159349860184618149760/10²⁰` 与 `UHi = 159349860184618149764/10²⁰`，
     `S = 10³⁸`、`deg = 24`、`12` 段覆盖 `[-X, G]`。
   - 由窄初值盒直接导出 `x(H)` 宽 `~3.5×10⁻²⁸`、`x(G)` 宽 `~1.4×10⁻²⁷`（远严于目标 `10⁻²⁶`）。
-/

open Set Real Filter Topology

namespace DT
namespace Lean20J

/-! ## 1. 通用尺度 `S : ℤ` (`0 < S`) 精确整数区间引擎 (`Iv`) -/

/-- 向下整除（当 `b > 0` 时与 `Int.ediv` 一致）。 -/
def fdivBy (a b : ℤ) : ℤ := a / b
/-- 向上整除（当 `b > 0` 时）。 -/
def cdivBy (a b : ℤ) : ℤ := -((-a) / b)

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

/-- 闭整数区间 `[lo / S, hi / S]`（尺度 `S : ℤ` 作为外部参数）。 -/
structure Iv where
  lo : ℤ
  hi : ℤ
deriving Repr, DecidableEq

namespace Iv

def mem (S : ℤ) (I : Iv) (x : ℝ) : Prop :=
  (I.lo : ℝ) / (S : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ) / (S : ℝ)

def ofIntScaled (c : ℤ) : Iv := ⟨c, c⟩
def add (I J : Iv) : Iv := ⟨I.lo + J.lo, I.hi + J.hi⟩
def sub (I J : Iv) : Iv := ⟨I.lo - J.hi, I.hi - J.lo⟩
def neg (I : Iv) : Iv := ⟨-I.hi, -I.lo⟩

def mul (S : ℤ) (I J : Iv) : Iv :=
  let p1 := I.lo * J.lo
  let p2 := I.lo * J.hi
  let p3 := I.hi * J.lo
  let p4 := I.hi * J.hi
  ⟨fdivBy (min (min p1 p2) (min p3 p4)) S, cdivBy (max (max p1 p2) (max p3 p4)) S⟩

def sq (S : ℤ) (I : Iv) : Iv :=
  if 0 ≤ I.lo then ⟨fdivBy (I.lo * I.lo) S, cdivBy (I.hi * I.hi) S⟩
  else if I.hi ≤ 0 then ⟨fdivBy (I.hi * I.hi) S, cdivBy (I.lo * I.lo) S⟩
  else ⟨0, cdivBy (max (I.lo * I.lo) (I.hi * I.hi)) S⟩

def divPosNat (I : Iv) (n : ℕ) : Iv :=
  ⟨fdivBy I.lo (n : ℤ), cdivBy I.hi (n : ℤ)⟩

theorem mem_ofIntScaled (S c : ℤ) : (ofIntScaled c).mem S ((c : ℝ) / (S : ℝ)) :=
  ⟨le_rfl, le_rfl⟩

theorem mem_mono {S : ℤ} (hS : 0 < S) {I J : Iv} {x : ℝ}
    (hx : I.mem S x) (hlo : J.lo ≤ I.lo) (hhi : I.hi ≤ J.hi) : J.mem S x := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hlo) hSR.le).trans hx.1,
         hx.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hhi) hSR.le)⟩

theorem mem_add {S : ℤ} {I J : Iv} {x y : ℝ} (hx : I.mem S x) (hy : J.mem S y) :
    (add I J).mem S (x + y) := by
  refine ⟨?_, ?_⟩ <;> simp only [add, Int.cast_add, add_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem mem_sub {S : ℤ} {I J : Iv} {x y : ℝ} (hx : I.mem S x) (hy : J.mem S y) :
    (sub I J).mem S (x - y) := by
  refine ⟨?_, ?_⟩ <;> simp only [sub, Int.cast_sub, sub_div] <;> linarith [hx.1, hx.2, hy.1, hy.2]

theorem mem_neg {S : ℤ} {I : Iv} {x : ℝ} (hx : I.mem S x) :
    (neg I).mem S (-x) := by
  refine ⟨?_, ?_⟩ <;> simp only [neg, Int.cast_neg, neg_div] <;> linarith [hx.1, hx.2]

theorem mem_mul {S : ℤ} (hS : 0 < S) {I J : Iv} {x y : ℝ}
    (hx : I.mem S x) (hy : J.mem S y) : (mul S I J).mem S (x * y) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hSne : (S : ℝ) ≠ 0 := hSR.ne'
  set a := (I.lo : ℝ); set b := (I.hi : ℝ)
  set c := (J.lo : ℝ); set d := (J.hi : ℝ)
  set X := x * (S : ℝ); set Y := y * (S : ℝ)
  have hX1 : a ≤ X := by
    have := mul_le_mul_of_nonneg_right hx.1 hSR.le; rwa [div_mul_cancel₀ _ hSne] at this
  have hX2 : X ≤ b := by
    have := mul_le_mul_of_nonneg_right hx.2 hSR.le; rwa [div_mul_cancel₀ _ hSne] at this
  have hY1 : c ≤ Y := by
    have := mul_le_mul_of_nonneg_right hy.1 hSR.le; rwa [div_mul_cancel₀ _ hSne] at this
  have hY2 : Y ≤ d := by
    have := mul_le_mul_of_nonneg_right hy.2 hSR.le; rwa [div_mul_cancel₀ _ hSne] at this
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
  have hXY : X * Y = x * y * ((S : ℝ) * (S : ℝ)) := by dsimp [X, Y]; ring
  constructor
  · change ((fdivBy (min (min (I.lo * J.lo) (I.lo * J.hi)) (min (I.hi * J.lo) (I.hi * J.hi))) S : ℤ) : ℝ) / (S : ℝ) ≤ x * y
    refine (div_le_div_of_nonneg_right (fdivBy_le hS) hSR.le).trans ?_
    rw [div_div, div_le_iff₀ (mul_pos hSR hSR), ← hXY]
    push_cast; exact hloR
  · change x * y ≤ ((cdivBy (max (max (I.lo * J.lo) (I.lo * J.hi)) (max (I.hi * J.lo) (I.hi * J.hi))) S : ℤ) : ℝ) / (S : ℝ)
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdivBy hS) hSR.le)
    rw [div_div, le_div_iff₀ (mul_pos hSR hSR), ← hXY]
    push_cast; exact hhiR

theorem mem_sq {S : ℤ} (hS : 0 < S) {I : Iv} {x : ℝ} (hx : I.mem S x) :
    (sq S I).mem S (x ^ 2) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hSne : (S : ℝ) ≠ 0 := hSR.ne'
  have hlo : (I.lo : ℝ) ≤ x * (S : ℝ) := by
    have := mul_le_mul_of_nonneg_right hx.1 hSR.le; rwa [div_mul_cancel₀ _ hSne] at this
  have hhi : x * (S : ℝ) ≤ (I.hi : ℝ) := by
    have := mul_le_mul_of_nonneg_right hx.2 hSR.le; rwa [div_mul_cancel₀ _ hSne] at this
  have hsq : x ^ 2 * ((S : ℝ) * (S : ℝ)) = (x * (S : ℝ)) ^ 2 := by ring
  unfold sq
  split_ifs with h1 h2
  · have h1r : (0 : ℝ) ≤ (I.lo : ℝ) := by exact_mod_cast h1
    constructor
    · refine (div_le_div_of_nonneg_right (fdivBy_le hS) hSR.le).trans ?_
      rw [div_div, div_le_iff₀ (mul_pos hSR hSR), hsq, Int.cast_mul]; nlinarith
    · refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdivBy hS) hSR.le)
      rw [div_div, le_div_iff₀ (mul_pos hSR hSR), hsq, Int.cast_mul]; nlinarith
  · have h2r : (I.hi : ℝ) ≤ 0 := by exact_mod_cast h2
    constructor
    · refine (div_le_div_of_nonneg_right (fdivBy_le hS) hSR.le).trans ?_
      rw [div_div, div_le_iff₀ (mul_pos hSR hSR), hsq, Int.cast_mul]; nlinarith
    · refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdivBy hS) hSR.le)
      rw [div_div, le_div_iff₀ (mul_pos hSR hSR), hsq, Int.cast_mul]; nlinarith
  · constructor
    · simp only [Int.cast_zero, zero_div]; exact sq_nonneg x
    · refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdivBy hS) hSR.le)
      rw [div_div, le_div_iff₀ (mul_pos hSR hSR), hsq]; push_cast
      by_cases hx0 : 0 ≤ x * (S : ℝ)
      · exact (by nlinarith : (x * (S : ℝ)) ^ 2 ≤ (I.hi : ℝ) * (I.hi : ℝ)).trans (le_max_right _ _)
      · exact (by nlinarith : (x * (S : ℝ)) ^ 2 ≤ (I.lo : ℝ) * (I.lo : ℝ)).trans (le_max_left _ _)

theorem mem_divPosNat {S : ℤ} (hS : 0 < S) {I : Iv} {x : ℝ} {n : ℕ} (hn : 0 < n)
    (hx : I.mem S x) : (divPosNat I n).mem S (x / (n : ℝ)) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hnZ : (0 : ℤ) < (n : ℤ) := by exact_mod_cast hn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  constructor
  · change ((fdivBy I.lo (n : ℤ) : ℤ) : ℝ) / (S : ℝ) ≤ x / (n : ℝ)
    refine (div_le_div_of_nonneg_right (fdivBy_le hnZ) hSR.le).trans ?_
    rw [Int.cast_natCast, div_right_comm]
    exact div_le_div_of_nonneg_right hx.1 hnR.le
  · change x / (n : ℝ) ≤ ((cdivBy I.hi (n : ℤ) : ℤ) : ℝ) / (S : ℝ)
    refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdivBy hnZ) hSR.le)
    rw [Int.cast_natCast, div_right_comm]
    exact div_le_div_of_nonneg_right hx.2 hnR.le

/-! ### 1.1 通用阶数交错 Maclaurin 三角上下界 -/

private theorem nonneg_of_hd_nonneg {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hp : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) : ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hd y).deriv]; exact hp y (interior_subset hy))
  linarith [hmono (by simp : (0 : ℝ) ∈ Ici 0) hx hx]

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
    rw [hcos_eq, hfac]; field_simp [hne]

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
          (by rw [Real.cos_zero, cosPS_zero]; norm_num)
          (fun t => by convert (Real.hasDerivAt_cos t).sub (hasDerivAt_cosPS_succ n t) using 1; ring)
          (fun t ht => by have hs := ih.2 t ht; rw [ite_eq_left hn] at hs; linarith) x hx
        linarith
      · have hmod : (n + 1) % 2 = 0 := by omega
        rw [ite_eq_left hmod]
        have h := nonneg_of_hd_nonneg
          (f := fun t => cosPS (n + 1) t - Real.cos t)
          (f' := fun t => Real.sin t - sinPS n t)
          (by rw [Real.cos_zero, cosPS_zero]; norm_num)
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
          (by rw [Real.sin_zero, sinPS_zero]; norm_num)
          (fun t => (Real.hasDerivAt_sin t).sub (hasDerivAt_sinPS_succ n t))
          (fun t ht => by have hc := hcos t ht; rw [ite_eq_right hmod] at hc; linarith) x hx
        linarith
      · have hmod : (n + 1) % 2 = 0 := by omega
        rw [ite_eq_left hmod]
        have h := nonneg_of_hd_nonneg
          (f := fun t => sinPS (n + 1) t - Real.sin t)
          (f' := fun t => cosPS (n + 1) t - Real.cos t)
          (by rw [Real.sin_zero, sinPS_zero]; norm_num)
          (fun t => (hasDerivAt_sinPS_succ n t).sub (Real.hasDerivAt_sin t))
          (fun t ht => by have hc := hcos t ht; rw [ite_eq_left hmod] at hc; linarith) x hx
        linarith
    exact ⟨hcos, hsin⟩

theorem cosPS_neg (n : ℕ) (x : ℝ) : cosPS n (-x) = cosPS n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold cosPS; rw [ih]
    have : (-x) ^ (2 * (n + 1)) = x ^ (2 * (n + 1)) := by rw [pow_mul, pow_mul]; norm_num
    rw [this]

theorem sinPS_neg (n : ℕ) (x : ℝ) : sinPS n (-x) = -sinPS n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold sinPS; rw [ih]
    have : (-x) ^ (2 * (n + 1) + 1) = -(x ^ (2 * (n + 1) + 1)) := by
      have hev : (-x) ^ (2 * (n + 1)) = x ^ (2 * (n + 1)) := by rw [pow_mul, pow_mul]; norm_num
      rw [pow_succ, hev, pow_succ]; ring
    rw [this]; ring

/-- 通用余弦交错截断误差界：对任意 `m : ℕ` 和 `x : ℝ`，`|cos x - cosPS m x| ≤ |x|^{2m+2}/(2m+2)!`。 -/
theorem abs_cos_sub_cosPS_le (m : ℕ) (x : ℝ) :
    |Real.cos x - cosPS m x| ≤ |x| ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ) := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y →
      |Real.cos y - cosPS m y| ≤ y ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ) := by
    intro y hy
    have h0 := (trig_maclaurin_bounds m).1 y hy
    have h1 := (trig_maclaurin_bounds (m + 1)).1 y hy
    have hfac : 0 < ((2 * (m + 1)).factorial : ℝ) := by positivity
    have hpow : 0 ≤ y ^ (2 * (m + 1)) := pow_nonneg hy _
    rw [abs_le]
    by_cases hm : m % 2 = 0
    · have hm1 : ¬ ((m + 1) % 2 = 0) := by omega
      rw [ite_eq_left hm] at h0; rw [ite_eq_right hm1] at h1
      have hterm : (-1 : ℝ) ^ (m + 1) = -1 := by
        rw [pow_succ, show m = 2 * (m / 2) by omega, pow_mul]; norm_num
      have hc : cosPS (m + 1) y = cosPS m y - y ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ) := by
        show cosPS m y + (-1 : ℝ) ^ (m + 1) * y ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ) = _
        rw [hterm]; ring
      constructor <;> linarith
    · have hm1 : (m + 1) % 2 = 0 := by omega
      rw [ite_eq_right hm] at h0; rw [ite_eq_left hm1] at h1
      have hterm : (-1 : ℝ) ^ (m + 1) = 1 := by
        have : (m + 1) % 2 = 0 := hm1
        rw [show m + 1 = 2 * ((m + 1) / 2) by omega, pow_mul]; norm_num
      have hc : cosPS (m + 1) y = cosPS m y + y ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ) := by
        show cosPS m y + (-1 : ℝ) ^ (m + 1) * y ^ (2 * (m + 1)) / ((2 * (m + 1)).factorial : ℝ) = _
        rw [hterm]; ring
      constructor <;> linarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact hnonneg x hx
  · rw [abs_of_nonpos hx]
    have h := hnonneg (-x) (by linarith)
    simpa [Real.cos_neg, cosPS_neg] using h

/-- 通用正弦交错截断误差界：对任意 `m : ℕ` 和 `x : ℝ`，`|sin x - sinPS m x| ≤ |x|^{2m+3}/(2m+3)!`。 -/
theorem abs_sin_sub_sinPS_le (m : ℕ) (x : ℝ) :
    |Real.sin x - sinPS m x| ≤ |x| ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ) := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y →
      |Real.sin y - sinPS m y| ≤ y ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ) := by
    intro y hy
    have h0 := (trig_maclaurin_bounds m).2 y hy
    have h1 := (trig_maclaurin_bounds (m + 1)).2 y hy
    have hfac : 0 < ((2 * (m + 1) + 1).factorial : ℝ) := by positivity
    have hpow : 0 ≤ y ^ (2 * (m + 1) + 1) := pow_nonneg hy _
    rw [abs_le]
    by_cases hm : m % 2 = 0
    · have hm1 : ¬ ((m + 1) % 2 = 0) := by omega
      rw [ite_eq_left hm] at h0; rw [ite_eq_right hm1] at h1
      have hterm : (-1 : ℝ) ^ (m + 1) = -1 := by
        rw [pow_succ, show m = 2 * (m / 2) by omega, pow_mul]; norm_num
      have hs : sinPS (m + 1) y = sinPS m y - y ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ) := by
        show sinPS m y + (-1 : ℝ) ^ (m + 1) * y ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ) = _
        rw [hterm]; ring
      constructor <;> linarith
    · have hm1 : (m + 1) % 2 = 0 := by omega
      rw [ite_eq_right hm] at h0; rw [ite_eq_left hm1] at h1
      have hterm : (-1 : ℝ) ^ (m + 1) = 1 := by
        rw [show m + 1 = 2 * ((m + 1) / 2) by omega, pow_mul]; norm_num
      have hs : sinPS (m + 1) y = sinPS m y + y ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ) := by
        show sinPS m y + (-1 : ℝ) ^ (m + 1) * y ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial : ℝ) = _
        rw [hterm]; ring
      constructor <;> linarith
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]; exact hnonneg x hx
  · rw [abs_of_nonpos hx]
    have h := hnonneg (-x) (by linarith)
    have hrew : Real.sin (-x) - sinPS m (-x) = -(Real.sin x - sinPS m x) := by
      rw [Real.sin_neg, sinPS_neg]; ring
    rw [hrew, abs_neg] at h
    exact h

/-- `cosMacN` 的单步累加。 -/
private def cosMacStep (S : ℤ) (nLo nHi : ℕ) (sqI : Iv) (st : Iv × Iv × Iv) (k : ℕ) : Iv × Iv × Iv :=
  let (p, lo, hi) := st
  let p' := mul S p sqI
  let t := divPosNat p' (2 * k).factorial
  let t' := if k % 2 = 1 then neg t else t
  (p', if k ≤ nLo then add lo t' else lo, if k ≤ nHi then add hi t' else hi)

private def sinMacStep (S : ℤ) (nLo nHi : ℕ) (sqI : Iv) (st : Iv × Iv × Iv) (k : ℕ) : Iv × Iv × Iv :=
  let (p, lo, hi) := st
  let p' := mul S p sqI
  let t := divPosNat p' (2 * k + 1).factorial
  let t' := if k % 2 = 1 then neg t else t
  (p', if k ≤ nLo then add lo t' else lo, if k ≤ nHi then add hi t' else hi)

/-- 区间版 `cos`：`nLo = 17`（奇数下界，34 次）、`nHi = 18`（偶数上界，36 次），精度 `< 2×10⁻⁴⁰`。 -/
def cosMacN (S : ℤ) (nLo nHi : ℕ) (I : Iv) : Iv :=
  let (_, lo, hi) := (List.range' 1 nHi).foldl (cosMacStep S nLo nHi (sq S I))
    (ofIntScaled S, ofIntScaled S, ofIntScaled S)
  ⟨lo.lo, hi.hi⟩

def sinMacPosN (S : ℤ) (nLo nHi : ℕ) (I : Iv) : Iv :=
  let (_, lo, hi) := (List.range' 1 nHi).foldl (sinMacStep S nLo nHi (sq S I)) (I, I, I)
  ⟨lo.lo, hi.hi⟩

def sinMacNegN (S : ℤ) (nLo nHi : ℕ) (I : Iv) : Iv :=
  neg (sinMacPosN S nLo nHi (neg I))

private theorem cosMacStep_mem {S : ℤ} (hS : 0 < S) (nLo nHi : ℕ) {sqI : Iv} {x : ℝ}
    (hx2 : sqI.mem S (x ^ 2)) (start len : ℕ) (hstart : 1 ≤ start)
    (st : Iv × Iv × Iv)
    (hp : st.1.mem S (x ^ (2 * (start - 1))))
    (hlo : st.2.1.mem S (cosPS (min (start - 1) nLo) x))
    (hhi : st.2.2.mem S (cosPS (min (start - 1) nHi) x)) :
    let st' := (List.range' start len).foldl (cosMacStep S nLo nHi sqI) st
    st'.1.mem S (x ^ (2 * (start + len - 1))) ∧
    st'.2.1.mem S (cosPS (min (start + len - 1) nLo) x) ∧
    st'.2.2.mem S (cosPS (min (start + len - 1) nHi) x) := by
  induction len generalizing start st with
  | zero => simpa using ⟨hp, hlo, hhi⟩
  | succ len ih =>
    simp only [List.range', List.foldl_cons]
    have hpow : x ^ (2 * (start - 1)) * x ^ 2 = x ^ (2 * start) := by
      rw [← pow_add]; congr 1; omega
    have hp' : (mul S st.1 sqI).mem S (x ^ (2 * start)) := by
      rw [← hpow]; exact mem_mul hS hp hx2
    have ht_mem : (divPosNat (mul S st.1 sqI) (2 * start).factorial).mem S
        (x ^ (2 * start) / ((2 * start).factorial : ℝ)) :=
      mem_divPosNat hS (Nat.factorial_pos _) hp'
    have ht'_mem : (if start % 2 = 1 then neg (divPosNat (mul S st.1 sqI) (2 * start).factorial)
        else divPosNat (mul S st.1 sqI) (2 * start).factorial).mem S
        ((-1 : ℝ) ^ start * x ^ (2 * start) / ((2 * start).factorial : ℝ)) := by
      by_cases hodd : start % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hs : (-1 : ℝ) ^ start = -1 := by
          rw [show start = 2 * (start / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
        rw [hs]; convert mem_neg ht_mem using 1; ring
      · simp only [hodd, ↓reduceIte]
        have hs : (-1 : ℝ) ^ start = 1 := by
          rw [show start = 2 * (start / 2) by omega, pow_mul]; norm_num
        rw [hs]; convert ht_mem using 1; ring
    set t := divPosNat (mul S st.1 sqI) (2 * start).factorial
    set t' := if start % 2 = 1 then neg t else t
    have hlo' : (if start ≤ nLo then add st.2.1 t' else st.2.1).mem S (cosPS (min start nLo) x) := by
      by_cases hle : start ≤ nLo
      · simp only [hle, ↓reduceIte]
        have hmin1 : min (start - 1) nLo = start - 1 := by omega
        have hmin2 : min start nLo = start := by omega
        rw [hmin1] at hlo; rw [hmin2]
        have hsucc : start = (start - 1) + 1 := by omega
        conv_rhs => rw [hsucc, cosPS, ← hsucc]
        exact mem_add hlo ht'_mem
      · simp only [hle, ↓reduceIte]
        have : min (start - 1) nLo = min start nLo := by omega
        rwa [← this]
    set t := divPosNat (mul S st.1 sqI) (2 * start).factorial
    set t' := if start % 2 = 1 then neg t else t
    have hhi' : (if start ≤ nHi then add st.2.2 t' else st.2.2).mem S (cosPS (min start nHi) x) := by
      by_cases hle : start ≤ nHi
      · simp only [hle, ↓reduceIte]
        have hmin1 : min (start - 1) nHi = start - 1 := by omega
        have hmin2 : min start nHi = start := by omega
        rw [hmin1] at hhi; rw [hmin2]
        have hsucc : start = (start - 1) + 1 := by omega
        conv_rhs => rw [hsucc, cosPS, ← hsucc]
        exact mem_add hhi ht'_mem
      · simp only [hle, ↓reduceIte]
        have : min (start - 1) nHi = min start nHi := by omega
        rwa [← this]
    have hres := ih (start + 1) (by omega)
      (cosMacStep S nLo nHi sqI st start)
      (by simpa [cosMacStep] using hp')
      (by simpa [cosMacStep] using hlo')
      (by simpa [cosMacStep] using hhi')
    simpa [show start + 1 + len - 1 = start + (len + 1) - 1 by omega] using hres

private theorem sinMacStep_mem {S : ℤ} (hS : 0 < S) (nLo nHi : ℕ) {sqI : Iv} {x : ℝ}
    (hx2 : sqI.mem S (x ^ 2)) (start len : ℕ) (hstart : 1 ≤ start)
    (st : Iv × Iv × Iv)
    (hp : st.1.mem S (x ^ (2 * (start - 1) + 1)))
    (hlo : st.2.1.mem S (sinPS (min (start - 1) nLo) x))
    (hhi : st.2.2.mem S (sinPS (min (start - 1) nHi) x)) :
    let st' := (List.range' start len).foldl (sinMacStep S nLo nHi sqI) st
    st'.1.mem S (x ^ (2 * (start + len - 1) + 1)) ∧
    st'.2.1.mem S (sinPS (min (start + len - 1) nLo) x) ∧
    st'.2.2.mem S (sinPS (min (start + len - 1) nHi) x) := by
  induction len generalizing start st with
  | zero => simpa using ⟨hp, hlo, hhi⟩
  | succ len ih =>
    simp only [List.range', List.foldl_cons]
    have hpow : x ^ (2 * (start - 1) + 1) * x ^ 2 = x ^ (2 * start + 1) := by
      rw [← pow_add]; congr 1; omega
    have hp' : (mul S st.1 sqI).mem S (x ^ (2 * start + 1)) := by
      rw [← hpow]; exact mem_mul hS hp hx2
    have ht_mem : (divPosNat (mul S st.1 sqI) (2 * start + 1).factorial).mem S
        (x ^ (2 * start + 1) / ((2 * start + 1).factorial : ℝ)) :=
      mem_divPosNat hS (Nat.factorial_pos _) hp'
    have ht'_mem : (if start % 2 = 1 then neg (divPosNat (mul S st.1 sqI) (2 * start + 1).factorial)
        else divPosNat (mul S st.1 sqI) (2 * start + 1).factorial).mem S
        ((-1 : ℝ) ^ start * x ^ (2 * start + 1) / ((2 * start + 1).factorial : ℝ)) := by
      by_cases hodd : start % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hs : (-1 : ℝ) ^ start = -1 := by
          rw [show start = 2 * (start / 2) + 1 by omega, pow_succ, pow_mul]; norm_num
        rw [hs]; convert mem_neg ht_mem using 1; ring
      · simp only [hodd, ↓reduceIte]
        have hs : (-1 : ℝ) ^ start = 1 := by
          rw [show start = 2 * (start / 2) by omega, pow_mul]; norm_num
        rw [hs]; convert ht_mem using 1; ring
    set t := divPosNat (mul S st.1 sqI) (2 * start + 1).factorial
    set t' := if start % 2 = 1 then neg t else t
    have hlo' : (if start ≤ nLo then add st.2.1 t' else st.2.1).mem S (sinPS (min start nLo) x) := by
      by_cases hle : start ≤ nLo
      · simp only [hle, ↓reduceIte]
        have hmin1 : min (start - 1) nLo = start - 1 := by omega
        have hmin2 : min start nLo = start := by omega
        rw [hmin1] at hlo; rw [hmin2]
        have hsucc : start = (start - 1) + 1 := by omega
        conv_rhs => rw [hsucc, sinPS, ← hsucc]
        exact mem_add hlo ht'_mem
      · simp only [hle, ↓reduceIte]
        have : min (start - 1) nLo = min start nLo := by omega
        rwa [← this]
    set t := divPosNat (mul S st.1 sqI) (2 * start + 1).factorial
    set t' := if start % 2 = 1 then neg t else t
    have hhi' : (if start ≤ nHi then add st.2.2 t' else st.2.2).mem S (sinPS (min start nHi) x) := by
      by_cases hle : start ≤ nHi
      · simp only [hle, ↓reduceIte]
        have hmin1 : min (start - 1) nHi = start - 1 := by omega
        have hmin2 : min start nHi = start := by omega
        rw [hmin1] at hhi; rw [hmin2]
        have hsucc : start = (start - 1) + 1 := by omega
        conv_rhs => rw [hsucc, sinPS, ← hsucc]
        exact mem_add hhi ht'_mem
      · simp only [hle, ↓reduceIte]
        have : min (start - 1) nHi = min start nHi := by omega
        rwa [← this]
    have hres := ih (start + 1) (by omega)
      (sinMacStep S nLo nHi sqI st start)
      (by simpa [sinMacStep] using hp')
      (by simpa [sinMacStep] using hlo')
      (by simpa [sinMacStep] using hhi')
    simpa [show start + 1 + len - 1 = start + (len + 1) - 1 by omega] using hres

theorem mem_cosMacN {S : ℤ} (hS : 0 < S) {nLo nHi : ℕ}
    (hodd : nLo % 2 = 1) (heven : nHi % 2 = 0) (hle : nLo ≤ nHi)
    {I : Iv} {x : ℝ} (hx : I.mem S x) : (cosMacN S nLo nHi I).mem S (Real.cos x) := by
  have hSRne : (S : ℝ) ≠ 0 := (by exact_mod_cast hS : (0 : ℝ) < (S : ℝ)).ne'
  have h1 : (ofIntScaled S).mem S 1 := by
    have := mem_ofIntScaled S S; rwa [div_self hSRne] at this
  have hst := cosMacStep_mem hS nLo nHi (mem_sq hS hx) 1 nHi le_rfl
    (ofIntScaled S, ofIntScaled S, ofIntScaled S)
    (by simpa using h1) (by simpa [cosPS] using h1) (by simpa [cosPS] using h1)
  have hloM : min (1 + nHi - 1) nLo = nLo := by omega
  have hhiM : min (1 + nHi - 1) nHi = nHi := by omega
  have hlo := hst.2.1; rw [hloM] at hlo
  have hhi := hst.2.2; rw [hhiM] at hhi
  have hc_lo : cosPS nLo x ≤ Real.cos x := by
    rcases le_total 0 x with h | h
    · have := (trig_maclaurin_bounds nLo).1 x h; rw [ite_eq_right (by omega)] at this; exact this
    · have := (trig_maclaurin_bounds nLo).1 (-x) (by linarith)
      rw [ite_eq_right (by omega)] at this; simpa [Real.cos_neg, cosPS_neg] using this
  have hc_hi : Real.cos x ≤ cosPS nHi x := by
    rcases le_total 0 x with h | h
    · have := (trig_maclaurin_bounds nHi).1 x h; rw [ite_eq_left heven] at this; exact this
    · have := (trig_maclaurin_bounds nHi).1 (-x) (by linarith)
      rw [ite_eq_left heven] at this; simpa [Real.cos_neg, cosPS_neg] using this
  unfold cosMacN
  exact ⟨hlo.1.trans hc_lo, hc_hi.trans hhi.2⟩

theorem mem_sinMacPosN {S : ℤ} (hS : 0 < S) {nLo nHi : ℕ}
    (hodd : nLo % 2 = 1) (heven : nHi % 2 = 0) (hle : nLo ≤ nHi)
    {I : Iv} {x : ℝ} (hx_nn : 0 ≤ x) (hx : I.mem S x) :
    (sinMacPosN S nLo nHi I).mem S (Real.sin x) := by
  have hst := sinMacStep_mem hS nLo nHi (mem_sq hS hx) 1 nHi le_rfl (I, I, I)
    (by simpa using hx) (by simpa [sinPS] using hx) (by simpa [sinPS] using hx)
  have hloM : min (1 + nHi - 1) nLo = nLo := by omega
  have hhiM : min (1 + nHi - 1) nHi = nHi := by omega
  have hlo := hst.2.1; rw [hloM] at hlo
  have hhi := hst.2.2; rw [hhiM] at hhi
  have hs_lo : sinPS nLo x ≤ Real.sin x := by
    have := (trig_maclaurin_bounds nLo).2 x hx_nn; rw [ite_eq_right (by omega)] at this; exact this
  have hs_hi : Real.sin x ≤ sinPS nHi x := by
    have := (trig_maclaurin_bounds nHi).2 x hx_nn; rw [ite_eq_left heven] at this; exact this
  unfold sinMacPosN
  exact ⟨hlo.1.trans hs_lo, hs_hi.trans hhi.2⟩

theorem mem_sinMacNegN {S : ℤ} (hS : 0 < S) {nLo nHi : ℕ}
    (hodd : nLo % 2 = 1) (heven : nHi % 2 = 0) (hle : nLo ≤ nHi)
    {I : Iv} {x : ℝ} (hx_np : x ≤ 0) (hx : I.mem S x) :
    (sinMacNegN S nLo nHi I).mem S (Real.sin x) := by
  have h := mem_neg (mem_sinMacPosN hS hodd heven hle (by linarith : 0 ≤ -x) (mem_neg hx))
  simpa [sinMacNegN, Real.sin_neg] using h

end Iv

/-! ## 2. 归一化域 `v ∈ [-1, 1]` 的通用阶数 Taylor Model 引擎 (`TM`) -/

/-- 以尺度 `S` 缩放的多项式在 `v` 处取值：`∑ cs[i] / S * v^i`。 -/
noncomputable def evalZ (S : ℤ) : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, v => (c : ℝ) / (S : ℝ) + v * evalZ S cs v

/-- 多项式形式导数整数系数列表。 -/
def derivZAux : ℕ → List ℤ → List ℤ
  | _, [] => []
  | k, c :: cs => ((k : ℤ) * c) :: derivZAux (k + 1) cs

def derivZ : List ℤ → List ℤ
  | [] => []
  | _ :: cs => derivZAux 1 cs

theorem evalZ_append (S : ℤ) (a b : List ℤ) (v : ℝ) :
    evalZ S (a ++ b) v = evalZ S a v + v ^ a.length * evalZ S b v := by
  induction a with
  | nil => simp [evalZ]
  | cons c cs ih => simp only [List.cons_append, evalZ, List.length_cons, ih, pow_succ']; ring

theorem evalZ_eq_sum (S : ℤ) (cs : List ℤ) (v : ℝ) :
    evalZ S cs v = ∑ i : Fin cs.length, (cs[i] : ℝ) / (S : ℝ) * v ^ (i : ℕ) := by
  induction cs with
  | nil => simp [evalZ]
  | cons c cs ih =>
    simp only [evalZ, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one,
      Fin.val_succ, ih, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro i _; simp [List.getElem_cons_succ]; ring

theorem evalZ_getD_sum (S : ℤ) (cs : List ℤ) (n : ℕ) (hlen : cs.length ≤ n) (v : ℝ) :
    evalZ S cs v = ∑ i ∈ Finset.range n, (cs.getD i 0 : ℝ) / (S : ℝ) * v ^ i := by
  rw [evalZ_eq_sum]
  have h1 : ∑ i : Fin cs.length, (cs[i] : ℝ) / (S : ℝ) * v ^ (i : ℕ) =
      ∑ i ∈ Finset.range cs.length, (cs.getD i 0 : ℝ) / (S : ℝ) * v ^ i := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl; intro i _
    simp [List.getD_eq_getElem?_getD]
  rw [h1]
  apply Finset.sum_subset (Finset.range_mono hlen)
  intro i hi hni
  have hge : cs.length ≤ i := Nat.le_of_not_lt (by simpa using hni)
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

private theorem hasDerivAt_pow_mul_evalZ (S : ℤ) (cs : List ℤ) (k : ℕ) (hk : 1 ≤ k) (v : ℝ) :
    HasDerivAt (fun t => t ^ k * evalZ S cs t) (v ^ (k - 1) * evalZ S (derivZAux k cs) v) v := by
  induction cs generalizing k with
  | nil => simp [evalZ, derivZAux, hasDerivAt_const]
  | cons c cs ih =>
    cases k with
    | zero => omega
    | succ k =>
      have h1 : HasDerivAt (fun t : ℝ => t ^ (k + 1) * ((c : ℝ) / (S : ℝ)))
          (((k + 1 : ℕ) : ℝ) * v ^ k * ((c : ℝ) / (S : ℝ))) v :=
        (hasDerivAt_pow (k + 1) v).mul_const _
      have h2 := ih (k + 2) (by omega)
      have hd := h1.add h2
      convert hd using 1
      · ext t; show t ^ (k + 1) * ((c : ℝ) / (S : ℝ) + t * evalZ S cs t) =
          t ^ (k + 1) * ((c : ℝ) / (S : ℝ)) + t ^ (k + 2) * evalZ S cs t; ring
      · simp only [derivZAux, evalZ, Nat.add_sub_cancel]; push_cast; ring

theorem hasDerivAt_evalZ (S : ℤ) (cs : List ℤ) (v : ℝ) :
    HasDerivAt (evalZ S cs) (evalZ S (derivZ cs) v) v := by
  cases cs with
  | nil => simp [evalZ, derivZ, hasDerivAt_const]
  | cons c cs =>
    have h := (hasDerivAt_const v ((c : ℝ) / (S : ℝ))).add (hasDerivAt_pow_mul_evalZ S cs 1 le_rfl v)
    convert h using 1
    · ext t; simp [evalZ]
    · simp [derivZ]

/-- 区间 Horner 估值。 -/
def evalZIv (S : ℤ) : List ℤ → Iv → Iv
  | [], _ => ⟨0, 0⟩
  | c :: cs, v => Iv.add (Iv.ofIntScaled c) (Iv.mul S v (evalZIv S cs v))

theorem mem_evalZIv {S : ℤ} (hS : 0 < S) (cs : List ℤ) (vI : Iv) {v : ℝ}
    (hv : vI.mem S v) : (evalZIv S cs vI).mem S (evalZ S cs v) := by
  induction cs with
  | nil => simp [evalZIv, evalZ, Iv.mem]
  | cons c cs ih =>
    simp only [evalZIv, evalZ]
    exact Iv.mem_add (Iv.mem_ofIntScaled S c) (Iv.mem_mul hS hv ih)

/-- 归一化域 `[-1, 1]` 上的 Taylor Model：`f(v) ∈ [evalZ S cs v - rad/S, evalZ S cs v + rad/S]`。 -/
structure TM where
  cs : List ℤ
  rad : ℤ
deriving Repr, DecidableEq

namespace TM

def Denotes (S : ℤ) (t : TM) (f : ℝ → ℝ) : Prop :=
  ∀ v : ℝ, |v| ≤ 1 → |f v - evalZ S t.cs v| ≤ (t.rad : ℝ) / (S : ℝ)

def pad (deg : ℕ) (cs : List ℤ) : List ℤ :=
  cs ++ List.replicate (deg + 1 - cs.length) 0

theorem pad_length (deg : ℕ) {cs : List ℤ} (h : cs.length ≤ deg + 1) :
    (pad deg cs).length = deg + 1 := by
  simp only [pad, List.length_append, List.length_replicate]; omega

theorem evalZ_replicate_zero (S : ℤ) (n : ℕ) (v : ℝ) :
    evalZ S (List.replicate n 0) v = 0 := by
  induction n with
  | zero => simp [evalZ]
  | succ n ih => simp [List.replicate_succ, evalZ, ih]

theorem evalZ_pad (S : ℤ) (deg : ℕ) (cs : List ℤ) (v : ℝ) :
    evalZ S (pad deg cs) v = evalZ S cs v := by
  rw [pad, evalZ_append]
  have hz : ∀ n : ℕ, evalZ S (List.replicate n 0) v = 0 := by
    intro n; induction n with
    | zero => simp [evalZ]
    | succ n ih => simp [List.replicate_succ, evalZ, ih]
  rw [hz]; ring

def addList : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: addList as bs

def subList : List ℤ → List ℤ → List ℤ
  | [], bs => bs.map (fun x => -x)
  | as, [] => as
  | a :: as, b :: bs => (a - b) :: subList as bs

theorem evalZ_addList (S : ℤ) (a b : List ℤ) (v : ℝ) :
    evalZ S (addList a b) v = evalZ S a v + evalZ S b v := by
  induction a generalizing b with
  | nil => simp [addList, evalZ]
  | cons x xs ih =>
    cases b with
    | nil => simp [addList, evalZ]
    | cons y ys => simp only [addList, evalZ, ih, Int.cast_add, add_div]; ring

theorem evalZ_subList (S : ℤ) (a b : List ℤ) (v : ℝ) :
    evalZ S (subList a b) v = evalZ S a v - evalZ S b v := by
  induction a generalizing b with
  | nil =>
    simp only [subList, evalZ, zero_sub]
    induction b with
    | nil => simp [evalZ]
    | cons y ys ih => simp only [List.map_cons, evalZ, ih, Int.cast_neg, neg_div]; ring
  | cons x xs ih =>
    cases b with
    | nil => simp [subList, evalZ]
    | cons y ys => simp only [subList, evalZ, ih, Int.cast_sub, sub_div]; ring

def add (a b : TM) : TM := ⟨addList a.cs b.cs, a.rad + b.rad⟩
def sub (a b : TM) : TM := ⟨subList a.cs b.cs, a.rad + b.rad⟩
def const (c : ℤ) (r : ℤ := 0) : TM := ⟨[c], r⟩
def constIv (I : Iv) : TM :=
  let mid := fdivBy (I.lo + I.hi) 2
  ⟨[mid], max (mid - I.lo) (I.hi - mid)⟩
def deriv (cs : List ℤ) : TM := ⟨derivZ cs, 0⟩

theorem denotes_add {S : ℤ} {a b : TM} {f g : ℝ → ℝ}
    (ha : a.Denotes S f) (hb : b.Denotes S g) : (add a b).Denotes S (fun v => f v + g v) := by
  intro v hv
  simp only [add, evalZ_addList, Int.cast_add, add_div]
  have h1 := ha v hv; have h2 := hb v hv
  calc |f v + g v - (evalZ S a.cs v + evalZ S b.cs v)|
      = |(f v - evalZ S a.cs v) + (g v - evalZ S b.cs v)| := by ring_nf
    _ ≤ |f v - evalZ S a.cs v| + |g v - evalZ S b.cs v| := abs_add_le _ _
    _ ≤ (a.rad : ℝ) / (S : ℝ) + (b.rad : ℝ) / (S : ℝ) := add_le_add h1 h2

theorem denotes_sub {S : ℤ} {a b : TM} {f g : ℝ → ℝ}
    (ha : a.Denotes S f) (hb : b.Denotes S g) : (sub a b).Denotes S (fun v => f v - g v) := by
  intro v hv
  simp only [sub, evalZ_subList, Int.cast_add, add_div]
  have h1 := ha v hv; have h2 := hb v hv
  calc |f v - g v - (evalZ S a.cs v - evalZ S b.cs v)|
      = |(f v - evalZ S a.cs v) + (-(g v - evalZ S b.cs v))| := by ring_nf
    _ ≤ |f v - evalZ S a.cs v| + |-(g v - evalZ S b.cs v)| := abs_add_le _ _
    _ = |f v - evalZ S a.cs v| + |g v - evalZ S b.cs v| := by rw [abs_neg]
    _ ≤ (a.rad : ℝ) / (S : ℝ) + (b.rad : ℝ) / (S : ℝ) := add_le_add h1 h2

theorem denotes_const (S c : ℤ) : (const c).Denotes S (fun _ => (c : ℝ) / (S : ℝ)) := by
  intro v _; simp [const, evalZ]

theorem denotes_constIv {S : ℤ} (hS : 0 < S) {I : Iv} {x : ℝ} (hx : I.mem S x) :
    (constIv I).Denotes S (fun _ => x) := by
  intro v _
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  set mid := fdivBy (I.lo + I.hi) 2
  change |x - ((mid : ℝ) / (S : ℝ) + v * 0)| ≤ ((max (mid - I.lo) (I.hi - mid) : ℤ) : ℝ) / (S : ℝ)
  rw [mul_zero, add_zero, abs_le]
  have hmax1 : ((mid - I.lo : ℤ) : ℝ) ≤ ((max (mid - I.lo) (I.hi - mid) : ℤ) : ℝ) := by
    exact_mod_cast le_max_left (mid - I.lo) (I.hi - mid)
  have hmax2 : ((I.hi - mid : ℤ) : ℝ) ≤ ((max (mid - I.lo) (I.hi - mid) : ℤ) : ℝ) := by
    exact_mod_cast le_max_right (mid - I.lo) (I.hi - mid)
  push_cast at hmax1 hmax2
  constructor
  · have h : (mid : ℝ) / (S : ℝ) - (I.lo : ℝ) / (S : ℝ) ≤
        ((max (mid - I.lo) (I.hi - mid) : ℤ) : ℝ) / (S : ℝ) := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right (by push_cast; linarith) hSR.le
    linarith [hx.1]
  · have h : (I.hi : ℝ) / (S : ℝ) - (mid : ℝ) / (S : ℝ) ≤
        ((max (mid - I.lo) (I.hi - mid) : ℤ) : ℝ) / (S : ℝ) := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right (by push_cast; linarith) hSR.le
    linarith [hx.2]

theorem denotes_deriv (S : ℤ) (cs : List ℤ) : (deriv cs).Denotes S (evalZ S (derivZ cs)) := by
  intro v _; simp [deriv]

/-- 系数绝对值之和：`∑ |c|`。 -/
def normZ : List ℤ → ℤ
  | [] => 0
  | c :: cs => c.natAbs + normZ cs

theorem normZ_nonneg (cs : List ℤ) : 0 ≤ normZ cs := by
  induction cs with
  | nil => simp [normZ]
  | cons c cs ih => simp only [normZ]; omega

theorem abs_evalZ_le_normZ {S : ℤ} (hS : 0 < S) (cs : List ℤ) {v : ℝ} (hv : |v| ≤ 1) :
    |evalZ S cs v| ≤ (normZ cs : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  induction cs with
  | nil => simp [evalZ, normZ]
  | cons c cs ih =>
    simp only [evalZ, normZ, Int.cast_add, Int.cast_natCast, add_div]
    calc |(c : ℝ) / (S : ℝ) + v * evalZ S cs v|
        ≤ |(c : ℝ) / (S : ℝ)| + |v * evalZ S cs v| := abs_add_le _ _
      _ = |(c : ℝ)| / (S : ℝ) + |v| * |evalZ S cs v| := by
          rw [abs_div, abs_of_pos hSR, abs_mul]
      _ ≤ (c.natAbs : ℝ) / (S : ℝ) + 1 * ((normZ cs : ℝ) / (S : ℝ)) := by
          have hc : |(c : ℝ)| = (c.natAbs : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
          rw [hc]
          exact add_le_add le_rfl (mul_le_mul hv ih (abs_nonneg _) zero_le_one)
      _ = (c.natAbs : ℝ) / (S : ℝ) + (normZ cs : ℝ) / (S : ℝ) := by ring

/-- 多项式在 `[-1, 1]` 上的严格整数下/上界（无 `wPowCeil`！）。 -/
def lowerBound (t : TM) : ℤ :=
  match t.cs with
  | [] => -t.rad
  | c0 :: rest => c0 - normZ rest - t.rad

def upperBound (t : TM) : ℤ :=
  match t.cs with
  | [] => t.rad
  | c0 :: rest => c0 + normZ rest + t.rad

theorem lowerBound_le {S : ℤ} (hS : 0 < S) {t : TM} {f : ℝ → ℝ}
    (ht : t.Denotes S f) {v : ℝ} (hv : |v| ≤ 1) :
    ((lowerBound t : ℤ) : ℝ) / (S : ℝ) ≤ f v := by
  have hd := (abs_le.mp (ht v hv)).1
  cases hcs : t.cs with
  | nil =>
    rw [hcs] at hd; simp only [evalZ, sub_zero] at hd
    simp only [lowerBound, hcs, Int.cast_neg, neg_div]; linarith
  | cons c0 rest =>
    rw [hcs] at hd; simp only [evalZ] at hd
    have hr := (abs_le.mp (abs_evalZ_le_normZ hS rest hv)).2
    have hvr : -((normZ rest : ℝ) / (S : ℝ)) ≤ v * evalZ S rest v := by
      have ha : |v * evalZ S rest v| ≤ (normZ rest : ℝ) / (S : ℝ) := by
        rw [abs_mul]
        calc |v| * |evalZ S rest v| ≤ 1 * ((normZ rest : ℝ) / (S : ℝ)) :=
              mul_le_mul hv (abs_evalZ_le_normZ hS rest hv) (abs_nonneg _) zero_le_one
          _ = (normZ rest : ℝ) / (S : ℝ) := one_mul _
      exact (abs_le.mp ha).1
    simp only [lowerBound, hcs, Int.cast_sub, sub_div]; linarith

theorem le_upperBound {S : ℤ} (hS : 0 < S) {t : TM} {f : ℝ → ℝ}
    (ht : t.Denotes S f) {v : ℝ} (hv : |v| ≤ 1) :
    f v ≤ ((upperBound t : ℤ) : ℝ) / (S : ℝ) := by
  have hd := (abs_le.mp (ht v hv)).2
  cases hcs : t.cs with
  | nil =>
    rw [hcs] at hd; simp only [evalZ, sub_zero] at hd
    simp only [upperBound, hcs]; linarith
  | cons c0 rest =>
    rw [hcs] at hd; simp only [evalZ] at hd
    have hvr : v * evalZ S rest v ≤ (normZ rest : ℝ) / (S : ℝ) := by
      have ha : |v * evalZ S rest v| ≤ (normZ rest : ℝ) / (S : ℝ) := by
        rw [abs_mul]
        calc |v| * |evalZ S rest v| ≤ 1 * ((normZ rest : ℝ) / (S : ℝ)) :=
              mul_le_mul hv (abs_evalZ_le_normZ hS rest hv) (abs_nonneg _) zero_le_one
          _ = (normZ rest : ℝ) / (S : ℝ) := one_mul _
      exact (abs_le.mp ha).2
    simp only [upperBound, hcs, Int.cast_add, add_div]; linarith

/-- 归一化多项式卷积：第 `k` 项整数卷积和。 -/
def rawConv (a b : List ℤ) (k : ℕ) : ℤ :=
  (List.range (k + 1)).foldl (fun acc i => acc + a.getD i 0 * b.getD (k - i) 0) 0

private theorem foldl_sum_eq (f : ℕ → ℤ) (l : List ℕ) (acc : ℤ) :
    l.foldl (fun s i => s + f i) acc = acc + (l.map f).sum := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

theorem rawConv_eq_sum (a b : List ℤ) (k : ℕ) :
    rawConv a b k = ∑ i ∈ Finset.range (k + 1), a.getD i 0 * b.getD (k - i) 0 := by
  unfold rawConv
  rw [foldl_sum_eq, zero_add]
  induction (k + 1) with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
    simp

theorem evalZ_mul_eq_convSum {S : ℤ} (a b : List ℤ) (n : ℕ)
    (ha : a.length ≤ n) (hb : b.length ≤ n) (v : ℝ) :
    evalZ S a v * evalZ S b v =
      ∑ k ∈ Finset.range (2 * n), (rawConv a b k : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ k := by
  rw [evalZ_getD_sum S a n ha v, evalZ_getD_sum S b n hb v, Finset.sum_mul_sum]
  have hL : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      (a.getD i 0 : ℝ) / (S : ℝ) * v ^ i * ((b.getD j 0 : ℝ) / (S : ℝ) * v ^ j) =
      ∑ p ∈ (Finset.range n ×ˢ Finset.range n),
        ((a.getD p.1 0 * b.getD p.2 0 : ℤ) : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ (p.1 + p.2) := by
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    push_cast; rw [pow_add]; ring
  rw [hL]
  have hR : ∑ k ∈ Finset.range (2 * n), (rawConv a b k : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ k =
      ∑ q ∈ (Finset.range (2 * n)).sigma (fun k => Finset.range (k + 1)),
        ((a.getD q.2 0 * b.getD (q.1 - q.2) 0 : ℤ) : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ q.1 := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl; intro k _
    rw [rawConv_eq_sum]; push_cast; rw [Finset.sum_div, Finset.sum_mul]
  rw [hR]
  symm
  refine Finset.sum_bij_ne_zero (fun q _ _ => (q.2, q.1 - q.2)) ?_ ?_ ?_ ?_
  · intro q hq hne
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    simp only [Finset.mem_product, Finset.mem_range]
    constructor
    · by_contra hc
      have hge : a.length ≤ q.2 := by omega
      have ha0 : a[q.2]?.getD 0 = 0 := by rw [List.getElem?_eq_none hge]; rfl
      apply hne; simp [List.getD_eq_getElem?_getD, ha0]
    · by_contra hc
      have hge : b.length ≤ q.1 - q.2 := by omega
      have hb0 : b[q.1 - q.2]?.getD 0 = 0 := by rw [List.getElem?_eq_none hge]; rfl
      apply hne; simp [List.getD_eq_getElem?_getD, hb0]
  · intro q₁ hq₁ _ q₂ hq₂ _ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq₁ hq₂
    have h1 : q₁.2 = q₂.2 := congrArg Prod.fst heq
    have h2 : q₁.1 - q₁.2 = q₂.1 - q₂.2 := congrArg Prod.snd heq
    have h3 : q₁.1 = q₂.1 := by omega
    cases q₁; cases q₂; simp_all
  · intro p hp hne
    simp only [Finset.mem_product, Finset.mem_range] at hp
    refine ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simpa [add_tsub_cancel_left] using hne
    · simp [add_tsub_cancel_left]
  · intro q hq _
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    have hsum : q.2 + (q.1 - q.2) = q.1 := by omega
    simp [hsum]

/-- 归一化域 `[-1, 1]` 的 Taylor Model 乘法（无 `wPowCeil`！）。 -/
def mulStep (S : ℤ) (a b : List ℤ) (st : List ℤ × ℤ) (k : ℕ) : List ℤ × ℤ :=
  let raw := rawConv a b k
  let q := fdivBy raw S
  let roundErr : ℤ := if raw == q * S then 0 else 1
  (q :: st.1, st.2 + roundErr)

def tailStep (S : ℤ) (a b : List ℤ) (acc : ℤ) (k : ℕ) : ℤ :=
  acc + cdivBy (rawConv a b k).natAbs S

def mul (S : ℤ) (deg : ℕ) (a b : TM) : TM :=
  let (csRev, rRound) := (List.range (deg + 1)).foldl (mulStep S a.cs b.cs) ([], 0)
  let rTail := (List.range' (deg + 1) (deg + 1)).foldl (tailStep S a.cs b.cs) 0
  let na := normZ a.cs
  let nb := normZ b.cs
  let rCross := cdivBy (na * b.rad) S + cdivBy (a.rad * nb) S + cdivBy (a.rad * b.rad) S
  ⟨csRev.reverse, rRound + rTail + rCross⟩

private theorem mulStep_sound {S : ℤ} (hS : 0 < S) (a b : List ℤ) (len : ℕ) {v : ℝ} (hv : |v| ≤ 1) :
    let (csRev, rRound) := (List.range len).foldl (mulStep S a b) ([], 0)
    csRev.length = len ∧
    |(∑ k ∈ Finset.range len, (rawConv a b k : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ k) -
      evalZ S csRev.reverse v| ≤ (rRound : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hSne : (S : ℝ) ≠ 0 := hSR.ne'
  induction len with
  | zero => simp [evalZ]
  | succ len ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set res := (List.range len).foldl (mulStep S a b) ([], 0)
    have hlen_eq : res.1.length = len := ih.1
    have hbound : |(∑ k ∈ Finset.range len, (rawConv a b k : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ k) -
        evalZ S res.1.reverse v| ≤ (res.2 : ℝ) / (S : ℝ) := ih.2
    simp only [mulStep]
    set raw := rawConv a b len
    set q := fdivBy raw S
    set rE : ℤ := if raw == q * S then 0 else 1
    refine ⟨by simp [hlen_eq], ?_⟩
    rw [List.reverse_cons, evalZ_append, List.length_reverse, hlen_eq, Finset.sum_range_succ]
    have hterm_eq : evalZ S [q] v = (q : ℝ) / (S : ℝ) := by simp [evalZ]
    rw [hterm_eq]
    have hdiff : |(raw : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ len - v ^ len * ((q : ℝ) / (S : ℝ))| ≤
        (rE : ℝ) / (S : ℝ) := by
      have hfac : (raw : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ len - v ^ len * ((q : ℝ) / (S : ℝ)) =
          ((raw - q * S : ℤ) : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ len := by
        push_cast; field_simp [hSne]
      rw [hfac, abs_mul, abs_div, abs_of_pos (mul_pos hSR hSR), abs_pow]
      have hvp : |v| ^ len ≤ 1 := pow_le_one₀ (abs_nonneg v) hv
      have hrem_nn : 0 ≤ raw - q * S := by
        have := Int.ediv_mul_le raw (ne_of_gt hS); dsimp [q, fdivBy]; omega
      have hrem_lt : raw - q * S < S := by
        have h1 : raw = S * (raw / S) + raw % S := (Int.mul_ediv_add_emod raw S).symm
        have h2 : raw % S < S := Int.emod_lt_of_pos raw hS
        dsimp [q, fdivBy]; linarith
      by_cases heq : raw = q * S
      · have : rE = 0 := by dsimp [rE]; simp [heq]
        rw [this]; simp [heq]
      · have : rE = 1 := by dsimp [rE]; simp [heq]
        rw [this]
        have habs : |((raw - q * S : ℤ) : ℝ)| ≤ (S : ℝ) := by
          rw [abs_of_nonneg (by exact_mod_cast hrem_nn)]; exact_mod_cast hrem_lt.le
        calc |((raw - q * S : ℤ) : ℝ)| / ((S : ℝ) * (S : ℝ)) * |v| ^ len
            ≤ (S : ℝ) / ((S : ℝ) * (S : ℝ)) * 1 :=
              mul_le_mul (div_le_div_of_nonneg_right habs (mul_pos hSR hSR).le) hvp (by positivity) (by positivity)
          _ = ((1 : ℤ) : ℝ) / (S : ℝ) := by push_cast; field_simp [hSne]
    rw [Int.cast_add, add_div]
    calc |(∑ k ∈ Finset.range len, (rawConv a b k : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ k) +
            (raw : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ len - (evalZ S res.1.reverse v + v ^ len * ((q : ℝ) / (S : ℝ)))|
        = |((∑ k ∈ Finset.range len, (rawConv a b k : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ k) - evalZ S res.1.reverse v) +
            ((raw : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ len - v ^ len * ((q : ℝ) / (S : ℝ)))| := by
              congr 1; ring
      _ ≤ _ + _ := abs_add_le _ _
      _ ≤ (res.2 : ℝ) / (S : ℝ) + (rE : ℝ) / (S : ℝ) := add_le_add hbound hdiff

private theorem foldl_tailStep_shift (S : ℤ) (a b : List ℤ) (start len : ℕ) (acc : ℤ) :
    (List.range' start len).foldl (tailStep S a b) acc =
      acc + (List.range' start len).foldl (tailStep S a b) 0 := by
  induction len generalizing start acc with
  | zero => simp
  | succ len ih =>
    simp only [List.range', List.foldl_cons, tailStep]
    rw [ih (start + 1) (acc + cdivBy (rawConv a b start).natAbs S),
        ih (start + 1) (0 + cdivBy (rawConv a b start).natAbs S)]
    omega

private theorem tailStep_sound {S : ℤ} (hS : 0 < S) (a b : List ℤ) (start len : ℕ) {v : ℝ} (hv : |v| ≤ 1) :
    |∑ k ∈ Finset.range len, (rawConv a b (start + k) : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ (start + k)| ≤
      (((List.range' start len).foldl (tailStep S a b) 0 : ℤ) : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  induction len generalizing start with
  | zero => simp
  | succ len ih =>
    simp only [List.range', List.foldl_cons, tailStep]
    rw [Finset.sum_range_succ']
    have hsum_eq : ∑ k ∈ Finset.range len, (rawConv a b (start + (k + 1)) : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ (start + (k + 1)) =
        ∑ k ∈ Finset.range len, (rawConv a b (start + 1 + k) : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ (start + 1 + k) := by
      apply Finset.sum_congr rfl; intro k _; rw [show start + (k + 1) = start + 1 + k by omega]
    rw [hsum_eq, Nat.add_zero]
    have hhead : |(rawConv a b start : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ start| ≤
        ((cdivBy (rawConv a b start).natAbs S : ℤ) : ℝ) / (S : ℝ) := by
      rw [abs_mul, abs_div, abs_of_pos (mul_pos hSR hSR), abs_pow]
      have hvp : |v| ^ start ≤ 1 := pow_le_one₀ (abs_nonneg v) hv
      have habs : |(rawConv a b start : ℝ)| = ((rawConv a b start).natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
      rw [habs]
      calc ((rawConv a b start).natAbs : ℝ) / ((S : ℝ) * (S : ℝ)) * |v| ^ start
          ≤ ((rawConv a b start).natAbs : ℝ) / ((S : ℝ) * (S : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hvp (by positivity)
        _ = (((rawConv a b start).natAbs : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) := by rw [div_div]; simp
        _ ≤ ((cdivBy (rawConv a b start).natAbs S : ℤ) : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (le_cdivBy hS) hSR.le
    have htail := ih (start + 1)
    rw [foldl_tailStep_shift S a b (start + 1) len (0 + cdivBy (rawConv a b start).natAbs S)]
    rw [zero_add, Int.cast_add, add_div]
    calc |(∑ k ∈ Finset.range len, (rawConv a b (start + 1 + k) : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ (start + 1 + k)) +
            (rawConv a b start : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ start|
        ≤ _ + _ := abs_add_le _ _
      _ ≤ (((List.range' (start + 1) len).foldl (tailStep S a b) 0 : ℤ) : ℝ) / (S : ℝ) +
          ((cdivBy (rawConv a b start).natAbs S : ℤ) : ℝ) / (S : ℝ) := add_le_add htail hhead
      _ = _ := by ring

theorem mul_length (S : ℤ) (deg : ℕ) (a b : TM) : (mul S deg a b).cs.length = deg + 1 := by
  unfold mul
  have haux : ∀ (l : List ℕ) (st : List ℤ × ℤ),
      (l.foldl (mulStep S a.cs b.cs) st).1.length = st.1.length + l.length := by
    intro l; induction l with
    | nil => intro st; simp
    | cons x xs ih => intro st; simp only [List.foldl_cons, List.length_cons, ih, mulStep]; omega
  simp [haux]

theorem denotes_mul {S : ℤ} (hS : 0 < S) {deg : ℕ} {a b : TM} {f g : ℝ → ℝ}
    (ha_len : a.cs.length ≤ deg + 1) (hb_len : b.cs.length ≤ deg + 1)
    (ha : a.Denotes S f) (hb : b.Denotes S g) :
    (mul S deg a b).Denotes S (fun v => f v * g v) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  intro v hv
  set ef := f v - evalZ S a.cs v
  set eg := g v - evalZ S b.cs v
  have hef : |ef| ≤ (a.rad : ℝ) / (S : ℝ) := ha v hv
  have heg : |eg| ≤ (b.rad : ℝ) / (S : ℝ) := hb v hv
  have hna : |evalZ S a.cs v| ≤ (normZ a.cs : ℝ) / (S : ℝ) := abs_evalZ_le_normZ hS a.cs hv
  have hnb : |evalZ S b.cs v| ≤ (normZ b.cs : ℝ) / (S : ℝ) := abs_evalZ_le_normZ hS b.cs hv
  have hconv := evalZ_mul_eq_convSum (S := S) a.cs b.cs (deg + 1) ha_len hb_len v
  have hsplit : ∑ k ∈ Finset.range (2 * (deg + 1)),
        (rawConv a.cs b.cs k : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ k =
      (∑ k ∈ Finset.range (deg + 1), (rawConv a.cs b.cs k : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ k) +
      (∑ k ∈ Finset.range (deg + 1), (rawConv a.cs b.cs (deg + 1 + k) : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ (deg + 1 + k)) := by
    rw [show 2 * (deg + 1) = (deg + 1) + (deg + 1) by omega, Finset.sum_range_add]
  have hm := (mulStep_sound hS a.cs b.cs (deg + 1) hv).2
  have ht := tailStep_sound hS a.cs b.cs (deg + 1) (deg + 1) hv
  have hna_nn : (0 : ℝ) ≤ (normZ a.cs : ℝ) / (S : ℝ) :=
    div_nonneg (by exact_mod_cast TM.normZ_nonneg a.cs) hSR.le
  have hnb_nn : (0 : ℝ) ≤ (normZ b.cs : ℝ) / (S : ℝ) :=
    div_nonneg (by exact_mod_cast TM.normZ_nonneg b.cs) hSR.le
  have har_nn : (0 : ℝ) ≤ (a.rad : ℝ) / (S : ℝ) := (abs_nonneg ef).trans hef
  have hbr_nn : (0 : ℝ) ≤ (b.rad : ℝ) / (S : ℝ) := (abs_nonneg eg).trans heg
  have hcross : |evalZ S a.cs v * eg + ef * evalZ S b.cs v + ef * eg| ≤
      ((cdivBy (normZ a.cs * b.rad) S + cdivBy (a.rad * normZ b.cs) S +
        cdivBy (a.rad * b.rad) S : ℤ) : ℝ) / (S : ℝ) := by
    have h1 : |evalZ S a.cs v * eg| ≤ ((cdivBy (normZ a.cs * b.rad) S : ℤ) : ℝ) / (S : ℝ) := by
      rw [abs_mul]
      calc |evalZ S a.cs v| * |eg|
          ≤ ((normZ a.cs : ℝ) / (S : ℝ)) * ((b.rad : ℝ) / (S : ℝ)) :=
            mul_le_mul hna heg (abs_nonneg _) hna_nn
        _ = ((normZ a.cs * b.rad : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) := by push_cast; rw [div_mul_div_comm, div_div]
        _ ≤ _ := div_le_div_of_nonneg_right (le_cdivBy hS) hSR.le
    have h2 : |ef * evalZ S b.cs v| ≤ ((cdivBy (a.rad * normZ b.cs) S : ℤ) : ℝ) / (S : ℝ) := by
      rw [abs_mul]
      calc |ef| * |evalZ S b.cs v|
          ≤ ((a.rad : ℝ) / (S : ℝ)) * ((normZ b.cs : ℝ) / (S : ℝ)) :=
            mul_le_mul hef hnb (abs_nonneg _) har_nn
        _ = ((a.rad * normZ b.cs : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) := by push_cast; rw [div_mul_div_comm, div_div]
        _ ≤ _ := div_le_div_of_nonneg_right (le_cdivBy hS) hSR.le
    have h3 : |ef * eg| ≤ ((cdivBy (a.rad * b.rad) S : ℤ) : ℝ) / (S : ℝ) := by
      rw [abs_mul]
      calc |ef| * |eg|
          ≤ ((a.rad : ℝ) / (S : ℝ)) * ((b.rad : ℝ) / (S : ℝ)) :=
            mul_le_mul hef heg (abs_nonneg _) har_nn
        _ = ((a.rad * b.rad : ℤ) : ℝ) / (S : ℝ) / (S : ℝ) := by push_cast; rw [div_mul_div_comm, div_div]
        _ ≤ _ := div_le_div_of_nonneg_right (le_cdivBy hS) hSR.le
    push_cast; simp only [add_div]
    calc |evalZ S a.cs v * eg + ef * evalZ S b.cs v + ef * eg|
        ≤ |evalZ S a.cs v * eg + ef * evalZ S b.cs v| + |ef * eg| := abs_add_le _ _
      _ ≤ (|evalZ S a.cs v * eg| + |ef * evalZ S b.cs v|) + |ef * eg| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ _ := by linarith
  have hfg : f v * g v = evalZ S a.cs v * evalZ S b.cs v +
      (evalZ S a.cs v * eg + ef * evalZ S b.cs v + ef * eg) := by dsimp [ef, eg]; ring
  set sHead := ∑ k ∈ Finset.range (deg + 1), (rawConv a.cs b.cs k : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ k
  set sTail := ∑ k ∈ Finset.range (deg + 1), (rawConv a.cs b.cs (deg + 1 + k) : ℝ) / ((S : ℝ) * (S : ℝ)) * v ^ (deg + 1 + k)
  set cErr := evalZ S a.cs v * eg + ef * evalZ S b.cs v + ef * eg
  set ePoly := evalZ S ((List.range (deg + 1)).foldl (mulStep S a.cs b.cs) ([], 0)).1.reverse v
  have hm' : |sHead - ePoly| ≤ (((List.range (deg + 1)).foldl (mulStep S a.cs b.cs) ([], 0)).2 : ℝ) / (S : ℝ) := hm
  have ht' : |sTail| ≤ (((List.range' (deg + 1) (deg + 1)).foldl (tailStep S a.cs b.cs) 0 : ℤ) : ℝ) / (S : ℝ) := ht
  dsimp only [mul]
  rw [hfg, hconv, hsplit]
  push_cast; simp only [add_div]
  calc |sHead + sTail + cErr - ePoly|
      = |(sHead - ePoly) + sTail + cErr| := by ring_nf
    _ ≤ |(sHead - ePoly) + sTail| + |cErr| := abs_add_le _ _
    _ ≤ (|sHead - ePoly| + |sTail|) + |cErr| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ _ := by push_cast at hcross; simp only [add_div] at hcross; linarith

theorem addList_length_le (a b : List ℤ) : (addList a b).length ≤ max a.length b.length := by
  induction a generalizing b with
  | nil => simp [addList]
  | cons x xs ih =>
    cases b with
    | nil => simp [addList]
    | cons y ys => simp only [addList, List.length_cons]; have := ih ys; omega

theorem subList_length_le (a b : List ℤ) : (subList a b).length ≤ max a.length b.length := by
  induction a generalizing b with
  | nil => simp [subList]
  | cons x xs ih =>
    cases b with
    | nil => simp [subList]
    | cons y ys => simp only [subList, List.length_cons]; have := ih ys; omega

theorem derivZ_length_le (cs : List ℤ) : (derivZ cs).length ≤ cs.length := by
  have haux : ∀ k (l : List ℤ), (derivZAux k l).length = l.length := by
    intro k l; induction l generalizing k with
    | nil => simp [derivZAux]
    | cons c cs ih => simp [derivZAux, ih]
  cases cs with
  | nil => simp [derivZ]
  | cons c cs => simp [derivZ, haux]

/-! ### 2.1 归一化三角 Taylor Model：`cos(m + w·v)`, `sin(m + w·v)` -/

/-- 由递推生成 `[w^k / k!]` 的精确整数区间（`k = 0 .. deg`），并给出 `w^{deg+1}/(deg+1)!` 上界。 -/
private def trigScaledStep (S wZ : ℤ)
    (st : Iv × List ℤ × List ℤ × ℤ × ℤ) (k : ℕ) : Iv × List ℤ × List ℤ × ℤ × ℤ :=
  let (cur, ccRev, scRev, cr, sr) := st
  let cur' := if k == 0 then cur else Iv.divPosNat (Iv.mul S cur ⟨wZ, wZ⟩) k
  let mid := fdivBy (cur'.lo + cur'.hi) 2
  let rad := max (mid - cur'.lo) (cur'.hi - mid)
  if k % 2 == 0 then
    let sign : ℤ := if (k / 2) % 2 == 0 then 1 else -1
    (cur', (sign * mid) :: ccRev, 0 :: scRev, cr + rad, sr)
  else
    let sign : ℤ := if ((k - 1) / 2) % 2 == 0 then 1 else -1
    (cur', 0 :: ccRev, (sign * mid) :: scRev, cr, sr + rad)

def trigScaledTM (S wZ : ℤ) (deg : ℕ) : TM × TM :=
  let (cur, ccRev, scRev, cr, sr) :=
    (List.range (deg + 1)).foldl (trigScaledStep S wZ) (⟨S, S⟩, [], [], 0, 0)
  let nxt := Iv.divPosNat (Iv.mul S cur ⟨wZ, wZ⟩) (deg + 1)
  let truncRad := max 0 nxt.hi
  (⟨ccRev.reverse, cr + truncRad⟩, ⟨scRev.reverse, sr + truncRad⟩)

def cosSinShift (S : ℤ) (deg : ℕ) (ct0 st0 : TM) (cm sm : Iv) : TM × TM :=
  let cI := constIv cm
  let sI := constIv sm
  (sub (mul S deg cI ct0) (mul S deg sI st0),
   add (mul S deg sI ct0) (mul S deg cI st0))

/-- 简化且 100% 透明的 `trigScaledTM` 实数可靠性：直接按 `len` 归纳证明 `ccRev.reverse` 表示
    `cosPS`、`scRev.reverse` 表示 `sinPS`，再由 `abs_cos_sub_cosPS_le` / `abs_sin_sub_sinPS_le` 收尾。 -/
private theorem trigScaledStep_sound {S wZ : ℤ} (hS : 0 < S) (hw : 0 ≤ wZ) (len : ℕ) :
    let (cur, ccRev, scRev, cr, sr) :=
      (List.range len).foldl (trigScaledStep S wZ) (⟨S, S⟩, [], [], 0, 0)
    ccRev.length = len ∧ scRev.length = len ∧
    (0 < len → cur.mem S (((wZ : ℝ) / (S : ℝ)) ^ (len - 1) / ((len - 1).factorial : ℝ))) ∧
    (∀ v : ℝ, |v| ≤ 1 →
      (∀ (j : ℕ), len = 2 * j + 1 →
        |Iv.cosPS j ((wZ : ℝ) / (S : ℝ) * v) - evalZ S ccRev.reverse v| ≤ (cr : ℝ) / (S : ℝ)) ∧
      (∀ (j : ℕ), len = 2 * j + 2 →
        |Iv.cosPS j ((wZ : ℝ) / (S : ℝ) * v) - evalZ S ccRev.reverse v| ≤ (cr : ℝ) / (S : ℝ)) ∧
      (∀ (j : ℕ), len = 2 * j + 2 →
        |Iv.sinPS j ((wZ : ℝ) / (S : ℝ) * v) - evalZ S scRev.reverse v| ≤ (sr : ℝ) / (S : ℝ)) ∧
      (∀ (j : ℕ), len = 2 * j + 3 →
        |Iv.sinPS j ((wZ : ℝ) / (S : ℝ) * v) - evalZ S scRev.reverse v| ≤ (sr : ℝ) / (S : ℝ))) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hSne : (S : ℝ) ≠ 0 := hSR.ne'
  set w := (wZ : ℝ) / (S : ℝ)
  have hwR : 0 ≤ w := div_nonneg (by exact_mod_cast hw) hSR.le
  induction len with
  | zero =>
    refine ⟨rfl, rfl, by omega, fun v _ => ⟨by omega, by omega, by omega, by omega⟩⟩
  | succ len ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set st := (List.range len).foldl (trigScaledStep S wZ) (⟨S, S⟩, [], [], 0, 0)
    have hclen : st.2.1.length = len := ih.1
    have hslen : st.2.2.1.length = len := ih.2.1
    have hcur_ih := ih.2.2.1; have hev_ih := ih.2.2.2
    have hcur' : (if len == 0 then st.1 else Iv.divPosNat (Iv.mul S st.1 ⟨wZ, wZ⟩) len).mem S
        (w ^ len / (len.factorial : ℝ)) := by
      cases len with
      | zero =>
        change (⟨S, S⟩ : Iv).mem S (w ^ 0 / ((0 : ℕ).factorial : ℝ))
        simp [Iv.mem, div_self hSne]
      | succ k =>
        have hbeq : (k + 1 == 0) = false := rfl
        rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hp : st.1.mem S (w ^ k / (k.factorial : ℝ)) := by simpa [st] using hcur_ih (by omega)
        have hmul := Iv.mem_mul hS hp (Iv.mem_ofIntScaled S wZ)
        have hdiv := Iv.mem_divPosNat hS (by omega : 0 < k + 1) hmul
        change (Iv.divPosNat (Iv.mul S st.1 (Iv.ofIntScaled wZ)) (k + 1)).mem S _
        have hrew : w ^ k / (k.factorial : ℝ) * ((wZ : ℝ) / (S : ℝ)) / ((k + 1 : ℕ) : ℝ) =
            w ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, pow_succ]; dsimp [w]; push_cast; field_simp
        rwa [hrew] at hdiv
    have hmid_err : ∀ (I : Iv) (x : ℝ), I.mem S x →
        let mid := fdivBy (I.lo + I.hi) 2
        let rad := max (mid - I.lo) (I.hi - mid)
        |x - (mid : ℝ) / (S : ℝ)| ≤ (rad : ℝ) / (S : ℝ) := by
      intro I x hx
      set mid := fdivBy (I.lo + I.hi) 2
      rw [abs_le]
      have h1 : ((mid - I.lo : ℤ) : ℝ) ≤ ((max (mid - I.lo) (I.hi - mid) : ℤ) : ℝ) := by
        exact_mod_cast le_max_left _ _
      have h2 : ((I.hi - mid : ℤ) : ℝ) ≤ ((max (mid - I.lo) (I.hi - mid) : ℤ) : ℝ) := by
        exact_mod_cast le_max_right _ _
      push_cast at h1 h2
      constructor
      · have : (mid : ℝ) / (S : ℝ) - (I.lo : ℝ) / (S : ℝ) ≤ ((max (mid - I.lo) (I.hi - mid) : ℤ) : ℝ) / (S : ℝ) := by
          rw [← sub_div]; exact div_le_div_of_nonneg_right (by push_cast; linarith) hSR.le
        linarith [hx.1]
      · have : (I.hi : ℝ) / (S : ℝ) - (mid : ℝ) / (S : ℝ) ≤ ((max (mid - I.lo) (I.hi - mid) : ℤ) : ℝ) / (S : ℝ) := by
          rw [← sub_div]; exact div_le_div_of_nonneg_right (by push_cast; linarith) hSR.le
        linarith [hx.2]
    set cur' := if len == 0 then st.1 else Iv.divPosNat (Iv.mul S st.1 ⟨wZ, wZ⟩) len
    set mid := fdivBy (cur'.lo + cur'.hi) 2
    set rad := max (mid - cur'.lo) (cur'.hi - mid)
    have hm := hmid_err cur' _ hcur'
    dsimp only [trigScaledStep]
    by_cases hev : len % 2 = 0
    · have hbeq : (len % 2 == 0) = true := by simp [hev]
      rw [hbeq]; simp only [↓reduceIte]
      set sign : ℤ := if (len / 2) % 2 == 0 then 1 else -1
      have hsignR : (sign : ℝ) = (-1 : ℝ) ^ (len / 2) := by
        by_cases hj : (len / 2) % 2 = 0
        · have hs1 : sign = 1 := by simp [sign, hj]
          rw [hs1, show len / 2 = 2 * ((len / 2) / 2) by omega]
          rw [Int.cast_one, pow_mul]; norm_num
        · have hs1 : sign = -1 := by simp [sign, hj]
          rw [hs1, show len / 2 = 2 * ((len / 2) / 2) + 1 by omega]
          rw [Int.cast_neg, Int.cast_one, pow_succ, pow_mul]; norm_num
      refine ⟨by dsimp; rw [show st.2.1.length = len from hclen],
        by dsimp; rw [show st.2.2.1.length = len from hslen],
        fun _ => hcur', fun v hv => ?_⟩
      have hvp : |v| ^ len ≤ 1 := pow_le_one₀ (abs_nonneg v) hv
      have hterm_err : |(-1 : ℝ) ^ (len / 2) * (w * v) ^ len / (len.factorial : ℝ) -
          v ^ len * ((sign * mid : ℤ) : ℝ) / (S : ℝ)| ≤ (rad : ℝ) / (S : ℝ) := by
        have heq : (-1 : ℝ) ^ (len / 2) * (w * v) ^ len / (len.factorial : ℝ) -
            v ^ len * ((sign * mid : ℤ) : ℝ) / (S : ℝ) =
            (-1 : ℝ) ^ (len / 2) * v ^ len * (w ^ len / (len.factorial : ℝ) - (mid : ℝ) / (S : ℝ)) := by
          push_cast; rw [hsignR, mul_pow]; ring
        rw [heq, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
        calc |v| ^ len * |w ^ len / (len.factorial : ℝ) - (mid : ℝ) / (S : ℝ)|
            ≤ 1 * ((rad : ℝ) / (S : ℝ)) :=
              mul_le_mul hvp hm (abs_nonneg _) zero_le_one
          _ = (rad : ℝ) / (S : ℝ) := one_mul _
      have hsc_eq : evalZ S ((0 : ℤ) :: st.2.2.1).reverse v = evalZ S st.2.2.1.reverse v := by
        rw [List.reverse_cons, evalZ_append]; simp [evalZ]
      have hcc_eq : evalZ S ((sign * mid) :: st.2.1).reverse v =
          evalZ S st.2.1.reverse v + v ^ len * ((sign * mid : ℤ) : ℝ) / (S : ℝ) := by
        rw [List.reverse_cons, evalZ_append, List.length_reverse, hclen]; simp [evalZ]; ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj
        rw [hcc_eq, Int.cast_add, add_div]
        cases j with
        | zero =>
          have hl0 : len = 0 := by omega
          subst hl0
          have hnil : st.2.1 = [] := by simp [st]
          have hsr0 : st.2.2.2.1 = 0 := by simp [st]
          rw [hnil, hsr0]
          have ht0 := hterm_err
          rw [show (0 : ℕ) / 2 = 0 by omega] at ht0
          simpa [evalZ, Iv.cosPS, List.reverse_nil, Int.cast_mul, rad, mid, cur'] using ht0
        | succ j' =>
          have hlen_prev : len = 2 * j' + 2 := by omega
          have hprev := (hev_ih v hv).2.1 j' hlen_prev
          have hcj : Iv.cosPS (j' + 1) (w * v) = Iv.cosPS j' (w * v) +
              (-1 : ℝ) ^ (j' + 1) * (w * v) ^ (2 * (j' + 1)) / ((2 * (j' + 1)).factorial : ℝ) := rfl
          rw [hcj]
          have hdiv2 : len / 2 = j' + 1 := by omega
          have hl_eq : 2 * (j' + 1) = len := by omega
          rw [hl_eq] at *
          rw [hdiv2] at hterm_err
          calc |Iv.cosPS j' (w * v) + (-1 : ℝ) ^ (j' + 1) * (w * v) ^ len / (len.factorial : ℝ) -
                (evalZ S st.2.1.reverse v + v ^ len * ((sign * mid : ℤ) : ℝ) / (S : ℝ))|
              = |(Iv.cosPS j' (w * v) - evalZ S st.2.1.reverse v) +
                  ((-1 : ℝ) ^ (j' + 1) * (w * v) ^ len / (len.factorial : ℝ) -
                    v ^ len * ((sign * mid : ℤ) : ℝ) / (S : ℝ))| := by ring_nf
            _ ≤ _ + _ := abs_add_le _ _
            _ ≤ (st.2.2.2.1 : ℝ) / (S : ℝ) + (rad : ℝ) / (S : ℝ) := add_le_add hprev hterm_err
      · intro j hj; omega
      · intro j hj; omega
      · intro j hj
        rw [hsc_eq]
        exact (hev_ih v hv).2.2.1 j (by omega)
    · have hbeq : (len % 2 == 0) = false := by simp [hev]
      rw [hbeq]; simp only [Bool.false_eq_true, ↓reduceIte]
      set sign : ℤ := if ((len - 1) / 2) % 2 == 0 then 1 else -1
      have hsignR : (sign : ℝ) = (-1 : ℝ) ^ ((len - 1) / 2) := by
        by_cases hj : ((len - 1) / 2) % 2 = 0
        · have hs1 : sign = 1 := by simp [sign, hj]
          rw [hs1, show (len - 1) / 2 = 2 * (((len - 1) / 2) / 2) by omega]
          rw [Int.cast_one, pow_mul]; norm_num
        · have hs1 : sign = -1 := by simp [sign, hj]
          rw [hs1, show (len - 1) / 2 = 2 * (((len - 1) / 2) / 2) + 1 by omega]
          rw [Int.cast_neg, Int.cast_one, pow_succ, pow_mul]; norm_num
      refine ⟨by dsimp; rw [show st.2.1.length = len from hclen],
        by dsimp; rw [show st.2.2.1.length = len from hslen],
        fun _ => hcur', fun v hv => ?_⟩
      have hvp : |v| ^ len ≤ 1 := pow_le_one₀ (abs_nonneg v) hv
      have hterm_err : |(-1 : ℝ) ^ ((len - 1) / 2) * (w * v) ^ len / (len.factorial : ℝ) -
          v ^ len * ((sign * mid : ℤ) : ℝ) / (S : ℝ)| ≤ (rad : ℝ) / (S : ℝ) := by
        have heq : (-1 : ℝ) ^ ((len - 1) / 2) * (w * v) ^ len / (len.factorial : ℝ) -
            v ^ len * ((sign * mid : ℤ) : ℝ) / (S : ℝ) =
            (-1 : ℝ) ^ ((len - 1) / 2) * v ^ len * (w ^ len / (len.factorial : ℝ) - (mid : ℝ) / (S : ℝ)) := by
          push_cast; rw [hsignR, mul_pow]; ring
        rw [heq, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_pow]
        calc |v| ^ len * |w ^ len / (len.factorial : ℝ) - (mid : ℝ) / (S : ℝ)|
            ≤ 1 * ((rad : ℝ) / (S : ℝ)) :=
              mul_le_mul hvp hm (abs_nonneg _) zero_le_one
          _ = (rad : ℝ) / (S : ℝ) := one_mul _
      have hcc_eq : evalZ S ((0 : ℤ) :: st.2.1).reverse v = evalZ S st.2.1.reverse v := by
        rw [List.reverse_cons, evalZ_append]; simp [evalZ]
      have hsc_eq : evalZ S ((sign * mid) :: st.2.2.1).reverse v =
          evalZ S st.2.2.1.reverse v + v ^ len * ((sign * mid : ℤ) : ℝ) / (S : ℝ) := by
        rw [List.reverse_cons, evalZ_append, List.length_reverse, hslen]; simp [evalZ]; ring
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj; omega
      · intro j hj
        rw [hcc_eq]
        exact (hev_ih v hv).1 j (by omega)
      · intro j hj
        rw [hsc_eq, Int.cast_add, add_div]
        cases j with
        | zero =>
          have hl1 : len = 1 := by omega
          subst hl1
          have hprev_eq : evalZ S st.2.2.1.reverse v = 0 := by simp [st, trigScaledStep, evalZ]
          have hsr0 : st.2.2.2.2 = 0 := by simp [st, trigScaledStep]
          rw [hprev_eq, hsr0]
          have ht1 := hterm_err
          rw [show (1 - 1) / 2 = 0 by omega] at ht1
          have heq1 : v * ((sign : ℝ) * (mid : ℝ)) / (S : ℝ) = (sign : ℝ) * (mid : ℝ) * v / (S : ℝ) := by ring
          simpa [Iv.sinPS, Int.cast_mul, mul_comm, heq1, rad, mid, cur'] using ht1
        | succ j' =>
          have hlen_prev : len = 2 * j' + 3 := by omega
          have hprev := (hev_ih v hv).2.2.2 j' hlen_prev
          have hsj : Iv.sinPS (j' + 1) (w * v) = Iv.sinPS j' (w * v) +
              (-1 : ℝ) ^ (j' + 1) * (w * v) ^ (2 * (j' + 1) + 1) / ((2 * (j' + 1) + 1).factorial : ℝ) := rfl
          rw [hsj]
          have hdiv2 : (len - 1) / 2 = j' + 1 := by omega
          have hl_eq : 2 * (j' + 1) + 1 = len := by omega
          rw [hdiv2] at hterm_err
          rw [hl_eq]
          calc |Iv.sinPS j' (w * v) + (-1 : ℝ) ^ (j' + 1) * (w * v) ^ len / (len.factorial : ℝ) -
                (evalZ S st.2.2.1.reverse v + v ^ len * ((sign * mid : ℤ) : ℝ) / (S : ℝ))|
              = |(Iv.sinPS j' (w * v) - evalZ S st.2.2.1.reverse v) +
                  ((-1 : ℝ) ^ (j' + 1) * (w * v) ^ len / (len.factorial : ℝ) -
                    v ^ len * ((sign * mid : ℤ) : ℝ) / (S : ℝ))| := by ring_nf
            _ ≤ _ + _ := abs_add_le _ _
            _ ≤ (st.2.2.2.2 : ℝ) / (S : ℝ) + (rad : ℝ) / (S : ℝ) := add_le_add hprev hterm_err
      · intro j hj; omega

theorem denotes_trigScaledTM {S wZ : ℤ} (hS : 0 < S) (hw : 0 ≤ wZ) (hw1 : wZ ≤ S)
    {deg : ℕ} (heven : deg % 2 = 0) (hpos : 2 ≤ deg) :
    let (ct0, st0) := trigScaledTM S wZ deg
    ct0.cs.length = deg + 1 ∧ st0.cs.length = deg + 1 ∧
    ct0.Denotes S (fun v => Real.cos ((wZ : ℝ) / (S : ℝ) * v)) ∧
    st0.Denotes S (fun v => Real.sin ((wZ : ℝ) / (S : ℝ) * v)) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  set w := (wZ : ℝ) / (S : ℝ)
  have hwR : 0 ≤ w := div_nonneg (by exact_mod_cast hw) hSR.le
  have hwR1 : w ≤ 1 := (div_le_one hSR).mpr (by exact_mod_cast hw1)
  have hst := trigScaledStep_sound hS hw (deg + 1)
  set res := (List.range (deg + 1)).foldl (trigScaledStep S wZ) (⟨S, S⟩, [], [], 0, 0)
  have hcur : res.1.mem S (w ^ deg / (deg.factorial : ℝ)) := by
    have := hst.2.2.1 (by omega); simpa [res, Nat.add_sub_cancel] using this
  have hnxt : (Iv.divPosNat (Iv.mul S res.1 ⟨wZ, wZ⟩) (deg + 1)).mem S
      (w ^ (deg + 1) / ((deg + 1).factorial : ℝ)) := by
    have hm := Iv.mem_mul hS hcur (Iv.mem_ofIntScaled S wZ)
    have hd := Iv.mem_divPosNat hS (by omega : 0 < deg + 1) hm
    change (Iv.divPosNat (Iv.mul S res.1 (Iv.ofIntScaled wZ)) (deg + 1)).mem S _
    have hrew : w ^ deg / (deg.factorial : ℝ) * ((wZ : ℝ) / (S : ℝ)) / ((deg + 1 : ℕ) : ℝ) =
        w ^ (deg + 1) / ((deg + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ, pow_succ]; dsimp [w]; push_cast; field_simp
    rwa [hrew] at hd
  have htrunc : w ^ (deg + 1) / ((deg + 1).factorial : ℝ) ≤
      ((max 0 (Iv.divPosNat (Iv.mul S res.1 ⟨wZ, wZ⟩) (deg + 1)).hi : ℤ) : ℝ) / (S : ℝ) :=
    hnxt.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) hSR.le)
  have htrunc2 : w ^ (deg + 2) / ((deg + 2).factorial : ℝ) ≤
      w ^ (deg + 1) / ((deg + 1).factorial : ℝ) := by
    have hfac : ((deg + 2).factorial : ℝ) = ((deg + 2 : ℕ) : ℝ) * ((deg + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hpow : w ^ (deg + 2) = w ^ (deg + 1) * w := pow_succ w (deg + 1)
    rw [hfac, hpow]
    have h1 : w ≤ ((deg + 2 : ℕ) : ℝ) := hwR1.trans (by exact_mod_cast (by omega : 1 ≤ deg + 2))
    have hfp : (0 : ℝ) < ((deg + 1).factorial : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) hfp]
    have hwp : 0 ≤ w ^ (deg + 1) := pow_nonneg hwR (deg + 1)
    calc w ^ (deg + 1) * w * ((deg + 1).factorial : ℝ)
        ≤ w ^ (deg + 1) * ((deg + 2 : ℕ) : ℝ) * ((deg + 1).factorial : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hwp) hfp.le
      _ = w ^ (deg + 1) * (((deg + 2 : ℕ) : ℝ) * ((deg + 1).factorial : ℝ)) := by ring
  set j := deg / 2
  have hdeg_eq : deg = 2 * j := by omega
  have hj_pos : 1 ≤ j := by omega
  refine ⟨by simp [hst.1], by simp [hst.2.1], ?_, ?_⟩
  · intro v hv
    have hps := (hst.2.2.2 v hv).1 j (by omega)
    have htr := Iv.abs_cos_sub_cosPS_le j (w * v)
    have habs_wv : |w * v| ≤ w := by
      rw [abs_mul, abs_of_nonneg hwR]
      calc w * |v| ≤ w * 1 := mul_le_mul_of_nonneg_left hv hwR
        _ = w := mul_one w
    have hidx : 2 * (j + 1) = deg + 2 := by omega
    rw [hidx] at htr
    have htr' : |Real.cos (w * v) - Iv.cosPS j (w * v)| ≤ w ^ (deg + 2) / ((deg + 2).factorial : ℝ) :=
      htr.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs_wv _) (by positivity))
    dsimp only [trigScaledTM]
    rw [Int.cast_add, add_div]
    calc |Real.cos (w * v) - evalZ S res.2.1.reverse v|
        = |(Real.cos (w * v) - Iv.cosPS j (w * v)) + (Iv.cosPS j (w * v) - evalZ S res.2.1.reverse v)| := by ring_nf
      _ ≤ _ + _ := abs_add_le _ _
      _ ≤ (res.2.2.2.1 : ℝ) / (S : ℝ) + ((max 0 (Iv.divPosNat (Iv.mul S res.1 ⟨wZ, wZ⟩) (deg + 1)).hi : ℤ) : ℝ) / (S : ℝ) := by
          linarith
  · intro v hv
    have hps := (hst.2.2.2 v hv).2.2.2 (j - 1) (by omega)
    have htr := Iv.abs_sin_sub_sinPS_le (j - 1) (w * v)
    have habs_wv : |w * v| ≤ w := by
      rw [abs_mul, abs_of_nonneg hwR]
      calc w * |v| ≤ w * 1 := mul_le_mul_of_nonneg_left hv hwR
        _ = w := mul_one w
    have hidx : 2 * (j - 1 + 1) + 1 = deg + 1 := by omega
    rw [hidx] at htr
    have htr' : |Real.sin (w * v) - Iv.sinPS (j - 1) (w * v)| ≤ w ^ (deg + 1) / ((deg + 1).factorial : ℝ) :=
      htr.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) habs_wv _) (by positivity))
    dsimp only [trigScaledTM]
    rw [Int.cast_add, add_div]
    calc |Real.sin (w * v) - evalZ S res.2.2.1.reverse v|
        = |(Real.sin (w * v) - Iv.sinPS (j - 1) (w * v)) + (Iv.sinPS (j - 1) (w * v) - evalZ S res.2.2.1.reverse v)| := by ring_nf
      _ ≤ _ + _ := abs_add_le _ _
      _ ≤ (res.2.2.2.2 : ℝ) / (S : ℝ) + ((max 0 (Iv.divPosNat (Iv.mul S res.1 ⟨wZ, wZ⟩) (deg + 1)).hi : ℤ) : ℝ) / (S : ℝ) := by
          linarith

theorem denotes_cosSinShift {S wZ : ℤ} (hS : 0 < S) {deg : ℕ}
    {ct0 st0 : TM} {cm sm : Iv} {m : ℝ}
    (hct_len : ct0.cs.length ≤ deg + 1) (hst_len : st0.cs.length ≤ deg + 1)
    (hct0 : ct0.Denotes S (fun v => Real.cos ((wZ : ℝ) / (S : ℝ) * v)))
    (hst0 : st0.Denotes S (fun v => Real.sin ((wZ : ℝ) / (S : ℝ) * v)))
    (hcm : cm.mem S (Real.cos m)) (hsm : sm.mem S (Real.sin m)) :
    let (ct, st) := cosSinShift S deg ct0 st0 cm sm
    ct.cs.length ≤ deg + 1 ∧ st.cs.length ≤ deg + 1 ∧
    ct.Denotes S (fun v => Real.cos (m + (wZ : ℝ) / (S : ℝ) * v)) ∧
    st.Denotes S (fun v => Real.sin (m + (wZ : ℝ) / (S : ℝ) * v)) := by
  have hcI := denotes_constIv hS hcm
  have hsI := denotes_constIv hS hsm
  have hcI_len : (constIv cm).cs.length ≤ deg + 1 := by simp [constIv]
  have hsI_len : (constIv sm).cs.length ≤ deg + 1 := by simp [constIv]
  have hm1 := denotes_mul hS hcI_len hct_len hcI hct0
  have hm2 := denotes_mul hS hsI_len hst_len hsI hst0
  have hm3 := denotes_mul hS hsI_len hct_len hsI hct0
  have hm4 := denotes_mul hS hcI_len hst_len hcI hst0
  dsimp only [cosSinShift]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (subList_length_le _ _).trans (max_le (by rw [mul_length]) (by rw [mul_length]))
  · exact (addList_length_le _ _).trans (max_le (by rw [mul_length]) (by rw [mul_length]))
  · have h := denotes_sub hm1 hm2
    intro v hv; simpa [Real.cos_add] using h v hv
  · have h := denotes_add hm3 hm4
    intro v hv; simpa [Real.sin_add] using h v hv

end TM

/-! ## 3. 通用分段归一化 ODE 验证器与实数可靠性定理 -/

structure SegCert where
  m : ℤ
  cm : Iv
  sm : Iv
  pLo : List ℤ
  pHi : List ℤ
deriving Repr, DecidableEq

/-- 给定共享的 `(ct0, st0)` 和 `uIv`、`wZ`，计算归一化域上 `(den, p̃'·den - w·num)` 的 TM。 -/
def odeCheckDenF (S : ℤ) (deg : ℕ) (uIv : Iv) (wZ : ℤ) (ct st : TM) (pcs : List ℤ) : TM × TM :=
  let Ut := TM.constIv uIv
  let Wt := TM.const wZ
  let one := TM.const S
  let two := TM.const (2 * S)
  let three := TM.const (3 * S)
  let p : TM := ⟨pcs, 0⟩
  let dp := TM.deriv pcs
  let p2 := TM.mul S deg p p
  let omp2 := TM.sub one p2
  let den := TM.sub
    (TM.add one (TM.mul S deg two p2))
    (TM.mul S deg Ut
      (TM.add (TM.mul S deg (TM.mul S deg three p) ct)
              (TM.mul S deg omp2 st)))
  let num := TM.mul S deg omp2
    (TM.sub one (TM.mul S deg Ut (TM.add (TM.mul S deg p ct) st)))
  (den, TM.sub (TM.mul S deg dp den) (TM.mul S deg Wt num))

theorem denotes_odeCheckDenF {S : ℤ} (hS : 0 < S) {deg : ℕ} {uIv : Iv} {wZ : ℤ}
    {U m : ℝ} {ct st : TM} {pcs : List ℤ}
    (hU : uIv.mem S U) (hp_len : pcs.length ≤ deg + 1)
    (hct_len : ct.cs.length ≤ deg + 1) (hst_len : st.cs.length ≤ deg + 1)
    (hct : ct.Denotes S (fun v => Real.cos (m + (wZ : ℝ) / (S : ℝ) * v)))
    (hst : st.Denotes S (fun v => Real.sin (m + (wZ : ℝ) / (S : ℝ) * v))) :
    let (den, F) := odeCheckDenF S deg uIv wZ ct st pcs
    den.Denotes S (fun v => DT.odeDen U (m + (wZ : ℝ) / (S : ℝ) * v) (evalZ S pcs v)) ∧
    F.Denotes S (fun v =>
      evalZ S (derivZ pcs) v * DT.odeDen U (m + (wZ : ℝ) / (S : ℝ) * v) (evalZ S pcs v) -
      ((wZ : ℝ) / (S : ℝ)) * DT.odeNum U (m + (wZ : ℝ) / (S : ℝ) * v) (evalZ S pcs v)) := by
  have hSRne : (S : ℝ) ≠ 0 := (by exact_mod_cast hS : (0 : ℝ) < (S : ℝ)).ne'
  have h1 := TM.denotes_const S S
  have h1' : (TM.const S).Denotes S (fun _ => (1 : ℝ)) := by simpa [div_self hSRne] using h1
  have h2' : (TM.const (2 * S)).Denotes S (fun _ => (2 : ℝ)) := by
    have := TM.denotes_const S (2 * S); convert this using 1; ext _; push_cast; field_simp [hSRne]
  have h3' : (TM.const (3 * S)).Denotes S (fun _ => (3 : ℝ)) := by
    have := TM.denotes_const S (3 * S); convert this using 1; ext _; push_cast; field_simp [hSRne]
  have hU' := TM.denotes_constIv hS hU
  have hW' := TM.denotes_const S wZ
  have hp' : (⟨pcs, 0⟩ : TM).Denotes S (evalZ S pcs) := fun v _ => by simp
  have hdp' := TM.denotes_deriv S pcs
  set Ut := TM.constIv uIv
  set Wt := TM.const wZ
  set one := TM.const S
  set two := TM.const (2 * S)
  set three := TM.const (3 * S)
  set p : TM := ⟨pcs, 0⟩
  set dp := TM.deriv pcs
  have hdp_len : dp.cs.length ≤ deg + 1 := (TM.derivZ_length_le pcs).trans hp_len
  have hU_len : Ut.cs.length ≤ deg + 1 := by simp [Ut, TM.constIv]
  have hW_len : Wt.cs.length ≤ deg + 1 := by simp [Wt, TM.const]
  have h1_len : one.cs.length ≤ deg + 1 := by simp [one, TM.const]
  have h2_len : two.cs.length ≤ deg + 1 := by simp [two, TM.const]
  have h3_len : three.cs.length ≤ deg + 1 := by simp [three, TM.const]
  set p2 := TM.mul S deg p p
  have hp2 := TM.denotes_mul hS hp_len hp_len hp' hp'
  have hp2_len : p2.cs.length ≤ deg + 1 := (TM.mul_length ..).le
  set omp2 := TM.sub one p2
  have homp2 := TM.denotes_sub h1' hp2
  have homp2_len : omp2.cs.length ≤ deg + 1 := (TM.subList_length_le _ _).trans (max_le h1_len hp2_len)
  set t3p := TM.mul S deg three p
  have h3p := TM.denotes_mul hS h3_len hp_len h3' hp'
  have h3p_len : t3p.cs.length ≤ deg + 1 := (TM.mul_length ..).le
  set t3pct := TM.mul S deg t3p ct
  have h3pct := TM.denotes_mul hS h3p_len hct_len h3p hct
  have h3pct_len : t3pct.cs.length ≤ deg + 1 := (TM.mul_length ..).le
  set tomp2st := TM.mul S deg omp2 st
  have homp2st := TM.denotes_mul hS homp2_len hst_len homp2 hst
  have homp2st_len : tomp2st.cs.length ≤ deg + 1 := (TM.mul_length ..).le
  set denIn := TM.add t3pct tomp2st
  have hden_in := TM.denotes_add h3pct homp2st
  have hden_in_len : denIn.cs.length ≤ deg + 1 := (TM.addList_length_le _ _).trans (max_le h3pct_len homp2st_len)
  set t2p2 := TM.mul S deg two p2
  have h2p2 := TM.denotes_mul hS h2_len hp2_len h2' hp2
  have h2p2_len : t2p2.cs.length ≤ deg + 1 := (TM.mul_length ..).le
  set denLhs := TM.add one t2p2
  have hden_lhs := TM.denotes_add h1' h2p2
  have hden_lhs_len : denLhs.cs.length ≤ deg + 1 := (TM.addList_length_le _ _).trans (max_le h1_len h2p2_len)
  set denRhs := TM.mul S deg Ut denIn
  have hden_rhs := TM.denotes_mul hS hU_len hden_in_len hU' hden_in
  have hden_rhs_len : denRhs.cs.length ≤ deg + 1 := (TM.mul_length ..).le
  set den := TM.sub denLhs denRhs
  have hden := TM.denotes_sub hden_lhs hden_rhs
  have hden_len : den.cs.length ≤ deg + 1 := (TM.subList_length_le _ _).trans (max_le hden_lhs_len hden_rhs_len)
  set pct := TM.mul S deg p ct
  have hpct := TM.denotes_mul hS hp_len hct_len hp' hct
  have hpct_len : pct.cs.length ≤ deg + 1 := (TM.mul_length ..).le
  set numIn1 := TM.add pct st
  have hnum_in1 := TM.denotes_add hpct hst
  have hnum_in1_len : numIn1.cs.length ≤ deg + 1 := (TM.addList_length_le _ _).trans (max_le hpct_len hst_len)
  set numIn2 := TM.sub one (TM.mul S deg Ut numIn1)
  have hnum_in2 := TM.denotes_sub h1' (TM.denotes_mul hS hU_len hnum_in1_len hU' hnum_in1)
  have hnum_in2_len : numIn2.cs.length ≤ deg + 1 :=
    (TM.subList_length_le _ _).trans (max_le h1_len (TM.mul_length ..).le)
  set num := TM.mul S deg omp2 numIn2
  have hnum := TM.denotes_mul hS homp2_len hnum_in2_len homp2 hnum_in2
  have hnum_len : num.cs.length ≤ deg + 1 := (TM.mul_length ..).le
  have hdpd := TM.denotes_mul hS hdp_len hden_len hdp' hden
  have hwnum := TM.denotes_mul hS hW_len hnum_len hW' hnum
  have hF := TM.denotes_sub hdpd hwnum
  refine ⟨?_, ?_⟩
  · intro v hv
    have h := hden v hv
    have heq : 1 + 2 * (evalZ S pcs v * evalZ S pcs v) -
        U * (3 * evalZ S pcs v * Real.cos (m + (wZ : ℝ) / (S : ℝ) * v) +
          (1 - evalZ S pcs v * evalZ S pcs v) * Real.sin (m + (wZ : ℝ) / (S : ℝ) * v)) =
        DT.odeDen U (m + (wZ : ℝ) / (S : ℝ) * v) (evalZ S pcs v) := by simp only [DT.odeDen]; ring
    simpa only [heq] using h
  · intro v hv
    have h := hF v hv
    have heq : evalZ S (derivZ pcs) v *
          (1 + 2 * (evalZ S pcs v * evalZ S pcs v) -
            U * (3 * evalZ S pcs v * Real.cos (m + (wZ : ℝ) / (S : ℝ) * v) +
              (1 - evalZ S pcs v * evalZ S pcs v) * Real.sin (m + (wZ : ℝ) / (S : ℝ) * v))) -
        (wZ : ℝ) / (S : ℝ) *
          ((1 - evalZ S pcs v * evalZ S pcs v) *
            (1 - U * (evalZ S pcs v * Real.cos (m + (wZ : ℝ) / (S : ℝ) * v) +
              Real.sin (m + (wZ : ℝ) / (S : ℝ) * v)))) =
        evalZ S (derivZ pcs) v * DT.odeDen U (m + (wZ : ℝ) / (S : ℝ) * v) (evalZ S pcs v) -
        (wZ : ℝ) / (S : ℝ) * DT.odeNum U (m + (wZ : ℝ) / (S : ℝ) * v) (evalZ S pcs v) := by
      simp only [DT.odeDen, DT.odeNum]; ring
    simpa only [heq] using h

/-- 单段 ODE 证书检查（分离谓词以避免 `simp` 重复展开大项）。 -/
def checkSegBool (S : ℤ) (deg nLo nHi : ℕ) (uIv : Iv) (wZ : ℤ) (ct0 st0 : TM) (sc : SegCert) : Bool :=
  let (ct, st) := TM.cosSinShift S deg ct0 st0 sc.cm sc.sm
  let (denLo, FLo) := odeCheckDenF S deg uIv wZ ct st sc.pLo
  let (denHi, FHi) := odeCheckDenF S deg uIv wZ ct st sc.pHi
  let cmRef := Iv.cosMacN S nLo nHi (Iv.ofIntScaled sc.m)
  let smRef := Iv.sinMacNegN S nLo nHi (Iv.ofIntScaled sc.m)
  (sc.pLo.length == deg + 1) && (sc.pHi.length == deg + 1) &&
  (sc.cm.lo ≤ cmRef.lo) && (cmRef.hi ≤ sc.cm.hi) &&
  (sc.sm.lo ≤ smRef.lo) && (smRef.hi ≤ sc.sm.hi) &&
  (sc.m ≤ 0) &&
  (TM.upperBound denLo < 0) &&
  (TM.upperBound denHi < 0) &&
  (0 < TM.lowerBound FLo) &&
  (TM.upperBound FHi < 0)

/-- 命题版单段证书条件（用 `let` 严格分离大项，杜绝 `whnf` 展开）。 -/
private theorem checkSegBool_spec {S : ℤ} {deg nLo nHi : ℕ} {uIv : Iv} {wZ : ℤ}
    {ct0 st0 : TM} {sc : SegCert}
    (hok : checkSegBool S deg nLo nHi uIv wZ ct0 st0 sc = true) :
    sc.pLo.length = deg + 1 ∧ sc.pHi.length = deg + 1 ∧
    sc.cm.lo ≤ (Iv.cosMacN S nLo nHi (Iv.ofIntScaled sc.m)).lo ∧
    (Iv.cosMacN S nLo nHi (Iv.ofIntScaled sc.m)).hi ≤ sc.cm.hi ∧
    sc.sm.lo ≤ (Iv.sinMacNegN S nLo nHi (Iv.ofIntScaled sc.m)).lo ∧
    (Iv.sinMacNegN S nLo nHi (Iv.ofIntScaled sc.m)).hi ≤ sc.sm.hi ∧
    sc.m ≤ 0 ∧
    (∀ ct st, (ct, st) = TM.cosSinShift S deg ct0 st0 sc.cm sc.sm →
      TM.upperBound (odeCheckDenF S deg uIv wZ ct st sc.pLo).1 < 0 ∧
      TM.upperBound (odeCheckDenF S deg uIv wZ ct st sc.pHi).1 < 0 ∧
      0 < TM.lowerBound (odeCheckDenF S deg uIv wZ ct st sc.pLo).2 ∧
      TM.upperBound (odeCheckDenF S deg uIv wZ ct st sc.pHi).2 < 0) := by
  unfold checkSegBool at hok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
  refine ⟨hok.1.1.1.1.1.1.1.1.1.1, hok.1.1.1.1.1.1.1.1.1.2,
    hok.1.1.1.1.1.1.1.1.2, hok.1.1.1.1.1.1.1.2,
    hok.1.1.1.1.1.1.2, hok.1.1.1.1.1.2,
    hok.1.1.1.1.2, ?_⟩
  intro ct st heq
  rw [← heq] at hok
  exact ⟨hok.1.1.1.2, hok.1.1.2, hok.1.2, hok.2⟩

set_option maxHeartbeats 800000 in
/-- **单段 ODE 严格上下解可靠性定理（零外部数值假设）**：
    对任意 `U ∈ uIv`、任意在 `[a, b] ⊆ [m - w, m + w]` 上满足 `HasDerivAt x (DT.odeR U g (x g)) g`
    且初值被 `[pLo, pHi]` 包裹的真实解 `x`，`x` 在 `[a, b]` 上处处被 `[pLo, pHi]` 严格包裹！ -/
theorem seg_bracket_sound {S : ℤ} (hS : 0 < S) {deg nLo nHi : ℕ}
    (hodd : nLo % 2 = 1) (heven : nHi % 2 = 0) (hle : nLo ≤ nHi)
    {uIv : Iv} {wZ : ℤ} (hw : 0 < wZ) {ct0 st0 : TM}
    (hct_len : ct0.cs.length ≤ deg + 1) (hst_len : st0.cs.length ≤ deg + 1)
    (hct0 : ct0.Denotes S (fun v => Real.cos ((wZ : ℝ) / (S : ℝ) * v)))
    (hst0 : st0.Denotes S (fun v => Real.sin ((wZ : ℝ) / (S : ℝ) * v)))
    {U : ℝ} (hU : uIv.mem S U) {sc : SegCert}
    (hok : checkSegBool S deg nLo nHi uIv wZ ct0 st0 sc = true)
    {x : ℝ → ℝ} {a b : ℝ}
    (ha_ge : ((sc.m - wZ : ℤ) : ℝ) / (S : ℝ) ≤ a)
    (hb_le : b ≤ ((sc.m + wZ : ℤ) : ℝ) / (S : ℝ))
    (hinitLo : evalZ S sc.pLo ((a - (sc.m : ℝ) / (S : ℝ)) / ((wZ : ℝ) / (S : ℝ))) ≤ x a)
    (hinitHi : x a ≤ evalZ S sc.pHi ((a - (sc.m : ℝ) / (S : ℝ)) / ((wZ : ℝ) / (S : ℝ))))
    (hx : ∀ g ∈ Icc a b, HasDerivAt x (DT.odeR U g (x g)) g) :
    ∀ g ∈ Icc a b,
      evalZ S sc.pLo ((g - (sc.m : ℝ) / (S : ℝ)) / ((wZ : ℝ) / (S : ℝ))) ≤ x g ∧
      x g ≤ evalZ S sc.pHi ((g - (sc.m : ℝ) / (S : ℝ)) / ((wZ : ℝ) / (S : ℝ))) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  set mR := (sc.m : ℝ) / (S : ℝ)
  set wR := (wZ : ℝ) / (S : ℝ)
  have hwR : 0 < wR := div_pos (by exact_mod_cast hw) hSR
  rcases checkSegBool_spec hok with ⟨hpl, hph, hcml, hcmh, hsml, hsmh, hm0, hbounds⟩
  rcases hbounds _ _ rfl with ⟨hdl, hdh, hfl, hfh⟩
  have hm_np : mR ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm0) hSR.le
  have hcm := Iv.mem_mono hS (Iv.mem_cosMacN hS hodd heven hle (Iv.mem_ofIntScaled S sc.m)) hcml hcmh
  have hsm := Iv.mem_mono hS (Iv.mem_sinMacNegN hS hodd heven hle hm_np (Iv.mem_ofIntScaled S sc.m)) hsml hsmh
  have hshift := TM.denotes_cosSinShift hS hct_len hst_len hct0 hst0 hcm hsm
  have hLo := denotes_odeCheckDenF hS hU hpl.le hshift.1 hshift.2.1 hshift.2.2.1 hshift.2.2.2
  have hHi := denotes_odeCheckDenF hS hU hph.le hshift.1 hshift.2.1 hshift.2.2.1 hshift.2.2.2
  have hv_bound : ∀ g ∈ Icc a b, |(g - mR) / wR| ≤ 1 := by
    intro g hg
    have h1 : ((sc.m - wZ : ℤ) : ℝ) / (S : ℝ) = mR - wR := by dsimp [mR, wR]; push_cast; ring
    have h2 : ((sc.m + wZ : ℤ) : ℝ) / (S : ℝ) = mR + wR := by dsimp [mR, wR]; push_cast; ring
    rw [abs_div, abs_of_pos hwR, div_le_one hwR, abs_le]
    constructor <;> linarith [hg.1, hg.2]
  have hlo_ineq : ∀ g ∈ Icc a b,
      evalZ S (derivZ sc.pLo) ((g - mR) / wR) / wR <
        DT.odeR U g (evalZ S sc.pLo ((g - mR) / wR)) := by
    intro g hg
    set v := (g - mR) / wR
    have hv := hv_bound g hg
    have hgv : mR + wR * v = g := by dsimp [v]; field_simp [hwR.ne']; ring
    have hden_neg : DT.odeDen U g (evalZ S sc.pLo v) < 0 := by
      have hub := TM.le_upperBound hS hLo.1 hv
      rw [hgv] at hub
      exact lt_of_le_of_lt hub (div_neg_of_neg_of_pos (by exact_mod_cast hdl) hSR)
    have hF_pos : 0 < evalZ S (derivZ sc.pLo) v * DT.odeDen U g (evalZ S sc.pLo v) -
        wR * DT.odeNum U g (evalZ S sc.pLo v) := by
      have hlb := TM.lowerBound_le hS hLo.2 hv
      rw [hgv] at hlb
      exact lt_of_lt_of_le (div_pos (by exact_mod_cast hfl) hSR) hlb
    rw [DT.odeR, lt_div_iff_of_neg hden_neg]
    have hrew : evalZ S (derivZ sc.pLo) v / wR * DT.odeDen U g (evalZ S sc.pLo v) =
        evalZ S (derivZ sc.pLo) v * DT.odeDen U g (evalZ S sc.pLo v) / wR := by ring
    rw [hrew, lt_div_iff₀ hwR]
    linarith
  have hhi_ineq : ∀ g ∈ Icc a b,
      DT.odeR U g (evalZ S sc.pHi ((g - mR) / wR)) <
        evalZ S (derivZ sc.pHi) ((g - mR) / wR) / wR := by
    intro g hg
    set v := (g - mR) / wR
    have hv := hv_bound g hg
    have hgv : mR + wR * v = g := by dsimp [v]; field_simp [hwR.ne']; ring
    have hden_neg : DT.odeDen U g (evalZ S sc.pHi v) < 0 := by
      have hub := TM.le_upperBound hS hHi.1 hv
      rw [hgv] at hub
      exact lt_of_le_of_lt hub (div_neg_of_neg_of_pos (by exact_mod_cast hdh) hSR)
    have hF_neg : evalZ S (derivZ sc.pHi) v * DT.odeDen U g (evalZ S sc.pHi v) -
        wR * DT.odeNum U g (evalZ S sc.pHi v) < 0 := by
      have hub := TM.le_upperBound hS hHi.2 hv
      rw [hgv] at hub
      exact lt_of_le_of_lt hub (div_neg_of_neg_of_pos (by exact_mod_cast hfh) hSR)
    rw [DT.odeR, div_lt_iff_of_neg hden_neg]
    have hrew : evalZ S (derivZ sc.pHi) v / wR * DT.odeDen U g (evalZ S sc.pHi v) =
        evalZ S (derivZ sc.pHi) v * DT.odeDen U g (evalZ S sc.pHi v) / wR := by ring
    rw [hrew, div_lt_iff₀ hwR]
    linarith
  have hv_deriv : ∀ g : ℝ, HasDerivAt (fun t => (t - mR) / wR) (1 / wR) g := fun g =>
    ((hasDerivAt_id g).sub (hasDerivAt_const g mR)).div_const wR |>.congr_deriv (by ring)
  have hpLo_d : ∀ g ∈ Icc a b,
      HasDerivAt (fun t => evalZ S sc.pLo ((t - mR) / wR))
        (evalZ S (derivZ sc.pLo) ((g - mR) / wR) / wR) g := fun g _ =>
    (HasDerivAt.comp g (hasDerivAt_evalZ S sc.pLo ((g - mR) / wR)) (hv_deriv g)).congr_deriv (by ring)
  have hpHi_d : ∀ g ∈ Icc a b,
      HasDerivAt (fun t => evalZ S sc.pHi ((t - mR) / wR))
        (evalZ S (derivZ sc.pHi) ((g - mR) / wR) / wR) g := fun g _ =>
    (HasDerivAt.comp g (hasDerivAt_evalZ S sc.pHi ((g - mR) / wR)) (hv_deriv g)).congr_deriv (by ring)
  intro g hg
  exact ⟨DT.Anchored19.ode_lower_strict_Icc hinitLo hx hpLo_d hlo_ineq g hg,
         DT.Anchored19.ode_upper_strict_Icc hinitHi hx hpHi_d hhi_ineq g hg⟩

/-- 区间 `[zLo, zHi]` 上的目标角估值可靠引理：直接导出 `x z ∈ [valLo, valHi]`。 -/
theorem eval_bracket_on_iv_sound {S : ℤ} (hS : 0 < S) {wZ : ℤ} (hw : 0 < wZ)
    {sc : SegCert} {x : ℝ → ℝ} {a b z : ℝ} {zIv : Iv}
    (hz : zIv.mem S z) (hz_ab : z ∈ Icc a b)
    (hbr : ∀ g ∈ Icc a b,
      evalZ S sc.pLo ((g - (sc.m : ℝ) / (S : ℝ)) / ((wZ : ℝ) / (S : ℝ))) ≤ x g ∧
      x g ≤ evalZ S sc.pHi ((g - (sc.m : ℝ) / (S : ℝ)) / ((wZ : ℝ) / (S : ℝ)))) :
    let vIv : Iv := ⟨fdivBy ((zIv.lo - sc.m) * S) wZ, cdivBy ((zIv.hi - sc.m) * S) wZ⟩
    ((evalZIv S sc.pLo vIv).lo : ℝ) / (S : ℝ) ≤ x z ∧
    x z ≤ ((evalZIv S sc.pHi vIv).hi : ℝ) / (S : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hwZ_pos : (0 : ℤ) < wZ := hw
  have hwR : (0 : ℝ) < (wZ : ℝ) := by exact_mod_cast hw
  set v := (z - (sc.m : ℝ) / (S : ℝ)) / ((wZ : ℝ) / (S : ℝ))
  have hv_mem : (⟨fdivBy ((zIv.lo - sc.m) * S) wZ, cdivBy ((zIv.hi - sc.m) * S) wZ⟩ : Iv).mem S v := by
    constructor
    · refine (div_le_div_of_nonneg_right (fdivBy_le hwZ_pos) hSR.le).trans ?_
      dsimp [v]
      rw [Int.cast_mul, Int.cast_sub, div_div, div_le_div_iff₀ (mul_pos hwR hSR) (div_pos hwR hSR)]
      have h1 := hz.1
      have : (zIv.lo : ℝ) - (sc.m : ℝ) ≤ (z - (sc.m : ℝ) / (S : ℝ)) * (S : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right h1 hSR.le
        rw [div_mul_cancel₀ _ hSR.ne'] at hm
        have hsm : (sc.m : ℝ) / (S : ℝ) * (S : ℝ) = (sc.m : ℝ) := div_mul_cancel₀ _ hSR.ne'
        linarith
      calc ((zIv.lo : ℝ) - (sc.m : ℝ)) * (S : ℝ) * ((wZ : ℝ) / (S : ℝ))
          = ((zIv.lo : ℝ) - (sc.m : ℝ)) * (wZ : ℝ) := by field_simp [hSR.ne']
        _ ≤ ((z - (sc.m : ℝ) / (S : ℝ)) * (S : ℝ)) * (wZ : ℝ) := mul_le_mul_of_nonneg_right this hwR.le
        _ = (z - (sc.m : ℝ) / (S : ℝ)) * ((wZ : ℝ) * (S : ℝ)) := by ring
    · refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdivBy hwZ_pos) hSR.le)
      dsimp [v]
      rw [Int.cast_mul, Int.cast_sub, div_div, div_le_div_iff₀ (div_pos hwR hSR) (mul_pos hwR hSR)]
      have h2 := hz.2
      have : (z - (sc.m : ℝ) / (S : ℝ)) * (S : ℝ) ≤ (zIv.hi : ℝ) - (sc.m : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right h2 hSR.le
        rw [div_mul_cancel₀ _ hSR.ne'] at hm
        have hsm : (sc.m : ℝ) / (S : ℝ) * (S : ℝ) = (sc.m : ℝ) := div_mul_cancel₀ _ hSR.ne'
        linarith
      calc (z - (sc.m : ℝ) / (S : ℝ)) * ((wZ : ℝ) * (S : ℝ))
          = ((z - (sc.m : ℝ) / (S : ℝ)) * (S : ℝ)) * (wZ : ℝ) := by ring
        _ ≤ ((zIv.hi : ℝ) - (sc.m : ℝ)) * (wZ : ℝ) := mul_le_mul_of_nonneg_right this hwR.le
        _ = ((zIv.hi : ℝ) - (sc.m : ℝ)) * (S : ℝ) * ((wZ : ℝ) / (S : ℝ)) := by field_simp [hSR.ne']
  have hlo := (mem_evalZIv hS sc.pLo _ hv_mem).1
  have hhi := (mem_evalZIv hS sc.pHi _ hv_mem).2
  have hb := hbr z hz_ab
  exact ⟨hlo.trans hb.1, hb.2.trans hhi⟩

/-! ## 4. 通用多段链可靠性与真实 `ULo` / `UHi` `10⁻²⁶` 级端点紧包围 -/

/-- 相邻两段单调衔接布尔检查（右端点 `v = +1` 与左端点 `v = -1`）。 -/
def checkLinkBool (S : ℤ) (wZ : ℤ) (a b : SegCert) : Bool :=
  (a.m + wZ == b.m - wZ) &&
  ((evalZIv S b.pLo ⟨-S, -S⟩).hi ≤ (evalZIv S a.pLo ⟨S, S⟩).lo) &&
  ((evalZIv S a.pHi ⟨S, S⟩).hi ≤ (evalZIv S b.pHi ⟨-S, -S⟩).lo)

/-- 首段初值盒覆盖与严格包裹检查（针对任意 `X ∈ [XLoZ/S, XHiZ/S]`、`x(-X) ∈ [x0LoZ/S, x0HiZ/S]`）。 -/
def checkInitBool (S wZ : ℤ) (s0 : SegCert) (XLoZ XHiZ x0LoZ x0HiZ : ℤ) : Bool :=
  let v0Iv : Iv := ⟨fdivBy ((-XHiZ - s0.m) * S) wZ, cdivBy ((-XLoZ - s0.m) * S) wZ⟩
  (s0.m - wZ ≤ -XHiZ) && (-XLoZ ≤ s0.m + wZ) &&
  ((evalZIv S s0.pLo v0Iv).hi ≤ x0LoZ) &&
  (x0HiZ ≤ (evalZIv S s0.pHi v0Iv).lo)

/-- 目标角区间 `z ∈ [zLoZ/S, zHiZ/S]` 的归一化 Horner 上下界。 -/
def evalTargetBounds (S wZ : ℤ) (sc : SegCert) (zLoZ zHiZ : ℤ) : Iv :=
  let vIv : Iv := ⟨fdivBy ((zLoZ - sc.m) * S) wZ, cdivBy ((zHiZ - sc.m) * S) wZ⟩
  ⟨(evalZIv S sc.pLo vIv).lo, (evalZIv S sc.pHi vIv).hi⟩

/-- 通用多段链可靠性定理：对任意非空段列表 `segs : List SegCert`、任意 `U ∈ uIv`、
    任意覆盖 `[a, b]` 的 `segs` 与满足 `HasDerivAt x (DT.odeR U g (x g)) g` 的真实解 `x`，
    逐段严格成立 `evalZ S sc.pLo ((g - m)/w) ≤ x g ≤ evalZ S sc.pHi ((g - m)/w)`。 -/
theorem chain_bracket_sound {S : ℤ} (hS : 0 < S) {deg nLo nHi : ℕ}
    (hodd : nLo % 2 = 1) (heven : nHi % 2 = 0) (hle : nLo ≤ nHi)
    {uIv : Iv} {wZ : ℤ} (hw : 0 < wZ) {ct0 st0 : TM}
    (hct_len : ct0.cs.length ≤ deg + 1) (hst_len : st0.cs.length ≤ deg + 1)
    (hct0 : ct0.Denotes S (fun v => Real.cos ((wZ : ℝ) / (S : ℝ) * v)))
    (hst0 : st0.Denotes S (fun v => Real.sin ((wZ : ℝ) / (S : ℝ) * v)))
    {U : ℝ} (hU : uIv.mem S U)
    {segs : List SegCert} {N : ℕ} (hlen : segs.length = N) (hN : 0 < N)
    (hsegs : ∀ i : ℕ, i < N → ∀ sc, segs[i]? = some sc →
      checkSegBool S deg nLo nHi uIv wZ ct0 st0 sc = true)
    (hlinks : ∀ i : ℕ, i + 1 < N → ∀ a b, segs[i]? = some a → segs[i + 1]? = some b →
      checkLinkBool S wZ a b = true)
    {x : ℝ → ℝ} {a b : ℝ}
    (h0_cov : ∀ s0, segs[0]? = some s0 →
      ((s0.m - wZ : ℤ) : ℝ) / (S : ℝ) ≤ a ∧ a ≤ ((s0.m + wZ : ℤ) : ℝ) / (S : ℝ) ∧
      evalZ S s0.pLo ((a - (s0.m : ℝ) / (S : ℝ)) / ((wZ : ℝ) / (S : ℝ))) ≤ x a ∧
      x a ≤ evalZ S s0.pHi ((a - (s0.m : ℝ) / (S : ℝ)) / ((wZ : ℝ) / (S : ℝ))))
    (_ha_le_b : a ≤ b)
    (hx : ∀ g ∈ Icc a b, HasDerivAt x (DT.odeR U g (x g)) g) :
    ∀ i : ℕ, i < N → ∀ sc, segs[i]? = some sc →
      ∀ g ∈ Icc (max a (((sc.m - wZ : ℤ) : ℝ) / (S : ℝ)))
                (min b (((sc.m + wZ : ℤ) : ℝ) / (S : ℝ))),
        evalZ S sc.pLo ((g - (sc.m : ℝ) / (S : ℝ)) / ((wZ : ℝ) / (S : ℝ))) ≤ x g ∧
        x g ≤ evalZ S sc.pHi ((g - (sc.m : ℝ) / (S : ℝ)) / ((wZ : ℝ) / (S : ℝ))) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hSne : (S : ℝ) ≠ 0 := hSR.ne'
  set wR := (wZ : ℝ) / (S : ℝ)
  have hwR : 0 < wR := div_pos (by exact_mod_cast hw) hSR
  have hneg1 : (⟨-S, -S⟩ : Iv).mem S (-1) := by
    simp [Iv.mem, neg_div, div_self hSne]
  have hpos1 : (⟨S, S⟩ : Iv).mem S 1 := by
    simp [Iv.mem, div_self hSne]
  intro i
  induction i with
  | zero =>
    intro hi sc hsc g hg
    obtain ⟨ha_ge, _, hinitLo, hinitHi⟩ := h0_cov sc hsc
    have hmax_eq : max a (((sc.m - wZ : ℤ) : ℝ) / (S : ℝ)) = a := max_eq_left ha_ge
    rw [hmax_eq] at hg
    have hb_seg := seg_bracket_sound hS hodd heven hle hw hct_len hst_len hct0 hst0 hU
      (hsegs 0 hi sc hsc) ha_ge (min_le_right _ _) hinitLo hinitHi
      (fun t ht => hx t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩)
    exact hb_seg g hg
  | succ i ih =>
    intro hi sc hsc g hg
    have hilen : i < segs.length := by omega
    obtain ⟨prev, hprev⟩ : ∃ prev, segs[i]? = some prev := ⟨segs[i], List.getElem?_eq_getElem hilen⟩
    have hlink := hlinks i hi prev sc hprev hsc
    unfold checkLinkBool at hlink
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlink
    rcases hlink with ⟨⟨hjoin, hlo_lk⟩, hhi_lk⟩
    set pt := ((prev.m + wZ : ℤ) : ℝ) / (S : ℝ)
    have hpt_eq : ((sc.m - wZ : ℤ) : ℝ) / (S : ℝ) = pt := by
      dsimp [pt]; rw [hjoin]
    by_cases hpt_le_b : pt ≤ b
    · by_cases hpt_ge_a : a ≤ pt
      · have hprev_at : evalZ S prev.pLo ((pt - (prev.m : ℝ) / (S : ℝ)) / wR) ≤ x pt ∧
            x pt ≤ evalZ S prev.pHi ((pt - (prev.m : ℝ) / (S : ℝ)) / wR) := by
          have hprev_lo_a : ((prev.m - wZ : ℤ) : ℝ) / (S : ℝ) ≤ pt := by
            have : (prev.m - wZ : ℤ) ≤ prev.m + wZ := by omega
            exact div_le_div_of_nonneg_right (by exact_mod_cast this) hSR.le
          have hmax_le : max a (((prev.m - wZ : ℤ) : ℝ) / (S : ℝ)) ≤ pt := max_le hpt_ge_a hprev_lo_a
          have hmin_ge : pt ≤ min b (((prev.m + wZ : ℤ) : ℝ) / (S : ℝ)) := le_min hpt_le_b le_rfl
          exact ih (by omega) prev hprev pt ⟨hmax_le, hmin_ge⟩
        have hv_prev : (pt - (prev.m : ℝ) / (S : ℝ)) / wR = 1 := by
          dsimp [pt, wR]; push_cast; field_simp [hSne, hwR.ne']; ring
        have hv_sc : (pt - (sc.m : ℝ) / (S : ℝ)) / wR = -1 := by
          dsimp [pt, wR]; rw [hjoin]; push_cast; field_simp [hSne, hwR.ne']; ring
        rw [hv_prev] at hprev_at
        have hinitLo : evalZ S sc.pLo ((pt - (sc.m : ℝ) / (S : ℝ)) / wR) ≤ x pt := by
          rw [hv_sc]
          have hm1 := (mem_evalZIv hS sc.pLo ⟨-S, -S⟩ hneg1).2
          have hm2 := (mem_evalZIv hS prev.pLo ⟨S, S⟩ hpos1).1
          have hleR : ((evalZIv S sc.pLo ⟨-S, -S⟩).hi : ℝ) / (S : ℝ) ≤
              ((evalZIv S prev.pLo ⟨S, S⟩).lo : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hlo_lk) hSR.le
          linarith [hprev_at.1]
        have hinitHi : x pt ≤ evalZ S sc.pHi ((pt - (sc.m : ℝ) / (S : ℝ)) / wR) := by
          rw [hv_sc]
          have hm1 := (mem_evalZIv hS prev.pHi ⟨S, S⟩ hpos1).2
          have hm2 := (mem_evalZIv hS sc.pHi ⟨-S, -S⟩ hneg1).1
          have hleR : ((evalZIv S prev.pHi ⟨S, S⟩).hi : ℝ) / (S : ℝ) ≤
              ((evalZIv S sc.pHi ⟨-S, -S⟩).lo : ℝ) / (S : ℝ) :=
            div_le_div_of_nonneg_right (by exact_mod_cast hhi_lk) hSR.le
          linarith [hprev_at.2]
        have hmax_eq : max a (((sc.m - wZ : ℤ) : ℝ) / (S : ℝ)) = pt := by
          rw [hpt_eq, max_eq_right hpt_ge_a]
        rw [hmax_eq] at hg
        have hb_seg := seg_bracket_sound hS hodd heven hle hw hct_len hst_len hct0 hst0 hU
          (hsegs (i + 1) hi sc hsc) hpt_eq.le (min_le_right _ _) hinitLo hinitHi
          (fun t ht => hx t ⟨hpt_ge_a.trans ht.1, ht.2.trans (min_le_left _ _)⟩)
        exact hb_seg g hg
      · -- Case a > pt: impossible because a ≤ s0.m + wZ ≤ prev.m + wZ = pt
        exfalso
        have hmono_end : ∀ k : ℕ, k < N → ∀ s0 sk, segs[0]? = some s0 → segs[k]? = some sk →
            s0.m + wZ ≤ sk.m + wZ := by
          intro k; induction k with
          | zero => intro _ s0 sk h0 hk; rw [h0] at hk; cases hk; omega
          | succ k ihk =>
            intro hkN s0 sk h0 hk
            have hklen : k < segs.length := by omega
            obtain ⟨pk, hpk⟩ : ∃ pk, segs[k]? = some pk := ⟨segs[k], List.getElem?_eq_getElem hklen⟩
            have hlk := hlinks k hkN pk sk hpk hk
            unfold checkLinkBool at hlk
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlk
            have hprev_le := ihk (by omega) s0 pk h0 hpk
            omega
        have h0len : 0 < segs.length := by omega
        obtain ⟨s0, hs0⟩ : ∃ s0, segs[0]? = some s0 := ⟨segs[0], List.getElem?_eq_getElem h0len⟩
        have hs0_le := hmono_end i (by omega) s0 prev hs0 hprev
        have ha_hi := (h0_cov s0 hs0).2.1
        have hpt_ge : ((s0.m + wZ : ℤ) : ℝ) / (S : ℝ) ≤ pt :=
          div_le_div_of_nonneg_right (by exact_mod_cast hs0_le) hSR.le
        linarith
    · -- Case b < pt: interval Icc (max a pt) (min b ...) is empty
      exfalso
      have h1 : pt ≤ g := by rw [← hpt_eq]; exact (le_max_right _ _).trans hg.1
      have h2 : g ≤ b := hg.2.trans (min_le_left _ _)
      linarith

/-- 由 `checkInitBool` 直接导出 `chain_bracket_sound` 所需的首段覆盖前提。 -/
theorem init_cov_of_checkInitBool {S wZ : ℤ} (hS : 0 < S) (hw : 0 < wZ)
    {s0 : SegCert} {XLoZ XHiZ x0LoZ x0HiZ : ℤ}
    (hok : checkInitBool S wZ s0 XLoZ XHiZ x0LoZ x0HiZ = true)
    {X : ℝ} (hX : (XLoZ : ℝ) / (S : ℝ) ≤ X ∧ X ≤ (XHiZ : ℝ) / (S : ℝ))
    {x : ℝ → ℝ} (hx0 : (x0LoZ : ℝ) / (S : ℝ) ≤ x (-X) ∧ x (-X) ≤ (x0HiZ : ℝ) / (S : ℝ)) :
    ((s0.m - wZ : ℤ) : ℝ) / (S : ℝ) ≤ -X ∧ -X ≤ ((s0.m + wZ : ℤ) : ℝ) / (S : ℝ) ∧
    evalZ S s0.pLo ((-X - (s0.m : ℝ) / (S : ℝ)) / ((wZ : ℝ) / (S : ℝ))) ≤ x (-X) ∧
    x (-X) ≤ evalZ S s0.pHi ((-X - (s0.m : ℝ) / (S : ℝ)) / ((wZ : ℝ) / (S : ℝ))) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hwR : (0 : ℝ) < (wZ : ℝ) := by exact_mod_cast hw
  unfold checkInitBool at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨hlo, hhi⟩, hpLo⟩, hpHi⟩
  have hnegX : (⟨-XHiZ, -XLoZ⟩ : Iv).mem S (-X) := by
    constructor <;> (rw [Int.cast_neg, neg_div]; linarith [hX.1, hX.2])
  have hv_mem : (⟨fdivBy ((-XHiZ - s0.m) * S) wZ, cdivBy ((-XLoZ - s0.m) * S) wZ⟩ : Iv).mem S
      ((-X - (s0.m : ℝ) / (S : ℝ)) / ((wZ : ℝ) / (S : ℝ))) := by
    constructor
    · refine (div_le_div_of_nonneg_right (fdivBy_le hw) hSR.le).trans ?_
      rw [Int.cast_mul, Int.cast_sub, div_div, div_le_div_iff₀ (mul_pos hwR hSR) (div_pos hwR hSR)]
      have hsub : ((-XHiZ : ℤ) : ℝ) - (s0.m : ℝ) ≤ (-X - (s0.m : ℝ) / (S : ℝ)) * (S : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hnegX.1 hSR.le
        rw [div_mul_cancel₀ _ hSR.ne'] at hm
        have hsm : (s0.m : ℝ) / (S : ℝ) * (S : ℝ) = (s0.m : ℝ) := div_mul_cancel₀ _ hSR.ne'
        linarith
      calc (((-XHiZ : ℤ) : ℝ) - (s0.m : ℝ)) * (S : ℝ) * ((wZ : ℝ) / (S : ℝ))
          = (((-XHiZ : ℤ) : ℝ) - (s0.m : ℝ)) * (wZ : ℝ) := by field_simp [hSR.ne']
        _ ≤ ((-X - (s0.m : ℝ) / (S : ℝ)) * (S : ℝ)) * (wZ : ℝ) := mul_le_mul_of_nonneg_right hsub hwR.le
        _ = (-X - (s0.m : ℝ) / (S : ℝ)) * ((wZ : ℝ) * (S : ℝ)) := by ring
    · refine le_trans ?_ (div_le_div_of_nonneg_right (le_cdivBy hw) hSR.le)
      rw [Int.cast_mul, Int.cast_sub, div_div, div_le_div_iff₀ (div_pos hwR hSR) (mul_pos hwR hSR)]
      have hsub : (-X - (s0.m : ℝ) / (S : ℝ)) * (S : ℝ) ≤ ((-XLoZ : ℤ) : ℝ) - (s0.m : ℝ) := by
        have hm := mul_le_mul_of_nonneg_right hnegX.2 hSR.le
        rw [div_mul_cancel₀ _ hSR.ne'] at hm
        have hsm : (s0.m : ℝ) / (S : ℝ) * (S : ℝ) = (s0.m : ℝ) := div_mul_cancel₀ _ hSR.ne'
        linarith
      calc (-X - (s0.m : ℝ) / (S : ℝ)) * ((wZ : ℝ) * (S : ℝ))
          = ((-X - (s0.m : ℝ) / (S : ℝ)) * (S : ℝ)) * (wZ : ℝ) := by ring
        _ ≤ (((-XLoZ : ℤ) : ℝ) - (s0.m : ℝ)) * (wZ : ℝ) := mul_le_mul_of_nonneg_right hsub hwR.le
        _ = (((-XLoZ : ℤ) : ℝ) - (s0.m : ℝ)) * (S : ℝ) * ((wZ : ℝ) / (S : ℝ)) := by field_simp [hSR.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : ((s0.m - wZ : ℤ) : ℝ) / (S : ℝ) ≤ ((-XHiZ : ℤ) : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlo) hSR.le
    exact h1.trans hnegX.1
  · have h2 : ((-XLoZ : ℤ) : ℝ) / (S : ℝ) ≤ ((s0.m + wZ : ℤ) : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hhi) hSR.le
    exact hnegX.2.trans h2
  · have hm := (mem_evalZIv hS s0.pLo _ hv_mem).2
    have hleR : ((evalZIv S s0.pLo _).hi : ℝ) / (S : ℝ) ≤ (x0LoZ : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hpLo) hSR.le
    exact hm.trans (hleR.trans hx0.1)
  · have hm := (mem_evalZIv hS s0.pHi _ hv_mem).1
    have hleR : (x0HiZ : ℝ) / (S : ℝ) ≤ ((evalZIv S s0.pHi _).lo : ℝ) / (S : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hpHi) hSR.le
    exact (hx0.2.trans hleR).trans hm

/-! ### 4.1 共享常量（`S = 10³⁸`, `deg = 24`, `w = 0.018967`, `12` 段） -/

def S20 : ℤ := 100000000000000000000000000000000000000
def DEG20 : ℕ := 24
def MAC_LO : ℕ := 17
def MAC_HI : ℕ := 18
def wZ20 : ℤ := 1896700000000000000000000000000000000
def ct0_20 : TM := (TM.trigScaledTM S20 wZ20 DEG20).1
def st0_20 : TM := (TM.trigScaledTM S20 wZ20 DEG20).2

private theorem S20_pos : (0 : ℤ) < S20 := by decide
private theorem wZ20_pos : (0 : ℤ) < wZ20 := by decide
private theorem wZ20_le : wZ20 ≤ S20 := by decide

private theorem trig20_sound :
    ct0_20.cs.length ≤ DEG20 + 1 ∧ st0_20.cs.length ≤ DEG20 + 1 ∧
    ct0_20.Denotes S20 (fun v => Real.cos ((wZ20 : ℝ) / (S20 : ℝ) * v)) ∧
    st0_20.Denotes S20 (fun v => Real.sin ((wZ20 : ℝ) / (S20 : ℝ) * v)) := by
  have h := TM.denotes_trigScaledTM S20_pos wZ20_pos.le wZ20_le (deg := DEG20) (by decide) (by decide)
  exact ⟨h.1.le, h.2.1.le, h.2.2.1, h.2.2.2⟩

/-! ### 4.2 端点 `ulo`（对应 `DT.Anchored19.ULoR`，12 段覆盖 `[-X, G]`） -/
def ulo_uZ : ℤ := 159349860184618149760000000000000000000
def ulo_uIv : Iv := ⟨ulo_uZ, ulo_uZ⟩
def ulo_XLoZ : ℤ := 73908513321516064165531208767287340401
def ulo_XHiZ : ℤ := 73908513321516064165531208767487340402
def ulo_x0LoZ : ℤ := 87683692369486881576224319144994637166
def ulo_x0HiZ : ℤ := 87683692369486881576224319145194637167
def ulo_HLoZ : ℤ := -39898726485124003366976948508845920431
def ulo_HHiZ : ℤ := -39898726485124003366976948508645920430
def ulo_GZ : ℤ := -28390762454500000000000000000000000000
def ulo_xHLoZ : ℤ := 63523474785568437174146036060116144363
def ulo_xHHiZ : ℤ := 63523474785568437174146036117462992257
def ulo_xGLoZ : ℤ := 56116097107346136230880973816314647375
def ulo_xGHiZ : ℤ := 56116097107346136230880974048246979029

def ulo_segs : List SegCert := [
  { m := -72011813321516064166000000000000000000,
    cm := ⟨75172782866385244380673235319369015952, 75172782866385244380673235319369015970⟩,
    sm := ⟨-65947348059821913066980333861586889593, -65947348059821913066980333861586889575⟩,
    pLo := [86229498841229668872675457871311101636, -1447027343307269586553326342344741239, 7111984028299122237113741273669963, -54039066398079995908712177609962, 167078158914814269500716424407, 4864208445305623316700111492, -331584629091759685115106529, 25049987837560652490624810, -1902409559313035120882776, 153536110548540049943285, -12789896303602234509778, 1096314999507292585306, -96125133117153908521, 8590043522386352721, -780059727444812125, 71819105268048508, -6691659589557012, 630030411435357, -59867261578463, 5735520261008, -553525132129, 53773054186, -5255113581, 516361639, -50988877],
    pHi := [86229498841229668872675457872200840594, -1447027343307269586553326341810074423, 7111984028299122237113741283937939, -54039066398079995908712177609962, 167078158914814269500716424407, 4864208445305623316700111492, -331584629091759685115106529, 25049987837560652490624810, -1902409559313035120882776, 153536110548540049943285, -12789896303602234509778, 1096314999507292585306, -96125133117153908521, 8590043522386352721, -780059727444812125, 71819105268048508, -6691659589557012, 630030411435357, -59867261578463, 5735520261008, -553525132129, 53773054186, -5255113581, 516361639, -50988877] },
  { m := -68218413321516064166000000000000000000,
    cm := ⟨77619749743318814056639549029507614757, 77619749743318814056639549029507614775⟩,
    sm := ⟨-63048984526196446103607106651214801999, -63048984526196446103607106651214801981⟩,
    pLo := [83363462588667744502237261975973853320, -1419222194444378666184452051411228167, 6792083072226022580142854347112724, -52549640973144712417576774426765, 201192258090039282979617034405, 2368378749383583040729222189, -121800306219057737026371417, 8484071814300522796591342, -508326251234980941087937, 34081292632732210861437, -2322630213396605699576, 163520741474074370840, -11760662240602480821, 862152763997301067, -64213353346573895, 4848462383628118, -370445931703205, 28598823768863, -2228156013204, 175015591870, -13847473441, 1102837326, -88354549, 7116872, -576088],
    pHi := [83363462588667744502237261977802315198, -1419222194444378666184452050985061723, 6792083072226022580142854387664292, -52549640973144712417576774426765, 201192258090039282979617034405, 2368378749383583040729222189, -121800306219057737026371417, 8484071814300522796591342, -508326251234980941087937, 34081292632732210861437, -2322630213396605699576, 163520741474074370840, -11760662240602480821, 862152763997301067, -64213353346573895, 4848462383628118, -370445931703205, 28598823768863, -2228156013204, 175015591870, -13847473441, 1102837326, -88354549, 7116872, -576088] },
  { m := -64425013321516064166000000000000000000,
    cm := ⟨79955036097387399643236546077572749956, 79955036097387399643236546077572749974⟩,
    sm := ⟨-60059905117020272409515298431086319886, -60059905117020272409515298431086319868⟩,
    pLo := [80551769422980329713107204051252664320, -1392677850261690315756520068747209690, 6481779003400537907785142749548168, -50860862307816849180702811776070, 219486119397675333607103092867, 1445558301352104093007037110, -42985258843384028757487675, 3666907318370187756261070, -164017280500323320945446, 9799707352609439072452, -557259241515067209213, 33450488517683677892, -2037019961121130178, 126666402463095532, -7997046965427871, 511859803236238, -33148526767592, 2168970713801, -143216140778, 9533303216, -639204687, 43138855, -2928606, 199887, -13710],
    pHi := [80551769422980329713107204054156687004, -1392677850261690315756520068073949368, 6481779003400537907785142814057332, -50860862307816849180702811776070, 219486119397675333607103092867, 1445558301352104093007037110, -42985258843384028757487675, 3666907318370187756261070, -164017280500323320945446, 9799707352609439072452, -557259241515067209213, 33450488517683677892, -2037019961121130178, 126666402463095532, -7997046965427871, 511859803236238, -33148526767592, 2168970713801, -143216140778, 9533303216, -639204687, 43138855, -2928606, 199887, -13710] },
  { m := -60631613321516064166000000000000000000,
    cm := ⟨82175281881670928570908501293620793031, 82175281881670928570908501293620793049⟩,
    sm := ⟨-56984410566995651016494128860065896839, -56984410566995651016494128860065896821⟩,
    pLo := [77791937507288691752618106399616962752, -1367353932153588026042046421948549001, 6181989034423275818245405108456377, -49052223773684002256377950841222, 232238838641699834166589889166, 1180355558719727024360345363, -4908648845042716372635200, 2054894650647743483202954, -55893926225666847320178, 3491291841181482637014, -161041186268836396383, 8616475782492610212, -451537844553235939, 24445536220169997, -1338488178784254, 74376004064490, -4179966672202, 237353779253, -13599951786, 785549375, -45702293, 2676210, -157635, 9335, -555],
    pHi := [77791937507288691752618106404224543780, -1367353932153588026042046420880412371, 6181989034423275818245405210809993, -49052223773684002256377950841222, 232238838641699834166589889166, 1180355558719727024360345363, -4908648845042716372635200, 2054894650647743483202954, -55893926225666847320178, 3491291841181482637014, -161041186268836396383, 8616475782492610212, -451537844553235939, 24445536220169997, -1338488178784254, 74376004064490, -4179966672202, 237353779253, -13599951786, 785549375, -45702293, 2676210, -157635, 9335, -555] },
  { m := -56838213321516064166000000000000000000,
    cm := ⟨84277292571439579684849905204922989974, 84277292571439579684849905204922989992⟩,
    sm := ⟨-53826925946295456623864252587149414807, -53826925946295456623864252587149414789⟩,
    pLo := [75081568934858018234914470329570885153, -1343207076701694525028490395279631582, 5893343969453101189323952051093469, -47146817031954049580463564564864, 244272871597056200482340097339, 1274978128012824237392145960, 19509991968394742460602336, 1544988267143299295279627, -13441063192997806298259, 1584197383382968244364, -50716992104860983548, 2693661102996407430, -119401850128588603, 5807704110343453, -279353974100883, 13738783717186, -681727865798, 34198907887, -1730802091, 88300949, -4537321, 234657, -12207, 638, -34],
    pHi := [75081568934858018234914470336881266813, -1343207076701694525028490393584931064, 5893343969453101189323952213487675, -47146817031954049580463564564864, 244272871597056200482340097339, 1274978128012824237392145960, 19509991968394742460602336, 1544988267143299295279627, -13441063192997806298259, 1584197383382968244364, -50716992104860983548, 2693661102996407430, -119401850128588603, 5807704110343453, -279353974100883, 13738783717186, -681727865798, 34198907887, -1730802091, 88300949, -4537321, 234657, -12207, 638, -34] },
  { m := -53044813321516064166000000000000000000,
    cm := ⟨86258043760486460319341857233338402327, 86258043760486460319341857233338402345⟩,
    sm := ⟨-50591994293702267844119310935965014019, -50591994293702267844119310935965014001⟩,
    pLo := [72418354933405152924339622944192656810, -1320191539470396662125397520689694673, 5616433317758089830027381657376823, -45137664388819396640215548049339, 258616601490085232307879987067, 1635709415593954831275169133, 40562453577548365082572938, 1521098106828057415756188, 8750326051318306461889, 1004438647855747645538, -13124589508234195493, 1052733223713724316, -34761679996327271, 1647722065963750, -68810698677788, 3064871549706, -135765220743, 6103795630, -276653328, 12637578, -581572, 26931, -1255, 59, -3],
    pHi := [72418354933405152924339622955791289010, -1320191539470396662125397518000888607, 5616433317758089830027381915031075, -45137664388819396640215548049339, 258616601490085232307879987067, 1635709415593954831275169133, 40562453577548365082572938, 1521098106828057415756188, 8750326051318306461889, 1004438647855747645538, -13124589508234195493, 1052733223713724316, -34761679996327271, 1647722065963750, -68810698677788, 3064871549706, -135765220743, 6103795630, -276653328, 12637578, -581572, 26931, -1255, 59, -3] },
  { m := -49251413321516064166000000000000000000,
    cm := ⟨88114685512691063521469265483471199520, 88114685512691063521469265483471199538⟩,
    sm := ⟨-47284270080012355078415996371683116316, -47284270080012355078415996371683116298⟩,
    pLo := [69800080679422047073797168504368780047, -1298259043103367719731591751794460187, 5351955763966347308083887285078879, -42995940472921656944631233771265, 277847064800691328480805719753, 2256098441102543711875618995, 63482571578933746802950242, 1797975405119833448580833, 25638868306912555428778, 927624320537280715363, 3763914089778598123, 584035869543029468, -8819280498918701, 573935472900212, -18794278257419, 802077281795, -31686562718, 1291571415, -53141787, 2192165, -91513, 3832, -162, 7, 0],
    pHi := [69800080679422047073797168522771133125, -1298259043103367719731591747528410181, 5351955763966347308083887693872331, -42995940472921656944631233771265, 277847064800691328480805719753, 2256098441102543711875618995, 63482571578933746802950242, 1797975405119833448580833, 25638868306912555428778, 927624320537280715363, 3763914089778598123, 584035869543029468, -8819280498918701, 573935472900212, -18794278257419, 802077281795, -31686562718, 1291571415, -53141787, 2192165, -91513, 3832, -162, 7, 0] },
  { m := -45458013321516064166000000000000000000,
    cm := ⟨89844546462552407136862752441840993955, 89844546462552407136862752441840993973⟩,
    sm := ⟨-43908512511109525688038980778335076117, -43908512511109525688038980778335076099⟩,
    pLo := [67224630970795649522147033200861060988, -1277358086716664646162018542777465232, 5100845432894614229922819823115227, -40671704925786746095122548439820, 304752966665622253265717534845, 3182322436667397340263382080, 92170017085057036747549492, 2348304685269887915526524, 43735284356632597586652, 1121447762206419037103, 15360113679818394118, 510642679175078617, 1463060843626701, 280288939702150, -4882317122470, 244838771150, -8502241558, 308133547, -12076764, 439105, -17181, 647, -25, 1, 0],
    pHi := [67224630970795649522147033230058170028, -1277358086716664646162018536008966440, 5100845432894614229922820471705521, -40671704925786746095122548439820, 304752966665622253265717534845, 3182322436667397340263382080, 92170017085057036747549492, 2348304685269887915526524, 43735284356632597586652, 1121447762206419037103, 15360113679818394118, 510642679175078617, 1463060843626701, 280288939702150, -4882317122470, 244838771150, -8502241558, 308133547, -12076764, 439105, -17181, 647, -25, 1, 0] },
  { m := -41664613321516064166000000000000000000,
    cm := ⟨91445137658791942859878807408050844354, 91445137658791942859878807408050844372⟩,
    sm := ⟨-40469578680344469671625929932955971410, -40469578680344469671625929932955971392⟩,
    pLo := [64689997789547528306063387709818750999, -1257432739967330424696125557417602935, 4864407642932382086351706969026898, -38090241381360415799352800004882, 342817650858235763147254436979, 4507613680316581888625929914, 130757551642089480192431751, 3227065691664259721069000, 67382582404981586480867, 1546527767073804529783, 27563426805799694219, 623349938462066419, 7666065747604440, 217369132663249, -404582771533, 82059982315, -3018950324, 62688906, -3720379, 84030, -4100, 118, -5, 0, 0],
    pHi := [64689997789547528306063387756142776193, -1257432739967330424696125546678728881, 4864407642932382086351707998077888, -38090241381360415799352800004882, 342817650858235763147254436979, 4507613680316581888625929914, 130757551642089480192431751, 3227065691664259721069000, 67382582404981586480867, 1546527767073804529783, 27563426805799694219, 623349938462066419, 7666065747604440, 217369132663249, -404582771533, 82059982315, -3018950324, 62688906, -3720379, 84030, -4100, 118, -5, 0, 0] },
  { m := -37871213321516064166000000000000000000,
    cm := ⟨92914156145495998626899440102767844632, 92914156145495998626899440102767844650⟩,
    sm := ⟨-36972416580072070685835981691936571196, -36972416580072070685835981691936571178⟩,
    pLo := [62194290856379216615278634477518691702, -1238420834894368676857630583671153574, 4644488105971406048645614807062766, -35144537747879314140746906521658, 396724921079412611748980835327, 6381324566286141171010559078, 184624916894757316772732558, 4557857287917970675431414, 101073968838835903336317, 2250908517983812261869, 43798283625902919304, 875382562499215068, 13389599515859772, 228458581496752, 789515440776, -1231273754, -2772756288, -43070820, -2815317, -23216, -2027, 4, -1, 0, 0],
    pHi := [62194290856379216615278634551016212960, -1238420834894368676857630566632898168, 4644488105971406048645616439751164, -35144537747879314140746906521658, 396724921079412611748980835327, 6381324566286141171010559078, 184624916894757316772732558, 4557857287917970675431414, 101073968838835903336317, 2250908517983812261869, 43798283625902919304, 875382562499215068, 13389599515859772, 228458581496752, 789515440776, -1231273754, -2772756288, -43070820, -2815317, -23216, -2027, 4, -1, 0, 0] },
  { m := -34077813321516064166000000000000000000,
    cm := ⟨94249488275645149999567429743918886966, 94249488275645149999567429743918886984⟩,
    sm := ⟨-33422057982401792992896988003708057327, -33422057982401792992896988003708057309⟩,
    pLo := [59735752546939979757259013673093868602, -1220251373621193365402963364536904277, 4443700348442378495933637285277244, -31683199073078339783458063372306, 473014767711060217078915185219, 9029883056925293042233425808, 261428760416007816581379560, 6546204751899762286939412, 150745113586133268955586, 3345683399463211803814, 67125232758089300402, 1269850434616389559, 19519592844394257, 235153363897012, -964198760897, -134227149940, -6300565325, -179443920, -5338281, -115743, -2945, -46, -1, 0, 0],
    pHi := [59735752546939979757259013789704749052, -1220251373621193365402963337504075825, 4443700348442378495933639875694314, -31683199073078339783458063372306, 473014767711060217078915185219, 9029883056925293042233425808, 261428760416007816581379560, 6546204751899762286939412, 150745113586133268955586, 3345683399463211803814, 67125232758089300402, 1269850434616389559, 19519592844394257, 235153363897012, -964198760897, -134227149940, -6300565325, -179443920, -5338281, -115743, -2945, -46, -1, 0, 0] },
  { m := -30284413321516064166000000000000000000,
    cm := ⟨95449212752262962101498609571332171245, 95449212752262962101498609571332171263⟩,
    sm := ⟨-29823611199404433212170304599495881742, -29823611199404433212170304599495881724⟩,
    pLo := [57312779010301049144887678896564001306, -1202840858463637827082191540798742053, 4265743327388171653501653509032015, -27492101924199106920709103671431, 581015543918292718058656525598, 12791768989343783429301054238, 372452897979333847566087243, 9511569857046592168598308, 224890119855776741144113, 5004484534362151360127, 100721062747420871336, 1804902189540586209, 24567828411760588, 115024138550679, -9303967153911, -477133318582, -16829349043, -482971451, -12592357, -285754, -5899, -94, -1, 0, 0],
    pHi := [57312779010301049144887679081578363532, -1202840858463637827082191497908564293, 4265743327388171653501657618977533, -27492101924199106920709103671431, 581015543918292718058656525598, 12791768989343783429301054238, 372452897979333847566087243, 9511569857046592168598308, 224890119855776741144113, 5004484534362151360127, 100721062747420871336, 1804902189540586209, 24567828411760588, 115024138550679, -9303967153911, -477133318582, -16829349043, -482971451, -12592357, -285754, -5899, -94, -1, 0, 0] }
]

def ulo_checkSeg (i : ℕ) : Bool :=
  match ulo_segs[i]? with
  | some sc => checkSegBool S20 DEG20 MAC_LO MAC_HI ulo_uIv wZ20 ct0_20 st0_20 sc
  | none => false

def ulo_checkLink (i : ℕ) : Bool :=
  match ulo_segs[i]?, ulo_segs[i + 1]? with
  | some a, some b => checkLinkBool S20 wZ20 a b
  | _, _ => false

set_option maxRecDepth 8192 in
private theorem ulo_seg_0_ok : ulo_checkSeg 0 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_seg_1_ok : ulo_checkSeg 1 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_seg_2_ok : ulo_checkSeg 2 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_seg_3_ok : ulo_checkSeg 3 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_seg_4_ok : ulo_checkSeg 4 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_seg_5_ok : ulo_checkSeg 5 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_seg_6_ok : ulo_checkSeg 6 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_seg_7_ok : ulo_checkSeg 7 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_seg_8_ok : ulo_checkSeg 8 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_seg_9_ok : ulo_checkSeg 9 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_seg_10_ok : ulo_checkSeg 10 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_seg_11_ok : ulo_checkSeg 11 = true := by decide

set_option maxRecDepth 8192 in
private theorem ulo_link_0_ok : ulo_checkLink 0 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_link_1_ok : ulo_checkLink 1 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_link_2_ok : ulo_checkLink 2 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_link_3_ok : ulo_checkLink 3 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_link_4_ok : ulo_checkLink 4 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_link_5_ok : ulo_checkLink 5 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_link_6_ok : ulo_checkLink 6 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_link_7_ok : ulo_checkLink 7 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_link_8_ok : ulo_checkLink 8 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_link_9_ok : ulo_checkLink 9 = true := by decide
set_option maxRecDepth 8192 in
private theorem ulo_link_10_ok : ulo_checkLink 10 = true := by decide

set_option maxRecDepth 8192 in
private theorem ulo_init_ok : (match ulo_segs[0]? with
  | some s0 => checkInitBool S20 wZ20 s0 ulo_XLoZ ulo_XHiZ ulo_x0LoZ ulo_x0HiZ
  | none => false) = true := by decide

set_option maxRecDepth 8192 in
private theorem ulo_H_eval_ok : (match ulo_segs[8]? with
  | some sc => (sc.m - wZ20 ≤ ulo_HLoZ) && (ulo_HHiZ ≤ sc.m + wZ20) &&
      ((evalTargetBounds S20 wZ20 sc ulo_HLoZ ulo_HHiZ).lo == ulo_xHLoZ) &&
      ((evalTargetBounds S20 wZ20 sc ulo_HLoZ ulo_HHiZ).hi == ulo_xHHiZ)
  | none => false) = true := by decide

set_option maxRecDepth 8192 in
private theorem ulo_G_eval_ok : (match ulo_segs[11]? with
  | some sc => (sc.m - wZ20 ≤ ulo_GZ) && (ulo_GZ ≤ sc.m + wZ20) &&
      ((evalTargetBounds S20 wZ20 sc ulo_GZ ulo_GZ).lo == ulo_xGLoZ) &&
      ((evalTargetBounds S20 wZ20 sc ulo_GZ ulo_GZ).hi == ulo_xGHiZ)
  | none => false) = true := by decide

private theorem ulo_all_segs : ∀ i : ℕ, i < 12 → ∀ sc, ulo_segs[i]? = some sc →
    checkSegBool S20 DEG20 MAC_LO MAC_HI ulo_uIv wZ20 ct0_20 st0_20 sc = true := by
  intro i hi sc hsc
  have h : ulo_checkSeg i = true := by
    interval_cases i
    · exact ulo_seg_0_ok
    · exact ulo_seg_1_ok
    · exact ulo_seg_2_ok
    · exact ulo_seg_3_ok
    · exact ulo_seg_4_ok
    · exact ulo_seg_5_ok
    · exact ulo_seg_6_ok
    · exact ulo_seg_7_ok
    · exact ulo_seg_8_ok
    · exact ulo_seg_9_ok
    · exact ulo_seg_10_ok
    · exact ulo_seg_11_ok
  unfold ulo_checkSeg at h; rw [hsc] at h; exact h

private theorem ulo_all_links : ∀ i : ℕ, i + 1 < 12 → ∀ a b,
    ulo_segs[i]? = some a → ulo_segs[i + 1]? = some b → checkLinkBool S20 wZ20 a b = true := by
  intro i hi a b ha hb
  have h : ulo_checkLink i = true := by
    have hi' : i < 11 := by omega
    interval_cases i
    · exact ulo_link_0_ok
    · exact ulo_link_1_ok
    · exact ulo_link_2_ok
    · exact ulo_link_3_ok
    · exact ulo_link_4_ok
    · exact ulo_link_5_ok
    · exact ulo_link_6_ok
    · exact ulo_link_7_ok
    · exact ulo_link_8_ok
    · exact ulo_link_9_ok
    · exact ulo_link_10_ok
  unfold ulo_checkLink at h; rw [ha, hb] at h; exact h

private theorem ulo_u_mem : ulo_uIv.mem S20 DT.Anchored19.ULoR := by
  constructor <;> (unfold ulo_uIv ulo_uZ DT.Anchored19.ULoR DT.Anchored19.ULoZ DT.Anchored19.SR DT.Anchored19.S S20; norm_num)

private theorem ulo_G_eq : (ulo_GZ : ℝ) / (S20 : ℝ) = DT.Anchored19.GGR := by
  unfold ulo_GZ DT.Anchored19.GGR DT.Anchored19.GGZ DT.Anchored19.SR DT.Anchored19.S S20; norm_num

theorem ulo_ode_tight_enclosure {X : ℝ} {x : ℝ → ℝ}
    (hX : (ulo_XLoZ : ℝ) / (S20 : ℝ) ≤ X ∧ X ≤ (ulo_XHiZ : ℝ) / (S20 : ℝ))
    (hx0 : (ulo_x0LoZ : ℝ) / (S20 : ℝ) ≤ x (-X) ∧ x (-X) ≤ (ulo_x0HiZ : ℝ) / (S20 : ℝ))
    (hx : ∀ g ∈ Icc (-X) DT.Anchored19.GGR, HasDerivAt x (DT.odeR DT.Anchored19.ULoR g (x g)) g) :
    ∀ i : ℕ, i < 12 → ∀ sc, ulo_segs[i]? = some sc →
      ∀ g ∈ Icc (max (-X) (((sc.m - wZ20 : ℤ) : ℝ) / (S20 : ℝ)))
                (min DT.Anchored19.GGR (((sc.m + wZ20 : ℤ) : ℝ) / (S20 : ℝ))),
        evalZ S20 sc.pLo ((g - (sc.m : ℝ) / (S20 : ℝ)) / ((wZ20 : ℝ) / (S20 : ℝ))) ≤ x g ∧
        x g ≤ evalZ S20 sc.pHi ((g - (sc.m : ℝ) / (S20 : ℝ)) / ((wZ20 : ℝ) / (S20 : ℝ))) := by
  have htr := trig20_sound
  have hle_b : -X ≤ DT.Anchored19.GGR := by
    have h1 : DT.Anchored19.GGR = (ulo_GZ : ℝ) / (S20 : ℝ) := ulo_G_eq.symm
    rw [h1]; have hcmp : -(ulo_XLoZ : ℝ) / (S20 : ℝ) ≤ (ulo_GZ : ℝ) / (S20 : ℝ) := by
      unfold ulo_XLoZ ulo_GZ S20; norm_num
    rw [neg_div] at hcmp; linarith [hX.1]
  exact chain_bracket_sound S20_pos (by decide) (by decide) (by decide) wZ20_pos
    htr.1 htr.2.1 htr.2.2.1 htr.2.2.2 ulo_u_mem (segs := ulo_segs) (N := 12) rfl (by decide)
    ulo_all_segs ulo_all_links
    (fun s0 hs0 => by
      have hi := ulo_init_ok; rw [hs0] at hi
      exact init_cov_of_checkInitBool S20_pos wZ20_pos hi hX hx0)
    hle_b hx

theorem ulo_xH_xG_tight {X H : ℝ} {x : ℝ → ℝ}
    (hX : (ulo_XLoZ : ℝ) / (S20 : ℝ) ≤ X ∧ X ≤ (ulo_XHiZ : ℝ) / (S20 : ℝ))
    (hx0 : (ulo_x0LoZ : ℝ) / (S20 : ℝ) ≤ x (-X) ∧ x (-X) ≤ (ulo_x0HiZ : ℝ) / (S20 : ℝ))
    (hH : (ulo_HLoZ : ℝ) / (S20 : ℝ) ≤ H ∧ H ≤ (ulo_HHiZ : ℝ) / (S20 : ℝ))
    (hx : ∀ g ∈ Icc (-X) DT.Anchored19.GGR, HasDerivAt x (DT.odeR DT.Anchored19.ULoR g (x g)) g) :
    ((ulo_xHLoZ : ℝ) / (S20 : ℝ) ≤ x H ∧ x H ≤ (ulo_xHHiZ : ℝ) / (S20 : ℝ)) ∧
    ((ulo_xGLoZ : ℝ) / (S20 : ℝ) ≤ x DT.Anchored19.GGR ∧ x DT.Anchored19.GGR ≤ (ulo_xGHiZ : ℝ) / (S20 : ℝ)) := by
  have henv := ulo_ode_tight_enclosure hX hx0 hx
  have hSR : (0 : ℝ) < (S20 : ℝ) := by exact_mod_cast S20_pos
  constructor
  · obtain ⟨sc, hsc⟩ : ∃ sc, ulo_segs[8]? = some sc := ⟨ulo_segs[8], List.getElem?_eq_getElem (by decide)⟩
    have hev := ulo_H_eval_ok; rw [hsc] at hev
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hev
    rcases hev with ⟨⟨⟨hmlo, hmhi⟩, hlo⟩, hhi⟩
    have hbr := henv 8 (by decide) sc hsc
    have hH_in : H ∈ Icc (max (-X) (((sc.m - wZ20 : ℤ) : ℝ) / (S20 : ℝ)))
        (min DT.Anchored19.GGR (((sc.m + wZ20 : ℤ) : ℝ) / (S20 : ℝ))) := by
      refine ⟨max_le ?_ ?_, le_min ?_ ?_⟩
      · have hcmp : -(ulo_XLoZ : ℝ) / (S20 : ℝ) ≤ (ulo_HLoZ : ℝ) / (S20 : ℝ) := by unfold ulo_XLoZ ulo_HLoZ S20; norm_num
        rw [neg_div] at hcmp; linarith [hX.1, hH.1]
      · exact (div_le_div_of_nonneg_right (by exact_mod_cast hmlo) hSR.le).trans hH.1
      · rw [← ulo_G_eq]
        have hcmp : (ulo_HHiZ : ℝ) / (S20 : ℝ) ≤ (ulo_GZ : ℝ) / (S20 : ℝ) := by unfold ulo_HHiZ ulo_GZ S20; norm_num
        linarith [hH.2]
      · exact hH.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hmhi) hSR.le)
    have he := eval_bracket_on_iv_sound S20_pos wZ20_pos (zIv := ⟨ulo_HLoZ, ulo_HHiZ⟩) hH hH_in hbr
    dsimp only [evalTargetBounds] at hlo hhi
    dsimp only at he
    rw [hlo, hhi] at he; exact he
  · obtain ⟨sc, hsc⟩ : ∃ sc, ulo_segs[11]? = some sc := ⟨ulo_segs[11], List.getElem?_eq_getElem (by decide)⟩
    have hev := ulo_G_eval_ok; rw [hsc] at hev
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hev
    rcases hev with ⟨⟨⟨hmlo, hmhi⟩, hlo⟩, hhi⟩
    have hbr := henv 11 (by decide) sc hsc
    have hG_mem : (⟨ulo_GZ, ulo_GZ⟩ : Iv).mem S20 DT.Anchored19.GGR := by
      rw [← ulo_G_eq]; exact Iv.mem_ofIntScaled S20 ulo_GZ
    have hG_in : DT.Anchored19.GGR ∈ Icc (max (-X) (((sc.m - wZ20 : ℤ) : ℝ) / (S20 : ℝ)))
        (min DT.Anchored19.GGR (((sc.m + wZ20 : ℤ) : ℝ) / (S20 : ℝ))) := by
      refine ⟨max_le ?_ ?_, le_min le_rfl ?_⟩
      · rw [← ulo_G_eq]
        have hcmp : -(ulo_XLoZ : ℝ) / (S20 : ℝ) ≤ (ulo_GZ : ℝ) / (S20 : ℝ) := by unfold ulo_XLoZ ulo_GZ S20; norm_num
        rw [neg_div] at hcmp; linarith [hX.1]
      · rw [← ulo_G_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast hmlo) hSR.le
      · rw [← ulo_G_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast hmhi) hSR.le
    have he := eval_bracket_on_iv_sound S20_pos wZ20_pos hG_mem hG_in hbr
    dsimp only [evalTargetBounds] at hlo hhi
    dsimp only at he
    rw [hlo, hhi] at he; exact he

theorem ulo_widths_lt_1e26 :
    ((ulo_xHHiZ - ulo_xHLoZ : ℤ) : ℝ) / (S20 : ℝ) < (1 : ℝ) / 10 ^ 26 ∧
    ((ulo_xGHiZ - ulo_xGLoZ : ℤ) : ℝ) / (S20 : ℝ) < (1 : ℝ) / 10 ^ 26 := by
  constructor
  · unfold ulo_xHHiZ ulo_xHLoZ S20; norm_num
  · unfold ulo_xGHiZ ulo_xGLoZ S20; norm_num

/-! ### 4.2 端点 `uhi`（对应 `DT.Anchored19.UHiR`，12 段覆盖 `[-X, G]`） -/
def uhi_uZ : ℤ := 159349860184618149764000000000000000000
def uhi_uIv : Iv := ⟨uhi_uZ, uhi_uZ⟩
def uhi_XLoZ : ℤ := 73908513321516064165531208767287340401
def uhi_XHiZ : ℤ := 73908513321516064165531208767487340402
def uhi_x0LoZ : ℤ := 87683692369486881575320257768085042351
def uhi_x0HiZ : ℤ := 87683692369486881575320257768285042352
def uhi_HLoZ : ℤ := -39898726485124003366976948508845920431
def uhi_HHiZ : ℤ := -39898726485124003366976948508645920430
def uhi_GZ : ℤ := -28390762454500000000000000000000000000
def uhi_xHLoZ : ℤ := 63523474785568437179218078079532988644
def uhi_xHHiZ : ℤ := 63523474785568437179218078136879837903
def uhi_xGLoZ : ℤ := 56116097107346136241566391351216375975
def uhi_xGHiZ : ℤ := 56116097107346136241566391583148713136

def uhi_segs : List SegCert := [
  { m := -72011813321516064166000000000000000000,
    cm := ⟨75172782866385244380673235319369015952, 75172782866385244380673235319369015970⟩,
    sm := ⟨-65947348059821913066980333861586889593, -65947348059821913066980333861586889575⟩,
    pLo := [86229498841229668871914956964753777429, -1447027343307269586403512436700886372, 7111984028299122243541910419293152, -54039066398079995729344044811679, 167078158914814274217287604778, 4864208445305623401876966992, -331584629091759682267023400, 25049987837560652460802436, -1902409559313035114836793, 153536110548540049503442, -12789896303602234470456, 1096314999507292581825, -96125133117153908204, 8590043522386352692, -780059727444812122, 71819105268048508, -6691659589557012, 630030411435357, -59867261578463, 5735520261008, -553525132129, 53773054186, -5255113581, 516361639, -50988877],
    pHi := [86229498841229668871914956965643516409, -1447027343307269586403512436166219536, 7111984028299122243541910429561128, -54039066398079995729344044811679, 167078158914814274217287604778, 4864208445305623401876966992, -331584629091759682267023400, 25049987837560652460802436, -1902409559313035114836793, 153536110548540049503442, -12789896303602234470456, 1096314999507292581825, -96125133117153908204, 8590043522386352692, -780059727444812122, 71819105268048508, -6691659589557012, 630030411435357, -59867261578463, 5735520261008, -553525132129, 53773054186, -5255113581, 516361639, -50988877] },
  { m := -68218413321516064166000000000000000000,
    cm := ⟨77619749743318814056639549029507614757, 77619749743318814056639549029507614775⟩,
    sm := ⟨-63048984526196446103607106651214801999, -63048984526196446103607106651214801981⟩,
    pLo := [83363462588667744501803614872964241661, -1419222194444378666006614768347250701, 6792083072226022587767916825766073, -52549640973144712196621049658984, 201192258090039288715902673196, 2368378749383583159638705588, -121800306219057734119660003, 8484071814300522825237710, -508326251234980938799674, 34081292632732210783025, -2322630213396605692623, 163520741474074370358, -11760662240602480785, 862152763997301064, -64213353346573895, 4848462383628118, -370445931703205, 28598823768863, -2228156013204, 175015591870, -13847473441, 1102837326, -88354549, 7116872, -576088],
    pHi := [83363462588667744501803614874792703587, -1419222194444378666006614767921084251, 6792083072226022587767916866317641, -52549640973144712196621049658984, 201192258090039288715902673196, 2368378749383583159638705588, -121800306219057734119660003, 8484071814300522825237710, -508326251234980938799674, 34081292632732210783025, -2322630213396605692623, 163520741474074370358, -11760662240602480785, 862152763997301064, -64213353346573895, 4848462383628118, -370445931703205, 28598823768863, -2228156013204, 175015591870, -13847473441, 1102837326, -88354549, 7116872, -576088] },
  { m := -64425013321516064166000000000000000000,
    cm := ⟨79955036097387399643236546077572749956, 79955036097387399643236546077572749974⟩,
    sm := ⟨-60059905117020272409515298431086319886, -60059905117020272409515298431086319868⟩,
    pLo := [80551769422980329713061595186005628124, -1392677850261690315545337420056673074, 6481779003400537916883843859757039, -50860862307816848908615537896330, 219486119397675340717230787143, 1445558301352104250115179387, -42985258843384025228228340, 3666907318370187815047361, -164017280500323319248861, 9799707352609439069150, -557259241515067207293, 33450488517683677804, -2037019961121130172, 126666402463095532, -7997046965427871, 511859803236238, -33148526767592, 2168970713801, -143216140778, 9533303216, -639204687, 43138855, -2928606, 199887, -13710],
    pHi := [80551769422980329713061595188909650864, -1392677850261690315545337419383412744, 6481779003400537916883843924266205, -50860862307816848908615537896330, 219486119397675340717230787143, 1445558301352104250115179387, -42985258843384025228228340, 3666907318370187815047361, -164017280500323319248861, 9799707352609439069150, -557259241515067207293, 33450488517683677804, -2037019961121130172, 126666402463095532, -7997046965427871, 511859803236238, -33148526767592, 2168970713801, -143216140778, 9533303216, -639204687, 43138855, -2928606, 199887, -13710] },
  { m := -60631613321516064166000000000000000000,
    cm := ⟨82175281881670928570908501293620793031, 82175281881670928570908501293620793049⟩,
    sm := ⟨-56984410566995651016494128860065896839, -56984410566995651016494128860065896821⟩,
    pLo := [77791937507288691753033553357718219440, -1367353932153588025790963123100308969, 6181989034423275829160731149667825, -49052223773684001920524679025465, 232238838641699843077924311241, 1180355558719727229524440999, -4908648845042711827134533, 2054894650647743570155969, -55893926225666845418152, 3491291841181482660146, -161041186268836395399, 8616475782492610198, -451537844553235938, 24445536220169997, -1338488178784254, 74376004064490, -4179966672202, 237353779253, -13599951786, 785549375, -45702293, 2676210, -157635, 9335, -555],
    pHi := [77791937507288691753033553362325800558, -1367353932153588025790963122032172311, 6181989034423275829160731252021443, -49052223773684001920524679025465, 232238838641699843077924311241, 1180355558719727229524440999, -4908648845042711827134533, 2054894650647743570155969, -55893926225666845418152, 3491291841181482660146, -161041186268836395399, 8616475782492610198, -451537844553235938, 24445536220169997, -1338488178784254, 74376004064490, -4179966672202, 237353779253, -13599951786, 785549375, -45702293, 2676210, -157635, 9335, -555] },
  { m := -56838213321516064166000000000000000000,
    cm := ⟨84277292571439579684849905204922989974, 84277292571439579684849905204922989992⟩,
    sm := ⟨-53826925946295456623864252587149414807, -53826925946295456623864252587149414789⟩,
    pLo := [75081568934858018235878581464851581129, -1343207076701694524729413063478644731, 5893343969453101202485835755599896, -47146817031954049164333532323607, 244272871597056211744628664322, 1274978128012824505312673139, 19509991968394748455178955, 1544988267143299416893614, -13441063192997803812952, 1584197383382968285877, -50716992104860982621, 2693661102996407436, -119401850128588603, 5807704110343453, -279353974100883, 13738783717186, -681727865798, 34198907887, -1730802091, 88300949, -4537321, 234657, -12207, 638, -34],
    pHi := [75081568934858018235878581472161962947, -1343207076701694524729413061783944173, 5893343969453101202485835917994106, -47146817031954049164333532323607, 244272871597056211744628664322, 1274978128012824505312673139, 19509991968394748455178955, 1544988267143299416893614, -13441063192997803812952, 1584197383382968285877, -50716992104860982621, 2693661102996407436, -119401850128588603, 5807704110343453, -279353974100883, 13738783717186, -681727865798, 34198907887, -1730802091, 88300949, -4537321, 234657, -12207, 638, -34] },
  { m := -53044813321516064166000000000000000000,
    cm := ⟨86258043760486460319341857233338402327, 86258043760486460319341857233338402345⟩,
    sm := ⟨-50591994293702267844119310935965014019, -50591994293702267844119310935965014001⟩,
    pLo := [72418354933405152925958054488103174095, -1320191539470396661768296058720267821, 5616433317758089845979299201939495, -45137664388819396122238458708073, 258616601490085246646064031735, 1635709415593955182550996116, 40562453577548373089226253, 1521098106828057584045838, 8750326051318309872715, 1004438647855747707680, -13124589508234194321, 1052733223713724332, -34761679996327271, 1647722065963750, -68810698677788, 3064871549706, -135765220743, 6103795630, -276653328, 12637578, -581572, 26931, -1255, 59, -3],
    pHi := [72418354933405152925958054499701806559, -1320191539470396661768296056031461691, 5616433317758089845979299459593753, -45137664388819396122238458708073, 258616601490085246646064031735, 1635709415593955182550996116, 40562453577548373089226253, 1521098106828057584045838, 8750326051318309872715, 1004438647855747707680, -13124589508234194321, 1052733223713724332, -34761679996327271, 1647722065963750, -68810698677788, 3064871549706, -135765220743, 6103795630, -276653328, 12637578, -581572, 26931, -1255, 59, -3] },
  { m := -49251413321516064166000000000000000000,
    cm := ⟨88114685512691063521469265483471199520, 88114685512691063521469265483471199538⟩,
    sm := ⟨-47284270080012355078415996371683116316, -47284270080012355078415996371683116298⟩,
    pLo := [69800080679422047076197995645755418909, -1298259043103367719303978354305854197, 5351955763966347327517926948874659, -42995940472921656296515867283125, 277847064800691346863355472356, 2256098441102544175030893259, 63482571578933757593620479, 1797975405119833681608815, 25638868306912560192582, 927624320537280805013, 3763914089778599733, 584035869543029492, -8819280498918700, 573935472900212, -18794278257419, 802077281795, -31686562718, 1291571415, -53141787, 2192165, -91513, 3832, -162, 7, 0],
    pHi := [69800080679422047076197995664157772427, -1298259043103367719303978350039804079, 5351955763966347327517927357668121, -42995940472921656296515867283125, 277847064800691346863355472356, 2256098441102544175030893259, 63482571578933757593620479, 1797975405119833681608815, 25638868306912560192582, 927624320537280805013, 3763914089778599733, 584035869543029492, -8819280498918700, 573935472900212, -18794278257419, 802077281795, -31686562718, 1291571415, -53141787, 2192165, -91513, 3832, -162, 7, 0] },
  { m := -45458013321516064166000000000000000000,
    cm := ⟨89844546462552407136862752441840993955, 89844546462552407136862752441840993973⟩,
    sm := ⟨-43908512511109525688038980778335076117, -43908512511109525688038980778335076099⟩,
    pLo := [67224630970795649525486317882274429574, -1277358086716664645648264126923358029, 5100845432894614253726540626603006, -40671704925786745279554525563192, 304752966665622276998227715713, 3182322436667397954809703583, 92170017085057051400190963, 2348304685269888239367438, 43735284356632604288746, 1121447762206419164913, 15360113679818396357, 510642679175078650, 1463060843626702, 280288939702150, -4882317122470, 244838771150, -8502241558, 308133547, -12076764, 439105, -17181, 647, -25, 1, 0],
    pHi := [67224630970795649525486317911471539320, -1277358086716664645648264120154859077, 5100845432894614253726541275193316, -40671704925786745279554525563192, 304752966665622276998227715713, 3182322436667397954809703583, 92170017085057051400190963, 2348304685269888239367438, 43735284356632604288746, 1121447762206419164913, 15360113679818396357, 510642679175078650, 1463060843626702, 280288939702150, -4882317122470, 244838771150, -8502241558, 308133547, -12076764, 439105, -17181, 647, -25, 1, 0] },
  { m := -41664613321516064166000000000000000000,
    cm := ⟨91445137658791942859878807408050844354, 91445137658791942859878807408050844372⟩,
    sm := ⟨-40469578680344469671625929932955971410, -40469578680344469671625929932955971392⟩,
    pLo := [64689997789547528310532321016986707107, -1257432739967330424076557872486365958, 4864407642932382115671326740722882, -38090241381360414766804336199293, 342817650858235794003114975869, 4507613680316582709485851972, 130757551642089500223399379, 3227065691664260172880432, 67382582404981595932896, 1546527767073804710254, 27563426805799697277, 623349938462066460, 7666065747604440, 217369132663249, -404582771533, 82059982315, -3018950324, 62688906, -3720379, 84030, -4100, 118, -5, 0, 0],
    pHi := [64689997789547528310532321063310733409, -1257432739967330424076557861747491652, 4864407642932382115671327769773898, -38090241381360414766804336199293, 342817650858235794003114975869, 4507613680316582709485851972, 130757551642089500223399379, 3227065691664260172880432, 67382582404981595932896, 1546527767073804710254, 27563426805799697277, 623349938462066460, 7666065747604440, 217369132663249, -404582771533, 82059982315, -3018950324, 62688906, -3720379, 84030, -4100, 118, -5, 0, 0] },
  { m := -37871213321516064166000000000000000000,
    cm := ⟨92914156145495998626899440102767844632, 92914156145495998626899440102767844650⟩,
    sm := ⟨-36972416580072070685835981691936571196, -36972416580072070685835981691936571178⟩,
    pLo := [62194290856379216621112763324961605800, -1238420834894368676107336723288348387, 4644488105971406084971863663835660, -35144537747879312825041235340606, 396724921079412652153162629426, 6381324566286142274818475986, 184624916894757344319853210, 4557857287917971307619049, 101073968838835916642575, 2250908517983812512769, 43798283625902923294, 875382562499215109, 13389599515859771, 228458581496752, 789515440776, -1231273754, -2772756288, -43070820, -2815317, -23216, -2027, 4, -1, 0, 0],
    pHi := [62194290856379216621112763398459128802, -1238420834894368676107336706250092575, 4644488105971406084971865296524096, -35144537747879312825041235340606, 396724921079412652153162629426, 6381324566286142274818475986, 184624916894757344319853210, 4557857287917971307619049, 101073968838835916642575, 2250908517983812512769, 43798283625902923294, 875382562499215109, 13389599515859771, 228458581496752, 789515440776, -1231273754, -2772756288, -43070820, -2815317, -23216, -2027, 4, -1, 0, 0] },
  { m := -34077813321516064166000000000000000000,
    cm := ⟨94249488275645149999567429743918886966, 94249488275645149999567429743918886984⟩,
    sm := ⟨-33422057982401792992896988003708057327, -33422057982401792992896988003708057309⟩,
    pLo := [59735752546939979764750244518335750439, -1220251373621193364490189215730278128, 4443700348442378541219186352660846, -31683199073078338095579800137537, 473014767711060270366985888216, 9029883056925294536210928831, 261428760416007854652026483, 6546204751899763172194390, 150745113586133287546972, 3345683399463212142622, 67125232758089305119, 1269850434616389577, 19519592844394255, 235153363897012, -964198760897, -134227149940, -6300565325, -179443920, -5338281, -115743, -2945, -46, -1, 0, 0],
    pHi := [59735752546939979764750244634946633663, -1220251373621193364490189188697449026, 4443700348442378541219188943077978, -31683199073078338095579800137537, 473014767711060270366985888216, 9029883056925294536210928831, 261428760416007854652026483, 6546204751899763172194390, 150745113586133287546972, 3345683399463212142622, 67125232758089305119, 1269850434616389577, 19519592844394255, 235153363897012, -964198760897, -134227149940, -6300565325, -179443920, -5338281, -115743, -2945, -46, -1, 0, 0] },
  { m := -30284413321516064166000000000000000000,
    cm := ⟨95449212752262962101498609571332171245, 95449212752262962101498609571332171263⟩,
    sm := ⟨-29823611199404433212170304599495881742, -29823611199404433212170304599495881724⟩,
    pLo := [57312779010301049154400006232977654358, -1202840858463637825966188194100100781, 4265743327388171710322670831217690, -27492101924199104740144918261368, 581015543918292788840864742276, 12791768989343785463538037706, 372452897979333900356186147, 9511569857046593404662596, 224890119855776766685894, 5004484534362151792276, 100721062747420875621, 1804902189540586134, 24567828411760582, 115024138550678, -9303967153911, -477133318582, -16829349043, -482971451, -12592357, -285754, -5899, -94, -1, 0, 0],
    pHi := [57312779010301049154400006417992020980, -1202840858463637825966188151209922005, 4265743327388171710322674941163306, -27492101924199104740144918261368, 581015543918292788840864742276, 12791768989343785463538037706, 372452897979333900356186147, 9511569857046593404662596, 224890119855776766685894, 5004484534362151792276, 100721062747420875621, 1804902189540586134, 24567828411760582, 115024138550678, -9303967153911, -477133318582, -16829349043, -482971451, -12592357, -285754, -5899, -94, -1, 0, 0] }
]

def uhi_checkSeg (i : ℕ) : Bool :=
  match uhi_segs[i]? with
  | some sc => checkSegBool S20 DEG20 MAC_LO MAC_HI uhi_uIv wZ20 ct0_20 st0_20 sc
  | none => false

def uhi_checkLink (i : ℕ) : Bool :=
  match uhi_segs[i]?, uhi_segs[i + 1]? with
  | some a, some b => checkLinkBool S20 wZ20 a b
  | _, _ => false

set_option maxRecDepth 8192 in
private theorem uhi_seg_0_ok : uhi_checkSeg 0 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_seg_1_ok : uhi_checkSeg 1 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_seg_2_ok : uhi_checkSeg 2 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_seg_3_ok : uhi_checkSeg 3 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_seg_4_ok : uhi_checkSeg 4 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_seg_5_ok : uhi_checkSeg 5 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_seg_6_ok : uhi_checkSeg 6 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_seg_7_ok : uhi_checkSeg 7 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_seg_8_ok : uhi_checkSeg 8 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_seg_9_ok : uhi_checkSeg 9 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_seg_10_ok : uhi_checkSeg 10 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_seg_11_ok : uhi_checkSeg 11 = true := by decide

set_option maxRecDepth 8192 in
private theorem uhi_link_0_ok : uhi_checkLink 0 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_link_1_ok : uhi_checkLink 1 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_link_2_ok : uhi_checkLink 2 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_link_3_ok : uhi_checkLink 3 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_link_4_ok : uhi_checkLink 4 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_link_5_ok : uhi_checkLink 5 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_link_6_ok : uhi_checkLink 6 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_link_7_ok : uhi_checkLink 7 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_link_8_ok : uhi_checkLink 8 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_link_9_ok : uhi_checkLink 9 = true := by decide
set_option maxRecDepth 8192 in
private theorem uhi_link_10_ok : uhi_checkLink 10 = true := by decide

set_option maxRecDepth 8192 in
private theorem uhi_init_ok : (match uhi_segs[0]? with
  | some s0 => checkInitBool S20 wZ20 s0 uhi_XLoZ uhi_XHiZ uhi_x0LoZ uhi_x0HiZ
  | none => false) = true := by decide

set_option maxRecDepth 8192 in
private theorem uhi_H_eval_ok : (match uhi_segs[8]? with
  | some sc => (sc.m - wZ20 ≤ uhi_HLoZ) && (uhi_HHiZ ≤ sc.m + wZ20) &&
      ((evalTargetBounds S20 wZ20 sc uhi_HLoZ uhi_HHiZ).lo == uhi_xHLoZ) &&
      ((evalTargetBounds S20 wZ20 sc uhi_HLoZ uhi_HHiZ).hi == uhi_xHHiZ)
  | none => false) = true := by decide

set_option maxRecDepth 8192 in
private theorem uhi_G_eval_ok : (match uhi_segs[11]? with
  | some sc => (sc.m - wZ20 ≤ uhi_GZ) && (uhi_GZ ≤ sc.m + wZ20) &&
      ((evalTargetBounds S20 wZ20 sc uhi_GZ uhi_GZ).lo == uhi_xGLoZ) &&
      ((evalTargetBounds S20 wZ20 sc uhi_GZ uhi_GZ).hi == uhi_xGHiZ)
  | none => false) = true := by decide

private theorem uhi_all_segs : ∀ i : ℕ, i < 12 → ∀ sc, uhi_segs[i]? = some sc →
    checkSegBool S20 DEG20 MAC_LO MAC_HI uhi_uIv wZ20 ct0_20 st0_20 sc = true := by
  intro i hi sc hsc
  have h : uhi_checkSeg i = true := by
    interval_cases i
    · exact uhi_seg_0_ok
    · exact uhi_seg_1_ok
    · exact uhi_seg_2_ok
    · exact uhi_seg_3_ok
    · exact uhi_seg_4_ok
    · exact uhi_seg_5_ok
    · exact uhi_seg_6_ok
    · exact uhi_seg_7_ok
    · exact uhi_seg_8_ok
    · exact uhi_seg_9_ok
    · exact uhi_seg_10_ok
    · exact uhi_seg_11_ok
  unfold uhi_checkSeg at h; rw [hsc] at h; exact h

private theorem uhi_all_links : ∀ i : ℕ, i + 1 < 12 → ∀ a b,
    uhi_segs[i]? = some a → uhi_segs[i + 1]? = some b → checkLinkBool S20 wZ20 a b = true := by
  intro i hi a b ha hb
  have h : uhi_checkLink i = true := by
    have hi' : i < 11 := by omega
    interval_cases i
    · exact uhi_link_0_ok
    · exact uhi_link_1_ok
    · exact uhi_link_2_ok
    · exact uhi_link_3_ok
    · exact uhi_link_4_ok
    · exact uhi_link_5_ok
    · exact uhi_link_6_ok
    · exact uhi_link_7_ok
    · exact uhi_link_8_ok
    · exact uhi_link_9_ok
    · exact uhi_link_10_ok
  unfold uhi_checkLink at h; rw [ha, hb] at h; exact h

private theorem uhi_u_mem : uhi_uIv.mem S20 DT.Anchored19.UHiR := by
  constructor <;> (unfold uhi_uIv uhi_uZ DT.Anchored19.UHiR DT.Anchored19.UHiZ DT.Anchored19.SR DT.Anchored19.S S20; norm_num)

private theorem uhi_G_eq : (uhi_GZ : ℝ) / (S20 : ℝ) = DT.Anchored19.GGR := by
  unfold uhi_GZ DT.Anchored19.GGR DT.Anchored19.GGZ DT.Anchored19.SR DT.Anchored19.S S20; norm_num

theorem uhi_ode_tight_enclosure {X : ℝ} {x : ℝ → ℝ}
    (hX : (uhi_XLoZ : ℝ) / (S20 : ℝ) ≤ X ∧ X ≤ (uhi_XHiZ : ℝ) / (S20 : ℝ))
    (hx0 : (uhi_x0LoZ : ℝ) / (S20 : ℝ) ≤ x (-X) ∧ x (-X) ≤ (uhi_x0HiZ : ℝ) / (S20 : ℝ))
    (hx : ∀ g ∈ Icc (-X) DT.Anchored19.GGR, HasDerivAt x (DT.odeR DT.Anchored19.UHiR g (x g)) g) :
    ∀ i : ℕ, i < 12 → ∀ sc, uhi_segs[i]? = some sc →
      ∀ g ∈ Icc (max (-X) (((sc.m - wZ20 : ℤ) : ℝ) / (S20 : ℝ)))
                (min DT.Anchored19.GGR (((sc.m + wZ20 : ℤ) : ℝ) / (S20 : ℝ))),
        evalZ S20 sc.pLo ((g - (sc.m : ℝ) / (S20 : ℝ)) / ((wZ20 : ℝ) / (S20 : ℝ))) ≤ x g ∧
        x g ≤ evalZ S20 sc.pHi ((g - (sc.m : ℝ) / (S20 : ℝ)) / ((wZ20 : ℝ) / (S20 : ℝ))) := by
  have htr := trig20_sound
  have hle_b : -X ≤ DT.Anchored19.GGR := by
    have h1 : DT.Anchored19.GGR = (uhi_GZ : ℝ) / (S20 : ℝ) := uhi_G_eq.symm
    rw [h1]; have hcmp : -(uhi_XLoZ : ℝ) / (S20 : ℝ) ≤ (uhi_GZ : ℝ) / (S20 : ℝ) := by
      unfold uhi_XLoZ uhi_GZ S20; norm_num
    rw [neg_div] at hcmp; linarith [hX.1]
  exact chain_bracket_sound S20_pos (by decide) (by decide) (by decide) wZ20_pos
    htr.1 htr.2.1 htr.2.2.1 htr.2.2.2 uhi_u_mem (segs := uhi_segs) (N := 12) rfl (by decide)
    uhi_all_segs uhi_all_links
    (fun s0 hs0 => by
      have hi := uhi_init_ok; rw [hs0] at hi
      exact init_cov_of_checkInitBool S20_pos wZ20_pos hi hX hx0)
    hle_b hx

theorem uhi_xH_xG_tight {X H : ℝ} {x : ℝ → ℝ}
    (hX : (uhi_XLoZ : ℝ) / (S20 : ℝ) ≤ X ∧ X ≤ (uhi_XHiZ : ℝ) / (S20 : ℝ))
    (hx0 : (uhi_x0LoZ : ℝ) / (S20 : ℝ) ≤ x (-X) ∧ x (-X) ≤ (uhi_x0HiZ : ℝ) / (S20 : ℝ))
    (hH : (uhi_HLoZ : ℝ) / (S20 : ℝ) ≤ H ∧ H ≤ (uhi_HHiZ : ℝ) / (S20 : ℝ))
    (hx : ∀ g ∈ Icc (-X) DT.Anchored19.GGR, HasDerivAt x (DT.odeR DT.Anchored19.UHiR g (x g)) g) :
    ((uhi_xHLoZ : ℝ) / (S20 : ℝ) ≤ x H ∧ x H ≤ (uhi_xHHiZ : ℝ) / (S20 : ℝ)) ∧
    ((uhi_xGLoZ : ℝ) / (S20 : ℝ) ≤ x DT.Anchored19.GGR ∧ x DT.Anchored19.GGR ≤ (uhi_xGHiZ : ℝ) / (S20 : ℝ)) := by
  have henv := uhi_ode_tight_enclosure hX hx0 hx
  have hSR : (0 : ℝ) < (S20 : ℝ) := by exact_mod_cast S20_pos
  constructor
  · obtain ⟨sc, hsc⟩ : ∃ sc, uhi_segs[8]? = some sc := ⟨uhi_segs[8], List.getElem?_eq_getElem (by decide)⟩
    have hev := uhi_H_eval_ok; rw [hsc] at hev
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hev
    rcases hev with ⟨⟨⟨hmlo, hmhi⟩, hlo⟩, hhi⟩
    have hbr := henv 8 (by decide) sc hsc
    have hH_in : H ∈ Icc (max (-X) (((sc.m - wZ20 : ℤ) : ℝ) / (S20 : ℝ)))
        (min DT.Anchored19.GGR (((sc.m + wZ20 : ℤ) : ℝ) / (S20 : ℝ))) := by
      refine ⟨max_le ?_ ?_, le_min ?_ ?_⟩
      · have hcmp : -(uhi_XLoZ : ℝ) / (S20 : ℝ) ≤ (uhi_HLoZ : ℝ) / (S20 : ℝ) := by unfold uhi_XLoZ uhi_HLoZ S20; norm_num
        rw [neg_div] at hcmp; linarith [hX.1, hH.1]
      · exact (div_le_div_of_nonneg_right (by exact_mod_cast hmlo) hSR.le).trans hH.1
      · rw [← uhi_G_eq]
        have hcmp : (uhi_HHiZ : ℝ) / (S20 : ℝ) ≤ (uhi_GZ : ℝ) / (S20 : ℝ) := by unfold uhi_HHiZ uhi_GZ S20; norm_num
        linarith [hH.2]
      · exact hH.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hmhi) hSR.le)
    have he := eval_bracket_on_iv_sound S20_pos wZ20_pos (zIv := ⟨uhi_HLoZ, uhi_HHiZ⟩) hH hH_in hbr
    dsimp only [evalTargetBounds] at hlo hhi
    dsimp only at he
    rw [hlo, hhi] at he; exact he
  · obtain ⟨sc, hsc⟩ : ∃ sc, uhi_segs[11]? = some sc := ⟨uhi_segs[11], List.getElem?_eq_getElem (by decide)⟩
    have hev := uhi_G_eval_ok; rw [hsc] at hev
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hev
    rcases hev with ⟨⟨⟨hmlo, hmhi⟩, hlo⟩, hhi⟩
    have hbr := henv 11 (by decide) sc hsc
    have hG_mem : (⟨uhi_GZ, uhi_GZ⟩ : Iv).mem S20 DT.Anchored19.GGR := by
      rw [← uhi_G_eq]; exact Iv.mem_ofIntScaled S20 uhi_GZ
    have hG_in : DT.Anchored19.GGR ∈ Icc (max (-X) (((sc.m - wZ20 : ℤ) : ℝ) / (S20 : ℝ)))
        (min DT.Anchored19.GGR (((sc.m + wZ20 : ℤ) : ℝ) / (S20 : ℝ))) := by
      refine ⟨max_le ?_ ?_, le_min le_rfl ?_⟩
      · rw [← uhi_G_eq]
        have hcmp : -(uhi_XLoZ : ℝ) / (S20 : ℝ) ≤ (uhi_GZ : ℝ) / (S20 : ℝ) := by unfold uhi_XLoZ uhi_GZ S20; norm_num
        rw [neg_div] at hcmp; linarith [hX.1]
      · rw [← uhi_G_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast hmlo) hSR.le
      · rw [← uhi_G_eq]; exact div_le_div_of_nonneg_right (by exact_mod_cast hmhi) hSR.le
    have he := eval_bracket_on_iv_sound S20_pos wZ20_pos hG_mem hG_in hbr
    dsimp only [evalTargetBounds] at hlo hhi
    dsimp only at he
    rw [hlo, hhi] at he; exact he

theorem uhi_widths_lt_1e26 :
    ((uhi_xHHiZ - uhi_xHLoZ : ℤ) : ℝ) / (S20 : ℝ) < (1 : ℝ) / 10 ^ 26 ∧
    ((uhi_xGHiZ - uhi_xGLoZ : ℤ) : ℝ) / (S20 : ℝ) < (1 : ℝ) / 10 ^ 26 := by
  constructor
  · unfold uhi_xHHiZ uhi_xHLoZ S20; norm_num
  · unfold uhi_xGHiZ uhi_xGLoZ S20; norm_num

#print axioms seg_bracket_sound
#print axioms chain_bracket_sound
#print axioms TM.denotes_trigScaledTM
#print axioms ulo_ode_tight_enclosure
#print axioms ulo_xH_xG_tight
#print axioms ulo_widths_lt_1e26
#print axioms uhi_ode_tight_enclosure
#print axioms uhi_xH_xG_tight
#print axioms uhi_widths_lt_1e26

end Lean20J
end DT
