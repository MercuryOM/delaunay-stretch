import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace DT.Lean24A

/-- 可计算的符号位掩码：在每个宽度为 `w` 的槽位（共 `n` 个）的最高位（第 `w - 1` 位）置 `1`。 -/
def mask (n w : ℕ) : ℕ :=
  ((2 : ℕ) ^ (w - 1)) * ((2 ^ (n * w) - 1) / (2 ^ w - 1))

private lemma two_pow_mul_sub_one (w m : ℕ) :
    2 ^ ((m + 1) * w) - 1 = (2 ^ w - 1) + 2 ^ w * (2 ^ (m * w) - 1) := by
  have h1 : 2 ^ ((m + 1) * w) = 2 ^ w * 2 ^ (m * w) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
  have h2 : 1 ≤ 2 ^ (m * w) := Nat.one_le_two_pow
  have h3 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  rw [h1, Nat.mul_sub_left_distrib, Nat.mul_one]
  have h4 : 2 ^ w ≤ 2 ^ w * 2 ^ (m * w) := Nat.le_mul_of_pos_right _ h2
  omega

lemma geom_dvd (w m : ℕ) : (2 ^ w - 1) ∣ (2 ^ (m * w) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [two_pow_mul_sub_one]
    exact Nat.dvd_add (dvd_refl _) (dvd_mul_of_dvd_right ih _)

lemma geom_step (w m : ℕ) (hw : 0 < w) :
    (2 ^ ((m + 1) * w) - 1) / (2 ^ w - 1) =
      1 + 2 ^ w * ((2 ^ (m * w) - 1) / (2 ^ w - 1)) := by
  have hpos : 0 < 2 ^ w - 1 := by
    have : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.ne_of_gt hw)
    omega
  rcases geom_dvd w m with ⟨t, ht⟩
  rw [two_pow_mul_sub_one, ht,
    show (2 ^ w - 1) + 2 ^ w * ((2 ^ w - 1) * t) = (2 ^ w - 1) * (1 + 2 ^ w * t) by ring,
    Nat.mul_div_right _ hpos, Nat.mul_div_right _ hpos]

lemma testBit_geom (n w k : ℕ) (hw : 0 < w) (hk : k < n) :
    ((2 ^ (n * w) - 1) / (2 ^ w - 1)).testBit (k * w) = true := by
  induction n generalizing k with
  | zero => omega
  | succ m ih =>
    rw [geom_step w m hw]
    have htwo_pos : 0 < 2 ^ w := Nat.pow_pos (by decide : 0 < 2)
    have hlt1 : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.ne_of_gt hw)
    cases k with
    | zero =>
      simp only [Nat.zero_mul, Nat.testBit_zero, decide_eq_true_eq]
      have hdvd : 2 ∣ 2 ^ w := dvd_pow_self 2 (Nat.ne_of_gt hw)
      rcases hdvd with ⟨t, ht⟩
      rw [ht, Nat.mul_assoc]
      omega
    | succ k' =>
      have hk' : k' < m := by omega
      have hidx : (k' + 1) * w = k' * w + w := by rw [Nat.add_mul, Nat.one_mul]
      rw [hidx, Nat.testBit_add,
        Nat.add_mul_div_left _ _ htwo_pos,
        Nat.div_eq_of_lt hlt1,
        Nat.zero_add]
      exact ih k' hk'

lemma testBit_mask (n w k : ℕ) (hw : 0 < w) (hk : k < n) :
    (mask n w).testBit (k * w + (w - 1)) = true := by
  unfold mask
  have hcomm : 2 ^ (w - 1) * ((2 ^ (n * w) - 1) / (2 ^ w - 1)) =
      ((2 ^ (n * w) - 1) / (2 ^ w - 1)) <<< (w - 1) := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm]
  rw [hcomm, Nat.testBit_shiftLeft]
  simp only [Nat.le_add_left, decide_true, Bool.true_and, Nat.add_sub_cancel]
  exact testBit_geom n w k hw hk

private lemma testBit_add_mul_pow_eq_true {q r k w : ℕ} (hw : 1 ≤ w)
    (hlo : 2 ^ (k * w + (w - 1)) ≤ r)
    (hhi : r < 2 ^ ((k + 1) * w)) :
    (q * 2 ^ ((k + 1) * w) + r).testBit (k * w + (w - 1)) = true := by
  set p := k * w + (w - 1)
  have hp1 : (k + 1) * w = p + 1 := by
    change (k + 1) * w = k * w + (w - 1) + 1
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hpow : 2 ^ ((k + 1) * w) = 2 ^ p * 2 := by
    rw [hp1, Nat.pow_succ]
  have hdiv_pos : 0 < 2 ^ p := Nat.pow_pos (by decide : 0 < 2)
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have hdiv_eq : (q * 2 ^ ((k + 1) * w) + r) / 2 ^ p = r / 2 ^ p + 2 * q := by
    rw [show q * 2 ^ ((k + 1) * w) + r = r + 2 ^ p * (2 * q) by rw [hpow]; ring,
      Nat.add_mul_div_left _ _ hdiv_pos]
  rw [hdiv_eq, Nat.add_mul_mod_self_left]
  have hr_ge : 1 ≤ r / 2 ^ p := by
    exact (Nat.le_div_iff_mul_le hdiv_pos).2 (by simpa [Nat.one_mul] using hlo)
  have hr_lt : r / 2 ^ p < 2 := by
    exact Nat.div_lt_of_lt_mul (by rw [← hpow]; exact hhi)
  omega

/-- 低位项绝对值上界：若 `addr` 单射且每项系数满足 `4 * |c i| < 2 ^ w`，
    则所有 `addr i < k` 的项之和满足 `4 * |low| ≤ (2 ^ w) ^ k - 1`。 -/
private lemma four_mul_abs_low_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w k : ℕ) (addr : ι → ℕ) (hinj : Function.Injective addr)
    (c : ι → ℤ) (hbound : ∀ i, 4 * |c i| < (2 : ℤ) ^ w) :
    4 * |∑ i ∈ Finset.univ.filter (fun i => addr i < k), c i * ((2 : ℤ) ^ w) ^ (addr i)| ≤
      ((2 : ℤ) ^ w) ^ k - 1 := by
  set B : ℤ := (2 : ℤ) ^ w
  set S : Finset ι := Finset.univ.filter (fun i => addr i < k)
  have hB_pos : 0 < B := by positivity
  have hB_ge1 : 1 ≤ B := by omega
  have h1 : |∑ i ∈ S, c i * B ^ (addr i)| ≤ ∑ i ∈ S, |c i * B ^ (addr i)| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : 4 * |∑ i ∈ S, c i * B ^ (addr i)| ≤ ∑ i ∈ S, (4 * |c i|) * B ^ (addr i) := by
    calc 4 * |∑ i ∈ S, c i * B ^ (addr i)|
        ≤ 4 * ∑ i ∈ S, |c i * B ^ (addr i)| := by linarith
      _ = ∑ i ∈ S, 4 * |c i * B ^ (addr i)| := Finset.mul_sum _ _ _
      _ = ∑ i ∈ S, (4 * |c i|) * B ^ (addr i) := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [abs_mul, abs_of_nonneg (pow_nonneg (le_of_lt hB_pos) _), mul_assoc]
  have h3 : ∑ i ∈ S, (4 * |c i|) * B ^ (addr i) ≤ ∑ i ∈ S, (B - 1) * B ^ (addr i) := by
    refine Finset.sum_le_sum ?_
    intro i _
    have hc : 4 * |c i| ≤ B - 1 := by have := hbound i; omega
    exact mul_le_mul_of_nonneg_right hc (pow_nonneg (le_of_lt hB_pos) _)
  have h4 : ∑ i ∈ S, (B - 1) * B ^ (addr i) = ∑ j ∈ S.image addr, (B - 1) * B ^ j := by
    symm
    exact Finset.sum_image (fun x _ y _ hxy => hinj hxy)
  have hsub : S.image addr ⊆ Finset.range k := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  have h5 : ∑ j ∈ S.image addr, (B - 1) * B ^ j ≤ ∑ j ∈ Finset.range k, (B - 1) * B ^ j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
    intro j _ _
    exact mul_nonneg (by omega) (pow_nonneg (le_of_lt hB_pos) _)
  have h6 : ∑ j ∈ Finset.range k, (B - 1) * B ^ j = B ^ k - 1 := by
    have hg := geom_sum_mul B k
    calc ∑ j ∈ Finset.range k, (B - 1) * B ^ j
        = (∑ j ∈ Finset.range k, B ^ j) * (B - 1) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
      _ = B ^ k - 1 := hg
  linarith

/-- 无进位符号检查（一般 `1 ≤ w` 版本）：任意有限索引上地址单射且 `< n`，
    每项系数满足 `4 * |c i| < 2 ^ w`。若编码值 `v ≥ 0` 且 `v.toNat &&& mask n w = 0`，
    则所有系数均非负。 -/
theorem nonneg_coeffs_of_mask_eq_zero_of_one_le
    {ι : Type*} [Fintype ι]
    (n w : ℕ) (hw : 1 ≤ w)
    (addr : ι → ℕ) (hinj : Function.Injective addr) (hlt : ∀ i, addr i < n)
    (c : ι → ℤ) (hbound : ∀ i, 4 * |c i| < (2 : ℤ) ^ w)
    (v : ℤ) (hv_eq : v = ∑ i : ι, c i * ((2 : ℤ) ^ w) ^ (addr i))
    (hv_nonneg : 0 ≤ v)
    (hmask : v.toNat &&& mask n w = 0) :
    ∀ i : ι, 0 ≤ c i := by
  classical
  intro i₀
  by_contra hneg
  push Not at hneg
  set B : ℤ := (2 : ℤ) ^ w
  set k : ℕ := addr i₀
  have hk_lt : k < n := hlt i₀
  have hB_pos : 0 < B := by positivity
  have hBk_pos : 0 < B ^ k := pow_pos hB_pos k
  have hBk1_pos : 0 < B ^ (k + 1) := pow_pos hB_pos (k + 1)
  set S_lo : Finset ι := Finset.univ.filter (fun i => addr i < k)
  set S_eq : Finset ι := Finset.univ.filter (fun i => addr i = k)
  set S_hi : Finset ι := Finset.univ.filter (fun i => k < addr i)
  have hEq_singleton : S_eq = {i₀} := by
    ext i
    simp only [S_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hi => hinj hi, fun hi => by subst hi; rfl⟩
  have hsplit : v =
      (∑ i ∈ S_hi, c i * B ^ (addr i)) +
      (c i₀ * B ^ k + ∑ i ∈ S_lo, c i * B ^ (addr i)) := by
    rw [hv_eq]
    have hdisj_lo_eq : Disjoint S_lo S_eq := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp hi1).2
      have h2 := (Finset.mem_filter.mp hi2).2
      omega
    have hdisj_hi : Disjoint S_hi (S_lo ∪ S_eq) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      have h1 := (Finset.mem_filter.mp hi1).2
      rcases Finset.mem_union.mp hi2 with hlo | heq
      · have h2 := (Finset.mem_filter.mp hlo).2; omega
      · have h2 := (Finset.mem_filter.mp heq).2; omega
    have hunion : Finset.univ = S_hi ∪ (S_lo ∪ S_eq) := by
      ext i
      simp only [S_hi, S_lo, S_eq, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
        true_and, true_iff]
      omega
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj_hi, Finset.sum_union hdisj_lo_eq, hEq_singleton,
      Finset.sum_singleton, add_comm (∑ i ∈ S_lo, _)]
  set low : ℤ := ∑ i ∈ S_lo, c i * B ^ (addr i)
  set high : ℤ := ∑ i ∈ S_hi, c i * B ^ (addr i)
  have hlow_abs : 4 * |low| ≤ B ^ k - 1 :=
    four_mul_abs_low_le w k addr hinj c hbound
  have hlow_bounds : -(B ^ k - 1) ≤ 4 * low ∧ 4 * low ≤ B ^ k - 1 := by
    have h := abs_le.mp (show |4 * low| ≤ B ^ k - 1 by
      rw [abs_mul, show |(4 : ℤ)| = 4 by decide]; exact hlow_abs)
    exact h
  have hc_abs := abs_lt.mp (show |4 * c i₀| < B by
    rw [abs_mul, show |(4 : ℤ)| = 4 by decide]; exact hbound i₀)
  have hc_lo : -B + 1 ≤ 4 * c i₀ := by omega
  have hc_hi : c i₀ ≤ -1 := by omega
  set r : ℤ := B ^ (k + 1) + (c i₀ * B ^ k + low)
  have hr_lt : r < B ^ (k + 1) := by
    have h1 : (4 * c i₀) * B ^ k ≤ (-4) * B ^ k :=
      mul_le_mul_of_nonneg_right (by omega) (le_of_lt hBk_pos)
    have h4 : 4 * (c i₀ * B ^ k + low) < 0 := by linarith [hlow_bounds.2]
    linarith
  have hpow_half : 2 * B = 4 * (2 : ℤ) ^ (w - 1) := by
    change 2 * (2 : ℤ) ^ w = 4 * (2 : ℤ) ^ (w - 1)
    have hw_eq : w = (w - 1) + 1 := by omega
    conv_lhs => rw [hw_eq, pow_succ]
    ring
  have hr_ge : (2 : ℤ) ^ (w - 1) * B ^ k ≤ r := by
    have h1 : (-B + 1) * B ^ k ≤ (4 * c i₀) * B ^ k :=
      mul_le_mul_of_nonneg_right hc_lo (le_of_lt hBk_pos)
    have h4_eq : 4 * r = 4 * B * B ^ k + (4 * c i₀) * B ^ k + 4 * low := by
      change 4 * (B ^ (k + 1) + (c i₀ * B ^ k + low)) = _
      rw [pow_succ]
      ring
    have h4_ge : 4 * ((2 : ℤ) ^ (w - 1) * B ^ k) ≤ 4 * r := by
      have hl : 4 * ((2 : ℤ) ^ (w - 1) * B ^ k) = 2 * B * B ^ k := by
        rw [← mul_assoc, ← hpow_half]
      rw [hl, h4_eq]
      nlinarith [hlow_bounds.1]
    omega
  have hr_nonneg : 0 ≤ r := by
    have : 0 ≤ (2 : ℤ) ^ (w - 1) * B ^ k := by positivity
    linarith
  have hdvd_high : B ^ (k + 1) ∣ high := by
    refine Finset.dvd_sum ?_
    intro i hi
    have hki : k + 1 ≤ addr i := by
      have := (Finset.mem_filter.mp hi).2
      omega
    exact dvd_mul_of_dvd_right (pow_dvd_pow B hki) _
  rcases hdvd_high with ⟨q, hq⟩
  have hv_decomp : v = (q - 1) * B ^ (k + 1) + r := by
    rw [hsplit]
    change high + (c i₀ * B ^ k + low) = (q - 1) * B ^ (k + 1) + (B ^ (k + 1) + (c i₀ * B ^ k + low))
    rw [hq]
    ring
  have hq1_nonneg : 0 ≤ q - 1 := by
    by_contra hq_neg
    have hq_le : q - 1 ≤ -1 := by omega
    have hmul : (q - 1) * B ^ (k + 1) ≤ (-1) * B ^ (k + 1) :=
      mul_le_mul_of_nonneg_right hq_le (le_of_lt hBk1_pos)
    linarith
  have hBk1_nat : B ^ (k + 1) = ((2 ^ ((k + 1) * w) : ℕ) : ℤ) := by
    change ((2 : ℤ) ^ w) ^ (k + 1) = _
    rw [← pow_mul, mul_comm w (k + 1)]
    push_cast
    rfl
  have hhalf_nat : (2 : ℤ) ^ (w - 1) * B ^ k = ((2 ^ (k * w + (w - 1)) : ℕ) : ℤ) := by
    change (2 : ℤ) ^ (w - 1) * ((2 : ℤ) ^ w) ^ k = _
    rw [← pow_mul, mul_comm w k, ← pow_add, add_comm (w - 1) (k * w)]
    push_cast
    rfl
  have hv_nat : v.toNat = (q - 1).toNat * 2 ^ ((k + 1) * w) + r.toNat := by
    apply (Nat.cast_inj (R := ℤ)).mp
    rw [Int.toNat_of_nonneg hv_nonneg, hv_decomp, hBk1_nat]
    push_cast
    rw [Int.toNat_of_nonneg hq1_nonneg, Int.toNat_of_nonneg hr_nonneg]
  have hr_nat_lo : 2 ^ (k * w + (w - 1)) ≤ r.toNat := by
    have : ((2 ^ (k * w + (w - 1)) : ℕ) : ℤ) ≤ (r.toNat : ℤ) := by
      rw [← hhalf_nat, Int.toNat_of_nonneg hr_nonneg]
      exact hr_ge
    exact_mod_cast this
  have hr_nat_hi : r.toNat < 2 ^ ((k + 1) * w) := by
    have : (r.toNat : ℤ) < ((2 ^ ((k + 1) * w) : ℕ) : ℤ) := by
      rw [← hBk1_nat, Int.toNat_of_nonneg hr_nonneg]
      exact hr_lt
    exact_mod_cast this
  have hbit_v : v.toNat.testBit (k * w + (w - 1)) = true := by
    rw [hv_nat]
    exact testBit_add_mul_pow_eq_true hw hr_nat_lo hr_nat_hi
  have hbit_m : (mask n w).testBit (k * w + (w - 1)) = true :=
    testBit_mask n w k (by omega) hk_lt
  have hbit_and : (v.toNat &&& mask n w).testBit (k * w + (w - 1)) = true := by
    rw [Nat.testBit_and, hbit_v, hbit_m]
    rfl
  rw [hmask, Nat.zero_testBit] at hbit_and
  exact Bool.false_ne_true hbit_and

/-- 主定理（Round 24 A 组接口）：设 `ι` 为有限类型，`addr : ι → ℕ` 单射且值 `< n`，
    `3 ≤ w`，`∀ i, 4 * |c i| < 2 ^ w`，`v = ∑ i, c i * (2 ^ w) ^ (addr i)`。
    若 `0 ≤ v` 且 `v.toNat &&& mask n w = 0`，则 `∀ i, 0 ≤ c i`。 -/
theorem nonneg_coeffs_of_mask_eq_zero
    {ι : Type*} [Fintype ι]
    (n w : ℕ) (hw : 3 ≤ w)
    (addr : ι → ℕ) (hinj : Function.Injective addr) (hlt : ∀ i, addr i < n)
    (c : ι → ℤ) (hbound : ∀ i, 4 * |c i| < (2 : ℤ) ^ w)
    (v : ℤ) (hv_eq : v = ∑ i : ι, c i * ((2 : ℤ) ^ w) ^ (addr i))
    (hv_nonneg : 0 ≤ v)
    (hmask : v.toNat &&& mask n w = 0) :
    ∀ i : ι, 0 ≤ c i :=
  nonneg_coeffs_of_mask_eq_zero_of_one_le n w (by omega) addr hinj hlt c hbound v hv_eq
    hv_nonneg hmask

/-- 便捷推论：直接以求和式表述，无需单独引入 `v`。 -/
theorem nonneg_coeffs_of_sum_mask_eq_zero
    {ι : Type*} [Fintype ι]
    (n w : ℕ) (hw : 3 ≤ w)
    (addr : ι → ℕ) (hinj : Function.Injective addr) (hlt : ∀ i, addr i < n)
    (c : ι → ℤ) (hbound : ∀ i, 4 * |c i| < (2 : ℤ) ^ w)
    (hv_nonneg : 0 ≤ ∑ i : ι, c i * ((2 : ℤ) ^ w) ^ (addr i))
    (hmask : (∑ i : ι, c i * ((2 : ℤ) ^ w) ^ (addr i)).toNat &&& mask n w = 0) :
    ∀ i : ι, 0 ≤ c i :=
  nonneg_coeffs_of_mask_eq_zero n w hw addr hinj hlt c hbound _ rfl hv_nonneg hmask

-- 小规模核内自检（`mask 3 3 = 4 + 32 + 256 = 292`）
example : mask 3 3 = 292 := by decide

#print axioms DT.Lean24A.mask
#print axioms DT.Lean24A.geom_dvd
#print axioms DT.Lean24A.geom_step
#print axioms DT.Lean24A.testBit_geom
#print axioms DT.Lean24A.testBit_mask
#print axioms DT.Lean24A.nonneg_coeffs_of_mask_eq_zero_of_one_le
#print axioms DT.Lean24A.nonneg_coeffs_of_mask_eq_zero
#print axioms DT.Lean24A.nonneg_coeffs_of_sum_mask_eq_zero

end DT.Lean24A
