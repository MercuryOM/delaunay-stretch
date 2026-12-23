import Outer18

/-!
# Lean19J：将 `Lean18/B_anti.py` 的纯整数 Bernstein 证明逐层形式化

本模块在独立命名空间 `DT.Lean19J` 下，逐层形式化 `outputs/Lean18/B_anti.py` 的精确整数
Bernstein 验证管线，并直接对接 `DT.Turn.DerivativeBox`（`outputs/Lean18/Outer18.lean`）：

1. **1D Bernstein 基与评价** (`bernB`, `evalB1`)：非负性、对称性、单位分解、线性性、上下界。
2. **1D de Casteljau 中点二分矩阵** (`leftMat`, `rightMat`, `leftSubdiv`, `rightSubdiv`)：
   逐项对应 `B_anti.py` 中的 `halves(n)`，证明精确缩放恒等式：
   - `evalB1 (leftSubdiv c) t = 2^n * evalB1 c (t / 2)`
   - `evalB1 (rightSubdiv c) t = 2^n * evalB1 c ((1 + t) / 2)`
   并导出左右两半非负推原区间非负（`evalB1_nonneg_of_halves`），
   以及与 `B_anti.py` 列表表示 `halvesList` / `matVecList` 的等价定理。
3. **3D 张量 Bernstein 评价与分轴二分** (`Tensor3`, `evalB3`, `subdivAxis`)：
   对应 `B_anti.py` 的 `act(coef, axis, A)`（axis ∈ {0, 1, 2}），证明 3 轴二分可靠性定理。
4. **递归证书树可靠性** (`CertTree`, `checkTree`, `checkTreeCyclic`)：
   不展开 4794 个叶子，仅用归纳证明：若 `checkTree c tr = true`，则 `evalB3 c ≥ 0` 于 `[0,1]^3`。
   另附与 `B_anti.py` `a = len(path) % 3` 一致的 `checkTreeCyclic` 及带缩放分母版本。
5. **单项式 → Bernstein 变换矩阵** (`monomToBernMat`, 对应 `B_anti.py` 的 `matrix(diff)`)：
   证明对任意满足 `∀ i ≤ n, C(n, i) ∣ D` 的 `D` 及次数 `≤ n` 的多项式 `p`，
   `evalB1 (monomToBern n D p) t = D * evalPow p (2 * t - 1)`。
6. **Chebyshev `T_i` / `dT_i` 多项式表示与 `Outer18.DerivativeBox` 对接**：
   证明 `chebT` 与 `DT.Turn.dT` 在 `i < 10` 上等于 `B_anti.py` 的精确整数多项式，
   建立 `initCoef`（`9×10×10` 纯整数张量）与 `DT.Turn.tensor dT` 的精确恒等式，
   最终无条件证毕 `derivativeBox_of_certTree` 和 `derivativeBox_of_certTreeCyclic`。

零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。
-/

namespace DT.Lean19J

open Real Set Finset
open DT.Lean17J DT.Turn

noncomputable section

/-! ## 1. 一维 Bernstein 基与基本性质 -/

/-- n 次 Bernstein 基多项式 `B_{n,k}(t) = C(n,k) t^k (1-t)^{n-k}`。 -/
def bernB (n k : ℕ) (t : ℝ) : ℝ :=
  (Nat.choose n k : ℝ) * t ^ k * (1 - t) ^ (n - k)

lemma bernB_nonneg {n k : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 ≤ bernB n k t := by
  unfold bernB
  have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  positivity

lemma bernB_symm {n k : ℕ} (hk : k ≤ n) (t : ℝ) :
    bernB n (n - k) (1 - t) = bernB n k t := by
  unfold bernB
  rw [Nat.choose_symm hk, Nat.sub_sub_self hk, sub_sub_cancel]
  ring

/-- 单位分解：`∑_{k=0}^{n} B_{n,k}(t) = 1`。 -/
theorem sum_bernB (n : ℕ) (t : ℝ) :
    ∑ k ∈ Finset.range (n + 1), bernB n k t = 1 := by
  calc ∑ k ∈ Finset.range (n + 1), bernB n k t
      = ∑ k ∈ Finset.range (n + 1), t ^ k * (1 - t) ^ (n - k) * (Nat.choose n k : ℝ) := by
          apply Finset.sum_congr rfl; intro k _; unfold bernB; ring
    _ = (t + (1 - t)) ^ n := (add_pow t (1 - t) n).symm
    _ = 1 := by simp

theorem sum_bernB_fin (n : ℕ) (t : ℝ) :
    ∑ k : Fin (n + 1), bernB n k.1 t = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => bernB n k t)]
  exact sum_bernB n t

/-- 一维整数 Bernstein 系数向量的实数评价。 -/
def evalB1 {n : ℕ} (c : Fin (n + 1) → ℤ) (t : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), (c k : ℝ) * bernB n k.1 t

/-- 系数全非负时，`evalB1 c t ≥ 0` 于 `[0, 1]`。 -/
theorem evalB1_nonneg_of_nonneg {n : ℕ} {c : Fin (n + 1) → ℤ}
    (hc : ∀ k, 0 ≤ c k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    0 ≤ evalB1 c t := by
  unfold evalB1
  apply Finset.sum_nonneg
  intro k _
  exact mul_nonneg (by exact_mod_cast hc k) (bernB_nonneg ht.1 ht.2)

/-- 系数全有下界 `low` 时，`low ≤ evalB1 c t` 于 `[0, 1]`。 -/
theorem le_evalB1_of_forall_le {n : ℕ} {c : Fin (n + 1) → ℤ} {low : ℤ}
    (hc : ∀ k, low ≤ c k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (low : ℝ) ≤ evalB1 c t := by
  calc (low : ℝ) = (low : ℝ) * 1 := (mul_one _).symm
    _ = (low : ℝ) * ∑ k : Fin (n + 1), bernB n k.1 t := by rw [sum_bernB_fin]
    _ = ∑ k : Fin (n + 1), (low : ℝ) * bernB n k.1 t := Finset.mul_sum _ _ _
    _ ≤ ∑ k : Fin (n + 1), (c k : ℝ) * bernB n k.1 t := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc k) (bernB_nonneg ht.1 ht.2)

/-- 翻转系数向量对应 `t ↦ 1 - t`。 -/
def revVec {n : ℕ} (c : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ :=
  fun k => c k.rev

theorem evalB1_revVec {n : ℕ} (c : Fin (n + 1) → ℤ) (t : ℝ) :
    evalB1 (revVec c) t = evalB1 c (1 - t) := by
  unfold evalB1 revVec
  rw [← Equiv.sum_comp Fin.revPerm (fun k : Fin (n + 1) => (c k : ℝ) * bernB n k.1 (1 - t))]
  apply Finset.sum_congr rfl
  intro k _
  change (c k.rev : ℝ) * bernB n k.1 t = (c k.rev : ℝ) * bernB n k.rev.1 (1 - t)
  have hk : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
  have hrev : k.rev.1 = n - k.1 := by
    simp [Fin.val_rev]
  rw [hrev, bernB_symm hk t]

/-! ## 2. 一维 de Casteljau 中点二分变换（对应 `B_anti.py` 的 `halves(n)`） -/

/-- `B_anti.py` 中左半区间矩阵 `A[i][j] = C(i, j) * 2^(n - i)`。 -/
def leftMat (n : ℕ) (i j : Fin (n + 1)) : ℤ :=
  (Nat.choose i.1 j.1 * 2 ^ (n - i.1) : ℕ)

/-- `B_anti.py` 中右半区间矩阵 `B[i][j] = A[n-i][n-j]`。 -/
def rightMat (n : ℕ) (i j : Fin (n + 1)) : ℤ :=
  leftMat n i.rev j.rev

/-- 矩阵作用在整数向量上。 -/
def matVec {m n : ℕ} (A : Fin (m + 1) → Fin (n + 1) → ℤ) (c : Fin (n + 1) → ℤ) :
    Fin (m + 1) → ℤ :=
  fun i => ∑ j : Fin (n + 1), A i j * c j

/-- 左半区间 de Casteljau 中点二分（已乘缩放因子 `2^n`）。 -/
def leftSubdiv {n : ℕ} (c : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ :=
  matVec (leftMat n) c

/-- 右半区间 de Casteljau 中点二分（已乘缩放因子 `2^n`）。 -/
def rightSubdiv {n : ℕ} (c : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ :=
  matVec (rightMat n) c

/-- 组合数核心恒等式：`C(n, i) * C(i, j) = C(n, j) * C(n - j, i - j)`。 -/
private lemma choose_mul_choose_eq {n i j : ℕ} (hji : j ≤ i) (_hin : i ≤ n) :
    Nat.choose n i * Nat.choose i j = Nat.choose n j * Nat.choose (n - j) (i - j) :=
  Nat.choose_mul hji

/-- `leftMat` 基函数转换核心恒等式。 -/
theorem sum_leftMat_mul_bernB (n j : ℕ) (hj : j ≤ n) (t : ℝ) :
    ∑ i ∈ Finset.range (n + 1), (Nat.choose i j * 2 ^ (n - i) : ℝ) * bernB n i t =
      (2 : ℝ) ^ n * bernB n j (t / 2) := by
  -- 去掉 j > i 的零项
  have htrim : ∑ i ∈ Finset.range (n + 1), (Nat.choose i j * 2 ^ (n - i) : ℝ) * bernB n i t =
      ∑ m ∈ Finset.range (n - j + 1),
        (Nat.choose (j + m) j * 2 ^ (n - (j + m)) : ℝ) * bernB n (j + m) t := by
    have hsplit : Finset.range (n + 1) = Finset.range j ∪ Finset.Ico j (n + 1) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range j) (Finset.Ico j (n + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hzero : ∑ i ∈ Finset.range j, (Nat.choose i j * 2 ^ (n - i) : ℝ) * bernB n i t = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp only [Finset.mem_range] at hi
      rw [Nat.choose_eq_zero_of_lt hi]
      simp
    rw [hzero, zero_add]
    refine Finset.sum_bij (fun i _ => i - j) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢
      omega
    · intro i1 hi1 i2 hi2 heq
      simp only [Finset.mem_Ico] at hi1 hi2
      omega
    · intro m hm
      simp only [Finset.mem_range, Finset.mem_Ico] at hm ⊢
      exact ⟨j + m, ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      simp only [Finset.mem_Ico] at hi
      have hji : j + (i - j) = i := by omega
      rw [hji]
  rw [htrim]
  -- 用二项式定理求和
  have hterm : ∀ m ∈ Finset.range (n - j + 1),
      (Nat.choose (j + m) j * 2 ^ (n - (j + m)) : ℝ) * bernB n (j + m) t =
        (Nat.choose n j : ℝ) * t ^ j *
          (t ^ m * (2 * (1 - t)) ^ (n - j - m) * (Nat.choose (n - j) m : ℝ)) := by
    intro m hm
    simp only [Finset.mem_range] at hm
    have hin : j + m ≤ n := by omega
    have hji : j ≤ j + m := Nat.le_add_right j m
    have hc : (Nat.choose n (j + m) : ℝ) * (Nat.choose (j + m) j : ℝ) =
        (Nat.choose n j : ℝ) * (Nat.choose (n - j) m : ℝ) := by
      have hnat := choose_mul_choose_eq hji hin
      rw [Nat.add_sub_cancel_left] at hnat
      exact_mod_cast hnat
    have hsub : n - (j + m) = n - j - m := by omega
    unfold bernB
    rw [hsub, pow_add, mul_pow]
    calc ((Nat.choose (j + m) j : ℝ) * (2 : ℝ) ^ (n - j - m)) *
            ((Nat.choose n (j + m) : ℝ) * (t ^ j * t ^ m) * (1 - t) ^ (n - j - m))
        = ((Nat.choose n (j + m) : ℝ) * (Nat.choose (j + m) j : ℝ)) *
            (t ^ j * t ^ m * ((2 : ℝ) ^ (n - j - m) * (1 - t) ^ (n - j - m))) := by ring
      _ = ((Nat.choose n j : ℝ) * (Nat.choose (n - j) m : ℝ)) *
            (t ^ j * t ^ m * ((2 : ℝ) ^ (n - j - m) * (1 - t) ^ (n - j - m))) := by rw [hc]
      _ = (Nat.choose n j : ℝ) * t ^ j *
            (t ^ m * ((2 : ℝ) ^ (n - j - m) * (1 - t) ^ (n - j - m)) * (Nat.choose (n - j) m : ℝ)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow t (2 * (1 - t)) (n - j)]
  have hadd : t + 2 * (1 - t) = 2 - t := by ring
  rw [hadd]
  unfold bernB
  have hpow2 : (2 : ℝ) ^ n = (2 : ℝ) ^ j * (2 : ℝ) ^ (n - j) := by
    rw [← pow_add, Nat.add_sub_cancel' hj]
  rw [hpow2]
  have hdiv : (2 : ℝ) ^ j * (t / 2) ^ j = t ^ j := by
    rw [div_pow]
    field_simp
  have hdiv2 : (2 : ℝ) ^ (n - j) * (1 - t / 2) ^ (n - j) = (2 - t) ^ (n - j) := by
    rw [← mul_pow]
    congr 1
    ring
  calc (Nat.choose n j : ℝ) * t ^ j * (2 - t) ^ (n - j)
      = (Nat.choose n j : ℝ) * ((2 : ℝ) ^ j * (t / 2) ^ j) *
          ((2 : ℝ) ^ (n - j) * (1 - t / 2) ^ (n - j)) := by rw [hdiv, hdiv2]
    _ = (2 : ℝ) ^ j * (2 : ℝ) ^ (n - j) *
          ((Nat.choose n j : ℝ) * (t / 2) ^ j * (1 - t / 2) ^ (n - j)) := by ring

/-- 一维左半区间 de Casteljau 中点二分的实数正确性：
`evalB1 (leftSubdiv c) t = 2^n * evalB1 c (t / 2)`。 -/
theorem evalB1_leftSubdiv {n : ℕ} (c : Fin (n + 1) → ℤ) (t : ℝ) :
    evalB1 (leftSubdiv c) t = (2 : ℝ) ^ n * evalB1 c (t / 2) := by
  unfold evalB1 leftSubdiv matVec leftMat
  simp_rw [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hpull : ∀ i : Fin (n + 1),
      (Nat.choose i.1 j.1 : ℝ) * (2 : ℝ) ^ (n - i.1) * (c j : ℝ) * bernB n i.1 t =
        (c j : ℝ) * ((Nat.choose i.1 j.1 * 2 ^ (n - i.1) : ℝ) * bernB n i.1 t) := by
    intro i; ring
  simp_rw [hpull]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun i => (Nat.choose i j.1 * 2 ^ (n - i) : ℝ) * bernB n i t)]
  rw [sum_leftMat_mul_bernB n j.1 (Nat.lt_succ_iff.mp j.2) t]
  ring

/-- 右半矩阵满足 `rightSubdiv c = revVec (leftSubdiv (revVec c))`。 -/
theorem rightSubdiv_eq_rev {n : ℕ} (c : Fin (n + 1) → ℤ) :
    rightSubdiv c = revVec (leftSubdiv (revVec c)) := by
  funext i
  unfold rightSubdiv leftSubdiv matVec rightMat revVec
  dsimp only
  rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin (n + 1) => leftMat n i.rev j * c j.rev)]
  apply Finset.sum_congr rfl
  intro j _
  simp [Fin.revPerm]

/-- 一维右半区间 de Casteljau 中点二分的实数正确性：
`evalB1 (rightSubdiv c) t = 2^n * evalB1 c ((1 + t) / 2)`。 -/
theorem evalB1_rightSubdiv {n : ℕ} (c : Fin (n + 1) → ℤ) (t : ℝ) :
    evalB1 (rightSubdiv c) t = (2 : ℝ) ^ n * evalB1 c ((1 + t) / 2) := by
  rw [rightSubdiv_eq_rev, evalB1_revVec, evalB1_leftSubdiv, evalB1_revVec]
  congr 2
  ring

/-- 左、右两半在 `[0, 1]` 上非负，则原多项式在 `[0, 1]` 上非负。 -/
theorem evalB1_nonneg_of_halves {n : ℕ} (c : Fin (n + 1) → ℤ)
    (hl : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ evalB1 (leftSubdiv c) t)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ evalB1 (rightSubdiv c) t) :
    ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ evalB1 c s := by
  intro s hs
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  by_cases hmid : s ≤ 1 / 2
  · have ht : 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
    have h := hl (2 * s) ht
    rw [evalB1_leftSubdiv, show 2 * s / 2 = s by ring] at h
    exact nonneg_of_mul_nonneg_right h h2pos
  · have ht : 2 * s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
    have h := hr (2 * s - 1) ht
    rw [evalB1_rightSubdiv, show (1 + (2 * s - 1)) / 2 = s by ring] at h
    exact nonneg_of_mul_nonneg_right h h2pos

/-- 一步中点二分判据：左右两半控制点均非负，则原 Bernstein 多项式在 `[0, 1]` 上非负。 -/
theorem evalB1_nonneg_of_subdiv_nonneg {n : ℕ} (c : Fin (n + 1) → ℤ)
    (hl : ∀ i, 0 ≤ leftSubdiv c i) (hr : ∀ i, 0 ≤ rightSubdiv c i) :
    ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ evalB1 c s :=
  evalB1_nonneg_of_halves c
    (fun _ ht => evalB1_nonneg_of_nonneg hl ht)
    (fun _ ht => evalB1_nonneg_of_nonneg hr ht)

/-- 统一的一维中点二分（`false` 为左半，`true` 为右半）。 -/
def subdiv1 {n : ℕ} (b : Bool) (c : Fin (n + 1) → ℤ) : Fin (n + 1) → ℤ :=
  if b then rightSubdiv c else leftSubdiv c

/-- `subdiv1` 对应的区间仿射映射 `[0,1] → [0, 1/2]` 或 `[1/2, 1]`。 -/
def halfMap (b : Bool) (t : ℝ) : ℝ :=
  if b then (1 + t) / 2 else t / 2

theorem evalB1_subdiv1 {n : ℕ} (b : Bool) (c : Fin (n + 1) → ℤ) (t : ℝ) :
    evalB1 (subdiv1 b c) t = (2 : ℝ) ^ n * evalB1 c (halfMap b t) := by
  cases b <;> simp [subdiv1, halfMap, evalB1_leftSubdiv, evalB1_rightSubdiv]

/-! ### 2b. 与 `B_anti.py` 列表版 `halves(n)` 的逐项一致 -/

/-- 直接照搬 `B_anti.py` 的 `halves(n)` 左半矩阵（`List (List Int)`）。 -/
def leftMatList (n : ℕ) : List (List Int) :=
  (List.range (n + 1)).map fun i =>
    (List.range (n + 1)).map fun j =>
      (Nat.choose i j * 2 ^ (n - i) : Nat)

/-- 直接照搬 `B_anti.py` 的 `halves(n)` 右半矩阵：`[row[::-1] for row in A[::-1]]`。 -/
def rightMatList (n : ℕ) : List (List Int) :=
  (leftMatList n).reverse.map List.reverse

/-- 列表矩阵与向量相乘（对应 `B_anti.py` 第 38 行）。 -/
def matVecList (A : List (List Int)) (c : List Int) : List Int :=
  A.map fun row => (List.zipWith (· * ·) row c).sum

private lemma list_sum_zipWith_eq_fin_sum {n : ℕ} (f g : Fin (n + 1) → ℤ) :
    (List.zipWith (· * ·) (List.ofFn f) (List.ofFn g)).sum =
      ∑ j : Fin (n + 1), f j * g j := by
  have hz : List.zipWith (· * ·) (List.ofFn f) (List.ofFn g) =
      List.ofFn (fun j : Fin (n + 1) => f j * g j) := by
    apply List.ext_getElem
    · simp
    · intro k hk1 hk2
      simp only [List.getElem_zipWith, List.getElem_ofFn]
  rw [hz, List.sum_ofFn]

theorem leftMatList_eq_ofFn (n : ℕ) :
    leftMatList n = List.ofFn (fun i : Fin (n + 1) => List.ofFn (leftMat n i)) := by
  apply List.ext_getElem
  · simp [leftMatList]
  · intro i hi1 hi2
    simp only [leftMatList, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, leftMat]

theorem rightMatList_eq_ofFn (n : ℕ) :
    rightMatList n = List.ofFn (fun i : Fin (n + 1) => List.ofFn (rightMat n i)) := by
  rw [rightMatList, leftMatList_eq_ofFn]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.length_map, List.length_reverse, List.length_ofFn] at hi1
    simp only [List.getElem_map, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.length_reverse, List.length_ofFn] at hj1
      simp only [List.getElem_reverse, List.length_ofFn, List.getElem_ofFn, rightMat]
      have hri : n + 1 - 1 - i = (⟨i, hi1⟩ : Fin (n + 1)).rev.1 := by
        simp [Fin.val_rev]
      have hrj : n + 1 - 1 - j = (⟨j, hj1⟩ : Fin (n + 1)).rev.1 := by
        simp [Fin.val_rev]
      simp only [leftMat, hri, hrj]

theorem matVecList_left_eq {n : ℕ} (c : Fin (n + 1) → ℤ) :
    matVecList (leftMatList n) (List.ofFn c) = List.ofFn (leftSubdiv c) := by
  rw [leftMatList_eq_ofFn, matVecList]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_ofFn, leftSubdiv, matVec]
    exact list_sum_zipWith_eq_fin_sum (leftMat n ⟨i, by simpa using hi2⟩) c

theorem matVecList_right_eq {n : ℕ} (c : Fin (n + 1) → ℤ) :
    matVecList (rightMatList n) (List.ofFn c) = List.ofFn (rightSubdiv c) := by
  rw [rightMatList_eq_ofFn, matVecList]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_ofFn, rightSubdiv, matVec]
    exact list_sum_zipWith_eq_fin_sum (rightMat n ⟨i, by simpa using hi2⟩) c

/-- 列表版 `leftMatList` 直接满足 1D Bernstein 中点二分恒等式。 -/
theorem evalB1_of_leftMatList {n : ℕ} (c : Fin (n + 1) → ℤ) (t : ℝ) :
    evalB1 (n := n) (fun i : Fin (n + 1) => (matVecList (leftMatList n) (List.ofFn c)).getD i.1 0) t =
      (2 : ℝ) ^ n * evalB1 c (t / 2) := by
  have heq : (fun i : Fin (n + 1) => (matVecList (leftMatList n) (List.ofFn c)).getD i.1 0) =
      leftSubdiv c := by
    rw [matVecList_left_eq]
    funext i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.2, ↓reduceDIte, Option.getD_some]
  rw [heq]
  exact evalB1_leftSubdiv c t

/-- 列表版 `rightMatList` 直接满足 1D Bernstein 中点二分恒等式。 -/
theorem evalB1_of_rightMatList {n : ℕ} (c : Fin (n + 1) → ℤ) (t : ℝ) :
    evalB1 (n := n) (fun i : Fin (n + 1) => (matVecList (rightMatList n) (List.ofFn c)).getD i.1 0) t =
      (2 : ℝ) ^ n * evalB1 c ((1 + t) / 2) := by
  have heq : (fun i : Fin (n + 1) => (matVecList (rightMatList n) (List.ofFn c)).getD i.1 0) =
      rightSubdiv c := by
    rw [matVecList_right_eq]
    funext i
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.2, ↓reduceDIte, Option.getD_some]
  rw [heq]
  exact evalB1_rightSubdiv c t

/-! ## 3. 三维张量 Bernstein 评价与分轴二分（对应 `B_anti.py` 的 `act`） -/

/-- `(n0, n1, n2)` 次三维整数 Bernstein 张量。 -/
abbrev Tensor3 (n0 n1 n2 : ℕ) :=
  Fin (n0 + 1) → Fin (n1 + 1) → Fin (n2 + 1) → ℤ

/-- 三维张量 Bernstein 评价。 -/
def evalB3 {n0 n1 n2 : ℕ} (c : Tensor3 n0 n1 n2) (t0 t1 t2 : ℝ) : ℝ :=
  ∑ i : Fin (n0 + 1), ∑ j : Fin (n1 + 1), ∑ k : Fin (n2 + 1),
    (c i j k : ℝ) * bernB n0 i.1 t0 * bernB n1 j.1 t1 * bernB n2 k.1 t2

theorem evalB3_nonneg_of_nonneg {n0 n1 n2 : ℕ} {c : Tensor3 n0 n1 n2}
    (hc : ∀ i j k, 0 ≤ c i j k)
    {t0 t1 t2 : ℝ} (h0 : t0 ∈ Icc (0 : ℝ) 1) (h1 : t1 ∈ Icc (0 : ℝ) 1) (h2 : t2 ∈ Icc (0 : ℝ) 1) :
    0 ≤ evalB3 c t0 t1 t2 := by
  unfold evalB3
  apply Finset.sum_nonneg; intro i _
  apply Finset.sum_nonneg; intro j _
  apply Finset.sum_nonneg; intro k _
  have hb0 := bernB_nonneg (n := n0) (k := i.1) h0.1 h0.2
  have hb1 := bernB_nonneg (n := n1) (k := j.1) h1.1 h1.2
  have hb2 := bernB_nonneg (n := n2) (k := k.1) h2.1 h2.2
  have hci : (0 : ℝ) ≤ c i j k := by exact_mod_cast hc i j k
  positivity

/-- 沿第 0、1、2 轴的矩阵作用（对应 `B_anti.py` 的 `act(coef, axis, A)`）。 -/
def actAxis0 {m n0 n1 n2 : ℕ} (A : Fin (m + 1) → Fin (n0 + 1) → ℤ)
    (c : Tensor3 n0 n1 n2) : Tensor3 m n1 n2 :=
  fun i j k => ∑ p : Fin (n0 + 1), A i p * c p j k

def actAxis1 {m n0 n1 n2 : ℕ} (A : Fin (m + 1) → Fin (n1 + 1) → ℤ)
    (c : Tensor3 n0 n1 n2) : Tensor3 n0 m n2 :=
  fun i j k => ∑ p : Fin (n1 + 1), A j p * c i p k

def actAxis2 {m n0 n1 n2 : ℕ} (A : Fin (m + 1) → Fin (n2 + 1) → ℤ)
    (c : Tensor3 n0 n1 n2) : Tensor3 n0 n1 m :=
  fun i j k => ∑ p : Fin (n2 + 1), A k p * c i j p

/-- `evalB3` 按第 0 轴展开为 1D `evalB1` 的外层和。 -/
private lemma evalB3_eq_axis0 {n0 n1 n2 : ℕ} (c : Tensor3 n0 n1 n2) (t0 t1 t2 : ℝ) :
    evalB3 c t0 t1 t2 =
      ∑ j : Fin (n1 + 1), ∑ k : Fin (n2 + 1),
        evalB1 (fun i => c i j k) t0 * bernB n1 j.1 t1 * bernB n2 k.1 t2 := by
  unfold evalB3 evalB1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  simp_rw [Finset.sum_mul]

/-- `evalB3` 按第 1 轴展开。 -/
private lemma evalB3_eq_axis1 {n0 n1 n2 : ℕ} (c : Tensor3 n0 n1 n2) (t0 t1 t2 : ℝ) :
    evalB3 c t0 t1 t2 =
      ∑ i : Fin (n0 + 1), ∑ k : Fin (n2 + 1),
        evalB1 (fun j => c i j k) t1 * bernB n0 i.1 t0 * bernB n2 k.1 t2 := by
  unfold evalB3 evalB1
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j _
  ring

/-- `evalB3` 按第 2 轴展开。 -/
private lemma evalB3_eq_axis2 {n0 n1 n2 : ℕ} (c : Tensor3 n0 n1 n2) (t0 t1 t2 : ℝ) :
    evalB3 c t0 t1 t2 =
      ∑ i : Fin (n0 + 1), ∑ j : Fin (n1 + 1),
        evalB1 (fun k => c i j k) t2 * bernB n0 i.1 t0 * bernB n1 j.1 t1 := by
  unfold evalB3 evalB1
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro k _
  ring

/-- 沿指定轴做一次中点二分（`b = false` 左半，`b = true` 右半）。 -/
def subdivAxis {n0 n1 n2 : ℕ} (a : Fin 3) (b : Bool)
    (c : Tensor3 n0 n1 n2) : Tensor3 n0 n1 n2 :=
  match a with
  | ⟨0, _⟩ => actAxis0 (if b then rightMat n0 else leftMat n0) c
  | ⟨1, _⟩ => actAxis1 (if b then rightMat n1 else leftMat n1) c
  | ⟨2, _⟩ => actAxis2 (if b then rightMat n2 else leftMat n2) c

/-- 沿 axis 0 中点二分的精确缩放定理。 -/
theorem evalB3_subdivAxis0 {n0 n1 n2 : ℕ} (b : Bool) (c : Tensor3 n0 n1 n2) (t0 t1 t2 : ℝ) :
    evalB3 (subdivAxis ⟨0, by decide⟩ b c) t0 t1 t2 =
      (2 : ℝ) ^ n0 * evalB3 c (halfMap b t0) t1 t2 := by
  rw [evalB3_eq_axis0, evalB3_eq_axis0, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  have h1 : (fun i => subdivAxis ⟨0, by decide⟩ b c i j k) =
      subdiv1 b (fun i => c i j k) := by
    cases b <;> rfl
  rw [h1, evalB1_subdiv1]
  ring

/-- 沿 axis 1 中点二分的精确缩放定理。 -/
theorem evalB3_subdivAxis1 {n0 n1 n2 : ℕ} (b : Bool) (c : Tensor3 n0 n1 n2) (t0 t1 t2 : ℝ) :
    evalB3 (subdivAxis ⟨1, by decide⟩ b c) t0 t1 t2 =
      (2 : ℝ) ^ n1 * evalB3 c t0 (halfMap b t1) t2 := by
  rw [evalB3_eq_axis1, evalB3_eq_axis1, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  have h1 : (fun j => subdivAxis ⟨1, by decide⟩ b c i j k) =
      subdiv1 b (fun j => c i j k) := by
    cases b <;> rfl
  rw [h1, evalB1_subdiv1]
  ring

/-- 沿 axis 2 中点二分的精确缩放定理。 -/
theorem evalB3_subdivAxis2 {n0 n1 n2 : ℕ} (b : Bool) (c : Tensor3 n0 n1 n2) (t0 t1 t2 : ℝ) :
    evalB3 (subdivAxis ⟨2, by decide⟩ b c) t0 t1 t2 =
      (2 : ℝ) ^ n2 * evalB3 c t0 t1 (halfMap b t2) := by
  rw [evalB3_eq_axis2, evalB3_eq_axis2, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  have h1 : (fun k => subdivAxis ⟨2, by decide⟩ b c i j k) =
      subdiv1 b (fun k => c i j k) := by
    cases b <;> rfl
  rw [h1, evalB1_subdiv1]
  ring

/-- 三维任一轴二分归约：左右子张量均在 `[0,1]^3` 非负，则父张量在 `[0,1]^3` 非负。 -/
theorem evalB3_nonneg_of_subdivAxis {n0 n1 n2 : ℕ} (a : Fin 3) (c : Tensor3 n0 n1 n2)
    (hl : ∀ t0 ∈ Icc (0 : ℝ) 1, ∀ t1 ∈ Icc (0 : ℝ) 1, ∀ t2 ∈ Icc (0 : ℝ) 1,
      0 ≤ evalB3 (subdivAxis a false c) t0 t1 t2)
    (hr : ∀ t0 ∈ Icc (0 : ℝ) 1, ∀ t1 ∈ Icc (0 : ℝ) 1, ∀ t2 ∈ Icc (0 : ℝ) 1,
      0 ≤ evalB3 (subdivAxis a true c) t0 t1 t2) :
    ∀ t0 ∈ Icc (0 : ℝ) 1, ∀ t1 ∈ Icc (0 : ℝ) 1, ∀ t2 ∈ Icc (0 : ℝ) 1,
      0 ≤ evalB3 c t0 t1 t2 := by
  intro t0 ht0 t1 ht1 t2 ht2
  fin_cases a
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ n0 := by positivity
    by_cases hmid : t0 ≤ 1 / 2
    · have h := hl (2 * t0) ⟨by linarith [ht0.1], by linarith⟩ t1 ht1 t2 ht2
      rw [evalB3_subdivAxis0, halfMap] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [show 2 * t0 / 2 = t0 by ring] at h
      exact nonneg_of_mul_nonneg_right h hpos
    · have h := hr (2 * t0 - 1) ⟨by linarith, by linarith [ht0.2]⟩ t1 ht1 t2 ht2
      rw [evalB3_subdivAxis0, halfMap] at h; simp only [↓reduceIte] at h
      rw [show (1 + (2 * t0 - 1)) / 2 = t0 by ring] at h
      exact nonneg_of_mul_nonneg_right h hpos
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ n1 := by positivity
    by_cases hmid : t1 ≤ 1 / 2
    · have h := hl t0 ht0 (2 * t1) ⟨by linarith [ht1.1], by linarith⟩ t2 ht2
      rw [evalB3_subdivAxis1, halfMap] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [show 2 * t1 / 2 = t1 by ring] at h
      exact nonneg_of_mul_nonneg_right h hpos
    · have h := hr t0 ht0 (2 * t1 - 1) ⟨by linarith, by linarith [ht1.2]⟩ t2 ht2
      rw [evalB3_subdivAxis1, halfMap] at h; simp only [↓reduceIte] at h
      rw [show (1 + (2 * t1 - 1)) / 2 = t1 by ring] at h
      exact nonneg_of_mul_nonneg_right h hpos
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ n2 := by positivity
    by_cases hmid : t2 ≤ 1 / 2
    · have h := hl t0 ht0 t1 ht1 (2 * t2) ⟨by linarith [ht2.1], by linarith⟩
      rw [evalB3_subdivAxis2, halfMap] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      rw [show 2 * t2 / 2 = t2 by ring] at h
      exact nonneg_of_mul_nonneg_right h hpos
    · have h := hr t0 ht0 t1 ht1 (2 * t2 - 1) ⟨by linarith, by linarith [ht2.2]⟩
      rw [evalB3_subdivAxis2, halfMap] at h; simp only [↓reduceIte] at h
      rw [show (1 + (2 * t2 - 1)) / 2 = t2 by ring] at h
      exact nonneg_of_mul_nonneg_right h hpos

/-! ## 4. 抽象证书树校验与可靠性（不展开 4794 叶） -/

/-- 检查三维张量全部控制点非负。 -/
def allNonneg3 {n0 n1 n2 : ℕ} (c : Tensor3 n0 n1 n2) : Bool :=
  (List.finRange (n0 + 1)).all fun i =>
    (List.finRange (n1 + 1)).all fun j =>
      (List.finRange (n2 + 1)).all fun k =>
        decide (0 ≤ c i j k)

theorem allNonneg3_iff {n0 n1 n2 : ℕ} (c : Tensor3 n0 n1 n2) :
    allNonneg3 c = true ↔ ∀ i j k, 0 ≤ c i j k := by
  simp [allNonneg3]

/-- 一般分轴证书树。 -/
inductive CertTree : Type where
  | leaf : CertTree
  | split : Fin 3 → CertTree → CertTree → CertTree
  deriving Repr, DecidableEq

/-- 沿指定分轴树递归验证控制点非负。 -/
def checkTree {n0 n1 n2 : ℕ} (c : Tensor3 n0 n1 n2) : CertTree → Bool
  | .leaf => allNonneg3 c
  | .split a l r =>
      checkTree (subdivAxis a false c) l && checkTree (subdivAxis a true c) r

/-- 证书树可靠性定理：通过校验则张量在 `[0,1]^3` 上处处非负。 -/
theorem evalB3_nonneg_of_checkTree {n0 n1 n2 : ℕ} {c : Tensor3 n0 n1 n2} {tr : CertTree}
    (h : checkTree c tr = true) :
    ∀ t0 ∈ Icc (0 : ℝ) 1, ∀ t1 ∈ Icc (0 : ℝ) 1, ∀ t2 ∈ Icc (0 : ℝ) 1,
      0 ≤ evalB3 c t0 t1 t2 := by
  induction tr generalizing c with
  | leaf =>
    simp only [checkTree, allNonneg3_iff] at h
    intro t0 h0 t1 h1 t2 h2
    exact evalB3_nonneg_of_nonneg h h0 h1 h2
  | split a l r ihl ihr =>
    simp only [checkTree, Bool.and_eq_true] at h
    exact evalB3_nonneg_of_subdivAxis a c (ihl h.1) (ihr h.2)

/-- 精确匹配 `B_anti.py` 的无标签二叉树（按深度 `depth % 3` 轮换切分轴）。 -/
inductive CyclicTree : Type where
  | leaf : CyclicTree
  | split : CyclicTree → CyclicTree → CyclicTree
  deriving Repr, DecidableEq

def checkTreeCyclic {n0 n1 n2 : ℕ} (depth : ℕ) (c : Tensor3 n0 n1 n2) : CyclicTree → Bool
  | .leaf => allNonneg3 c
  | .split l r =>
      let a : Fin 3 := ⟨depth % 3, Nat.mod_lt depth (by decide)⟩
      checkTreeCyclic (depth + 1) (subdivAxis a false c) l &&
        checkTreeCyclic (depth + 1) (subdivAxis a true c) r

theorem evalB3_nonneg_of_checkTreeCyclic {n0 n1 n2 : ℕ} {depth : ℕ}
    {c : Tensor3 n0 n1 n2} {tr : CyclicTree}
    (h : checkTreeCyclic depth c tr = true) :
    ∀ t0 ∈ Icc (0 : ℝ) 1, ∀ t1 ∈ Icc (0 : ℝ) 1, ∀ t2 ∈ Icc (0 : ℝ) 1,
      0 ≤ evalB3 c t0 t1 t2 := by
  induction tr generalizing depth c with
  | leaf =>
    simp only [checkTreeCyclic, allNonneg3_iff] at h
    intro t0 h0 t1 h1 t2 h2
    exact evalB3_nonneg_of_nonneg h h0 h1 h2
  | split l r ihl ihr =>
    simp only [checkTreeCyclic, Bool.and_eq_true] at h
    exact evalB3_nonneg_of_subdivAxis ⟨depth % 3, Nat.mod_lt depth (by decide)⟩ c
      (ihl h.1) (ihr h.2)

/-! ## 5. 单项式 → Bernstein 变换矩阵（对应 `B_anti.py` 的 `matrix(diff)`） -/

/-- 单项式列表评价 `evalPow ps y = ∑ j, ps[j] * y^j`。 -/
def evalPow (ps : List ℤ) (y : ℝ) : ℝ :=
  match ps with
  | [] => 0
  | p :: rest => (p : ℝ) + y * evalPow rest y

theorem evalPow_eq_sum (ps : List ℤ) (y : ℝ) :
    evalPow ps y = ∑ j ∈ Finset.range ps.length, (ps.getD j 0 : ℝ) * y ^ j := by
  induction ps with
  | nil => simp [evalPow]
  | cons p rest ih =>
    simp only [evalPow, List.length_cons, ih]
    rw [Finset.sum_range_succ']
    simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ, Finset.mul_sum]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- 将单项式 `t^i`（`i ≤ n`）写成 `n` 次 Bernstein 基：`∑_{k=0}^n C(k,i) * (D / C(n,i)) * B_{n,k}(t) = D * t^i`。 -/
theorem sum_choose_mul_bernB (n i : ℕ) (hi : i ≤ n) (t : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (Nat.choose k i : ℝ) * bernB n k t =
      (Nat.choose n i : ℝ) * t ^ i := by
  have hsplit : Finset.range (n + 1) = Finset.range i ∪ Finset.Ico i (n + 1) := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range i) (Finset.Ico i (n + 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ k ∈ Finset.range i, (Nat.choose k i : ℝ) * bernB n k t = 0 := by
    apply Finset.sum_eq_zero; intro k hk
    simp only [Finset.mem_range] at hk
    rw [Nat.choose_eq_zero_of_lt hk]; simp
  rw [hzero, zero_add]
  have hreindex : ∑ k ∈ Finset.Ico i (n + 1), (Nat.choose k i : ℝ) * bernB n k t =
      ∑ m ∈ Finset.range (n - i + 1),
        (Nat.choose (i + m) i : ℝ) * bernB n (i + m) t := by
    refine Finset.sum_bij (fun k _ => k - i) ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
    · intro k1 hk1 k2 hk2 heq; simp only [Finset.mem_Ico] at hk1 hk2; omega
    · intro m hm; simp only [Finset.mem_range, Finset.mem_Ico] at hm ⊢
      exact ⟨i + m, ⟨by omega, by omega⟩, by omega⟩
    · intro k hk; simp only [Finset.mem_Ico] at hk
      rw [show i + (k - i) = k by omega]
  rw [hreindex]
  have hterm : ∀ m ∈ Finset.range (n - i + 1),
      (Nat.choose (i + m) i : ℝ) * bernB n (i + m) t =
        (Nat.choose n i : ℝ) * t ^ i *
          (t ^ m * (1 - t) ^ (n - i - m) * (Nat.choose (n - i) m : ℝ)) := by
    intro m hm; simp only [Finset.mem_range] at hm
    have hnat := choose_mul_choose_eq (n := n) (i := i + m) (j := i) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at hnat
    have hc : (Nat.choose n (i + m) : ℝ) * (Nat.choose (i + m) i : ℝ) =
        (Nat.choose n i : ℝ) * (Nat.choose (n - i) m : ℝ) := by exact_mod_cast hnat
    unfold bernB
    rw [show n - (i + m) = n - i - m by omega, pow_add]
    calc (Nat.choose (i + m) i : ℝ) *
            ((Nat.choose n (i + m) : ℝ) * (t ^ i * t ^ m) * (1 - t) ^ (n - i - m))
        = ((Nat.choose n (i + m) : ℝ) * (Nat.choose (i + m) i : ℝ)) *
            (t ^ i * t ^ m * (1 - t) ^ (n - i - m)) := by ring
      _ = ((Nat.choose n i : ℝ) * (Nat.choose (n - i) m : ℝ)) *
            (t ^ i * t ^ m * (1 - t) ^ (n - i - m)) := by rw [hc]
      _ = (Nat.choose n i : ℝ) * t ^ i *
            (t ^ m * (1 - t) ^ (n - i - m) * (Nat.choose (n - i) m : ℝ)) := by ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow t (1 - t) (n - i)]
  simp

/-- 精确对应 `B_anti.py` 第 27-29 行的 `cell(p, k)`。 -/
def monomCell (n D : ℕ) (p : List ℤ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range p.length,
    ∑ i ∈ Finset.range (min j k + 1),
      p.getD j 0 * (Nat.choose j i : ℤ) * (2 : ℤ) ^ i * (-1 : ℤ) ^ (j - i) *
        (Nat.choose k i : ℤ) * ((D / Nat.choose n i : ℕ) : ℤ)

/-- `monomCell` 在任意 `∀ i ≤ n, C(n,i) ∣ D` 下满足精确多项式变换恒等式：
`evalB1 (fun k => monomCell n D p k.1) t = D * evalPow p (2 * t - 1)`。 -/
theorem evalB1_monomCell (n D : ℕ) (hD : ∀ i ≤ n, Nat.choose n i ∣ D)
    (p : List ℤ) (hdeg : p.length ≤ n + 1) (t : ℝ) :
    evalB1 (fun k : Fin (n + 1) => monomCell n D p k.1) t =
      (D : ℝ) * evalPow p (2 * t - 1) := by
  unfold evalB1 monomCell
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    ((∑ j ∈ Finset.range p.length,
        ∑ i ∈ Finset.range (min j k + 1),
          p.getD j 0 * (Nat.choose j i : ℤ) * (2 : ℤ) ^ i * (-1 : ℤ) ^ (j - i) *
            (Nat.choose k i : ℤ) * ((D / Nat.choose n i : ℕ) : ℤ) : ℤ) : ℝ) * bernB n k t)]
  -- 把每个内层 i 和扩展到 range (j + 1)（k < i 时 C(k, i) = 0）
  have hpad : ∀ k ∈ Finset.range (n + 1),
      ((∑ j ∈ Finset.range p.length,
          ∑ i ∈ Finset.range (min j k + 1),
            p.getD j 0 * (Nat.choose j i : ℤ) * (2 : ℤ) ^ i * (-1 : ℤ) ^ (j - i) *
              (Nat.choose k i : ℤ) * ((D / Nat.choose n i : ℕ) : ℤ) : ℤ) : ℝ) =
      ∑ j ∈ Finset.range p.length,
        ∑ i ∈ Finset.range (j + 1),
          (p.getD j 0 : ℝ) * (Nat.choose j i : ℝ) * (2 : ℝ) ^ i * (-1 : ℝ) ^ (j - i) *
            (Nat.choose k i : ℝ) * ((D / Nat.choose n i : ℕ) : ℝ) := by
    intro k _
    push_cast
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_subset
    · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
    · intro i hi hni
      simp only [Finset.mem_range] at hi hni
      have hki : k < i := by omega
      rw [Nat.choose_eq_zero_of_lt hki]
      simp
  rw [Finset.sum_congr rfl (fun k hk => by rw [hpad k hk])]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [evalPow_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j hj
  have hjn : j ≤ n := by
    simp only [Finset.mem_range] at hj; omega
  rw [Finset.sum_comm]
  -- 对每个 i 求关于 k 的 Bernstein 和
  have hinner : ∀ i ∈ Finset.range (j + 1),
      ∑ k ∈ Finset.range (n + 1),
        (p.getD j 0 : ℝ) * (Nat.choose j i : ℝ) * (2 : ℝ) ^ i * (-1 : ℝ) ^ (j - i) *
          (Nat.choose k i : ℝ) * ((D / Nat.choose n i : ℕ) : ℝ) * bernB n k t =
      (D : ℝ) * (p.getD j 0 : ℝ) *
        ((2 * t) ^ i * (-1 : ℝ) ^ (j - i) * (Nat.choose j i : ℝ)) := by
    intro i hi
    have hin : i ≤ n := by simp only [Finset.mem_range] at hi; omega
    have hfactor : ∑ k ∈ Finset.range (n + 1),
        (p.getD j 0 : ℝ) * (Nat.choose j i : ℝ) * (2 : ℝ) ^ i * (-1 : ℝ) ^ (j - i) *
          (Nat.choose k i : ℝ) * ((D / Nat.choose n i : ℕ) : ℝ) * bernB n k t =
      (p.getD j 0 : ℝ) * (Nat.choose j i : ℝ) * (2 : ℝ) ^ i * (-1 : ℝ) ^ (j - i) *
        ((D / Nat.choose n i : ℕ) : ℝ) *
        ∑ k ∈ Finset.range (n + 1), (Nat.choose k i : ℝ) * bernB n k t := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _; ring
    rw [hfactor, sum_choose_mul_bernB n i hin t]
    have hdvd : ((D / Nat.choose n i : ℕ) : ℝ) * (Nat.choose n i : ℝ) = (D : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel (hD i hin)
    rw [mul_pow]
    calc (p.getD j 0 : ℝ) * (Nat.choose j i : ℝ) * (2 : ℝ) ^ i * (-1 : ℝ) ^ (j - i) *
            ((D / Nat.choose n i : ℕ) : ℝ) * ((Nat.choose n i : ℝ) * t ^ i)
        = (((D / Nat.choose n i : ℕ) : ℝ) * (Nat.choose n i : ℝ)) * (p.getD j 0 : ℝ) *
            ((2 : ℝ) ^ i * t ^ i * (-1 : ℝ) ^ (j - i) * (Nat.choose j i : ℝ)) := by ring
      _ = (D : ℝ) * (p.getD j 0 : ℝ) *
            ((2 : ℝ) ^ i * t ^ i * (-1 : ℝ) ^ (j - i) * (Nat.choose j i : ℝ)) := by rw [hdvd]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← add_pow (2 * t) (-1) j]
  have : 2 * t + -1 = 2 * t - 1 := by ring
  rw [this]; ring

/-! ## 6. Chebyshev `T_i`、`dT_i` 精确整数多项式与 `Outer18.DerivativeBox` 对接 -/

/-- `B_anti.py` 的 `D` 常数：`lcm_{i=0..8} C(8,i) = 280`，`lcm_{i=0..9} C(9,i) = 252`。 -/
def D8 : ℕ := 280
def D9 : ℕ := 252

theorem D8_dvd : ∀ i ≤ 8, Nat.choose 8 i ∣ D8 := by decide
theorem D9_dvd : ∀ i ≤ 9, Nat.choose 9 i ∣ D9 := by decide

/-- 精确对应 `B_anti.py` 的 Chebyshev `T_0 .. T_9` 单项式系数表。 -/
def chebPoly : ℕ → List ℤ
  | 0 => [1]
  | 1 => [0, 1]
  | i + 2 =>
      let p1 := 0 :: (chebPoly (i + 1)).map (2 * ·)
      let p0 := chebPoly i
      (List.range (max p1.length p0.length)).map fun j => p1.getD j 0 - p0.getD j 0

/-- 精确对应 `B_anti.py` 的导数 `dT_0 .. dT_9` 单项式系数表。 -/
def dChebPoly (i : ℕ) : List ℤ :=
  ((chebPoly i).mapIdx fun j a => (j : ℤ) * a).tail

theorem chebPoly_len : ∀ i < 10, (chebPoly i).length ≤ 10 := by decide
theorem dChebPoly_len : ∀ i < 10, (dChebPoly i).length ≤ 9 := by decide

/-- 单项式评价与 `chebT` 精确一致。 -/
theorem evalPow_chebPoly (i : ℕ) (x : ℝ) :
    evalPow (chebPoly i) x = chebT i x := by
  induction i using Nat.twoStepInduction with
  | zero => simp [chebPoly, evalPow, chebT]
  | one => simp [chebPoly, evalPow, chebT]
  | more i ih0 ih1 =>
    rw [chebPoly, evalPow_eq_sum]
    set p1 := 0 :: (chebPoly (i + 1)).map (2 * ·)
    set p0 := chebPoly i
    set L := max p1.length p0.length
    have hlen : ((List.range L).map fun j => p1.getD j 0 - p0.getD j 0).length = L := by simp
    rw [hlen]
    have hsplit : ∑ j ∈ Finset.range L,
        ((((List.range L).map fun j => p1.getD j 0 - p0.getD j 0).getD j 0 : ℤ) : ℝ) * x ^ j =
      (∑ j ∈ Finset.range L, (p1.getD j 0 : ℝ) * x ^ j) -
        (∑ j ∈ Finset.range L, (p0.getD j 0 : ℝ) * x ^ j) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j hj
      have hjL : j < L := Finset.mem_range.mp hj
      simp [List.getD_eq_getElem?_getD, hjL]
      ring
    rw [hsplit]
    have hsum_pad : ∀ (ps : List ℤ), ps.length ≤ L →
        ∑ j ∈ Finset.range L, (ps.getD j 0 : ℝ) * x ^ j = evalPow ps x := by
      intro ps hps
      rw [evalPow_eq_sum]
      symm
      apply Finset.sum_subset
      · intro j hj; exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) hps)
      · intro j hj hnj
        have hge : ps.length ≤ j := not_lt.mp (by simpa [Finset.mem_range] using hnj)
        have h0 : ps.getD j 0 = 0 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
        rw [h0]
        simp
    rw [hsum_pad p1 (le_max_left _ _), hsum_pad p0 (le_max_right _ _)]
    have hp1 : evalPow p1 x = 2 * x * evalPow (chebPoly (i + 1)) x := by
      rw [evalPow_eq_sum, evalPow_eq_sum]
      simp only [p1, List.length_cons, List.length_map]
      rw [Finset.sum_range_succ']
      simp only [List.getD_cons_zero, Int.cast_zero, zero_mul, add_zero, List.getD_cons_succ,
        Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j hj
      have hjl : j < (chebPoly (i + 1)).length := Finset.mem_range.mp hj
      simp [List.getD_eq_getElem?_getD, hjl]
      ring
    rw [hp1, ih1, ih0, chebT]

/-- `evalPow` 对 `x` 的求导等于系数求导列表 `((ps.mapIdx (j*a)).tail)`。 -/
private lemma hasDerivAt_evalPow (ps : List ℤ) (x : ℝ) :
    HasDerivAt (evalPow ps) (evalPow ((ps.mapIdx fun j a => (j : ℤ) * a).tail) x) x := by
  have hd : ∀ (ps : List ℤ),
      HasDerivAt (fun t => ∑ j ∈ Finset.range ps.length, (ps.getD j 0 : ℝ) * t ^ j)
        (∑ j ∈ Finset.range ps.length, (ps.getD j 0 : ℝ) * ((j : ℝ) * x ^ (j - 1))) x := by
    intro qs
    apply HasDerivAt.fun_sum
    intro j _
    exact (hasDerivAt_pow j x).const_mul _
  have hfun : evalPow ps = fun t => ∑ j ∈ Finset.range ps.length, (ps.getD j 0 : ℝ) * t ^ j := by
    funext t; exact evalPow_eq_sum ps t
  rw [hfun]
  have hval : evalPow ((ps.mapIdx fun j a => (j : ℤ) * a).tail) x =
      ∑ j ∈ Finset.range ps.length, (ps.getD j 0 : ℝ) * ((j : ℝ) * x ^ (j - 1)) := by
    cases ps with
    | nil => simp [evalPow]
    | cons p rest =>
      rw [evalPow_eq_sum]
      simp only [List.mapIdx_cons, List.tail_cons, List.length_mapIdx, List.length_cons]
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, List.getD_cons_succ,
        Nat.add_sub_cancel]
      apply Finset.sum_congr rfl; intro j hj
      have hjr : j < rest.length := Finset.mem_range.mp hj
      simp [List.getD_eq_getElem?_getD, hjr]
      ring
  rw [hval]
  exact hd ps

/-- 单项式导数列表评价与 `DT.Turn.dT` 精确一致。 -/
theorem evalPow_dChebPoly (i : ℕ) (x : ℝ) :
    evalPow (dChebPoly i) x = dT i x := by
  have h1 := hasDerivAt_evalPow (chebPoly i) x
  have hfun : evalPow (chebPoly i) = chebT i := funext (evalPow_chebPoly i)
  rw [hfun] at h1
  exact h1.unique (deriv_t i x)

/-- `B_anti.py` 的 `matrix(diff=True)[0]`（`9×10` 矩阵）。 -/
def matDiff (k : Fin 9) (i : Fin 10) : ℤ :=
  monomCell 8 D8 (dChebPoly i.1) k.1

/-- `B_anti.py` 的 `matrix(diff=False)[0]`（`10×10` 矩阵）。 -/
def matVal (k : Fin 10) (i : Fin 10) : ℤ :=
  monomCell 9 D9 (chebPoly i.1) k.1

/-- 精确对应 `B_anti.py` 经三轴变换后的初始 `9×10×10` 纯整数 Bernstein 张量。 -/
def initCoef : Tensor3 8 9 9 :=
  actAxis2 matVal (actAxis1 matVal (actAxis0 matDiff
    (fun i j k => DT.Lean17J.profCoefAt i.1 j.1 k.1)))

/-- 初始缩放分母 `2^44 * D8 * D9 * D9`。 -/
def initDen : ℕ := DT.Lean17J.Data.profDen.toNat * D8 * D9 * D9

theorem initDen_pos : 0 < (initDen : ℝ) := by
  unfold initDen D8 D9 DT.Lean17J.Data.profDen
  norm_num

/-- 广义三轴张量配对求和（避免 6 重求和重排）。 -/
private def tensorEval {n0 n1 n2 : ℕ} (c : Tensor3 n0 n1 n2)
    (f0 : Fin (n0 + 1) → ℝ) (f1 : Fin (n1 + 1) → ℝ) (f2 : Fin (n2 + 1) → ℝ) : ℝ :=
  ∑ i : Fin (n0 + 1), ∑ j : Fin (n1 + 1), ∑ k : Fin (n2 + 1),
    (c i j k : ℝ) * f0 i * f1 j * f2 k

private lemma tensorEval_actAxis0 {m n0 n1 n2 : ℕ}
    (A : Fin (m + 1) → Fin (n0 + 1) → ℤ) (c : Tensor3 n0 n1 n2)
    (f0 : Fin (m + 1) → ℝ) (f1 : Fin (n1 + 1) → ℝ) (f2 : Fin (n2 + 1) → ℝ) :
    tensorEval (actAxis0 A c) f0 f1 f2 =
      tensorEval c (fun p => ∑ i : Fin (m + 1), (A i p : ℝ) * f0 i) f1 f2 := by
  unfold tensorEval actAxis0
  have h1 : ∀ i : Fin (m + 1),
      (∑ j : Fin (n1 + 1), ∑ k : Fin (n2 + 1),
        (∑ p : Fin (n0 + 1), (A i p : ℝ) * (c p j k : ℝ)) * f0 i * f1 j * f2 k) =
      ∑ p : Fin (n0 + 1), ∑ j : Fin (n1 + 1), ∑ k : Fin (n2 + 1),
        (c p j k : ℝ) * ((A i p : ℝ) * f0 i) * f1 j * f2 k := by
    intro i
    calc (∑ j, ∑ k, (∑ p, (A i p : ℝ) * (c p j k : ℝ)) * f0 i * f1 j * f2 k)
        = ∑ j, ∑ k, ∑ p, (c p j k : ℝ) * ((A i p : ℝ) * f0 i) * f1 j * f2 k := by
            apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro k _
            simp_rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro p _; ring
      _ = ∑ j, ∑ p, ∑ k, (c p j k : ℝ) * ((A i p : ℝ) * f0 i) * f1 j * f2 k := by
            apply Finset.sum_congr rfl; intro j _; exact Finset.sum_comm
      _ = ∑ p, ∑ j, ∑ k, (c p j k : ℝ) * ((A i p : ℝ) * f0 i) * f1 j * f2 k :=
            Finset.sum_comm
  simp_rw [Int.cast_sum, Int.cast_mul, h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  simp_rw [Finset.mul_sum, Finset.sum_mul]

private lemma tensorEval_actAxis1 {m n0 n1 n2 : ℕ}
    (A : Fin (m + 1) → Fin (n1 + 1) → ℤ) (c : Tensor3 n0 n1 n2)
    (f0 : Fin (n0 + 1) → ℝ) (f1 : Fin (m + 1) → ℝ) (f2 : Fin (n2 + 1) → ℝ) :
    tensorEval (actAxis1 A c) f0 f1 f2 =
      tensorEval c f0 (fun p => ∑ j : Fin (m + 1), (A j p : ℝ) * f1 j) f2 := by
  unfold tensorEval actAxis1
  apply Finset.sum_congr rfl; intro i _
  have h1 : ∀ j : Fin (m + 1),
      (∑ k : Fin (n2 + 1),
        (∑ p : Fin (n1 + 1), (A j p : ℝ) * (c i p k : ℝ)) * f0 i * f1 j * f2 k) =
      ∑ p : Fin (n1 + 1), ∑ k : Fin (n2 + 1),
        (c i p k : ℝ) * f0 i * ((A j p : ℝ) * f1 j) * f2 k := by
    intro j
    calc (∑ k, (∑ p, (A j p : ℝ) * (c i p k : ℝ)) * f0 i * f1 j * f2 k)
        = ∑ k, ∑ p, (c i p k : ℝ) * f0 i * ((A j p : ℝ) * f1 j) * f2 k := by
            apply Finset.sum_congr rfl; intro k _
            simp_rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro p _; ring
      _ = ∑ p, ∑ k, (c i p k : ℝ) * f0 i * ((A j p : ℝ) * f1 j) * f2 k := Finset.sum_comm
  simp_rw [Int.cast_sum, Int.cast_mul, h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  simp_rw [Finset.mul_sum, Finset.sum_mul]

private lemma tensorEval_actAxis2 {m n0 n1 n2 : ℕ}
    (A : Fin (m + 1) → Fin (n2 + 1) → ℤ) (c : Tensor3 n0 n1 n2)
    (f0 : Fin (n0 + 1) → ℝ) (f1 : Fin (n1 + 1) → ℝ) (f2 : Fin (m + 1) → ℝ) :
    tensorEval (actAxis2 A c) f0 f1 f2 =
      tensorEval c f0 f1 (fun p => ∑ k : Fin (m + 1), (A k p : ℝ) * f2 k) := by
  unfold tensorEval actAxis2
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  simp_rw [Int.cast_sum, Int.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _; ring

private lemma evalB1_matDiff (i : Fin 10) (t : ℝ) :
    evalB1 (fun k : Fin 9 => matDiff k i) t = (D8 : ℝ) * dT i.1 (2 * t - 1) := by
  unfold matDiff
  rw [evalB1_monomCell 8 D8 D8_dvd (dChebPoly i.1) (dChebPoly_len i.1 i.2) t, evalPow_dChebPoly]

private lemma evalB1_matVal (i : Fin 10) (t : ℝ) :
    evalB1 (fun k : Fin 10 => matVal k i) t = (D9 : ℝ) * chebT i.1 (2 * t - 1) := by
  unfold matVal
  rw [evalB1_monomCell 9 D9 D9_dvd (chebPoly i.1) (chebPoly_len i.1 i.2) t, evalPow_chebPoly]

/-- `evalB3 initCoef` 与 `Outer18.tensor dT` 的精确代数恒等式。 -/
theorem evalB3_initCoef (t0 t1 t2 : ℝ) :
    evalB3 initCoef t0 t1 t2 =
      (initDen : ℝ) * tensor dT (2 * t0 - 1) (2 * t1 - 1) (2 * t2 - 1) := by
  change tensorEval initCoef (fun r => bernB 8 r.1 t0) (fun q => bernB 9 q.1 t1)
      (fun p => bernB 9 p.1 t2) = _
  unfold initCoef
  rw [tensorEval_actAxis2, tensorEval_actAxis1, tensorEval_actAxis0]
  unfold tensorEval
  have h0 : ∀ i : Fin 10, (∑ r : Fin 9, (matDiff r i : ℝ) * bernB 8 r.1 t0) =
      (D8 : ℝ) * dT i.1 (2 * t0 - 1) := fun i => evalB1_matDiff i t0
  have h1 : ∀ j : Fin 10, (∑ q : Fin 10, (matVal q j : ℝ) * bernB 9 q.1 t1) =
      (D9 : ℝ) * chebT j.1 (2 * t1 - 1) := fun j => evalB1_matVal j t1
  have h2 : ∀ k : Fin 10, (∑ p : Fin 10, (matVal p k : ℝ) * bernB 9 p.1 t2) =
      (D9 : ℝ) * chebT k.1 (2 * t2 - 1) := fun k => evalB1_matVal k t2
  simp_rw [h0, h1, h2]
  unfold tensor initDen
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    ∑ j : Fin 10, ∑ k : Fin 10,
      (profCoefAt i j.1 k.1 : ℝ) * ((D8 : ℝ) * dT i (2 * t0 - 1)) *
        ((D9 : ℝ) * chebT j.1 (2 * t1 - 1)) * ((D9 : ℝ) * chebT k.1 (2 * t2 - 1)))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    ∑ k : Fin 10,
      (profCoefAt i j k.1 : ℝ) * ((D8 : ℝ) * dT i (2 * t0 - 1)) *
        ((D9 : ℝ) * chebT j (2 * t1 - 1)) * ((D9 : ℝ) * chebT k.1 (2 * t2 - 1)))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Fin.sum_univ_eq_sum_range (fun k =>
    (profCoefAt i j k : ℝ) * ((D8 : ℝ) * dT i (2 * t0 - 1)) *
      ((D9 : ℝ) * chebT j (2 * t1 - 1)) * ((D9 : ℝ) * chebT k (2 * t2 - 1)))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k _
  have hden_pos : (DT.Lean17J.Data.profDen : ℝ) ≠ 0 := by
    unfold DT.Lean17J.Data.profDen; norm_num
  have htoNat : ((DT.Lean17J.Data.profDen.toNat : ℕ) : ℝ) = (DT.Lean17J.Data.profDen : ℝ) := by
    unfold DT.Lean17J.Data.profDen; norm_num
  push_cast
  rw [htoNat]
  field_simp [hden_pos]

/-- 最终对接 `Outer18.DerivativeBox`：任意通过 `checkTree initCoef tr = true` 的证书树
均直接推出 `DT.Turn.DerivativeBox`（无需展开 4794 叶）。 -/
theorem derivativeBox_of_certTree (tr : CertTree) (h : checkTree initCoef tr = true) :
    DerivativeBox := by
  intro x hx z hz y hy
  have ht0 : (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have ht1 : (z + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have ht2 : (y + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hnn := evalB3_nonneg_of_checkTree h ((x + 1) / 2) ht0 ((z + 1) / 2) ht1 ((y + 1) / 2) ht2
  rw [evalB3_initCoef,
      show 2 * ((x + 1) / 2) - 1 = x by ring,
      show 2 * ((z + 1) / 2) - 1 = z by ring,
      show 2 * ((y + 1) / 2) - 1 = y by ring] at hnn
  exact nonneg_of_mul_nonneg_right hnn initDen_pos

/-- 使用 `B_anti.py` 精确轮换轴顺序（`depth % 3`）的 `DerivativeBox` 对接定理。 -/
theorem derivativeBox_of_certTreeCyclic (tr : CyclicTree)
    (h : checkTreeCyclic 0 initCoef tr = true) :
    DerivativeBox := by
  intro x hx z hz y hy
  have ht0 : (x + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have ht1 : (z + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have ht2 : (y + 1) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hnn := evalB3_nonneg_of_checkTreeCyclic h ((x + 1) / 2) ht0 ((z + 1) / 2) ht1 ((y + 1) / 2) ht2
  rw [evalB3_initCoef,
      show 2 * ((x + 1) / 2) - 1 = x by ring,
      show 2 * ((z + 1) / 2) - 1 = z by ring,
      show 2 * ((y + 1) / 2) - 1 = y by ring] at hnn
  exact nonneg_of_mul_nonneg_right hnn initDen_pos

/-! ## 7. 小型内核回归见证（验证 `evalB1_nonneg_of_subdiv_nonneg` 与 `checkTree`） -/

/-- 示例：`p(t) = 2t - 1` 虽在 `[0,1]` 有负值，但 `p(t) = t^2 - t + 1/2`（缩放 2 倍为 `[2, 1, 2]`）
经一次中点二分后两半均非负；此处测试二次 Bernstein 系数 `[1, -1, 4]`：
在 `t = 1/3` 为正，且 `leftSubdiv = [4, 0, 4]`、`rightSubdiv = [4, 10, 16]` 全非负。 -/
private def sampleQuad : Fin 3 → ℤ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -1
  | ⟨2, _⟩ => 4

example : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ evalB1 sampleQuad s := by
  refine evalB1_nonneg_of_subdiv_nonneg sampleQuad ?_ ?_
  · intro i; fin_cases i <;> decide
  · intro i; fin_cases i <;> decide

#print axioms evalB1_leftSubdiv
#print axioms evalB1_rightSubdiv
#print axioms evalB1_of_leftMatList
#print axioms evalB1_of_rightMatList
#print axioms evalB3_nonneg_of_checkTree
#print axioms evalB3_nonneg_of_checkTreeCyclic
#print axioms evalB1_monomCell
#print axioms evalB3_initCoef
#print axioms derivativeBox_of_certTree
#print axioms derivativeBox_of_certTreeCyclic

end
end DT.Lean19J
