import Tree19

/-!
# Lean20H：内核可扩展核验 `DT.Fast19.test = true` 与闭合 `DT.Turn.DerivativeBox`

本模块在独立命名空间 `DT.Lean20H` 下完成全内核、零 `sorry`、零 `admit`、
零 `native_decide`、零新增公理的完整验证管线：

1. **`rev02` 对称性折半**（4794 叶 → 2397 叶）：
   `initCoef` 在 `(i, j, k) ↦ (8 - i, j, 9 - k)` 下严格不变，且
   `isFlip02 1 node640 node1171 = true`。
2. **一维 de Casteljau 递推与 `leftSubdiv` / `rightSubdiv` 精确等价**。
3. **SWAR 单 `Nat` 900 通道并行打包引擎**（`W = 356` 位/通道，`B = 2^344` 偏置，
   联合溢出/借位保护位）：通用 `checkSwar_sound` 可靠性定理。
4. **分层 `O(N)` 纯 `List` 打包桥接**：从 `DT.Lean17J.Data.profCoef` 直接构造 `initPacked`。
5. **内核实测闭合**：仅在最后执行节启用 `exponentiation.threshold` / `shiftLeft.threshold`，
   通过 `Eq.refl true` 在 Lean 4 内核完成 `node640` 全部 **2397 叶**核验，
   导出 `DT.Fast19.test = true` 及 `DT.Turn.DerivativeBox`。
-/

set_option maxHeartbeats 400000
set_option maxRecDepth 4096

namespace DT.Lean20H

open DT.Lean19J DT.Fast19

/-! ## 1. `rev02` 对称性折半（4794 叶 → 2397 叶） -/

def rev02 {n0 n1 n2 : ℕ} (c : Tensor3 n0 n1 n2) : Tensor3 n0 n1 n2 :=
  fun i j k => c i.rev j k.rev

def isFlip02 (depth : ℕ) : CyclicTree → CyclicTree → Bool
  | .leaf, .leaf => true
  | .split l1 r1, .split l2 r2 =>
      let m := depth % 3
      if m == 0 || m == 2 then
        isFlip02 (depth + 1) l1 r2 && isFlip02 (depth + 1) r1 l2
      else
        isFlip02 (depth + 1) l1 l2 && isFlip02 (depth + 1) r1 r2
  | _, _ => false

private lemma revVec_revVec {n : ℕ} (c : Fin (n + 1) → ℤ) :
    revVec (revVec c) = c := by
  funext i; simp [revVec]

private lemma leftSubdiv_revVec {n : ℕ} (c : Fin (n + 1) → ℤ) :
    leftSubdiv (revVec c) = revVec (rightSubdiv c) := by
  rw [rightSubdiv_eq_rev, revVec_revVec]

private lemma rightSubdiv_revVec {n : ℕ} (c : Fin (n + 1) → ℤ) :
    rightSubdiv (revVec c) = revVec (leftSubdiv c) := by
  rw [rightSubdiv_eq_rev, revVec_revVec]

private lemma subdivAxis0_rev02 {n0 n1 n2 : ℕ} (b : Bool) (c : Tensor3 n0 n1 n2) :
    subdivAxis ⟨0, by decide⟩ b (rev02 c) = rev02 (subdivAxis ⟨0, by decide⟩ (!b) c) := by
  funext i j k
  cases b
  · exact congrFun (leftSubdiv_revVec (fun p => c p j k.rev)) i
  · exact congrFun (rightSubdiv_revVec (fun p => c p j k.rev)) i

private lemma subdivAxis1_rev02 {n0 n1 n2 : ℕ} (b : Bool) (c : Tensor3 n0 n1 n2) :
    subdivAxis ⟨1, by decide⟩ b (rev02 c) = rev02 (subdivAxis ⟨1, by decide⟩ b c) := by
  funext i j k; cases b <;> rfl

private lemma subdivAxis2_rev02 {n0 n1 n2 : ℕ} (b : Bool) (c : Tensor3 n0 n1 n2) :
    subdivAxis ⟨2, by decide⟩ b (rev02 c) = rev02 (subdivAxis ⟨2, by decide⟩ (!b) c) := by
  funext i j k
  cases b
  · exact congrFun (leftSubdiv_revVec (fun p => c i.rev j p)) k
  · exact congrFun (rightSubdiv_revVec (fun p => c i.rev j p)) k

private lemma allNonneg3_rev02 {n0 n1 n2 : ℕ} (c : Tensor3 n0 n1 n2) :
    allNonneg3 (rev02 c) = allNonneg3 c := by
  apply Bool.eq_iff_iff.mpr
  simp only [allNonneg3_iff, rev02]
  exact ⟨fun h i j k => by simpa using h i.rev j k.rev, fun h i j k => h i.rev j k.rev⟩

theorem checkTreeCyclic_isFlip02 {n0 n1 n2 : ℕ} {depth : ℕ}
    {c : Tensor3 n0 n1 n2} {t1 t2 : CyclicTree}
    (hf : isFlip02 depth t1 t2 = true) :
    checkTreeCyclic depth (rev02 c) t2 = checkTreeCyclic depth c t1 := by
  induction t1 generalizing depth c t2 with
  | leaf =>
    cases t2 with
    | leaf => exact allNonneg3_rev02 c
    | split _ _ => simp [isFlip02] at hf
  | split l1 r1 ihl ihr =>
    cases t2 with
    | leaf => simp [isFlip02] at hf
    | split l2 r2 =>
      unfold isFlip02 at hf
      have hm : depth % 3 = 0 ∨ depth % 3 = 1 ∨ depth % 3 = 2 := by omega
      rcases hm with h0 | h1 | h2
      · simp only [h0, beq_self_eq_true, Bool.true_or, ↓reduceIte, Bool.and_eq_true] at hf
        unfold checkTreeCyclic; simp only [h0]
        rw [subdivAxis0_rev02, subdivAxis0_rev02]
        simp only [Bool.not_false, Bool.not_true]
        rw [ihr hf.2, ihl hf.1, Bool.and_comm]
      · have hb : ((depth % 3 == 0) || (depth % 3 == 2)) = false := by simp [h1]
        simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hf
        unfold checkTreeCyclic; simp only [h1]
        rw [subdivAxis1_rev02, subdivAxis1_rev02, ihl hf.1, ihr hf.2]
      · simp only [h2, beq_self_eq_true, Bool.or_true, ↓reduceIte, Bool.and_eq_true] at hf
        unfold checkTreeCyclic; simp only [h2]
        rw [subdivAxis2_rev02, subdivAxis2_rev02]
        simp only [Bool.not_false, Bool.not_true]
        rw [ihr hf.2, ihl hf.1, Bool.and_comm]

theorem node640_flip02_node1171 : isFlip02 1 node640 node1171 = true := Eq.refl true

theorem test_of_node640
    (hsym : rev02 initCoef = initCoef)
    (hleft : checkTreeCyclic 1 (subdivAxis ⟨0, by decide⟩ false initCoef) node640 = true) :
    DT.Fast19.test = true := by
  have hfull : DT.Fast19.full = CyclicTree.split node640 node1171 := rfl
  unfold DT.Fast19.test
  rw [DT.Fast19.check_eq, DT.Fast19.input_eq, hfull]
  unfold checkTreeCyclic
  simp only [Nat.zero_mod, Bool.and_eq_true]
  refine ⟨hleft, ?_⟩
  have h0 := subdivAxis0_rev02 (b := true) initCoef
  rw [hsym] at h0
  simp only [Bool.not_true] at h0
  rw [h0, checkTreeCyclic_isFlip02 node640_flip02_node1171, hleft]

/-! ## 2. 一维 de Casteljau 递推与 `leftSubdiv` / `rightSubdiv` 精确等价 -/

def dcElem (c : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, i => c i
  | r + 1, i => dcElem c r i + dcElem c r (i + 1)

theorem dcElem_eq_sum (c : ℕ → ℤ) (r i : ℕ) :
    dcElem c r i = ∑ j ∈ Finset.range (r + 1), (Nat.choose r j : ℤ) * c (i + j) := by
  induction r generalizing i with
  | zero => simp [dcElem]
  | succ r ih =>
    rw [dcElem, ih i, ih (i + 1)]
    rw [Finset.sum_range_succ' (fun j => (Nat.choose r j : ℤ) * c (i + j)) r]
    rw [Finset.sum_range_succ (fun j => (Nat.choose r j : ℤ) * c (i + 1 + j)) r]
    rw [Finset.sum_range_succ' (fun j => (Nat.choose (r + 1) j : ℤ) * c (i + j)) (r + 1)]
    rw [Finset.sum_range_succ (fun j => (Nat.choose (r + 1) (j + 1) : ℤ) * c (i + (j + 1))) r]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, add_zero]
    have hmid :
        (∑ j ∈ Finset.range r, (Nat.choose r (j + 1) : ℤ) * c (i + (j + 1))) +
          (∑ j ∈ Finset.range r, (Nat.choose r j : ℤ) * c (i + 1 + j)) =
        ∑ j ∈ Finset.range r, (Nat.choose (r + 1) (j + 1) : ℤ) * c (i + (j + 1)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      rw [show i + 1 + j = i + (j + 1) by omega, Nat.choose_succ_succ r j]
      push_cast; ring
    rw [show i + 1 + r = i + (r + 1) by omega]
    linarith

theorem dcElem_left_eq {n : ℕ} (c : Fin (n + 1) → ℤ) (r : Fin (n + 1)) :
    dcElem (fun j => if h : j < n + 1 then c ⟨j, h⟩ else 0) r.1 0 * (2 : ℤ) ^ (n - r.1) =
      leftSubdiv c r := by
  rw [dcElem_eq_sum, Finset.sum_mul]
  unfold leftSubdiv matVec leftMat
  have hcast : ∀ j : Fin (n + 1),
      ((Nat.choose r.1 j.1 * 2 ^ (n - r.1) : ℕ) : ℤ) * c j =
      ((Nat.choose r.1 j.1 : ℤ) * (if h : j.1 < n + 1 then c ⟨j.1, h⟩ else 0)) * (2 : ℤ) ^ (n - r.1) := by
    intro j; simp only [j.2, ↓reduceDIte]; push_cast; ring
  simp_rw [hcast]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    (Nat.choose r.1 j : ℤ) * (if h : j < n + 1 then c ⟨j, h⟩ else 0) * (2 : ℤ) ^ (n - r.1))]
  simp only [zero_add]
  apply Finset.sum_subset
  · intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
  · intro j _ hnj
    simp only [Finset.mem_range, not_lt] at hnj
    rw [Nat.choose_eq_zero_of_lt (by omega : r.1 < j)]; simp

theorem dcElem_right_eq {n : ℕ} (c : Fin (n + 1) → ℤ) (r : Fin (n + 1)) :
    dcElem (fun j => if h : j < n + 1 then c ⟨j, h⟩ else 0) r.1 (n - r.1) * (2 : ℤ) ^ (n - r.1) =
      rightSubdiv c ⟨n - r.1, by omega⟩ := by
  rw [dcElem_eq_sum, Finset.sum_mul]
  unfold rightSubdiv matVec rightMat leftMat
  have hrev_r : (⟨n - r.1, by omega⟩ : Fin (n + 1)).rev.1 = r.1 := by
    simp [Fin.val_rev]; omega
  have hcast : ∀ j : Fin (n + 1),
      ((Nat.choose (⟨n - r.1, by omega⟩ : Fin (n + 1)).rev.1 j.rev.1 *
        2 ^ (n - (⟨n - r.1, by omega⟩ : Fin (n + 1)).rev.1) : ℕ) : ℤ) * c j =
      ((Nat.choose r.1 (n - j.1) * 2 ^ (n - r.1) : ℕ) : ℤ) *
        (if h : j.1 < n + 1 then c ⟨j.1, h⟩ else 0) := by
    intro j
    rw [hrev_r, show j.rev.1 = n - j.1 by simp [Fin.val_rev]]
    simp only [j.2, ↓reduceDIte]
  simp_rw [hcast]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    ((Nat.choose r.1 (n - j) * 2 ^ (n - r.1) : ℕ) : ℤ) *
      (if h : j < n + 1 then c ⟨j, h⟩ else 0))]
  have hsplit : Finset.range (n + 1) = Finset.range (n - r.1) ∪ Finset.Ico (n - r.1) (n + 1) := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (n - r.1)) (Finset.Ico (n - r.1) (n + 1)) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hzero : ∑ j ∈ Finset.range (n - r.1),
      ((Nat.choose r.1 (n - j) * 2 ^ (n - r.1) : ℕ) : ℤ) *
        (if h : j < n + 1 then c ⟨j, h⟩ else 0) = 0 := by
    apply Finset.sum_eq_zero; intro j hj
    simp only [Finset.mem_range] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega : r.1 < n - j)]; simp
  rw [hzero, zero_add]
  refine Finset.sum_bij (fun k _ => n - r.1 + k) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
  · intro _ _ _ _ heq; omega
  · intro j hj; simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢
    exact ⟨j - (n - r.1), by omega, by omega⟩
  · intro k hk
    simp only [Finset.mem_range] at hk
    have hch : Nat.choose r.1 (n - (n - r.1 + k)) = Nat.choose r.1 k := by
      rw [show n - (n - r.1 + k) = r.1 - k by omega]
      exact Nat.choose_symm (by omega)
    rw [hch]; push_cast; ring

/-! ## 3. SWAR 单 `Nat` 900 通道并行打包引擎 -/

def W : ℕ := 356
def bBits : ℕ := 344
def B : ℕ := 2 ^ bBits
def BInt : ℤ := (B : ℤ)
def s0 : ℕ := 100 * W
def s1 : ℕ := 10 * W
def s2 : ℕ := W

def totalLanes : ℕ := 900
def totalBits : ℕ := totalLanes * W
def laneMask : ℕ := 2 ^ W - 1
def twoPowW : ℕ := 2 ^ W
def twoPowB1 : ℕ := 2 ^ (bBits + 1)
def oneMask : ℕ := (2 ^ totalBits - 1) / laneMask
def topBit : ℕ := 2 ^ (W - 1)
def topBitMask : ℕ := topBit * oneMask
def overflowMask : ℕ := (laneMask - (twoPowB1 - 1)) * oneMask
def topAndOverflow : ℕ := topBitMask ||| overflowMask
def signMask : ℕ := B * oneMask
def biasFix8 : ℕ := ((2 ^ 8 - 1) * B) * oneMask
def biasFix9 : ℕ := ((2 ^ 9 - 1) * B) * oneMask

def rep9Slices : ℕ := (2 ^ (9 * s0) - 1) / (2 ^ s0 - 1)
def rep90Rows : ℕ := (2 ^ (90 * s1) - 1) / (2 ^ s1 - 1)

def m0_1 : ℕ := 2 ^ (1 * s0) - 1
def m0_2 : ℕ := 2 ^ (2 * s0) - 1
def m0_3 : ℕ := 2 ^ (3 * s0) - 1
def m0_4 : ℕ := 2 ^ (4 * s0) - 1
def m0_5 : ℕ := 2 ^ (5 * s0) - 1
def m0_6 : ℕ := 2 ^ (6 * s0) - 1
def m0_7 : ℕ := 2 ^ (7 * s0) - 1
def m0_8 : ℕ := 2 ^ (8 * s0) - 1

def m1_1 : ℕ := (2 ^ (1 * s1) - 1) * rep9Slices
def m1_2 : ℕ := (2 ^ (2 * s1) - 1) * rep9Slices
def m1_3 : ℕ := (2 ^ (3 * s1) - 1) * rep9Slices
def m1_4 : ℕ := (2 ^ (4 * s1) - 1) * rep9Slices
def m1_5 : ℕ := (2 ^ (5 * s1) - 1) * rep9Slices
def m1_6 : ℕ := (2 ^ (6 * s1) - 1) * rep9Slices
def m1_7 : ℕ := (2 ^ (7 * s1) - 1) * rep9Slices
def m1_8 : ℕ := (2 ^ (8 * s1) - 1) * rep9Slices
def m1_9 : ℕ := (2 ^ (9 * s1) - 1) * rep9Slices

def m2_1 : ℕ := (2 ^ (1 * s2) - 1) * rep90Rows
def m2_2 : ℕ := (2 ^ (2 * s2) - 1) * rep90Rows
def m2_3 : ℕ := (2 ^ (3 * s2) - 1) * rep90Rows
def m2_4 : ℕ := (2 ^ (4 * s2) - 1) * rep90Rows
def m2_5 : ℕ := (2 ^ (5 * s2) - 1) * rep90Rows
def m2_6 : ℕ := (2 ^ (6 * s2) - 1) * rep90Rows
def m2_7 : ℕ := (2 ^ (7 * s2) - 1) * rep90Rows
def m2_8 : ℕ := (2 ^ (8 * s2) - 1) * rep90Rows
def m2_9 : ℕ := (2 ^ (9 * s2) - 1) * rep90Rows

def lm0_1 : ℕ := m0_1 <<< (1 * s0)
def lm0_2 : ℕ := m0_1 <<< (2 * s0)
def lm0_3 : ℕ := m0_1 <<< (3 * s0)
def lm0_4 : ℕ := m0_1 <<< (4 * s0)
def lm0_5 : ℕ := m0_1 <<< (5 * s0)
def lm0_6 : ℕ := m0_1 <<< (6 * s0)
def lm0_7 : ℕ := m0_1 <<< (7 * s0)
def lm0_8 : ℕ := m0_1 <<< (8 * s0)

def lm1_1 : ℕ := m1_1 <<< (1 * s1)
def lm1_2 : ℕ := m1_1 <<< (2 * s1)
def lm1_3 : ℕ := m1_1 <<< (3 * s1)
def lm1_4 : ℕ := m1_1 <<< (4 * s1)
def lm1_5 : ℕ := m1_1 <<< (5 * s1)
def lm1_6 : ℕ := m1_1 <<< (6 * s1)
def lm1_7 : ℕ := m1_1 <<< (7 * s1)
def lm1_8 : ℕ := m1_1 <<< (8 * s1)
def lm1_9 : ℕ := m1_1 <<< (9 * s1)

def lm2_1 : ℕ := m2_1 <<< (1 * s2)
def lm2_2 : ℕ := m2_1 <<< (2 * s2)
def lm2_3 : ℕ := m2_1 <<< (3 * s2)
def lm2_4 : ℕ := m2_1 <<< (4 * s2)
def lm2_5 : ℕ := m2_1 <<< (5 * s2)
def lm2_6 : ℕ := m2_1 <<< (6 * s2)
def lm2_7 : ℕ := m2_1 <<< (7 * s2)
def lm2_8 : ℕ := m2_1 <<< (8 * s2)
def lm2_9 : ℕ := m2_1 <<< (9 * s2)

abbrev laneIdx (i : Fin 9) (j : Fin 10) (k : Fin 10) : ℕ :=
  (i.1 * 10 + j.1) * 10 + k.1

def getLane (x p : ℕ) : ℕ := (x / 2 ^ (p * W)) % twoPowW

def Rep (x : ℕ) (c : Tensor3 8 9 9) : Prop :=
  x < 2 ^ totalBits ∧
  ∀ (i : Fin 9) (j : Fin 10) (k : Fin 10),
    (getLane x (laneIdx i j k) : ℤ) = c i j k + BInt ∧
    getLane x (laneIdx i j k) < twoPowB1

/-! ### 3a. 基础符号不等式与几何级数引理（零大整数 `decide`） -/

private lemma twoPowW_pos : 0 < twoPowW := by unfold twoPowW; positivity
private lemma twoPowW_gt_one : 1 < twoPowW := by
  unfold twoPowW W; exact Nat.one_lt_two_pow (by decide)
private lemma laneMask_pos : 0 < laneMask := by
  have := twoPowW_gt_one; unfold laneMask twoPowW at *; omega
private lemma laneMask_ne_zero : (0 : ℕ) ≠ laneMask := by
  have := laneMask_pos; omega
private lemma topBit_pos : 0 < topBit := by unfold topBit; positivity
private lemma topBit_lt_twoPowW : topBit < twoPowW := by
  unfold topBit twoPowW W; exact Nat.pow_lt_pow_right (by decide) (by decide)
private lemma B_lt_twoPowW : B < twoPowW := by
  unfold B twoPowW bBits W; exact Nat.pow_lt_pow_right (by decide) (by decide)
private lemma twoPowB1_lt_twoPowW : twoPowB1 < twoPowW := by
  unfold twoPowB1 twoPowW bBits W; exact Nat.pow_lt_pow_right (by decide) (by decide)
private lemma twoPowB1_le_topBit : twoPowB1 ≤ topBit := by
  unfold twoPowB1 topBit bBits W; exact Nat.pow_le_pow_right (by decide) (by decide)
private lemma laneMask_lt_twoPowW : laneMask < twoPowW := by
  have := twoPowW_pos; unfold laneMask twoPowW at *; omega
private lemma laneMask_sub_lt_twoPowW : laneMask - (twoPowB1 - 1) < twoPowW :=
  lt_of_le_of_lt (Nat.sub_le _ _) laneMask_lt_twoPowW
private lemma topOrOverflow_lt_twoPowW : (topBit ||| (laneMask - (twoPowB1 - 1))) < twoPowW :=
  Nat.or_lt_two_pow topBit_lt_twoPowW laneMask_sub_lt_twoPowW
private lemma laneMask_sub_eq :
    laneMask - (twoPowB1 - 1) = (2 ^ (W - (bBits + 1)) - 1) * 2 ^ (bBits + 1) := by
  have h1 : 2 ^ W = 2 ^ (W - (bBits + 1)) * 2 ^ (bBits + 1) := by
    rw [← Nat.pow_add]
    have : W - (bBits + 1) + (bBits + 1) = W := by unfold W bBits; omega
    rw [this]
  have h2 : 1 ≤ 2 ^ (W - (bBits + 1)) := Nat.one_le_two_pow
  have h3 : 1 ≤ 2 ^ (bBits + 1) := Nat.one_le_two_pow
  unfold laneMask twoPowB1
  rw [h1, Nat.sub_mul, Nat.one_mul]
  have h4 : 2 ^ (bBits + 1) ≤ 2 ^ (W - (bBits + 1)) * 2 ^ (bBits + 1) := Nat.le_mul_of_pos_left _ h2
  omega

private lemma two_pow_mul_sub_one (w m : ℕ) :
    2 ^ ((m + 1) * w) - 1 = (2 ^ w - 1) + 2 ^ w * (2 ^ (m * w) - 1) := by
  have h1 : 2 ^ ((m + 1) * w) = 2 ^ w * 2 ^ (m * w) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
  have h2 : 1 ≤ 2 ^ (m * w) := Nat.one_le_two_pow
  have h3 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  rw [h1, Nat.mul_sub_left_distrib, Nat.mul_one]
  have h4 : 2 ^ w ≤ 2 ^ w * 2 ^ (m * w) := Nat.le_mul_of_pos_right _ h2
  omega

private lemma geom_dvd (w m : ℕ) : (2 ^ w - 1) ∣ (2 ^ (m * w) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [two_pow_mul_sub_one]
    exact Nat.dvd_add (dvd_refl _) (dvd_mul_of_dvd_right ih _)

private lemma geom_step (w m : ℕ) (hw : 0 < w) :
    (2 ^ ((m + 1) * w) - 1) / (2 ^ w - 1) =
      1 + 2 ^ w * ((2 ^ (m * w) - 1) / (2 ^ w - 1)) := by
  have hpos : 0 < 2 ^ w - 1 := by
    have : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.ne_of_gt hw); omega
  rcases geom_dvd w m with ⟨t, ht⟩
  rw [two_pow_mul_sub_one, ht,
    show (2 ^ w - 1) + 2 ^ w * ((2 ^ w - 1) * t) = (2 ^ w - 1) * (1 + 2 ^ w * t) by ring,
    Nat.mul_div_right _ hpos, Nat.mul_div_right _ hpos]

private lemma geom_mul_cancel (w m : ℕ) :
    (2 ^ (m * w) - 1) / (2 ^ w - 1) * (2 ^ w - 1) = 2 ^ (m * w) - 1 :=
  Nat.div_mul_cancel (geom_dvd w m)

private lemma testBit_getLane (x p b : ℕ) (hb : b < W) :
    (getLane x p).testBit b = x.testBit (p * W + b) := by
  simp only [getLane, twoPowW, Nat.testBit_mod_two_pow, hb, decide_true, Bool.true_and,
    Nat.testBit_div_two_pow]
  rw [Nat.add_comm]

private lemma getLane_zero_of_lt {x p : ℕ} (hx : x < 2 ^ totalBits) (hp : totalLanes ≤ p) :
    getLane x p = 0 := by
  have hle : 2 ^ totalBits ≤ 2 ^ (p * W) :=
    Nat.pow_le_pow_right (by decide) (by unfold totalBits; exact Nat.mul_le_mul_right W hp)
  simp [getLane, Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

private lemma eq_zero_of_lanes_zero (q : ℕ) (h : ∀ m, (q / 2 ^ (m * W)) % twoPowW = 0) : q = 0 := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    by_cases hq : q = 0
    · exact hq
    · have h0 := h 0
      simp only [Nat.zero_mul, pow_zero, Nat.div_one] at h0
      have hge : twoPowW ≤ q := by
        by_contra hlt; have hlt' : q < twoPowW := Nat.lt_of_not_ge hlt
        rw [Nat.mod_eq_of_lt hlt'] at h0; exact hq h0
      have hdiv_pos : 0 < q / twoPowW := Nat.div_pos_iff.mpr ⟨twoPowW_pos, hge⟩
      have hdiv_lt : q / twoPowW < q := Nat.div_lt_self (Nat.pos_of_ne_zero hq) twoPowW_gt_one
      have hdiv_zero := ih (q / twoPowW) hdiv_lt (fun m => by
        have hm := h (m + 1)
        have hpow : 2 ^ ((m + 1) * W) = twoPowW * 2 ^ (m * W) := by
          unfold twoPowW; rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
        rwa [hpow, ← Nat.div_div_eq_div_mul] at hm)
      omega

private lemma lt_two_pow_total_of_lanes {x : ℕ} (h : ∀ p, totalLanes ≤ p → getLane x p = 0) :
    x < 2 ^ totalBits := by
  by_contra hge; have hge' : 2 ^ totalBits ≤ x := Nat.le_of_not_lt hge
  have hdiv_pos : 0 < x / 2 ^ totalBits := Nat.div_pos_iff.mpr ⟨by positivity, hge'⟩
  have hdiv_zero := eq_zero_of_lanes_zero (x / 2 ^ totalBits) (fun m => by
    have hm := h (totalLanes + m) (Nat.le_add_right _ _)
    unfold getLane at hm
    have hpow : 2 ^ ((totalLanes + m) * W) = 2 ^ totalBits * 2 ^ (m * W) := by
      unfold totalBits; rw [Nat.add_mul, Nat.pow_add]
    rwa [hpow, ← Nat.div_div_eq_div_mul] at hm)
  omega

private lemma getLane_and (x y p : ℕ) :
    getLane (x &&& y) p = getLane x p &&& getLane y p := by
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < W
  · simp [testBit_getLane _ _ _ hb, Nat.testBit_and]
  · simp [getLane, twoPowW, Nat.testBit_and, Nat.testBit_mod_two_pow, hb]

private lemma getLane_or (x y p : ℕ) :
    getLane (x ||| y) p = getLane x p ||| getLane y p := by
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < W
  · simp [testBit_getLane _ _ _ hb, Nat.testBit_or]
  · simp [getLane, twoPowW, Nat.testBit_or, Nat.testBit_mod_two_pow, hb]

private lemma getLane_xor (x y p : ℕ) :
    getLane (x ^^^ y) p = getLane x p ^^^ getLane y p := by
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < W
  · simp [testBit_getLane _ _ _ hb, Nat.testBit_xor]
  · simp [getLane, twoPowW, Nat.testBit_xor, Nat.testBit_mod_two_pow, hb]

private lemma getLane_and_mask {x mask p : ℕ} (h : getLane mask p = laneMask ∨ getLane mask p = 0) :
    getLane (x &&& mask) p = if getLane mask p = laneMask then getLane x p else 0 := by
  rw [getLane_and]
  rcases h with h1 | h0
  · rw [h1]; simp only [↓reduceIte, laneMask, getLane, twoPowW, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod]
  · rw [h0]; simp [laneMask_ne_zero]

private lemma getLane_shr_mul (x q p : ℕ) :
    getLane (x >>> (q * W)) p = getLane x (p + q) := by
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < W
  · rw [testBit_getLane _ _ _ hb, testBit_getLane _ _ _ hb, Nat.testBit_shiftRight]
    congr 1; rw [Nat.add_mul]; omega
  · simp [getLane, twoPowW, Nat.testBit_mod_two_pow, hb]

private lemma getLane_shl_mul (x q p : ℕ) :
    getLane (x <<< (q * W)) p = if q ≤ p then getLane x (p - q) else 0 := by
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < W
  · rw [testBit_getLane _ _ _ hb, Nat.testBit_shiftLeft]
    by_cases hqp : q ≤ p
    · simp only [hqp, ↓reduceIte, testBit_getLane _ _ _ hb]
      have hge : q * W ≤ p * W + b := le_trans (Nat.mul_le_mul_right W hqp) (Nat.le_add_right _ _)
      simp only [hge, decide_true, Bool.true_and]
      congr 1; rw [Nat.sub_mul]
      have hle' : q * W ≤ p * W := Nat.mul_le_mul_right W hqp
      omega
    · simp only [hqp, ↓reduceIte, Nat.zero_testBit]
      have hlt : p * W + b < q * W := by
        have hmul : (p + 1) * W ≤ q * W := Nat.mul_le_mul_right W (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      simp [not_le.mpr hlt]
  · split_ifs <;> simp [getLane, twoPowW, Nat.testBit_mod_two_pow, hb]

private lemma getLane_shl_small {x sh : ℕ} (hsh : sh < W)
    (hfit : ∀ p, getLane x p < 2 ^ (W - sh)) (p : ℕ) :
    getLane (x <<< sh) p = getLane x p <<< sh := by
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < W
  · rw [testBit_getLane _ _ _ hb, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    by_cases hsb : sh ≤ b
    · simp only [hsb, decide_true, Bool.true_and,
        show sh ≤ p * W + b by omega, testBit_getLane _ _ _ (by omega : b - sh < W)]
      congr 1; omega
    · simp only [hsb, decide_false, Bool.false_and]
      cases p with
      | zero => simp [hsb]
      | succ p' =>
        have hge : sh ≤ (p' + 1) * W + b := by rw [Nat.add_mul, Nat.one_mul]; omega
        simp only [hge, decide_true, Bool.true_and]
        have hprev : (p' + 1) * W + b - sh = p' * W + (W + b - sh) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hprev, ← testBit_getLane x p' (W + b - sh) (by omega)]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hfit p')
          (Nat.pow_le_pow_right (by decide) (by omega)))
  · have hlhs : (getLane (x <<< sh) p).testBit b = false := by
      simp [getLane, twoPowW, Nat.testBit_mod_two_pow, hb]
    rw [hlhs, Nat.testBit_shiftLeft]
    by_cases hsb : sh ≤ b
    · simp only [hsb, decide_true, Bool.true_and]
      symm; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hfit p)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    · simp [hsb]

private lemma getLane_shl_add_mul {x sh q p : ℕ} (hsh : sh < W)
    (hfit : ∀ r, getLane x r < 2 ^ (W - sh)) :
    getLane (x <<< (sh + q * W)) p = if q ≤ p then getLane x (p - q) <<< sh else 0 := by
  rw [Nat.shiftLeft_add, getLane_shl_mul]
  split_ifs
  · exact getLane_shl_small hsh hfit _
  · rfl

private lemma div_add_of_lane_no_carry {x y : ℕ}
    (hfit : ∀ p, getLane x p + getLane y p < twoPowW) :
    ∀ p, (x + y) / 2 ^ (p * W) = x / 2 ^ (p * W) + y / 2 ^ (p * W) := by
  intro p; induction p with
  | zero => simp
  | succ p ih =>
    have hpow : 2 ^ ((p + 1) * W) = 2 ^ (p * W) * twoPowW := by
      simp [twoPowW, Nat.add_mul, Nat.pow_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih]
    set X := x / 2 ^ (p * W); set Y := y / 2 ^ (p * W)
    have hrem : X % twoPowW + Y % twoPowW < twoPowW := hfit p
    have hX := Nat.div_add_mod X twoPowW
    have hY := Nat.div_add_mod Y twoPowW
    have heq : X + Y = twoPowW * (X / twoPowW + Y / twoPowW) + (X % twoPowW + Y % twoPowW) := by
      rw [Nat.mul_add]; omega
    rw [heq, Nat.mul_add_div twoPowW_pos, Nat.div_eq_of_lt hrem, Nat.add_zero]

private lemma getLane_add {x y : ℕ}
    (hfit : ∀ p, getLane x p + getLane y p < twoPowW) (p : ℕ) :
    getLane (x + y) p = getLane x p + getLane y p := by
  unfold getLane; rw [div_add_of_lane_no_carry hfit p]
  have hrem := hfit p; unfold getLane at hrem
  rw [Nat.add_mod, Nat.mod_eq_of_lt hrem]

private lemma mod_mul_eq (x a b : ℕ) : x % (a * b) = x % a + a * ((x / a) % b) := by
  have h := Nat.mod_mul_right_div_self x a b
  have hdm := Nat.div_add_mod (x % (a * b)) a
  have hma : (x % (a * b)) % a = x % a := Nat.mod_mod_of_dvd x (dvd_mul_right a b)
  rw [hma, h] at hdm
  omega

private lemma le_of_lane_le {x y : ℕ} (hfit : ∀ p, getLane y p ≤ getLane x p)
    (hx : x < 2 ^ totalBits) (hy : y < 2 ^ totalBits) : y ≤ x := by
  suffices ∀ n, y % 2 ^ (n * W) ≤ x % 2 ^ (n * W) by
    have h := this totalLanes
    change y % 2 ^ totalBits ≤ x % 2 ^ totalBits at h
    rwa [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
  intro n; induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    have hpow : 2 ^ ((n + 1) * W) = 2 ^ (n * W) * twoPowW := by
      simp [twoPowW, Nat.add_mul, Nat.pow_add]
    rw [hpow, mod_mul_eq, mod_mul_eq]
    exact Nat.add_le_add ih (Nat.mul_le_mul_left _ (hfit n))

private lemma div_sub_of_lane_le {x y : ℕ}
    (hfit : ∀ p, getLane y p ≤ getLane x p)
    (hx : x < 2 ^ totalBits) (hy : y < 2 ^ totalBits) :
    ∀ p, (x - y) / 2 ^ (p * W) = x / 2 ^ (p * W) - y / 2 ^ (p * W) := by
  intro p; induction p with
  | zero => simp
  | succ p ih =>
    have hpow : 2 ^ ((p + 1) * W) = 2 ^ (p * W) * twoPowW := by
      simp [twoPowW, Nat.add_mul, Nat.pow_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih]
    set X := x / 2 ^ (p * W); set Y := y / 2 ^ (p * W)
    have hrem : Y % twoPowW ≤ X % twoPowW := hfit p
    have hYX : Y ≤ X := by
      refine le_of_lane_le (fun q => ?_) (lt_of_le_of_lt (Nat.div_le_self _ _) hx)
        (lt_of_le_of_lt (Nat.div_le_self _ _) hy)
      have hld : ∀ z, getLane (z / 2 ^ (p * W)) q = getLane z (p + q) := by
        intro z; rw [← Nat.shiftRight_eq_div_pow, getLane_shr_mul, Nat.add_comm]
      rw [hld, hld]; exact hfit (p + q)
    have hX := Nat.div_add_mod X twoPowW
    have hY := Nat.div_add_mod Y twoPowW
    have hdiv_le : Y / twoPowW ≤ X / twoPowW := Nat.div_le_div_right hYX
    have hmul_sub : twoPowW * (X / twoPowW - Y / twoPowW) = twoPowW * (X / twoPowW) - twoPowW * (Y / twoPowW) :=
      Nat.mul_sub_left_distrib _ _ _
    have hle_mul : twoPowW * (Y / twoPowW) ≤ twoPowW * (X / twoPowW) := Nat.mul_le_mul_left _ hdiv_le
    have heq : X - Y = twoPowW * (X / twoPowW - Y / twoPowW) + (X % twoPowW - Y % twoPowW) := by
      omega
    have hrem_lt : X % twoPowW - Y % twoPowW < twoPowW :=
      lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ twoPowW_pos)
    rw [heq, Nat.mul_add_div twoPowW_pos, Nat.div_eq_of_lt hrem_lt, Nat.add_zero]

private lemma getLane_sub {x y : ℕ}
    (hfit : ∀ p, getLane y p ≤ getLane x p)
    (hx : x < 2 ^ totalBits) (hy : y < 2 ^ totalBits) (p : ℕ) :
    getLane (x - y) p = getLane x p - getLane y p := by
  unfold getLane; rw [div_sub_of_lane_le hfit hx hy p]
  set X := x / 2 ^ (p * W); set Y := y / 2 ^ (p * W)
  have hrem : Y % twoPowW ≤ X % twoPowW := hfit p
  have hYX : Y ≤ X := by
    refine le_of_lane_le (fun q => ?_) (lt_of_le_of_lt (Nat.div_le_self _ _) hx)
      (lt_of_le_of_lt (Nat.div_le_self _ _) hy)
    have hld : ∀ z, getLane (z / 2 ^ (p * W)) q = getLane z (p + q) := by
      intro z; rw [← Nat.shiftRight_eq_div_pow, getLane_shr_mul, Nat.add_comm]
    rw [hld, hld]; exact hfit (p + q)
  have hX := Nat.div_add_mod X twoPowW
  have hY := Nat.div_add_mod Y twoPowW
  have hdiv_le : Y / twoPowW ≤ X / twoPowW := Nat.div_le_div_right hYX
  have hmul_sub : twoPowW * (X / twoPowW - Y / twoPowW) = twoPowW * (X / twoPowW) - twoPowW * (Y / twoPowW) :=
    Nat.mul_sub_left_distrib _ _ _
  have hle_mul : twoPowW * (Y / twoPowW) ≤ twoPowW * (X / twoPowW) := Nat.mul_le_mul_left _ hdiv_le
  have heq : X - Y = twoPowW * (X / twoPowW - Y / twoPowW) + (X % twoPowW - Y % twoPowW) := by
    omega
  rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ twoPowW_pos))]

private lemma getLane_const_mul_oneMask {c : ℕ} (hc : c < twoPowW) (p : ℕ) :
    getLane (c * oneMask) p = if p < totalLanes then c else 0 := by
  have hgen : ∀ m p, getLane (c * ((2 ^ (m * W) - 1) / (2 ^ W - 1))) p =
      if p < m then c else 0 := by
    intro m; induction m with
    | zero => intro p; simp [getLane]
    | succ m ih =>
      intro p
      rw [geom_step W m (by decide : 0 < W), Nat.mul_add, Nat.mul_one]
      have hcomm : c * (2 ^ W * ((2 ^ (m * W) - 1) / (2 ^ W - 1))) =
          twoPowW * (c * ((2 ^ (m * W) - 1) / (2 ^ W - 1))) := by unfold twoPowW; ring
      rw [hcomm]
      cases p with
      | zero =>
        simp only [getLane, Nat.zero_mul, pow_zero, Nat.div_one, Nat.zero_lt_succ, ↓reduceIte]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
      | succ p' =>
        unfold getLane
        have hpow : 2 ^ ((p' + 1) * W) = twoPowW * 2 ^ (p' * W) := by
          unfold twoPowW; rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ twoPowW_pos,
          Nat.div_eq_of_lt hc, Nat.zero_add]
        have hlt_eq : p' + 1 < m + 1 ↔ p' < m := by omega
        simp only [hlt_eq]
        exact ih p'
  have h1 : oneMask = (2 ^ (totalLanes * W) - 1) / (2 ^ W - 1) := by
    unfold oneMask totalBits laneMask; rfl
  rw [h1]
  exact hgen totalLanes p

private lemma getLane_blockMask (n blk step k : ℕ) (hstep : 0 < step) (hk : k ≤ blk) (p : ℕ) :
    getLane ((2 ^ (k * (step * W)) - 1) *
      ((2 ^ (n * (blk * step * W)) - 1) / (2 ^ (blk * step * W) - 1))) p =
      if p / (blk * step) < n ∧ (p % (blk * step)) / step < k then laneMask else 0 := by
  by_cases hblk : blk = 0
  · subst hblk; simp only [Nat.le_zero] at hk; subst hk; simp [getLane]
  have hblk_pos : 0 < blk := Nat.pos_of_ne_zero hblk
  set u := blk * step * W
  have hu_pos : 0 < u := Nat.mul_pos (Nat.mul_pos hblk_pos hstep) (by decide)
  set A := 2 ^ (k * (step * W)) - 1
  have hA_lt : A < 2 ^ u := by
    have hle : k * (step * W) ≤ u := by
      change k * (step * W) ≤ blk * step * W
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right W (Nat.mul_le_mul_right step hk)
    exact lt_of_lt_of_le (by
      have : 1 ≤ 2 ^ (k * (step * W)) := Nat.one_le_two_pow; change 2 ^ _ - 1 < 2 ^ _; omega)
      (Nat.pow_le_pow_right (by decide) hle)
  have hgeom : ∀ m p,
      getLane (A * ((2 ^ (m * u) - 1) / (2 ^ u - 1))) p =
        if p / (blk * step) < m ∧ (p % (blk * step)) / step < k then laneMask else 0 := by
    intro m; induction m with
    | zero => intro p; simp [getLane]
    | succ m ih =>
      intro p
      rw [geom_step u m hu_pos, Nat.mul_add, Nat.mul_one]
      set rest := (2 ^ (m * u) - 1) / (2 ^ u - 1)
      have hcomm : A * (2 ^ u * rest) = 2 ^ u * (A * rest) := by ring
      rw [hcomm]
      by_cases hp : p < blk * step
      · have hdp : p / (blk * step) = 0 := Nat.div_eq_of_lt hp
        have hmp : p % (blk * step) = p := Nat.mod_eq_of_lt hp
        have hdiv_lt : p * W + W ≤ u := by
          have := Nat.mul_le_mul_right W (show p + 1 ≤ blk * step by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; simpa [u, Nat.mul_assoc] using this
        have hu_split : 2 ^ u = 2 ^ (p * W) * (twoPowW * 2 ^ (u - (p * W + W))) := by
          unfold twoPowW; rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        unfold getLane
        have hdv : 2 ^ (p * W) ∣ 2 ^ u * (A * rest) :=
          ⟨twoPowW * 2 ^ (u - (p * W + W)) * (A * rest), by rw [hu_split]; ring⟩
        rw [Nat.add_div_of_dvd_left hdv,
          show 2 ^ u * (A * rest) / 2 ^ (p * W) =
            twoPowW * (2 ^ (u - (p * W + W)) * (A * rest)) by
            rw [hu_split, Nat.mul_assoc, Nat.mul_div_right _ (by positivity)]; ring,
          Nat.add_mul_mod_self_left]
        simp only [hdp, Nat.zero_lt_succ, true_and, hmp]
        by_cases hps : p / step < k
        · simp only [hps, ↓reduceIte]
          have hpw : p * W + W ≤ k * (step * W) := by
            have hdm := Nat.div_add_mod p step
            have hml := Nat.mod_lt p hstep
            have hmul : step * (p / step + 1) ≤ step * k := Nat.mul_le_mul_left step (by omega)
            rw [Nat.mul_add, Nat.mul_one] at hmul
            have hle_p : p + 1 ≤ k * step := by rw [Nat.mul_comm step k] at hmul; omega
            have := Nat.mul_le_mul_right W hle_p
            rw [Nat.add_mul, Nat.one_mul] at this; simpa [Nat.mul_assoc] using this
          apply Nat.eq_of_testBit_eq; intro b
          by_cases hb : b < W
          · rw [show twoPowW = 2 ^ W from rfl, Nat.testBit_mod_two_pow]
            simp only [hb, decide_true, Bool.true_and, Nat.testBit_div_two_pow,
              A, laneMask, Nat.testBit_two_pow_sub_one,
              show b + p * W < k * (step * W) by omega]
          · simp [twoPowW, laneMask, Nat.testBit_mod_two_pow, hb, Nat.testBit_two_pow_sub_one]
        · simp only [hps, ↓reduceIte]
          have hpw : k * (step * W) ≤ p * W := by
            have hdm := Nat.div_add_mod p step
            have hmul : step * k ≤ step * (p / step) := Nat.mul_le_mul_left step (Nat.le_of_not_lt hps)
            have hle_p : k * step ≤ p := by rw [Nat.mul_comm step k] at hmul; omega
            have := Nat.mul_le_mul_right W hle_p
            simpa [Nat.mul_assoc] using this
          have hA_le : A < 2 ^ (p * W) :=
            lt_of_lt_of_le (by
              have : 1 ≤ 2 ^ (k * (step * W)) := Nat.one_le_two_pow; change 2 ^ _ - 1 < 2 ^ _; omega)
              (Nat.pow_le_pow_right (by decide) hpw)
          rw [Nat.div_eq_of_lt hA_le, Nat.zero_mod]
      · have hge : blk * step ≤ p := Nat.le_of_not_lt hp
        set p' := p - blk * step
        have hpeq : p = blk * step + p' := by omega
        have hdp : p / (blk * step) = p' / (blk * step) + 1 := by
          rw [hpeq, Nat.add_div_left _ (Nat.mul_pos hblk_pos hstep)]
        have hmp : p % (blk * step) = p' % (blk * step) := by
          rw [hpeq, Nat.add_mod_left]
        have hcond : (p / (blk * step) < m + 1 ∧ (p % (blk * step)) / step < k) ↔
            (p' / (blk * step) < m ∧ (p' % (blk * step)) / step < k) := by
          rw [hdp, hmp]; omega
        have hlhs : getLane (A + 2 ^ u * (A * rest)) p = getLane (A * rest) p' := by
          unfold getLane
          have hpow : 2 ^ (p * W) = 2 ^ u * 2 ^ (p' * W) := by
            rw [hpeq, Nat.add_mul, Nat.pow_add]
          rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ u),
            Nat.div_eq_of_lt hA_lt, Nat.zero_add]
        rw [hlhs, ih p']
        simp only [hcond]
  exact hgeom n p

/-! ### 3b. 轴向掩码与 `dcIter` -/

private def axisCoord (a : Fin 3) (i : Fin 9) (j : Fin 10) (k : Fin 10) : ℕ :=
  match a with | ⟨0, _⟩ => i.1 | ⟨1, _⟩ => j.1 | ⟨2, _⟩ => k.1

private def axisDeg (a : Fin 3) : ℕ :=
  match a with | ⟨0, _⟩ => 8 | ⟨1, _⟩ => 9 | ⟨2, _⟩ => 9

private def axisStep (a : Fin 3) : ℕ :=
  match a with | ⟨0, _⟩ => 100 | ⟨1, _⟩ => 10 | ⟨2, _⟩ => 1

private def axisMask (a : Fin 3) (m : ℕ) : ℕ :=
  match a with
  | ⟨0, _⟩ => 2 ^ (m * s0) - 1
  | ⟨1, _⟩ => (2 ^ (m * s1) - 1) * rep9Slices
  | ⟨2, _⟩ => (2 ^ (m * s2) - 1) * rep90Rows

private lemma getLane_axisMask (a : Fin 3) (m : ℕ) (hm : m ≤ axisDeg a + 1)
    (i : Fin 9) (j : Fin 10) (k : Fin 10) :
    getLane (axisMask a m) (laneIdx i j k) =
      if axisCoord a i j k < m then laneMask else 0 := by
  fin_cases a
  · have h1 := getLane_blockMask 1 9 100 m (by decide) hm (laneIdx i j k)
    have hpos : 0 < 2 ^ (9 * 100 * W) - 1 := by
      have : 1 < 2 ^ (9 * 100 * W) := Nat.one_lt_two_pow (by unfold W; decide); omega
    have heq : (2 ^ (m * (100 * W)) - 1) * ((2 ^ (1 * (9 * 100 * W)) - 1) / (2 ^ (9 * 100 * W) - 1)) =
        2 ^ (m * s0) - 1 := by simp [Nat.div_self hpos, s0]
    rw [heq] at h1
    have hd1 : laneIdx i j k / (9 * 100) = 0 := by unfold laneIdx; omega
    have hm1 : (laneIdx i j k % (9 * 100)) / 100 = i.1 := by unfold laneIdx; omega
    rw [hd1, hm1] at h1
    rw [show axisMask ⟨0, by decide⟩ m = 2 ^ (m * s0) - 1 from rfl,
      show axisCoord ⟨0, by decide⟩ i j k = i.1 from rfl]
    have h01 : (0 < 1 ∧ i.1 < m) ↔ i.1 < m := by simp
    simpa [h01] using h1
  · have h1 := getLane_blockMask 9 10 10 m (by decide) hm (laneIdx i j k)
    have hd1 : laneIdx i j k / (10 * 10) = i.1 := by unfold laneIdx; omega
    have hm1 : (laneIdx i j k % (10 * 10)) / 10 = j.1 := by unfold laneIdx; omega
    rw [hd1, hm1] at h1
    have hi9 : i.1 < 9 := i.2
    simp only [hi9, true_and] at h1
    have h1' : getLane ((2 ^ (m * s1) - 1) * rep9Slices) (laneIdx i j k) =
        if j.1 < m then laneMask else 0 := by
      have hs1_def : 10 * W = s1 := rfl
      have hs0_def : 100 * W = s0 := rfl
      have hr9_def : (2 ^ (9 * s0) - 1) / (2 ^ s0 - 1) = rep9Slices := rfl
      rwa [hs1_def, hs0_def, hr9_def] at h1
    exact h1'
  · have h1 := getLane_blockMask 90 10 1 m (by decide) hm (laneIdx i j k)
    have hd1 : laneIdx i j k / (10 * 1) = i.1 * 10 + j.1 := by unfold laneIdx; omega
    have hm1 : (laneIdx i j k % (10 * 1)) / 1 = k.1 := by unfold laneIdx; omega
    have hij : i.1 * 10 + j.1 < 90 := by omega
    rw [hd1, hm1] at h1
    simp only [hij, true_and] at h1
    have h1' : getLane ((2 ^ (m * s2) - 1) * rep90Rows) (laneIdx i j k) =
        if k.1 < m then laneMask else 0 := by
      have hs2_def : 1 * W = s2 := Nat.one_mul W
      have hs1_def : 10 * 1 * W = s1 := by rw [Nat.mul_one]; rfl
      have hr90_def : (2 ^ (90 * s1) - 1) / (2 ^ s1 - 1) = rep90Rows := rfl
      rwa [hs2_def, hs1_def, hr90_def] at h1
    exact h1'

private lemma axisMask_lt_aux (step m cap n rep : ℕ)
    (hm : m * step ≤ cap) (hn : n * cap = totalBits)
    (hgc : rep * (2 ^ cap - 1) = 2 ^ (n * cap) - 1) :
    (2 ^ (m * step) - 1) * rep < 2 ^ totalBits := by
  have h1 : 2 ^ (m * step) - 1 ≤ 2 ^ cap - 1 :=
    Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hm) 1
  have hsub := Nat.mul_le_mul_right rep h1
  rw [Nat.mul_comm (2 ^ cap - 1) rep] at hsub
  have hle : (2 ^ (m * step) - 1) * rep ≤ 2 ^ (n * cap) - 1 := hsub.trans_eq hgc
  have h1p : 1 ≤ 2 ^ (n * cap) := Nat.one_le_two_pow
  rw [← hn]; exact Nat.lt_of_le_of_lt hle (Nat.sub_lt h1p (by decide))

set_option exponentiation.threshold 500000
set_option shiftLeft.threshold 500000

private lemma axisMask_lt_total (a : Fin 3) (m : ℕ) (hm : m ≤ axisDeg a + 1) :
    axisMask a m < 2 ^ totalBits := by
  fin_cases a
  · have hle : m * s0 ≤ totalBits := by
      change m * (100 * W) ≤ 900 * W; have : m ≤ 9 := hm; nlinarith
    have h1p : 1 ≤ 2 ^ (m * s0) := Nat.one_le_two_pow
    exact lt_of_lt_of_le (Nat.sub_lt h1p (by decide))
      (Nat.pow_le_pow_right (by decide) hle)
  · have hm10 : m ≤ 10 := hm
    have hle_ms : m * s1 ≤ s0 := by
      show m * (10 * W) ≤ 100 * W
      calc m * (10 * W) ≤ 10 * (10 * W) := Nat.mul_le_mul_right _ hm10
        _ = 100 * W := by ring
    exact axisMask_lt_aux s1 m s0 9 rep9Slices hle_ms
      (by unfold s0 totalBits totalLanes; ring) (geom_mul_cancel s0 9)
  · have hm10 : m ≤ 10 := hm
    have hle_ms : m * s2 ≤ s1 := by
      show m * W ≤ 10 * W
      exact Nat.mul_le_mul_right W hm10
    exact axisMask_lt_aux s2 m s1 90 rep90Rows hle_ms
      (by unfold s1 totalBits totalLanes; ring) (geom_mul_cancel s1 90)

private lemma getLane_axisMask_hi (a : Fin 3) (m : ℕ) (hm : m ≤ axisDeg a + 1)
    (p : ℕ) (hp : totalLanes ≤ p) :
    getLane (axisMask a m) p = 0 :=
  getLane_zero_of_lt (axisMask_lt_total a m hm) hp

private def fiber (a : Fin 3) (c : Tensor3 8 9 9) (i : Fin 9) (j : Fin 10) (k : Fin 10) (q : ℕ) : ℤ :=
  match a with
  | ⟨0, _⟩ => if h : q < 9 then c ⟨q, h⟩ j k else 0
  | ⟨1, _⟩ => if h : q < 10 then c i ⟨q, h⟩ k else 0
  | ⟨2, _⟩ => if h : q < 10 then c i j ⟨q, h⟩ else 0

private def dcSpecStep (a : Fin 3) (d m : ℕ) : ℕ :=
  let mk := axisMask a m
  let st := axisStep a * W
  (d &&& mk) + ((d >>> st) &&& mk)

private def dcIter (a : Fin 3) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | r + 1 => dcSpecStep a (dcIter a x r) (axisDeg a + 1 - (r + 1))

private lemma dcIter_lane (a : Fin 3) (c : Tensor3 8 9 9) (x : ℕ) (hrep : Rep x c)
    (r : ℕ) (hr : r ≤ axisDeg a) :
    (∀ p, totalLanes ≤ p → getLane (dcIter a x r) p = 0) ∧
    (∀ (i : Fin 9) (j : Fin 10) (k : Fin 10),
      axisCoord a i j k ≤ axisDeg a - r →
      (getLane (dcIter a x r) (laneIdx i j k) : ℤ) =
        dcElem (fiber a c i j k) r (axisCoord a i j k) + (2 ^ r : ℤ) * BInt ∧
      getLane (dcIter a x r) (laneIdx i j k) < 2 ^ (bBits + 1 + r)) := by
  induction r with
  | zero =>
    refine ⟨fun p hp => getLane_zero_of_lt hrep.1 hp, ?_⟩
    intro i j k _
    have hr' := hrep.2 i j k
    have hfib : dcElem (fiber a c i j k) 0 (axisCoord a i j k) = c i j k := by
      fin_cases a <;> simp [dcElem, fiber, axisCoord, i.2, j.2, k.2]
    simpa [dcIter, hfib, twoPowB1] using hr'
  | succ r ih =>
    rcases ih (by omega) with ⟨hhi, hval⟩
    set d := dcIter a x r
    set m := axisDeg a + 1 - (r + 1)
    have hm_le : m ≤ axisDeg a + 1 := by omega
    set mk := axisMask a m
    have hfit_add : ∀ p, getLane (d &&& mk) p + getLane ((d >>> (axisStep a * W)) &&& mk) p < twoPowW := by
      intro p
      by_cases hp : totalLanes ≤ p
      · rw [getLane_and, getLane_axisMask_hi a m hm_le p hp, Nat.and_zero,
          getLane_and, getLane_axisMask_hi a m hm_le p hp, Nat.and_zero]
        exact twoPowW_pos
      · set i : Fin 9 := ⟨p / 100, by unfold totalLanes at hp; omega⟩
        set j : Fin 10 := ⟨(p % 100) / 10, by omega⟩
        set k : Fin 10 := ⟨p % 10, by omega⟩
        have hp_eq : p = laneIdx i j k := by unfold laneIdx; dsimp [i, j, k]; omega
        rw [hp_eq]
        have hmp := getLane_axisMask a m hm_le i j k
        by_cases hcoord : axisCoord a i j k < m
        · have h1_lt : getLane d (laneIdx i j k) < 2 ^ (bBits + 1 + r) := (hval i j k (by omega)).2
          have h2_lt : getLane (d >>> (axisStep a * W)) (laneIdx i j k) < 2 ^ (bBits + 1 + r) := by
            rw [getLane_shr_mul]
            fin_cases a
            · have hi1 : i.1 + 1 < 9 := by simp [axisCoord, axisDeg, m] at hcoord; omega
              rw [show laneIdx i j k + axisStep ⟨0, by decide⟩ = laneIdx ⟨i.1 + 1, hi1⟩ j k by
                unfold laneIdx axisStep; simp; ring]
              exact (hval ⟨i.1 + 1, hi1⟩ j k (by change i.1 + 1 ≤ 8 - r; change i.1 < 9 - (r + 1) at hcoord; omega)).2
            · have hj1 : j.1 + 1 < 10 := by simp [axisCoord, axisDeg, m] at hcoord; omega
              rw [show laneIdx i j k + axisStep ⟨1, by decide⟩ = laneIdx i ⟨j.1 + 1, hj1⟩ k by
                unfold laneIdx axisStep; simp; ring]
              exact (hval i ⟨j.1 + 1, hj1⟩ k (by change j.1 + 1 ≤ 9 - r; change j.1 < 10 - (r + 1) at hcoord; omega)).2
            · have hk1 : k.1 + 1 < 10 := by simp [axisCoord, axisDeg, m] at hcoord; omega
              rw [show laneIdx i j k + axisStep ⟨2, by decide⟩ = laneIdx i j ⟨k.1 + 1, hk1⟩ by
                unfold laneIdx axisStep; simp; ring]
              exact (hval i j ⟨k.1 + 1, hk1⟩ (by change k.1 + 1 ≤ 9 - r; change k.1 < 10 - (r + 1) at hcoord; omega)).2
          have hmk_on : getLane mk (laneIdx i j k) = laneMask := by simpa [hcoord] using hmp
          rw [getLane_and_mask (Or.inl hmk_on), getLane_and_mask (Or.inl hmk_on)]
          simp only [hmk_on, ↓reduceIte]
          have hbound : 2 ^ (bBits + 1 + r) + 2 ^ (bBits + 1 + r) ≤ twoPowW := by
            have hr9 : r ≤ 9 := le_trans (by omega) (by fin_cases a <;> decide : axisDeg a ≤ 9)
            rw [show 2 ^ (bBits + 1 + r) + 2 ^ (bBits + 1 + r) = 2 ^ (bBits + 2 + r) by
              rw [show bBits + 2 + r = bBits + 1 + r + 1 by omega, Nat.pow_succ]; ring]
            unfold twoPowW bBits W; exact Nat.pow_le_pow_right (by decide) (by omega)
          omega
        · have hmk_off : getLane mk (laneIdx i j k) = 0 := by simpa [hcoord] using hmp
          rw [getLane_and_mask (Or.inr hmk_off), getLane_and_mask (Or.inr hmk_off)]
          simp only [hmk_off, laneMask_ne_zero, ↓reduceIte, Nat.add_zero]
          exact twoPowW_pos
    refine ⟨?_, ?_⟩
    · intro p hp
      change getLane (dcSpecStep a d m) p = 0
      unfold dcSpecStep
      rw [getLane_add hfit_add p, getLane_and, getLane_axisMask_hi a m hm_le p hp, Nat.and_zero,
        getLane_and, getLane_axisMask_hi a m hm_le p hp, Nat.and_zero]
    · intro i j k hle
      have hcoord : axisCoord a i j k < m := by omega
      have hmk_on : getLane mk (laneIdx i j k) = laneMask := by
        simpa [hcoord] using getLane_axisMask a m hm_le i j k
      change (getLane (dcSpecStep a d m) (laneIdx i j k) : ℤ) = _ ∧
        getLane (dcSpecStep a d m) (laneIdx i j k) < _
      unfold dcSpecStep
      rw [getLane_add hfit_add, getLane_and_mask (Or.inl hmk_on), getLane_and_mask (Or.inl hmk_on)]
      simp only [hmk_on, ↓reduceIte, getLane_shr_mul]
      have hv1 := hval i j k (by
        have : axisDeg a - (r + 1) ≤ axisDeg a - r := Nat.sub_le_sub_left (Nat.le_succ r) _
        exact le_trans hle this)
      have hv2 : (getLane d (laneIdx i j k + axisStep a) : ℤ) =
            dcElem (fiber a c i j k) r (axisCoord a i j k + 1) + (2 ^ r : ℤ) * BInt ∧
          getLane d (laneIdx i j k + axisStep a) < 2 ^ (bBits + 1 + r) := by
        fin_cases a
        · have hi1 : i.1 + 1 < 9 := by change i.1 ≤ 8 - (r + 1) at hle; omega
          rw [show laneIdx i j k + axisStep ⟨0, by decide⟩ = laneIdx ⟨i.1 + 1, hi1⟩ j k by
            unfold laneIdx axisStep; simp; ring]
          exact hval ⟨i.1 + 1, hi1⟩ j k (by
            change i.1 + 1 ≤ 8 - r
            change i.1 ≤ 8 - (r + 1) at hle
            change r+1 ≤ 8 at hr; omega)
        · have hj1 : j.1 + 1 < 10 := by change j.1 ≤ 9 - (r + 1) at hle; omega
          rw [show laneIdx i j k + axisStep ⟨1, by decide⟩ = laneIdx i ⟨j.1 + 1, hj1⟩ k by
            unfold laneIdx axisStep; simp; ring]
          exact hval i ⟨j.1 + 1, hj1⟩ k (by
            change j.1 + 1 ≤ 9 - r
            change j.1 ≤ 9 - (r + 1) at hle
            change r+1 ≤ 9 at hr; omega)
        · have hk1 : k.1 + 1 < 10 := by change k.1 ≤ 9 - (r + 1) at hle; omega
          rw [show laneIdx i j k + axisStep ⟨2, by decide⟩ = laneIdx i j ⟨k.1 + 1, hk1⟩ by
            unfold laneIdx axisStep; simp; ring]
          exact hval i j ⟨k.1 + 1, hk1⟩ (by
            change k.1 + 1 ≤ 9 - r
            change k.1 ≤ 9 - (r + 1) at hle
            change r+1 ≤ 9 at hr; omega)
      constructor
      · push_cast [hv1.1, hv2.1, dcElem]; rw [pow_succ]; ring
      · rw [show bBits + 1 + (r + 1) = (bBits + 1 + r) + 1 by omega, Nat.pow_succ]; omega

/-! ### 3c. 通用偏置减法与符号检查可靠性 -/

private lemma add_topBit_eq_or {v : ℕ} (hv : v < topBit) : v ||| topBit = v + topBit := by
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.testBit_or]
  by_cases hb : b = W - 1
  · subst hb
    have h1 : v.testBit (W - 1) = false := Nat.testBit_lt_two_pow hv
    have h2 : topBit.testBit (W - 1) = true := by simp [topBit]
    have h3 : (v + topBit).testBit (W - 1) = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      change decide ((v + topBit) / topBit % 2 = 1) = true
      rw [Nat.add_div_right _ topBit_pos, Nat.div_eq_of_lt hv]; decide
    rw [h1, h2, h3]; rfl
  · have h2 : topBit.testBit b = false := by simp [topBit, Nat.testBit_two_pow, Ne.symm hb]
    rw [h2, Bool.or_false]
    by_cases hbl : b < W - 1
    · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : topBit = 2 ^ b * 2 ^ (W - 1 - b) := by
        unfold topBit; rw [← Nat.pow_add]; congr 1; omega
      rcases dvd_pow_self 2 (by omega : W - 1 - b ≠ 0) with ⟨q, hq⟩
      rw [show (v + topBit) / 2 ^ b = v / 2 ^ b + 2 * q by
        rw [hpow, hq, show 2 ^ b * (2 * q) = (2 * q) * 2 ^ b by ring,
          Nat.add_mul_div_right _ _ (by positivity)], Nat.add_mul_mod_self_left]
    · have h1 : v.testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))
      have h3 : (v + topBit).testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by
          have : topBit + topBit = twoPowW := by
            unfold topBit twoPowW
            conv_rhs => rw [show W = (W - 1) + 1 by unfold W; omega, Nat.pow_succ]
            ring
          omega : v + topBit < twoPowW)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h1, h3]

private lemma xor_topBit_of_add {v : ℕ} (hv : v < topBit) : (v + topBit) ^^^ topBit = v := by
  rw [← add_topBit_eq_or hv]
  apply Nat.eq_of_testBit_eq; intro b
  rw [Nat.testBit_xor, Nat.testBit_or]
  have hf : v.testBit b = false ∨ topBit.testBit b = false := by
    by_cases hb : b = W - 1
    · left; subst hb; exact Nat.testBit_lt_two_pow hv
    · right; simp [topBit, Nat.testBit_two_pow, Ne.symm hb]
  rcases hf with h | h <;> simp [h]

private lemma testBit_add_topBit_lt {v k : ℕ} (hv : v < topBit) (hk : k < W - 1) :
    (v + topBit).testBit k = v.testBit k := by
  rw [← add_topBit_eq_or hv, Nat.testBit_or]
  simp [topBit, Nat.testBit_two_pow, show W - 1 ≠ k by omega]

private lemma biasSub_sound {raw n : ℕ} (hn : n = 8 ∨ n = 9)
    (hraw_lt : ∀ p, getLane raw p < topBit)
    (hraw_hi : ∀ p, totalLanes ≤ p → getLane raw p = 0)
    (hchk : (((raw ||| topBitMask) - ((2 ^ n - 1) * B) * oneMask) &&& topAndOverflow) == topBitMask) :
    let out := ((raw ||| topBitMask) - ((2 ^ n - 1) * B) * oneMask) ^^^ topBitMask
    out < 2 ^ totalBits ∧
    ∀ p < totalLanes,
      (2 ^ n - 1) * B ≤ getLane raw p ∧
      getLane out p = getLane raw p - (2 ^ n - 1) * B ∧
      getLane out p < twoPowB1 := by
  set bias := (2 ^ n - 1) * B
  set biasMask := bias * oneMask
  set t := (raw ||| topBitMask) - biasMask
  have hbias_lt : bias < topBit := by
    have hmul : 2 ^ n - 1 < 2 ^ 10 := by rcases hn with rfl | rfl <;> decide
    calc bias = (2 ^ n - 1) * 2 ^ bBits := rfl
      _ < 2 ^ 10 * 2 ^ bBits := Nat.mul_lt_mul_of_pos_right hmul (by positivity)
      _ = 2 ^ (10 + bBits) := (Nat.pow_add 2 10 bBits).symm
      _ ≤ topBit := Nat.pow_le_pow_right (by decide) (by unfold bBits W; omega)
  have hbias_w : bias < twoPowW := lt_trans hbias_lt topBit_lt_twoPowW
  have hbm_tot : biasMask < 2 ^ totalBits := by
    apply lt_two_pow_total_of_lanes; intro p hp
    simp [biasMask, getLane_const_mul_oneMask hbias_w, not_lt.mpr hp]
  have hor_tot : raw ||| topBitMask < 2 ^ totalBits := by
    apply lt_two_pow_total_of_lanes; intro p hp
    rw [getLane_or, hraw_hi p hp]
    simp [topBitMask, getLane_const_mul_oneMask topBit_lt_twoPowW, not_lt.mpr hp]
  have hle_lane : ∀ p, getLane biasMask p ≤ getLane (raw ||| topBitMask) p := by
    intro p; rw [getLane_or]
    change getLane (bias * oneMask) p ≤ getLane raw p ||| getLane (topBit * oneMask) p
    rw [getLane_const_mul_oneMask hbias_w, getLane_const_mul_oneMask topBit_lt_twoPowW]
    by_cases hp : p < totalLanes
    · simp only [hp, ↓reduceIte, add_topBit_eq_or (hraw_lt p)]; omega
    · simp [hp, hraw_hi p (Nat.le_of_not_lt hp)]
  have ht_lane : ∀ p, getLane t p =
      if p < totalLanes then getLane raw p + topBit - bias else 0 := by
    intro p; rw [getLane_sub hle_lane hor_tot hbm_tot, getLane_or]
    change (getLane raw p ||| getLane (topBit * oneMask) p) - getLane (bias * oneMask) p = _
    rw [getLane_const_mul_oneMask hbias_w, getLane_const_mul_oneMask topBit_lt_twoPowW]
    by_cases hp : p < totalLanes
    · simp [hp, add_topBit_eq_or (hraw_lt p)]
    · simp [hp, hraw_hi p (Nat.le_of_not_lt hp)]
  have hchk_eq : t &&& topAndOverflow = topBitMask := by simpa [beq_iff_eq] using hchk
  have hmask_const : topAndOverflow = (topBit ||| (laneMask - (twoPowB1 - 1))) * oneMask := by
    apply Nat.eq_of_testBit_eq; intro b
    set p := b / W; set r := b % W
    have hb_lt : r < W := Nat.mod_lt b (by decide)
    have hbeq : b = p * W + r := (Nat.div_add_mod' b W).symm
    rw [hbeq, ← testBit_getLane _ p r hb_lt, ← testBit_getLane _ p r hb_lt]
    unfold topAndOverflow topBitMask overflowMask
    rw [getLane_or, getLane_const_mul_oneMask topBit_lt_twoPowW,
      getLane_const_mul_oneMask laneMask_sub_lt_twoPowW,
      getLane_const_mul_oneMask topOrOverflow_lt_twoPowW]
    by_cases hp : p < totalLanes <;> simp [hp]
  have hlane_chk : ∀ p < totalLanes,
      (getLane raw p + topBit - bias) &&& (topBit ||| (laneMask - (twoPowB1 - 1))) = topBit := by
    intro p hp
    have := congrArg (fun z => getLane z p) hchk_eq
    rw [getLane_and, hmask_const, ht_lane p,
      getLane_const_mul_oneMask topOrOverflow_lt_twoPowW] at this
    change _ = getLane (topBit * oneMask) p at this
    rw [getLane_const_mul_oneMask topBit_lt_twoPowW] at this
    simpa [hp] using this
  have hraw_info : ∀ p < totalLanes,
      bias ≤ getLane raw p ∧ getLane raw p - bias < twoPowB1 := by
    intro p hp
    have hc := hlane_chk p hp
    have hbit_top : (getLane raw p + topBit - bias).testBit (W - 1) = true := by
      have := congrArg (fun z => z.testBit (W - 1)) hc
      simp only [Nat.testBit_and, Nat.testBit_or, topBit, Nat.testBit_two_pow_self,
        Bool.true_or, Bool.and_true] at this
      exact this
    have hge : bias ≤ getLane raw p := by
      by_contra hlt
      have hlt' : getLane raw p < bias := Nat.lt_of_not_ge hlt
      have hf : (getLane raw p + topBit - bias).testBit (W - 1) = false :=
        Nat.testBit_lt_two_pow (by change getLane raw p + topBit - bias < topBit; omega)
      rw [hf] at hbit_top; exact Bool.noConfusion hbit_top
    have hlt_b1 : getLane raw p - bias < twoPowB1 := by
      by_contra hge_b
      have hge_b' : twoPowB1 ≤ getLane raw p - bias := Nat.le_of_not_lt hge_b
      set v := getLane raw p - bias
      have hv_top : v < topBit := lt_of_le_of_lt (Nat.sub_le _ _) (hraw_lt p)
      have hdiv_pos : 0 < v / twoPowB1 := Nat.div_pos_iff.mpr ⟨by unfold twoPowB1; positivity, hge_b'⟩
      have hq_nz : v / twoPowB1 ≠ 0 := Nat.ne_of_gt hdiv_pos
      have hex : ∃ k, bBits + 1 ≤ k ∧ k < W - 1 ∧ v.testBit k = true := by
        set m := Nat.log2 (v / twoPowB1)
        have hbt : (v / twoPowB1).testBit m = true := Nat.testBit_log2 hq_nz
        have hvk : v.testBit (bBits + 1 + m) = true := by
          unfold twoPowB1 at hbt; rw [Nat.testBit_div_two_pow] at hbt
          rwa [Nat.add_comm] at hbt
        have hlt_k : bBits + 1 + m < W - 1 := by
          by_contra hge_k
          have hf := Nat.testBit_lt_two_pow (lt_of_lt_of_le hv_top
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge_k)))
          rw [hf] at hvk; exact Bool.noConfusion hvk
        exact ⟨bBits + 1 + m, by omega, hlt_k, hvk⟩
      rcases hex with ⟨k, hk_ge, hk_lt, hvk⟩
      have hvt : (getLane raw p + topBit - bias).testBit k = true := by
        rw [show getLane raw p + topBit - bias = v + topBit by omega,
          testBit_add_topBit_lt hv_top hk_lt, hvk]
      have hmbit : (laneMask - (twoPowB1 - 1)).testBit k = true := by
        rw [laneMask_sub_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hdiv : ((2 ^ (W - (bBits + 1)) - 1) * 2 ^ (bBits + 1)) / 2 ^ k =
            (2 ^ (W - (bBits + 1)) - 1) / 2 ^ (k - (bBits + 1)) := by
          rw [show 2 ^ k = 2 ^ (bBits + 1) * 2 ^ (k - (bBits + 1)) by
            rw [← Nat.pow_add]; congr 1; omega,
            ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]
        rw [hdiv]
        have ht := Nat.testBit_two_pow_sub_one (W - (bBits + 1)) (k - (bBits + 1))
        rw [Nat.testBit_eq_decide_div_mod_eq] at ht
        rw [ht]; simp [show k - (bBits + 1) < W - (bBits + 1) by omega]
      have htk : topBit.testBit k = false := by
        simp [topBit, Nat.testBit_two_pow, show W - 1 ≠ k by omega]
      have hbad := congrArg (fun z => z.testBit k) hc
      simp only [Nat.testBit_and, Nat.testBit_or, hvt, hmbit, Bool.or_true, Bool.and_true, htk] at hbad
      exact Bool.noConfusion hbad
    exact ⟨hge, hlt_b1⟩
  refine ⟨?_, ?_⟩
  · apply lt_two_pow_total_of_lanes; intro p hp
    rw [getLane_xor, ht_lane p]
    simp [topBitMask, getLane_const_mul_oneMask topBit_lt_twoPowW, not_lt.mpr hp]
  · intro p hp
    have ⟨hge, hlt⟩ := hraw_info p hp
    have hout : getLane (t ^^^ topBitMask) p = getLane raw p - bias := by
      rw [getLane_xor, ht_lane p]
      change (if p < totalLanes then getLane raw p + topBit - bias else 0) ^^^
          getLane (topBit * oneMask) p = _
      rw [getLane_const_mul_oneMask topBit_lt_twoPowW]
      simp only [hp, ↓reduceIte, show getLane raw p + topBit - bias = (getLane raw p - bias) + topBit by omega]
      exact xor_topBit_of_add (lt_of_lt_of_le hlt twoPowB1_le_topBit)
    exact ⟨hge, hout, hout ▸ hlt⟩

theorem allNonneg_of_signMask {x : ℕ} {c : Tensor3 8 9 9}
    (hrep : Rep x c) (h : ((x &&& signMask) == signMask) = true) :
    allNonneg3 c = true := by
  rw [allNonneg3_iff]
  have heq : x &&& signMask = signMask := by simpa [beq_iff_eq] using h
  intro i j k
  have hl := congrArg (fun z => getLane z (laneIdx i j k)) heq
  rw [getLane_and] at hl
  have hidx_lt : laneIdx i j k < totalLanes := by unfold laneIdx totalLanes; omega
  change getLane x (laneIdx i j k) &&& getLane (B * oneMask) (laneIdx i j k) =
      getLane (B * oneMask) (laneIdx i j k) at hl
  rw [getLane_const_mul_oneMask B_lt_twoPowW] at hl
  simp only [hidx_lt, ↓reduceIte] at hl
  have hbit := congrArg (fun z => z.testBit bBits) hl
  simp only [Nat.testBit_and, B, Nat.testBit_two_pow_self, Bool.and_true] at hbit
  have hge : B ≤ getLane x (laneIdx i j k) := by
    by_contra hlt
    have hf := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt)
    rw [hf] at hbit; exact Bool.noConfusion hbit
  have hr := (hrep.2 i j k).1
  have hb_eq : (B : ℤ) = BInt := rfl
  have hge_z : BInt ≤ (getLane x (laneIdx i j k) : ℤ) := by rw [← hb_eq]; exact_mod_cast hge
  omega

/-! ### 3d. 展开优化的 3 轴并行 SWAR de Casteljau（纯 GMP） -/

def split0Fast (x : ℕ) : Option (ℕ × ℕ) :=
  let d0 := x
  let l0 := (d0 &&& m0_1) <<< 8
  let r0 := (d0 &&& lm0_8) <<< 8
  let d1 := (d0 &&& m0_8) + ((d0 >>> s0) &&& m0_8)
  let l1 := l0 ||| ((d1 &&& m0_1) <<< (7 + 1 * s0))
  let r1 := r0 ||| ((d1 &&& lm0_7) <<< 7)
  let d2 := (d1 &&& m0_7) + ((d1 >>> s0) &&& m0_7)
  let l2 := l1 ||| ((d2 &&& m0_1) <<< (6 + 2 * s0))
  let r2 := r1 ||| ((d2 &&& lm0_6) <<< 6)
  let d3 := (d2 &&& m0_6) + ((d2 >>> s0) &&& m0_6)
  let l3 := l2 ||| ((d3 &&& m0_1) <<< (5 + 3 * s0))
  let r3 := r2 ||| ((d3 &&& lm0_5) <<< 5)
  let d4 := (d3 &&& m0_5) + ((d3 >>> s0) &&& m0_5)
  let l4 := l3 ||| ((d4 &&& m0_1) <<< (4 + 4 * s0))
  let r4 := r3 ||| ((d4 &&& lm0_4) <<< 4)
  let d5 := (d4 &&& m0_4) + ((d4 >>> s0) &&& m0_4)
  let l5 := l4 ||| ((d5 &&& m0_1) <<< (3 + 5 * s0))
  let r5 := r4 ||| ((d5 &&& lm0_3) <<< 3)
  let d6 := (d5 &&& m0_3) + ((d5 >>> s0) &&& m0_3)
  let l6 := l5 ||| ((d6 &&& m0_1) <<< (2 + 6 * s0))
  let r6 := r5 ||| ((d6 &&& lm0_2) <<< 2)
  let d7 := (d6 &&& m0_2) + ((d6 >>> s0) &&& m0_2)
  let l7 := l6 ||| ((d7 &&& m0_1) <<< (1 + 7 * s0))
  let r7 := r6 ||| ((d7 &&& lm0_1) <<< 1)
  let d8 := (d7 &&& m0_1) + ((d7 >>> s0) &&& m0_1)
  let l8 := l7 ||| ((d8 &&& m0_1) <<< (8 * s0))
  let r8 := r7 ||| (d8 &&& m0_1)
  let lt := (l8 ||| topBitMask) - biasFix8
  let rt := (r8 ||| topBitMask) - biasFix8
  if ((lt &&& topAndOverflow) == topBitMask) && ((rt &&& topAndOverflow) == topBitMask) then
    some (lt ^^^ topBitMask, rt ^^^ topBitMask)
  else none

def split1Fast (x : ℕ) : Option (ℕ × ℕ) :=
  let d0 := x
  let l0 := (d0 &&& m1_1) <<< 9
  let r0 := (d0 &&& lm1_9) <<< 9
  let d1 := (d0 &&& m1_9) + ((d0 >>> s1) &&& m1_9)
  let l1 := l0 ||| ((d1 &&& m1_1) <<< (8 + 1 * s1))
  let r1 := r0 ||| ((d1 &&& lm1_8) <<< 8)
  let d2 := (d1 &&& m1_8) + ((d1 >>> s1) &&& m1_8)
  let l2 := l1 ||| ((d2 &&& m1_1) <<< (7 + 2 * s1))
  let r2 := r1 ||| ((d2 &&& lm1_7) <<< 7)
  let d3 := (d2 &&& m1_7) + ((d2 >>> s1) &&& m1_7)
  let l3 := l2 ||| ((d3 &&& m1_1) <<< (6 + 3 * s1))
  let r3 := r2 ||| ((d3 &&& lm1_6) <<< 6)
  let d4 := (d3 &&& m1_6) + ((d3 >>> s1) &&& m1_6)
  let l4 := l3 ||| ((d4 &&& m1_1) <<< (5 + 4 * s1))
  let r4 := r3 ||| ((d4 &&& lm1_5) <<< 5)
  let d5 := (d4 &&& m1_5) + ((d4 >>> s1) &&& m1_5)
  let l5 := l4 ||| ((d5 &&& m1_1) <<< (4 + 5 * s1))
  let r5 := r4 ||| ((d5 &&& lm1_4) <<< 4)
  let d6 := (d5 &&& m1_4) + ((d5 >>> s1) &&& m1_4)
  let l6 := l5 ||| ((d6 &&& m1_1) <<< (3 + 6 * s1))
  let r6 := r5 ||| ((d6 &&& lm1_3) <<< 3)
  let d7 := (d6 &&& m1_3) + ((d6 >>> s1) &&& m1_3)
  let l7 := l6 ||| ((d7 &&& m1_1) <<< (2 + 7 * s1))
  let r7 := r6 ||| ((d7 &&& lm1_2) <<< 2)
  let d8 := (d7 &&& m1_2) + ((d7 >>> s1) &&& m1_2)
  let l8 := l7 ||| ((d8 &&& m1_1) <<< (1 + 8 * s1))
  let r8 := r7 ||| ((d8 &&& lm1_1) <<< 1)
  let d9 := (d8 &&& m1_1) + ((d8 >>> s1) &&& m1_1)
  let l9 := l8 ||| ((d9 &&& m1_1) <<< (9 * s1))
  let r9 := r8 ||| (d9 &&& m1_1)
  let lt := (l9 ||| topBitMask) - biasFix9
  let rt := (r9 ||| topBitMask) - biasFix9
  if ((lt &&& topAndOverflow) == topBitMask) && ((rt &&& topAndOverflow) == topBitMask) then
    some (lt ^^^ topBitMask, rt ^^^ topBitMask)
  else none

def split2Fast (x : ℕ) : Option (ℕ × ℕ) :=
  let d0 := x
  let l0 := (d0 &&& m2_1) <<< 9
  let r0 := (d0 &&& lm2_9) <<< 9
  let d1 := (d0 &&& m2_9) + ((d0 >>> s2) &&& m2_9)
  let l1 := l0 ||| ((d1 &&& m2_1) <<< (8 + 1 * s2))
  let r1 := r0 ||| ((d1 &&& lm2_8) <<< 8)
  let d2 := (d1 &&& m2_8) + ((d1 >>> s2) &&& m2_8)
  let l2 := l1 ||| ((d2 &&& m2_1) <<< (7 + 2 * s2))
  let r2 := r1 ||| ((d2 &&& lm2_7) <<< 7)
  let d3 := (d2 &&& m2_7) + ((d2 >>> s2) &&& m2_7)
  let l3 := l2 ||| ((d3 &&& m2_1) <<< (6 + 3 * s2))
  let r3 := r2 ||| ((d3 &&& lm2_6) <<< 6)
  let d4 := (d3 &&& m2_6) + ((d3 >>> s2) &&& m2_6)
  let l4 := l3 ||| ((d4 &&& m2_1) <<< (5 + 4 * s2))
  let r4 := r3 ||| ((d4 &&& lm2_5) <<< 5)
  let d5 := (d4 &&& m2_5) + ((d4 >>> s2) &&& m2_5)
  let l5 := l4 ||| ((d5 &&& m2_1) <<< (4 + 5 * s2))
  let r5 := r4 ||| ((d5 &&& lm2_4) <<< 4)
  let d6 := (d5 &&& m2_4) + ((d5 >>> s2) &&& m2_4)
  let l6 := l5 ||| ((d6 &&& m2_1) <<< (3 + 6 * s2))
  let r6 := r5 ||| ((d6 &&& lm2_3) <<< 3)
  let d7 := (d6 &&& m2_3) + ((d6 >>> s2) &&& m2_3)
  let l7 := l6 ||| ((d7 &&& m2_1) <<< (2 + 7 * s2))
  let r7 := r6 ||| ((d7 &&& lm2_2) <<< 2)
  let d8 := (d7 &&& m2_2) + ((d7 >>> s2) &&& m2_2)
  let l8 := l7 ||| ((d8 &&& m2_1) <<< (1 + 8 * s2))
  let r8 := r7 ||| ((d8 &&& lm2_1) <<< 1)
  let d9 := (d8 &&& m2_1) + ((d8 >>> s2) &&& m2_1)
  let l9 := l8 ||| ((d9 &&& m2_1) <<< (9 * s2))
  let r9 := r8 ||| (d9 &&& m2_1)
  let lt := (l9 ||| topBitMask) - biasFix9
  let rt := (r9 ||| topBitMask) - biasFix9
  if ((lt &&& topAndOverflow) == topBitMask) && ((rt &&& topAndOverflow) == topBitMask) then
    some (lt ^^^ topBitMask, rt ^^^ topBitMask)
  else none

def checkSwar (depth : ℕ) (x : ℕ) : CyclicTree → Bool
  | .leaf => (x &&& signMask) == signMask
  | .split l r =>
      let res := match depth % 3 with
        | 0 => split0Fast x | 1 => split1Fast x | _ => split2Fast x
      match res with
      | some (lx, rx) => checkSwar (depth + 1) lx l && checkSwar (depth + 1) rx r
      | none => false

/-! ### 3e. `split0Fast/1/2` 与统一递归 `splitSpec` 的零展开桥接 -/

private def accL (a : Fin 3) (x : ℕ) : ℕ → ℕ
  | 0 => (dcIter a x 0 &&& axisMask a 1) <<< axisDeg a
  | r + 1 =>
      accL a x r |||
        ((dcIter a x (r + 1) &&& axisMask a 1) <<<
          ((axisDeg a - (r + 1)) + (r + 1) * (axisStep a * W)))

private def accR (a : Fin 3) (x : ℕ) : ℕ → ℕ
  | 0 => (dcIter a x 0 &&& (axisMask a 1 <<< (axisDeg a * (axisStep a * W)))) <<< axisDeg a
  | r + 1 =>
      accR a x r |||
        ((dcIter a x (r + 1) &&&
          (axisMask a 1 <<< ((axisDeg a - (r + 1)) * (axisStep a * W)))) <<< (axisDeg a - (r + 1)))

private def splitSpec (a : Fin 3) (x : ℕ) : Option (ℕ × ℕ) :=
  let lr := accL a x (axisDeg a)
  let rr := accR a x (axisDeg a)
  let bf := ((2 ^ axisDeg a - 1) * B) * oneMask
  let lt := (lr ||| topBitMask) - bf
  let rt := (rr ||| topBitMask) - bf
  if ((lt &&& topAndOverflow) == topBitMask) && ((rt &&& topAndOverflow) == topBitMask) then
    some (lt ^^^ topBitMask, rt ^^^ topBitMask)
  else none

private def laneIdx0 (a : Fin 3) (i : Fin 9) (j : Fin 10) (k : Fin 10) : ℕ :=
  match a with
  | ⟨0, _⟩ => laneIdx ⟨0, by decide⟩ j k
  | ⟨1, _⟩ => laneIdx i ⟨0, by decide⟩ k
  | ⟨2, _⟩ => laneIdx i j ⟨0, by decide⟩

private lemma getLane_or_disjoint_acc {x y p : ℕ} (h : getLane x p = 0 ∨ getLane y p = 0) :
    getLane (x ||| y) p = getLane x p + getLane y p := by
  rw [getLane_or]
  rcases h with hx | hy
  · simp [hx]
  · simp [hy]

private lemma sub_coord_ne_zero (a : Fin 3) (i : Fin 9) (j : Fin 10) (k : Fin 10)
    (t : ℕ) (ht : t ≤ axisDeg a) (hne : axisCoord a i j k ≠ t)
    (hle : t * axisStep a ≤ laneIdx i j k) :
    let q := laneIdx i j k - t * axisStep a
    ¬ (match a with | ⟨0, _⟩ => q / 100 | ⟨1, _⟩ => (q % 100) / 10 | ⟨2, _⟩ => q % 10) < 1 := by
  fin_cases a
  · change i.1 ≠ t at hne; change t * 100 ≤ (i.1 * 10 + j.1) * 10 + k.1 at hle
    change ¬ (((i.1 * 10 + j.1) * 10 + k.1) - t * 100) / 100 < 1
    omega
  · change j.1 ≠ t at hne; change t ≤ 9 at ht
    change t * 10 ≤ (i.1 * 10 + j.1) * 10 + k.1 at hle
    change ¬ ((((i.1 * 10 + j.1) * 10 + k.1) - t * 10) % 100) / 10 < 1
    by_cases hjt : t < j.1
    · have : ((i.1 * 10 + j.1) * 10 + k.1) - t * 10 = i.1 * 100 + ((j.1 - t) * 10 + k.1) := by omega
      rw [this, Nat.mul_add_mod_self_right]; omega
    · have hlt : j.1 < t := by omega
      have hi1 : 1 ≤ i.1 := by omega
      have : ((i.1 * 10 + j.1) * 10 + k.1) - t * 10 = (i.1 - 1) * 100 + ((j.1 + 10 - t) * 10 + k.1) := by omega
      rw [this, Nat.mul_add_mod_self_right]; omega
  · change k.1 ≠ t at hne; change t ≤ 9 at ht
    change t * 1 ≤ (i.1 * 10 + j.1) * 10 + k.1 at hle
    change ¬ (((i.1 * 10 + j.1) * 10 + k.1) - t * 1) % 10 < 1
    by_cases hkt : t < k.1
    · have : ((i.1 * 10 + j.1) * 10 + k.1) - t * 1 = (i.1 * 10 + j.1) * 10 + (k.1 - t) := by omega
      rw [this, Nat.mul_comm _ 10, Nat.mul_add_mod]; omega
    · have hlt : k.1 < t := by omega
      have hij1 : 1 ≤ i.1 * 10 + j.1 := by omega
      have : ((i.1 * 10 + j.1) * 10 + k.1) - t * 1 = (i.1 * 10 + j.1 - 1) * 10 + (k.1 + 10 - t) := by omega
      rw [this, Nat.mul_comm _ 10, Nat.mul_add_mod]; omega

private lemma accL_sound (a : Fin 3) (c : Tensor3 8 9 9) (x : ℕ) (hrep : Rep x c)
    (r : ℕ) (hr : r ≤ axisDeg a) :
    (∀ p, totalLanes ≤ p → getLane (accL a x r) p = 0) ∧
    (∀ (i : Fin 9) (j : Fin 10) (k : Fin 10),
      getLane (accL a x r) (laneIdx i j k) =
        if axisCoord a i j k ≤ r then
          getLane (dcIter a x (axisCoord a i j k)) (laneIdx0 a i j k) <<<
            (axisDeg a - axisCoord a i j k)
        else 0) := by
  have hterm : ∀ (t : ℕ) (ht : t ≤ axisDeg a),
      let sh := axisDeg a - t
      let tm := (dcIter a x t &&& axisMask a 1) <<< (sh + t * (axisStep a * W))
      (∀ p, totalLanes ≤ p → getLane tm p = 0) ∧
      (∀ (i : Fin 9) (j : Fin 10) (k : Fin 10),
        getLane tm (laneIdx i j k) =
          if axisCoord a i j k = t then getLane (dcIter a x t) (laneIdx0 a i j k) <<< sh else 0) := by
    intro t ht
    set sh := axisDeg a - t
    have hsh : sh < W := by fin_cases a <;> (unfold W; simp [sh, axisDeg]; omega)
    have hfit : ∀ p, getLane (dcIter a x t &&& axisMask a 1) p < 2 ^ (W - sh) := by
      intro p
      by_cases hp : totalLanes ≤ p
      · rw [getLane_and, getLane_axisMask_hi a 1 (by fin_cases a <;> decide) p hp, Nat.and_zero]
        positivity
      · set i : Fin 9 := ⟨p / 100, by unfold totalLanes at hp; omega⟩
        set j : Fin 10 := ⟨(p % 100) / 10, by omega⟩
        set k : Fin 10 := ⟨p % 10, by omega⟩
        rw [show p = laneIdx i j k by unfold laneIdx; dsimp [i, j, k]; omega]
        have hmp := getLane_axisMask a 1 (by fin_cases a <;> decide) i j k
        by_cases hc : axisCoord a i j k < 1
        · have hon : getLane (axisMask a 1) (laneIdx i j k) = laneMask := by simpa [hc] using hmp
          rw [getLane_and_mask (Or.inl hon)]; simp only [hon, ↓reduceIte]
          exact lt_of_lt_of_le ((dcIter_lane a c x hrep t ht).2 i j k (by omega)).2
            (Nat.pow_le_pow_right (by decide) (by fin_cases a <;> (unfold bBits W at *; simp [sh, axisDeg] at *; omega)))
        · have hoff : getLane (axisMask a 1) (laneIdx i j k) = 0 := by simpa [hc] using hmp
          rw [getLane_and_mask (Or.inr hoff)]; simp [hoff, laneMask_ne_zero]
    have hshift : ∀ p, getLane ((dcIter a x t &&& axisMask a 1) <<< (sh + t * (axisStep a * W))) p =
        if t * axisStep a ≤ p then getLane (dcIter a x t &&& axisMask a 1) (p - t * axisStep a) <<< sh else 0 := by
      intro p; rw [show sh + t * (axisStep a * W) = sh + (t * axisStep a) * W by ring]
      exact getLane_shl_add_mul hsh hfit
    refine ⟨?_, ?_⟩
    · intro p hp; rw [hshift p]; split_ifs with hle
      · by_cases hsub : totalLanes ≤ p - t * axisStep a
        · rw [getLane_and, getLane_axisMask_hi a 1 (by fin_cases a <;> decide) _ hsub]; simp
        · set q := p - t * axisStep a
          have hq_lt : q < 900 := Nat.lt_of_not_ge hsub
          set i : Fin 9 := ⟨q / 100, by omega⟩
          set j : Fin 10 := ⟨(q % 100) / 10, by omega⟩
          set k : Fin 10 := ⟨q % 10, by omega⟩
          have hqeq : q = laneIdx i j k := by unfold laneIdx; dsimp [i, j, k]; omega
          have hmp := getLane_axisMask a 1 (by fin_cases a <;> decide) i j k
          have hnot : ¬ axisCoord a i j k < 1 := by
            have hq_def : q = p - t * axisStep a := rfl
            fin_cases a
            · change t ≤ 8 at ht; change 900 ≤ p at hp; change q = p - t * 100 at hq_def
              change ¬ q / 100 < 1; omega
            · change t ≤ 9 at ht; change 900 ≤ p at hp; change q = p - t * 10 at hq_def
              change ¬ (q % 100) / 10 < 1
              have hq_ge : 810 ≤ q := by omega
              omega
            · change t ≤ 9 at ht; change 900 ≤ p at hp; change q = p - t * 1 at hq_def
              change ¬ q % 10 < 1
              have hq_ge : 891 ≤ q := by omega
              omega
          have hoff : getLane (axisMask a 1) (laneIdx i j k) = 0 := by simpa [hnot] using hmp
          rw [hqeq, getLane_and_mask (Or.inr hoff), hoff]; simp [laneMask_ne_zero]
      · rfl
    · intro i j k; rw [hshift (laneIdx i j k)]
      by_cases heq : axisCoord a i j k = t
      · simp only [heq, ↓reduceIte]
        have hle : t * axisStep a ≤ laneIdx i j k := by
          fin_cases a
          · change i.1 = t at heq; change t * 100 ≤ (i.1 * 10 + j.1) * 10 + k.1; omega
          · change j.1 = t at heq; change t * 10 ≤ (i.1 * 10 + j.1) * 10 + k.1; omega
          · change k.1 = t at heq; change t * 1 ≤ (i.1 * 10 + j.1) * 10 + k.1; omega
        simp only [hle, ↓reduceIte]
        have hidx0 : laneIdx i j k - t * axisStep a = laneIdx0 a i j k := by
          fin_cases a
          · change i.1 = t at heq; change ((i.1 * 10 + j.1) * 10 + k.1) - t * 100 = ((0 * 10 + j.1) * 10 + k.1); omega
          · change j.1 = t at heq; change ((i.1 * 10 + j.1) * 10 + k.1) - t * 10 = ((i.1 * 10 + 0) * 10 + k.1); omega
          · change k.1 = t at heq; change ((i.1 * 10 + j.1) * 10 + k.1) - t * 1 = ((i.1 * 10 + j.1) * 10 + 0); omega
        rw [hidx0]
        have hon : getLane (axisMask a 1) (laneIdx0 a i j k) = laneMask := by
          fin_cases a
          · simpa [laneIdx0, axisCoord] using getLane_axisMask ⟨0, by decide⟩ 1 (by decide) ⟨0, by decide⟩ j k
          · simpa [laneIdx0, axisCoord] using getLane_axisMask ⟨1, by decide⟩ 1 (by decide) i ⟨0, by decide⟩ k
          · simpa [laneIdx0, axisCoord] using getLane_axisMask ⟨2, by decide⟩ 1 (by decide) i j ⟨0, by decide⟩
        rw [getLane_and_mask (Or.inl hon)]; simp [hon]
      · simp only [heq, ↓reduceIte]; split_ifs with hle
        · set q := laneIdx i j k - t * axisStep a
          have hq_lt : q < 900 := by
            have : laneIdx i j k < 900 := by change (i.1 * 10 + j.1) * 10 + k.1 < 900; omega
            exact lt_of_le_of_lt (Nat.sub_le _ _) this
          set i' : Fin 9 := ⟨q / 100, by omega⟩
          set j' : Fin 10 := ⟨(q % 100) / 10, by omega⟩
          set k' : Fin 10 := ⟨q % 10, by omega⟩
          have hqeq : q = laneIdx i' j' k' := by change q = (i'.1 * 10 + j'.1) * 10 + k'.1; dsimp [i', j', k']; omega
          have hnot : ¬ axisCoord a i' j' k' < 1 := by
            have h := sub_coord_ne_zero a i j k t ht heq hle
            fin_cases a <;> exact h
          have hoff : getLane (axisMask a 1) (laneIdx i' j' k') = 0 := by
            simpa [hnot] using getLane_axisMask a 1 (by fin_cases a <;> decide) i' j' k'
          rw [hqeq, getLane_and_mask (Or.inr hoff), hoff]; simp [laneMask_ne_zero]
        · rfl
  induction r with
  | zero =>
    have h0 := hterm 0 (Nat.zero_le _)
    refine ⟨?_, ?_⟩
    · intro p hp; simpa [accL] using h0.1 p hp
    · intro i j k
      have hi := h0.2 i j k
      by_cases hc : axisCoord a i j k = 0
      · simpa [accL, hc] using hi
      · simpa [accL, hc] using hi
  | succ r ih =>
    rcases ih (by omega) with ⟨hhi, hval⟩
    have ht := hterm (r + 1) hr
    refine ⟨?_, ?_⟩
    · intro p hp
      change getLane (accL a x r ||| _) p = 0
      rw [getLane_or, hhi p hp, ht.1 p hp]; rfl
    · intro i j k
      change getLane (accL a x r ||| _) (laneIdx i j k) = _
      rw [getLane_or, hval i j k, ht.2 i j k]
      by_cases hle : axisCoord a i j k ≤ r
      · have hne : axisCoord a i j k ≠ r + 1 := by omega
        have hle2 : axisCoord a i j k ≤ r + 1 := by omega
        simp only [hle, hle2, hne, ↓reduceIte, Nat.or_zero]
      · by_cases heq : axisCoord a i j k = r + 1
        · rw [heq]
          simp only [show ¬ r + 1 ≤ r by omega, le_refl, ↓reduceIte, Nat.zero_or]
        · have hne2 : ¬ axisCoord a i j k ≤ r + 1 := by omega
          simp only [hle, heq, hne2, ↓reduceIte, Nat.or_zero]

private lemma accR_sound (a : Fin 3) (c : Tensor3 8 9 9) (x : ℕ) (hrep : Rep x c)
    (r : ℕ) (hr : r ≤ axisDeg a) :
    (∀ p, totalLanes ≤ p → getLane (accR a x r) p = 0) ∧
    (∀ (i : Fin 9) (j : Fin 10) (k : Fin 10),
      getLane (accR a x r) (laneIdx i j k) =
        if axisDeg a - r ≤ axisCoord a i j k then
          getLane (dcIter a x (axisDeg a - axisCoord a i j k)) (laneIdx i j k) <<<
            (axisCoord a i j k)
        else 0) := by
  have hterm : ∀ (t : ℕ) (ht : t ≤ axisDeg a),
      let sh := axisDeg a - t
      let tm := (dcIter a x t &&& (axisMask a 1 <<< (sh * (axisStep a * W)))) <<< sh
      (∀ p, totalLanes ≤ p → getLane tm p = 0) ∧
      (∀ (i : Fin 9) (j : Fin 10) (k : Fin 10),
        getLane tm (laneIdx i j k) =
          if axisCoord a i j k = sh then getLane (dcIter a x t) (laneIdx i j k) <<< sh else 0) := by
    intro t ht
    set sh := axisDeg a - t
    have hsh : sh < W := by fin_cases a <;> (unfold W; simp [sh, axisDeg]; omega)
    have hmp : ∀ (i : Fin 9) (j : Fin 10) (k : Fin 10),
        getLane (axisMask a 1 <<< (sh * (axisStep a * W))) (laneIdx i j k) =
          if axisCoord a i j k = sh then laneMask else 0 := by
      intro i j k
      rw [show sh * (axisStep a * W) = (sh * axisStep a) * W by ring, getLane_shl_mul]
      by_cases heq : axisCoord a i j k = sh
      · have hle : sh * axisStep a ≤ laneIdx i j k := by
          fin_cases a
          · change i.1 = sh at heq; change sh * 100 ≤ (i.1 * 10 + j.1) * 10 + k.1; omega
          · change j.1 = sh at heq; change sh * 10 ≤ (i.1 * 10 + j.1) * 10 + k.1; omega
          · change k.1 = sh at heq; change sh * 1 ≤ (i.1 * 10 + j.1) * 10 + k.1; omega
        simp only [hle, heq, ↓reduceIte]
        have hidx0 : laneIdx i j k - sh * axisStep a = laneIdx0 a i j k := by
          fin_cases a
          · change i.1 = sh at heq; change ((i.1 * 10 + j.1) * 10 + k.1) - sh * 100 = ((0 * 10 + j.1) * 10 + k.1); omega
          · change j.1 = sh at heq; change ((i.1 * 10 + j.1) * 10 + k.1) - sh * 10 = ((i.1 * 10 + 0) * 10 + k.1); omega
          · change k.1 = sh at heq; change ((i.1 * 10 + j.1) * 10 + k.1) - sh * 1 = ((i.1 * 10 + j.1) * 10 + 0); omega
        rw [hidx0]
        fin_cases a
        · simpa [laneIdx0, axisCoord] using getLane_axisMask ⟨0, by decide⟩ 1 (by decide) ⟨0, by decide⟩ j k
        · simpa [laneIdx0, axisCoord] using getLane_axisMask ⟨1, by decide⟩ 1 (by decide) i ⟨0, by decide⟩ k
        · simpa [laneIdx0, axisCoord] using getLane_axisMask ⟨2, by decide⟩ 1 (by decide) i j ⟨0, by decide⟩
      · simp only [heq, ↓reduceIte]; split_ifs with hle
        · set q := laneIdx i j k - sh * axisStep a
          have hq_lt : q < 900 := by
            have : laneIdx i j k < 900 := by change (i.1 * 10 + j.1) * 10 + k.1 < 900; omega
            exact lt_of_le_of_lt (Nat.sub_le _ _) this
          set i' : Fin 9 := ⟨q / 100, by omega⟩
          set j' : Fin 10 := ⟨(q % 100) / 10, by omega⟩
          set k' : Fin 10 := ⟨q % 10, by omega⟩
          have hqeq : q = laneIdx i' j' k' := by change q = (i'.1 * 10 + j'.1) * 10 + k'.1; dsimp [i', j', k']; omega
          have hnot : ¬ axisCoord a i' j' k' < 1 := by
            have h := sub_coord_ne_zero a i j k sh (Nat.sub_le _ _) heq hle
            fin_cases a <;> exact h
          rw [hqeq]; simpa [hnot] using getLane_axisMask a 1 (by fin_cases a <;> decide) i' j' k'
        · rfl
    have hhi_go : ∀ p, totalLanes ≤ p →
        getLane (dcIter a x t &&& (axisMask a 1 <<< (sh * (axisStep a * W)))) p = 0 := by
      intro p hp; rw [getLane_and, (dcIter_lane a c x hrep t ht).1 p hp, Nat.zero_and]
    have hfit : ∀ p,
        getLane (dcIter a x t &&& (axisMask a 1 <<< (sh * (axisStep a * W)))) p < 2 ^ (W - sh) := by
      intro p
      by_cases hp : totalLanes ≤ p
      · rw [hhi_go p hp]; positivity
      · set i : Fin 9 := ⟨p / 100, by unfold totalLanes at hp; omega⟩
        set j : Fin 10 := ⟨(p % 100) / 10, by omega⟩
        set k : Fin 10 := ⟨p % 10, by omega⟩
        rw [show p = laneIdx i j k by unfold laneIdx; dsimp [i, j, k]; omega]
        by_cases hc : axisCoord a i j k = sh
        · have hon : getLane (axisMask a 1 <<< (sh * (axisStep a * W))) (laneIdx i j k) = laneMask := by
            simpa [hc] using hmp i j k
          rw [getLane_and_mask (Or.inl hon)]; simp only [hon, ↓reduceIte]
          exact lt_of_lt_of_le ((dcIter_lane a c x hrep t ht).2 i j k (by omega)).2
            (Nat.pow_le_pow_right (by decide) (by fin_cases a <;> (unfold bBits W at *; simp [sh, axisDeg] at *; omega)))
        · have hoff : getLane (axisMask a 1 <<< (sh * (axisStep a * W))) (laneIdx i j k) = 0 := by
            simpa [hc] using hmp i j k
          rw [getLane_and_mask (Or.inr hoff)]; simp [hoff, laneMask_ne_zero]
    refine ⟨?_, ?_⟩
    · intro p hp; rw [getLane_shl_small hsh hfit, hhi_go p hp, Nat.zero_shiftLeft]
    · intro i j k; rw [getLane_shl_small hsh hfit]
      by_cases hc : axisCoord a i j k = sh
      · have hon : getLane (axisMask a 1 <<< (sh * (axisStep a * W))) (laneIdx i j k) = laneMask := by
          simpa [hc] using hmp i j k
        rw [getLane_and_mask (Or.inl hon)]; simp [hon, hc]
      · have hoff : getLane (axisMask a 1 <<< (sh * (axisStep a * W))) (laneIdx i j k) = 0 := by
          simpa [hc] using hmp i j k
        rw [getLane_and_mask (Or.inr hoff)]; simp [hoff, hc, laneMask_ne_zero]
  induction r with
  | zero =>
    have h0 := hterm 0 (Nat.zero_le _)
    refine ⟨?_, ?_⟩
    · intro p hp; simpa [accR] using h0.1 p hp
    · intro i j k
      have hi := h0.2 i j k
      have hbd : axisCoord a i j k ≤ axisDeg a := by fin_cases a <;> simp [axisCoord, axisDeg] <;> omega
      by_cases heq : axisCoord a i j k = axisDeg a
      · simpa [accR, heq] using hi
      · simpa [accR, heq, show ¬ axisDeg a ≤ axisCoord a i j k by omega] using hi
  | succ r ih =>
    rcases ih (by omega) with ⟨hhi, hval⟩
    have ht := hterm (r + 1) hr
    refine ⟨?_, ?_⟩
    · intro p hp
      change getLane (accR a x r ||| _) p = 0
      rw [getLane_or, hhi p hp, ht.1 p hp]; rfl
    · intro i j k
      change getLane (accR a x r ||| _) (laneIdx i j k) = _
      rw [getLane_or, hval i j k, ht.2 i j k]
      by_cases hge : axisDeg a - r ≤ axisCoord a i j k
      · have hne : axisCoord a i j k ≠ axisDeg a - (r + 1) := by omega
        have hge2 : axisDeg a - (r + 1) ≤ axisCoord a i j k := by omega
        simp only [hge, hge2, hne, ↓reduceIte, Nat.or_zero]
      · by_cases heq : axisCoord a i j k = axisDeg a - (r + 1)
        · rw [heq]
          simp only [show ¬ axisDeg a - r ≤ axisDeg a - (r + 1) by omega,
            show axisDeg a - (axisDeg a - (r + 1)) = r + 1 by omega,
            le_refl, ↓reduceIte, Nat.zero_or]
        · have hne2 : ¬ axisDeg a - (r + 1) ≤ axisCoord a i j k := by omega
          simp only [hge, heq, hne2, ↓reduceIte, Nat.or_zero]

private lemma splitSpec_sound (a : Fin 3) (x : ℕ) (c : Tensor3 8 9 9)
    (hrep : Rep x c) {lx rx : ℕ}
    (hres : splitSpec a x = some (lx, rx)) :
    Rep lx (subdivAxis a false c) ∧ Rep rx (subdivAxis a true c) := by
  unfold splitSpec at hres; simp only [] at hres
  split_ifs at hres with hchk
  simp only [Option.some.injEq, Prod.mk.injEq] at hres
  rw [Bool.and_eq_true] at hchk
  set n := axisDeg a
  have hn : n = 8 ∨ n = 9 := by fin_cases a <;> simp [n, axisDeg]
  have hL := accL_sound a c x hrep n (le_refl n)
  have hR := accR_sound a c x hrep n (le_refl n)
  have hl_val : ∀ (i : Fin 9) (j : Fin 10) (k : Fin 10),
      (getLane (accL a x n) (laneIdx i j k) : ℤ) =
        subdivAxis a false c i j k + (2 ^ n : ℤ) * BInt ∧
      getLane (accL a x n) (laneIdx i j k) < topBit := by
    intro i j k
    have hc_le : axisCoord a i j k ≤ n := by fin_cases a <;> simp [n, axisCoord, axisDeg] <;> omega
    have hacc := hL.2 i j k; simp only [hc_le, ↓reduceIte] at hacc
    rw [hacc, Nat.shiftLeft_eq]
    set t := axisCoord a i j k
    have hdv : (getLane (dcIter a x t) (laneIdx0 a i j k) : ℤ) =
          dcElem (fiber a c i j k) t 0 + (2 ^ t : ℤ) * BInt ∧
        getLane (dcIter a x t) (laneIdx0 a i j k) < 2 ^ (bBits + 1 + t) := by
      fin_cases a
      · exact (dcIter_lane ⟨0, by decide⟩ c x hrep i.1 (by change i.1 ≤ 8; omega)).2
          ⟨0, by decide⟩ j k (by change 0 ≤ 8 - i.1; omega)
      · exact (dcIter_lane ⟨1, by decide⟩ c x hrep j.1 (by change j.1 ≤ 9; omega)).2
          i ⟨0, by decide⟩ k (by change 0 ≤ 9 - j.1; omega)
      · exact (dcIter_lane ⟨2, by decide⟩ c x hrep k.1 (by change k.1 ≤ 9; omega)).2
          i j ⟨0, by decide⟩ (by change 0 ≤ 9 - k.1; omega)
    change ((getLane (dcIter a x t) (laneIdx0 a i j k) * 2 ^ (n - t) : ℕ) : ℤ) = _ ∧
      getLane (dcIter a x t) (laneIdx0 a i j k) * 2 ^ (n - t) < topBit
    constructor
    · push_cast; rw [hdv.1]
      have hpow_b : (2 : ℤ) ^ t * BInt * (2 : ℤ) ^ (n - t) = (2 : ℤ) ^ n * BInt := by
        calc (2 : ℤ) ^ t * BInt * (2 : ℤ) ^ (n - t)
            = ((2 : ℤ) ^ t * (2 : ℤ) ^ (n - t)) * BInt := by ring
          _ = (2 : ℤ) ^ n * BInt := by rw [← pow_add, Nat.add_sub_cancel' hc_le]
      have hdc : dcElem (fiber a c i j k) t 0 * (2 : ℤ) ^ (n - t) = subdivAxis a false c i j k := by
        fin_cases a
        · simpa [fiber, t, n, axisCoord, axisDeg, subdivAxis] using!
            dcElem_left_eq (fun q : Fin 9 => c q j k) i
        · simpa [fiber, t, n, axisCoord, axisDeg, subdivAxis] using!
            dcElem_left_eq (fun q : Fin 10 => c i q k) j
        · simpa [fiber, t, n, axisCoord, axisDeg, subdivAxis] using!
            dcElem_left_eq (fun q : Fin 10 => c i j q) k


      linarith only [hpow_b,hdc]
    · refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hdv.2 (by positivity)) ?_
      rw [← Nat.pow_add]; unfold topBit bBits W
      have hn9 : n ≤ 9 := by fin_cases a <;> decide
      exact Nat.pow_le_pow_right (by decide) (by omega)
  have hr_val : ∀ (i : Fin 9) (j : Fin 10) (k : Fin 10),
      (getLane (accR a x n) (laneIdx i j k) : ℤ) =
        subdivAxis a true c i j k + (2 ^ n : ℤ) * BInt ∧
      getLane (accR a x n) (laneIdx i j k) < topBit := by
    intro i j k
    have hacc := hR.2 i j k; simp only [n, Nat.sub_self, Nat.zero_le, ↓reduceIte] at hacc
    rw [hacc, Nat.shiftLeft_eq]
    set t := n - axisCoord a i j k
    have hc_le : axisCoord a i j k ≤ n := by fin_cases a <;> simp [n, axisCoord, axisDeg] <;> omega
    have ht_le : t ≤ n := Nat.sub_le _ _
    have hdv := (dcIter_lane a c x hrep t ht_le).2 i j k (by omega)
    have hsub_t : n - t = axisCoord a i j k := by omega
    rw [← hsub_t]
    constructor
    · push_cast; rw [hdv.1]
      have hpow_b : (2 : ℤ) ^ t * BInt * (2 : ℤ) ^ (n - t) = (2 : ℤ) ^ n * BInt := by
        calc (2 : ℤ) ^ t * BInt * (2 : ℤ) ^ (n - t)
            = ((2 : ℤ) ^ t * (2 : ℤ) ^ (n - t)) * BInt := by ring
          _ = (2 : ℤ) ^ n * BInt := by rw [← pow_add, Nat.add_sub_cancel' ht_le]
      have hdc : dcElem (fiber a c i j k) t (axisCoord a i j k) * (2 : ℤ) ^ (n - t) =
          subdivAxis a true c i j k := by
        fin_cases a
        · change t ≤ 8 at ht_le
          change 8 - t = i.1 at hsub_t
          have heq := dcElem_right_eq (fun q : Fin 9 => c q j k) ⟨t, by omega⟩
          have hi_eq : (⟨8 - t, by omega⟩ : Fin 9) = i := Fin.ext (by omega)
          simp only [axisCoord]
          rw [← hsub_t]
          simpa [fiber, n, axisCoord, axisDeg, subdivAxis, hi_eq] using! heq
        · change t ≤ 9 at ht_le
          change 9 - t = j.1 at hsub_t
          have heq := dcElem_right_eq (fun q : Fin 10 => c i q k) ⟨t, by omega⟩
          have hj_eq : (⟨9 - t, by omega⟩ : Fin 10) = j := Fin.ext (by omega)
          simp only [axisCoord]
          rw [← hsub_t]
          simpa [fiber, n, axisCoord, axisDeg, subdivAxis, hj_eq] using! heq
        · change t ≤ 9 at ht_le
          change 9 - t = k.1 at hsub_t
          have heq := dcElem_right_eq (fun q : Fin 10 => c i j q) ⟨t, by omega⟩
          have hk_eq : (⟨9 - t, by omega⟩ : Fin 10) = k := Fin.ext (by omega)
          simp only [axisCoord]
          rw [← hsub_t]
          simpa [fiber, n, axisCoord, axisDeg, subdivAxis, hk_eq] using! heq
      linarith only [hpow_b,hdc]
    · refine lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hdv.2 (by positivity)) ?_
      rw [← Nat.pow_add]; unfold topBit bBits W
      have hn9 : n ≤ 9 := by fin_cases a <;> decide
      exact Nat.pow_le_pow_right (by decide) (by omega)
  have hlt_all_l : ∀ p, getLane (accL a x n) p < topBit := by
    intro p; by_cases hp : totalLanes ≤ p
    · rw [hL.1 p hp]; exact topBit_pos
    · set i : Fin 9 := ⟨p / 100, by unfold totalLanes at hp; omega⟩
      set j : Fin 10 := ⟨(p % 100) / 10, by omega⟩
      set k : Fin 10 := ⟨p % 10, by omega⟩
      rw [show p = laneIdx i j k by unfold laneIdx; dsimp [i, j, k]; omega]
      exact (hl_val i j k).2
  have hlt_all_r : ∀ p, getLane (accR a x n) p < topBit := by
    intro p; by_cases hp : totalLanes ≤ p
    · rw [hR.1 p hp]; exact topBit_pos
    · set i : Fin 9 := ⟨p / 100, by unfold totalLanes at hp; omega⟩
      set j : Fin 10 := ⟨(p % 100) / 10, by omega⟩
      set k : Fin 10 := ⟨p % 10, by omega⟩
      rw [show p = laneIdx i j k by unfold laneIdx; dsimp [i, j, k]; omega]
      exact (hr_val i j k).2
  have hbl := biasSub_sound hn hlt_all_l hL.1 hchk.1
  have hbr := biasSub_sound hn hlt_all_r hR.1 hchk.2
  rw [← hres.1, ← hres.2]
  constructor
  · refine ⟨hbl.1, fun i j k => ?_⟩
    have hidx : laneIdx i j k < totalLanes := by unfold laneIdx totalLanes; omega
    have ⟨hge, heq, hlt⟩ := hbl.2 (laneIdx i j k) hidx
    refine ⟨?_, hlt⟩
    rw [heq]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hsub_cast : ((getLane (accL a x n) (laneIdx i j k) - (2 ^ n - 1) * B : ℕ) : ℤ) =
        (getLane (accL a x n) (laneIdx i j k) : ℤ) - ((2 ^ n : ℤ) - 1) * BInt := by
      rw [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_sub h1]; simp [BInt]
    rw [hsub_cast, (hl_val i j k).1]; ring
  · refine ⟨hbr.1, fun i j k => ?_⟩
    have hidx : laneIdx i j k < totalLanes := by unfold laneIdx totalLanes; omega
    have ⟨hge, heq, hlt⟩ := hbr.2 (laneIdx i j k) hidx
    refine ⟨?_, hlt⟩
    rw [heq]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hsub_cast : ((getLane (accR a x n) (laneIdx i j k) - (2 ^ n - 1) * B : ℕ) : ℤ) =
        (getLane (accR a x n) (laneIdx i j k) : ℤ) - ((2 ^ n : ℤ) - 1) * BInt := by
      rw [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_sub h1]; simp [BInt]
    rw [hsub_cast, (hr_val i j k).1]; ring

private lemma m0_1_eq : m0_1 = axisMask ⟨0, by decide⟩ 1 := by unfold m0_1 axisMask; rfl
private lemma m0_2_eq : m0_2 = axisMask ⟨0, by decide⟩ 2 := by unfold m0_2 axisMask; rfl
private lemma m0_3_eq : m0_3 = axisMask ⟨0, by decide⟩ 3 := by unfold m0_3 axisMask; rfl
private lemma m0_4_eq : m0_4 = axisMask ⟨0, by decide⟩ 4 := by unfold m0_4 axisMask; rfl
private lemma m0_5_eq : m0_5 = axisMask ⟨0, by decide⟩ 5 := by unfold m0_5 axisMask; rfl
private lemma m0_6_eq : m0_6 = axisMask ⟨0, by decide⟩ 6 := by unfold m0_6 axisMask; rfl
private lemma m0_7_eq : m0_7 = axisMask ⟨0, by decide⟩ 7 := by unfold m0_7 axisMask; rfl
private lemma m0_8_eq : m0_8 = axisMask ⟨0, by decide⟩ 8 := by unfold m0_8 axisMask; rfl
private lemma m1_1_eq : m1_1 = axisMask ⟨1, by decide⟩ 1 := by unfold m1_1 axisMask; rfl
private lemma m1_2_eq : m1_2 = axisMask ⟨1, by decide⟩ 2 := by unfold m1_2 axisMask; rfl
private lemma m1_3_eq : m1_3 = axisMask ⟨1, by decide⟩ 3 := by unfold m1_3 axisMask; rfl
private lemma m1_4_eq : m1_4 = axisMask ⟨1, by decide⟩ 4 := by unfold m1_4 axisMask; rfl
private lemma m1_5_eq : m1_5 = axisMask ⟨1, by decide⟩ 5 := by unfold m1_5 axisMask; rfl
private lemma m1_6_eq : m1_6 = axisMask ⟨1, by decide⟩ 6 := by unfold m1_6 axisMask; rfl
private lemma m1_7_eq : m1_7 = axisMask ⟨1, by decide⟩ 7 := by unfold m1_7 axisMask; rfl
private lemma m1_8_eq : m1_8 = axisMask ⟨1, by decide⟩ 8 := by unfold m1_8 axisMask; rfl
private lemma m1_9_eq : m1_9 = axisMask ⟨1, by decide⟩ 9 := by unfold m1_9 axisMask; rfl
private lemma m2_1_eq : m2_1 = axisMask ⟨2, by decide⟩ 1 := by unfold m2_1 axisMask; rfl
private lemma m2_2_eq : m2_2 = axisMask ⟨2, by decide⟩ 2 := by unfold m2_2 axisMask; rfl
private lemma m2_3_eq : m2_3 = axisMask ⟨2, by decide⟩ 3 := by unfold m2_3 axisMask; rfl
private lemma m2_4_eq : m2_4 = axisMask ⟨2, by decide⟩ 4 := by unfold m2_4 axisMask; rfl
private lemma m2_5_eq : m2_5 = axisMask ⟨2, by decide⟩ 5 := by unfold m2_5 axisMask; rfl
private lemma m2_6_eq : m2_6 = axisMask ⟨2, by decide⟩ 6 := by unfold m2_6 axisMask; rfl
private lemma m2_7_eq : m2_7 = axisMask ⟨2, by decide⟩ 7 := by unfold m2_7 axisMask; rfl
private lemma m2_8_eq : m2_8 = axisMask ⟨2, by decide⟩ 8 := by unfold m2_8 axisMask; rfl
private lemma m2_9_eq : m2_9 = axisMask ⟨2, by decide⟩ 9 := by unfold m2_9 axisMask; rfl

private lemma s0_eq : axisStep ⟨0, by decide⟩ * W = s0 := rfl
private lemma s1_eq : axisStep ⟨1, by decide⟩ * W = s1 := rfl
private lemma s2_eq : axisStep ⟨2, by decide⟩ * W = s2 := by unfold axisStep s2; simp
private lemma bf8_eq : ((2 ^ axisDeg ⟨0, by decide⟩ - 1) * B) * oneMask = biasFix8 := by
  exact congrArg (fun k => ((2 ^ k - 1) * B) * oneMask) rfl
private lemma bf9_eq : ((2 ^ axisDeg ⟨1, by decide⟩ - 1) * B) * oneMask = biasFix9 := by
  exact congrArg (fun k => ((2 ^ k - 1) * B) * oneMask) rfl
private lemma bf9_eq2 : ((2 ^ axisDeg ⟨2, by decide⟩ - 1) * B) * oneMask = biasFix9 := by
  exact congrArg (fun k => ((2 ^ k - 1) * B) * oneMask) rfl

private lemma dcStep_bridge (a : Fin 3) (d m step mk : ℕ)
    (hstep : axisStep a * W = step) (hmk : mk = axisMask a m) :
    (d &&& mk) + ((d >>> step) &&& mk) = dcSpecStep a d m := by
  subst hstep; subst hmk; rfl

private lemma splitSpec_eq_if (a : Fin 3) (x : ℕ) (n lr rr bf : ℕ)
    (hn : axisDeg a = n)
    (hl : lr = accL a x n) (hr : rr = accR a x n)
    (hb : bf = ((2 ^ n - 1) * B) * oneMask) :
    (let lt := (lr ||| topBitMask) - bf
     let rt := (rr ||| topBitMask) - bf
     if ((lt &&& topAndOverflow) == topBitMask) && ((rt &&& topAndOverflow) == topBitMask) then
       some (lt ^^^ topBitMask, rt ^^^ topBitMask)
     else none) = splitSpec a x := by
  subst n; subst lr; subst rr; subst bf; unfold splitSpec; rfl

private lemma split0Fast_eq (x : ℕ) : split0Fast x = splitSpec ⟨0, by decide⟩ x := by
  unfold split0Fast
  set d0 := x
  set l0 := (d0 &&& m0_1) <<< 8
  set r0 := (d0 &&& lm0_8) <<< 8
  set d1 := (d0 &&& m0_8) + ((d0 >>> s0) &&& m0_8)
  set l1 := l0 ||| ((d1 &&& m0_1) <<< (7 + 1 * s0))
  set r1 := r0 ||| ((d1 &&& lm0_7) <<< 7)
  set d2 := (d1 &&& m0_7) + ((d1 >>> s0) &&& m0_7)
  set l2 := l1 ||| ((d2 &&& m0_1) <<< (6 + 2 * s0))
  set r2 := r1 ||| ((d2 &&& lm0_6) <<< 6)
  set d3 := (d2 &&& m0_6) + ((d2 >>> s0) &&& m0_6)
  set l3 := l2 ||| ((d3 &&& m0_1) <<< (5 + 3 * s0))
  set r3 := r2 ||| ((d3 &&& lm0_5) <<< 5)
  set d4 := (d3 &&& m0_5) + ((d3 >>> s0) &&& m0_5)
  set l4 := l3 ||| ((d4 &&& m0_1) <<< (4 + 4 * s0))
  set r4 := r3 ||| ((d4 &&& lm0_4) <<< 4)
  set d5 := (d4 &&& m0_4) + ((d4 >>> s0) &&& m0_4)
  set l5 := l4 ||| ((d5 &&& m0_1) <<< (3 + 5 * s0))
  set r5 := r4 ||| ((d5 &&& lm0_3) <<< 3)
  set d6 := (d5 &&& m0_3) + ((d5 >>> s0) &&& m0_3)
  set l6 := l5 ||| ((d6 &&& m0_1) <<< (2 + 6 * s0))
  set r6 := r5 ||| ((d6 &&& lm0_2) <<< 2)
  set d7 := (d6 &&& m0_2) + ((d6 >>> s0) &&& m0_2)
  set l7 := l6 ||| ((d7 &&& m0_1) <<< (1 + 7 * s0))
  set r7 := r6 ||| ((d7 &&& lm0_1) <<< 1)
  set d8 := (d7 &&& m0_1) + ((d7 >>> s0) &&& m0_1)
  set l8 := l7 ||| ((d8 &&& m0_1) <<< (8 * s0))
  set r8 := r7 ||| (d8 &&& m0_1)
  have hd0 : d0 = dcIter ⟨0, by decide⟩ x 0 := rfl
  have hd1 : d1 = dcIter ⟨0, by decide⟩ x 1 := by
    rw [show dcIter ⟨0, by decide⟩ x 1 = dcSpecStep ⟨0, by decide⟩ (dcIter ⟨0, by decide⟩ x 0) 8 from rfl, ← hd0]
    exact dcStep_bridge ⟨0, by decide⟩ d0 8 s0 m0_8 s0_eq m0_8_eq
  have hd2 : d2 = dcIter ⟨0, by decide⟩ x 2 := by
    rw [show dcIter ⟨0, by decide⟩ x 2 = dcSpecStep ⟨0, by decide⟩ (dcIter ⟨0, by decide⟩ x 1) 7 from rfl, ← hd1]
    exact dcStep_bridge ⟨0, by decide⟩ d1 7 s0 m0_7 s0_eq m0_7_eq
  have hd3 : d3 = dcIter ⟨0, by decide⟩ x 3 := by
    rw [show dcIter ⟨0, by decide⟩ x 3 = dcSpecStep ⟨0, by decide⟩ (dcIter ⟨0, by decide⟩ x 2) 6 from rfl, ← hd2]
    exact dcStep_bridge ⟨0, by decide⟩ d2 6 s0 m0_6 s0_eq m0_6_eq
  have hd4 : d4 = dcIter ⟨0, by decide⟩ x 4 := by
    rw [show dcIter ⟨0, by decide⟩ x 4 = dcSpecStep ⟨0, by decide⟩ (dcIter ⟨0, by decide⟩ x 3) 5 from rfl, ← hd3]
    exact dcStep_bridge ⟨0, by decide⟩ d3 5 s0 m0_5 s0_eq m0_5_eq
  have hd5 : d5 = dcIter ⟨0, by decide⟩ x 5 := by
    rw [show dcIter ⟨0, by decide⟩ x 5 = dcSpecStep ⟨0, by decide⟩ (dcIter ⟨0, by decide⟩ x 4) 4 from rfl, ← hd4]
    exact dcStep_bridge ⟨0, by decide⟩ d4 4 s0 m0_4 s0_eq m0_4_eq
  have hd6 : d6 = dcIter ⟨0, by decide⟩ x 6 := by
    rw [show dcIter ⟨0, by decide⟩ x 6 = dcSpecStep ⟨0, by decide⟩ (dcIter ⟨0, by decide⟩ x 5) 3 from rfl, ← hd5]
    exact dcStep_bridge ⟨0, by decide⟩ d5 3 s0 m0_3 s0_eq m0_3_eq
  have hd7 : d7 = dcIter ⟨0, by decide⟩ x 7 := by
    rw [show dcIter ⟨0, by decide⟩ x 7 = dcSpecStep ⟨0, by decide⟩ (dcIter ⟨0, by decide⟩ x 6) 2 from rfl, ← hd6]
    exact dcStep_bridge ⟨0, by decide⟩ d6 2 s0 m0_2 s0_eq m0_2_eq
  have hd8 : d8 = dcIter ⟨0, by decide⟩ x 8 := by
    rw [show dcIter ⟨0, by decide⟩ x 8 = dcSpecStep ⟨0, by decide⟩ (dcIter ⟨0, by decide⟩ x 7) 1 from rfl, ← hd7]
    exact dcStep_bridge ⟨0, by decide⟩ d7 1 s0 m0_1 s0_eq m0_1_eq
  have hl0 : l0 = accL ⟨0, by decide⟩ x 0 := by simp [l0, accL, hd0, m0_1_eq]; rfl
  have hl1 : l1 = accL ⟨0, by decide⟩ x 1 := by simp [l1, accL, hl0, hd1, m0_1_eq, s0_eq]; rfl
  have hl2 : l2 = accL ⟨0, by decide⟩ x 2 := by simp [l2, accL, hl1, hd2, m0_1_eq, s0_eq]; rfl
  have hl3 : l3 = accL ⟨0, by decide⟩ x 3 := by simp [l3, accL, hl2, hd3, m0_1_eq, s0_eq]; rfl
  have hl4 : l4 = accL ⟨0, by decide⟩ x 4 := by simp [l4, accL, hl3, hd4, m0_1_eq, s0_eq]; rfl
  have hl5 : l5 = accL ⟨0, by decide⟩ x 5 := by simp [l5, accL, hl4, hd5, m0_1_eq, s0_eq]; rfl
  have hl6 : l6 = accL ⟨0, by decide⟩ x 6 := by simp [l6, accL, hl5, hd6, m0_1_eq, s0_eq]; rfl
  have hl7 : l7 = accL ⟨0, by decide⟩ x 7 := by simp [l7, accL, hl6, hd7, m0_1_eq, s0_eq]; rfl
  have hl8 : l8 = accL ⟨0, by decide⟩ x 8 := by simp [l8, accL, hl7, hd8, m0_1_eq, s0_eq]; rfl
  have hr0 : r0 = accR ⟨0, by decide⟩ x 0 := by simp [r0, accR, hd0, lm0_8, m0_1_eq, s0_eq]; rfl
  have hr1 : r1 = accR ⟨0, by decide⟩ x 1 := by simp [r1, accR, hr0, hd1, lm0_7, m0_1_eq, s0_eq]; rfl
  have hr2 : r2 = accR ⟨0, by decide⟩ x 2 := by simp [r2, accR, hr1, hd2, lm0_6, m0_1_eq, s0_eq]; rfl
  have hr3 : r3 = accR ⟨0, by decide⟩ x 3 := by simp [r3, accR, hr2, hd3, lm0_5, m0_1_eq, s0_eq]; rfl
  have hr4 : r4 = accR ⟨0, by decide⟩ x 4 := by simp [r4, accR, hr3, hd4, lm0_4, m0_1_eq, s0_eq]; rfl
  have hr5 : r5 = accR ⟨0, by decide⟩ x 5 := by simp [r5, accR, hr4, hd5, lm0_3, m0_1_eq, s0_eq]; rfl
  have hr6 : r6 = accR ⟨0, by decide⟩ x 6 := by simp [r6, accR, hr5, hd6, lm0_2, m0_1_eq, s0_eq]; rfl
  have hr7 : r7 = accR ⟨0, by decide⟩ x 7 := by simp [r7, accR, hr6, hd7, lm0_1, m0_1_eq, s0_eq]; rfl
  have hr8 : r8 = accR ⟨0, by decide⟩ x 8 := by simp [r8, accR, hr7, hd8, m0_1_eq, s0_eq]; rfl
  exact splitSpec_eq_if ⟨0, by decide⟩ x 8 l8 r8 biasFix8 rfl hl8 hr8 rfl

private lemma split1Fast_eq (x : ℕ) : split1Fast x = splitSpec ⟨1, by decide⟩ x := by
  unfold split1Fast
  set d0 := x
  set l0 := (d0 &&& m1_1) <<< 9
  set r0 := (d0 &&& lm1_9) <<< 9
  set d1 := (d0 &&& m1_9) + ((d0 >>> s1) &&& m1_9)
  set l1 := l0 ||| ((d1 &&& m1_1) <<< (8 + 1 * s1))
  set r1 := r0 ||| ((d1 &&& lm1_8) <<< 8)
  set d2 := (d1 &&& m1_8) + ((d1 >>> s1) &&& m1_8)
  set l2 := l1 ||| ((d2 &&& m1_1) <<< (7 + 2 * s1))
  set r2 := r1 ||| ((d2 &&& lm1_7) <<< 7)
  set d3 := (d2 &&& m1_7) + ((d2 >>> s1) &&& m1_7)
  set l3 := l2 ||| ((d3 &&& m1_1) <<< (6 + 3 * s1))
  set r3 := r2 ||| ((d3 &&& lm1_6) <<< 6)
  set d4 := (d3 &&& m1_6) + ((d3 >>> s1) &&& m1_6)
  set l4 := l3 ||| ((d4 &&& m1_1) <<< (5 + 4 * s1))
  set r4 := r3 ||| ((d4 &&& lm1_5) <<< 5)
  set d5 := (d4 &&& m1_5) + ((d4 >>> s1) &&& m1_5)
  set l5 := l4 ||| ((d5 &&& m1_1) <<< (4 + 5 * s1))
  set r5 := r4 ||| ((d5 &&& lm1_4) <<< 4)
  set d6 := (d5 &&& m1_4) + ((d5 >>> s1) &&& m1_4)
  set l6 := l5 ||| ((d6 &&& m1_1) <<< (3 + 6 * s1))
  set r6 := r5 ||| ((d6 &&& lm1_3) <<< 3)
  set d7 := (d6 &&& m1_3) + ((d6 >>> s1) &&& m1_3)
  set l7 := l6 ||| ((d7 &&& m1_1) <<< (2 + 7 * s1))
  set r7 := r6 ||| ((d7 &&& lm1_2) <<< 2)
  set d8 := (d7 &&& m1_2) + ((d7 >>> s1) &&& m1_2)
  set l8 := l7 ||| ((d8 &&& m1_1) <<< (1 + 8 * s1))
  set r8 := r7 ||| ((d8 &&& lm1_1) <<< 1)
  set d9 := (d8 &&& m1_1) + ((d8 >>> s1) &&& m1_1)
  set l9 := l8 ||| ((d9 &&& m1_1) <<< (9 * s1))
  set r9 := r8 ||| (d9 &&& m1_1)
  have hd0 : d0 = dcIter ⟨1, by decide⟩ x 0 := rfl
  have hd1 : d1 = dcIter ⟨1, by decide⟩ x 1 := by
    rw [show dcIter ⟨1, by decide⟩ x 1 = dcSpecStep ⟨1, by decide⟩ (dcIter ⟨1, by decide⟩ x 0) 9 from rfl, ← hd0]
    exact dcStep_bridge ⟨1, by decide⟩ d0 9 s1 m1_9 s1_eq m1_9_eq
  have hd2 : d2 = dcIter ⟨1, by decide⟩ x 2 := by
    rw [show dcIter ⟨1, by decide⟩ x 2 = dcSpecStep ⟨1, by decide⟩ (dcIter ⟨1, by decide⟩ x 1) 8 from rfl, ← hd1]
    exact dcStep_bridge ⟨1, by decide⟩ d1 8 s1 m1_8 s1_eq m1_8_eq
  have hd3 : d3 = dcIter ⟨1, by decide⟩ x 3 := by
    rw [show dcIter ⟨1, by decide⟩ x 3 = dcSpecStep ⟨1, by decide⟩ (dcIter ⟨1, by decide⟩ x 2) 7 from rfl, ← hd2]
    exact dcStep_bridge ⟨1, by decide⟩ d2 7 s1 m1_7 s1_eq m1_7_eq
  have hd4 : d4 = dcIter ⟨1, by decide⟩ x 4 := by
    rw [show dcIter ⟨1, by decide⟩ x 4 = dcSpecStep ⟨1, by decide⟩ (dcIter ⟨1, by decide⟩ x 3) 6 from rfl, ← hd3]
    exact dcStep_bridge ⟨1, by decide⟩ d3 6 s1 m1_6 s1_eq m1_6_eq
  have hd5 : d5 = dcIter ⟨1, by decide⟩ x 5 := by
    rw [show dcIter ⟨1, by decide⟩ x 5 = dcSpecStep ⟨1, by decide⟩ (dcIter ⟨1, by decide⟩ x 4) 5 from rfl, ← hd4]
    exact dcStep_bridge ⟨1, by decide⟩ d4 5 s1 m1_5 s1_eq m1_5_eq
  have hd6 : d6 = dcIter ⟨1, by decide⟩ x 6 := by
    rw [show dcIter ⟨1, by decide⟩ x 6 = dcSpecStep ⟨1, by decide⟩ (dcIter ⟨1, by decide⟩ x 5) 4 from rfl, ← hd5]
    exact dcStep_bridge ⟨1, by decide⟩ d5 4 s1 m1_4 s1_eq m1_4_eq
  have hd7 : d7 = dcIter ⟨1, by decide⟩ x 7 := by
    rw [show dcIter ⟨1, by decide⟩ x 7 = dcSpecStep ⟨1, by decide⟩ (dcIter ⟨1, by decide⟩ x 6) 3 from rfl, ← hd6]
    exact dcStep_bridge ⟨1, by decide⟩ d6 3 s1 m1_3 s1_eq m1_3_eq
  have hd8 : d8 = dcIter ⟨1, by decide⟩ x 8 := by
    rw [show dcIter ⟨1, by decide⟩ x 8 = dcSpecStep ⟨1, by decide⟩ (dcIter ⟨1, by decide⟩ x 7) 2 from rfl, ← hd7]
    exact dcStep_bridge ⟨1, by decide⟩ d7 2 s1 m1_2 s1_eq m1_2_eq
  have hd9 : d9 = dcIter ⟨1, by decide⟩ x 9 := by
    rw [show dcIter ⟨1, by decide⟩ x 9 = dcSpecStep ⟨1, by decide⟩ (dcIter ⟨1, by decide⟩ x 8) 1 from rfl, ← hd8]
    exact dcStep_bridge ⟨1, by decide⟩ d8 1 s1 m1_1 s1_eq m1_1_eq
  have hl0 : l0 = accL ⟨1, by decide⟩ x 0 := by simp [l0, accL, hd0, m1_1_eq]; rfl
  have hl1 : l1 = accL ⟨1, by decide⟩ x 1 := by simp [l1, accL, hl0, hd1, m1_1_eq, s1_eq]; rfl
  have hl2 : l2 = accL ⟨1, by decide⟩ x 2 := by simp [l2, accL, hl1, hd2, m1_1_eq, s1_eq]; rfl
  have hl3 : l3 = accL ⟨1, by decide⟩ x 3 := by simp [l3, accL, hl2, hd3, m1_1_eq, s1_eq]; rfl
  have hl4 : l4 = accL ⟨1, by decide⟩ x 4 := by simp [l4, accL, hl3, hd4, m1_1_eq, s1_eq]; rfl
  have hl5 : l5 = accL ⟨1, by decide⟩ x 5 := by simp [l5, accL, hl4, hd5, m1_1_eq, s1_eq]; rfl
  have hl6 : l6 = accL ⟨1, by decide⟩ x 6 := by simp [l6, accL, hl5, hd6, m1_1_eq, s1_eq]; rfl
  have hl7 : l7 = accL ⟨1, by decide⟩ x 7 := by simp [l7, accL, hl6, hd7, m1_1_eq, s1_eq]; rfl
  have hl8 : l8 = accL ⟨1, by decide⟩ x 8 := by simp [l8, accL, hl7, hd8, m1_1_eq, s1_eq]; rfl
  have hl9 : l9 = accL ⟨1, by decide⟩ x 9 := by simp [l9, accL, hl8, hd9, m1_1_eq, s1_eq]; rfl
  have hr0 : r0 = accR ⟨1, by decide⟩ x 0 := by simp [r0, accR, hd0, lm1_9, m1_1_eq, s1_eq]; rfl
  have hr1 : r1 = accR ⟨1, by decide⟩ x 1 := by simp [r1, accR, hr0, hd1, lm1_8, m1_1_eq, s1_eq]; rfl
  have hr2 : r2 = accR ⟨1, by decide⟩ x 2 := by simp [r2, accR, hr1, hd2, lm1_7, m1_1_eq, s1_eq]; rfl
  have hr3 : r3 = accR ⟨1, by decide⟩ x 3 := by simp [r3, accR, hr2, hd3, lm1_6, m1_1_eq, s1_eq]; rfl
  have hr4 : r4 = accR ⟨1, by decide⟩ x 4 := by simp [r4, accR, hr3, hd4, lm1_5, m1_1_eq, s1_eq]; rfl
  have hr5 : r5 = accR ⟨1, by decide⟩ x 5 := by simp [r5, accR, hr4, hd5, lm1_4, m1_1_eq, s1_eq]; rfl
  have hr6 : r6 = accR ⟨1, by decide⟩ x 6 := by simp [r6, accR, hr5, hd6, lm1_3, m1_1_eq, s1_eq]; rfl
  have hr7 : r7 = accR ⟨1, by decide⟩ x 7 := by simp [r7, accR, hr6, hd7, lm1_2, m1_1_eq, s1_eq]; rfl
  have hr8 : r8 = accR ⟨1, by decide⟩ x 8 := by simp [r8, accR, hr7, hd8, lm1_1, m1_1_eq, s1_eq]; rfl
  have hr9 : r9 = accR ⟨1, by decide⟩ x 9 := by simp [r9, accR, hr8, hd9, m1_1_eq, s1_eq]; rfl
  exact splitSpec_eq_if ⟨1, by decide⟩ x 9 l9 r9 biasFix9 rfl hl9 hr9 rfl

private lemma split2Fast_eq (x : ℕ) : split2Fast x = splitSpec ⟨2, by decide⟩ x := by
  unfold split2Fast
  set d0 := x
  set l0 := (d0 &&& m2_1) <<< 9
  set r0 := (d0 &&& lm2_9) <<< 9
  set d1 := (d0 &&& m2_9) + ((d0 >>> s2) &&& m2_9)
  set l1 := l0 ||| ((d1 &&& m2_1) <<< (8 + 1 * s2))
  set r1 := r0 ||| ((d1 &&& lm2_8) <<< 8)
  set d2 := (d1 &&& m2_8) + ((d1 >>> s2) &&& m2_8)
  set l2 := l1 ||| ((d2 &&& m2_1) <<< (7 + 2 * s2))
  set r2 := r1 ||| ((d2 &&& lm2_7) <<< 7)
  set d3 := (d2 &&& m2_7) + ((d2 >>> s2) &&& m2_7)
  set l3 := l2 ||| ((d3 &&& m2_1) <<< (6 + 3 * s2))
  set r3 := r2 ||| ((d3 &&& lm2_6) <<< 6)
  set d4 := (d3 &&& m2_6) + ((d3 >>> s2) &&& m2_6)
  set l4 := l3 ||| ((d4 &&& m2_1) <<< (5 + 4 * s2))
  set r4 := r3 ||| ((d4 &&& lm2_5) <<< 5)
  set d5 := (d4 &&& m2_5) + ((d4 >>> s2) &&& m2_5)
  set l5 := l4 ||| ((d5 &&& m2_1) <<< (4 + 5 * s2))
  set r5 := r4 ||| ((d5 &&& lm2_4) <<< 4)
  set d6 := (d5 &&& m2_4) + ((d5 >>> s2) &&& m2_4)
  set l6 := l5 ||| ((d6 &&& m2_1) <<< (3 + 6 * s2))
  set r6 := r5 ||| ((d6 &&& lm2_3) <<< 3)
  set d7 := (d6 &&& m2_3) + ((d6 >>> s2) &&& m2_3)
  set l7 := l6 ||| ((d7 &&& m2_1) <<< (2 + 7 * s2))
  set r7 := r6 ||| ((d7 &&& lm2_2) <<< 2)
  set d8 := (d7 &&& m2_2) + ((d7 >>> s2) &&& m2_2)
  set l8 := l7 ||| ((d8 &&& m2_1) <<< (1 + 8 * s2))
  set r8 := r7 ||| ((d8 &&& lm2_1) <<< 1)
  set d9 := (d8 &&& m2_1) + ((d8 >>> s2) &&& m2_1)
  set l9 := l8 ||| ((d9 &&& m2_1) <<< (9 * s2))
  set r9 := r8 ||| (d9 &&& m2_1)
  have hd0 : d0 = dcIter ⟨2, by decide⟩ x 0 := rfl
  have hd1 : d1 = dcIter ⟨2, by decide⟩ x 1 := by
    rw [show dcIter ⟨2, by decide⟩ x 1 = dcSpecStep ⟨2, by decide⟩ (dcIter ⟨2, by decide⟩ x 0) 9 from rfl, ← hd0]
    exact dcStep_bridge ⟨2, by decide⟩ d0 9 s2 m2_9 s2_eq m2_9_eq
  have hd2 : d2 = dcIter ⟨2, by decide⟩ x 2 := by
    rw [show dcIter ⟨2, by decide⟩ x 2 = dcSpecStep ⟨2, by decide⟩ (dcIter ⟨2, by decide⟩ x 1) 8 from rfl, ← hd1]
    exact dcStep_bridge ⟨2, by decide⟩ d1 8 s2 m2_8 s2_eq m2_8_eq
  have hd3 : d3 = dcIter ⟨2, by decide⟩ x 3 := by
    rw [show dcIter ⟨2, by decide⟩ x 3 = dcSpecStep ⟨2, by decide⟩ (dcIter ⟨2, by decide⟩ x 2) 7 from rfl, ← hd2]
    exact dcStep_bridge ⟨2, by decide⟩ d2 7 s2 m2_7 s2_eq m2_7_eq
  have hd4 : d4 = dcIter ⟨2, by decide⟩ x 4 := by
    rw [show dcIter ⟨2, by decide⟩ x 4 = dcSpecStep ⟨2, by decide⟩ (dcIter ⟨2, by decide⟩ x 3) 6 from rfl, ← hd3]
    exact dcStep_bridge ⟨2, by decide⟩ d3 6 s2 m2_6 s2_eq m2_6_eq
  have hd5 : d5 = dcIter ⟨2, by decide⟩ x 5 := by
    rw [show dcIter ⟨2, by decide⟩ x 5 = dcSpecStep ⟨2, by decide⟩ (dcIter ⟨2, by decide⟩ x 4) 5 from rfl, ← hd4]
    exact dcStep_bridge ⟨2, by decide⟩ d4 5 s2 m2_5 s2_eq m2_5_eq
  have hd6 : d6 = dcIter ⟨2, by decide⟩ x 6 := by
    rw [show dcIter ⟨2, by decide⟩ x 6 = dcSpecStep ⟨2, by decide⟩ (dcIter ⟨2, by decide⟩ x 5) 4 from rfl, ← hd5]
    exact dcStep_bridge ⟨2, by decide⟩ d5 4 s2 m2_4 s2_eq m2_4_eq
  have hd7 : d7 = dcIter ⟨2, by decide⟩ x 7 := by
    rw [show dcIter ⟨2, by decide⟩ x 7 = dcSpecStep ⟨2, by decide⟩ (dcIter ⟨2, by decide⟩ x 6) 3 from rfl, ← hd6]
    exact dcStep_bridge ⟨2, by decide⟩ d6 3 s2 m2_3 s2_eq m2_3_eq
  have hd8 : d8 = dcIter ⟨2, by decide⟩ x 8 := by
    rw [show dcIter ⟨2, by decide⟩ x 8 = dcSpecStep ⟨2, by decide⟩ (dcIter ⟨2, by decide⟩ x 7) 2 from rfl, ← hd7]
    exact dcStep_bridge ⟨2, by decide⟩ d7 2 s2 m2_2 s2_eq m2_2_eq
  have hd9 : d9 = dcIter ⟨2, by decide⟩ x 9 := by
    rw [show dcIter ⟨2, by decide⟩ x 9 = dcSpecStep ⟨2, by decide⟩ (dcIter ⟨2, by decide⟩ x 8) 1 from rfl, ← hd8]
    exact dcStep_bridge ⟨2, by decide⟩ d8 1 s2 m2_1 s2_eq m2_1_eq
  have hl0 : l0 = accL ⟨2, by decide⟩ x 0 := by simp [l0, accL, hd0, m2_1_eq]; rfl
  have hl1 : l1 = accL ⟨2, by decide⟩ x 1 := by simp [l1, accL, hl0, hd1, m2_1_eq, s2_eq]; rfl
  have hl2 : l2 = accL ⟨2, by decide⟩ x 2 := by simp [l2, accL, hl1, hd2, m2_1_eq, s2_eq]; rfl
  have hl3 : l3 = accL ⟨2, by decide⟩ x 3 := by simp [l3, accL, hl2, hd3, m2_1_eq, s2_eq]; rfl
  have hl4 : l4 = accL ⟨2, by decide⟩ x 4 := by simp [l4, accL, hl3, hd4, m2_1_eq, s2_eq]; rfl
  have hl5 : l5 = accL ⟨2, by decide⟩ x 5 := by simp [l5, accL, hl4, hd5, m2_1_eq, s2_eq]; rfl
  have hl6 : l6 = accL ⟨2, by decide⟩ x 6 := by simp [l6, accL, hl5, hd6, m2_1_eq, s2_eq]; rfl
  have hl7 : l7 = accL ⟨2, by decide⟩ x 7 := by simp [l7, accL, hl6, hd7, m2_1_eq, s2_eq]; rfl
  have hl8 : l8 = accL ⟨2, by decide⟩ x 8 := by simp [l8, accL, hl7, hd8, m2_1_eq, s2_eq]; rfl
  have hl9 : l9 = accL ⟨2, by decide⟩ x 9 := by simp [l9, accL, hl8, hd9, m2_1_eq, s2_eq]; rfl
  have hr0 : r0 = accR ⟨2, by decide⟩ x 0 := by simp [r0, accR, hd0, lm2_9, m2_1_eq, s2_eq]; rfl
  have hr1 : r1 = accR ⟨2, by decide⟩ x 1 := by simp [r1, accR, hr0, hd1, lm2_8, m2_1_eq, s2_eq]; rfl
  have hr2 : r2 = accR ⟨2, by decide⟩ x 2 := by simp [r2, accR, hr1, hd2, lm2_7, m2_1_eq, s2_eq]; rfl
  have hr3 : r3 = accR ⟨2, by decide⟩ x 3 := by simp [r3, accR, hr2, hd3, lm2_6, m2_1_eq, s2_eq]; rfl
  have hr4 : r4 = accR ⟨2, by decide⟩ x 4 := by simp [r4, accR, hr3, hd4, lm2_5, m2_1_eq, s2_eq]; rfl
  have hr5 : r5 = accR ⟨2, by decide⟩ x 5 := by simp [r5, accR, hr4, hd5, lm2_4, m2_1_eq, s2_eq]; rfl
  have hr6 : r6 = accR ⟨2, by decide⟩ x 6 := by simp [r6, accR, hr5, hd6, lm2_3, m2_1_eq, s2_eq]; rfl
  have hr7 : r7 = accR ⟨2, by decide⟩ x 7 := by simp [r7, accR, hr6, hd7, lm2_2, m2_1_eq, s2_eq]; rfl
  have hr8 : r8 = accR ⟨2, by decide⟩ x 8 := by simp [r8, accR, hr7, hd8, lm2_1, m2_1_eq, s2_eq]; rfl
  have hr9 : r9 = accR ⟨2, by decide⟩ x 9 := by simp [r9, accR, hr8, hd9, m2_1_eq, s2_eq]; rfl
  exact splitSpec_eq_if ⟨2, by decide⟩ x 9 l9 r9 biasFix9 rfl hl9 hr9 rfl

theorem checkSwar_sound {depth : ℕ} {x : ℕ} {c : Tensor3 8 9 9} {tr : CyclicTree}
    (hrep : Rep x c) (h : checkSwar depth x tr = true) :
    checkTreeCyclic depth c tr = true := by
  induction tr generalizing depth x c with
  | leaf => exact allNonneg_of_signMask hrep h
  | split l r ihl ihr =>
    unfold checkSwar at h
    set a : Fin 3 := ⟨depth % 3, Nat.mod_lt depth (by decide)⟩
    have hsp : (match depth % 3 with
        | 0 => split0Fast x | 1 => split1Fast x | _ => split2Fast x) = splitSpec a x := by
      have hm : depth % 3 = 0 ∨ depth % 3 = 1 ∨ depth % 3 = 2 := by omega
      rcases hm with h0 | h1 | h2
      · simp [a, h0, split0Fast_eq]
      · simp [a, h1, split1Fast_eq]
      · simp [a, h2, split2Fast_eq]
    rw [hsp] at h
    cases hs : splitSpec a x with
    | none => simp [hs] at h
    | some p =>
      simp only [hs, Bool.and_eq_true] at h
      have ⟨hlr, hrr⟩ := splitSpec_sound a x c hrep hs
      simp only [checkTreeCyclic, Bool.and_eq_true]
      exact ⟨ihl hlr h.1, ihr hrr h.2⟩

/-! ## 4. 快速纯 `List` 分层打包与 `initCoef` 桥接 -/

def dotList : List ℤ → List ℤ → ℤ
  | a :: as, b :: bs => a * b + dotList as bs
  | _, _ => 0

def matDiffList : List (List ℤ) :=
  (List.range 9).map fun k => (List.range 10).map fun i =>
    let p := dChebPoly i
    (List.range p.length).foldl (fun acc j =>
      acc + (List.range (min j k + 1)).foldl (fun acc2 q =>
        acc2 + p.getD j 0 * (Nat.choose j q : ℤ) * (2 : ℤ) ^ q * (-1 : ℤ) ^ (j - q) *
          (Nat.choose k q : ℤ) * ((D8 / Nat.choose 8 q : ℕ) : ℤ)) 0) 0

def matValList : List (List ℤ) :=
  (List.range 10).map fun k => (List.range 10).map fun i =>
    let p := chebPoly i
    (List.range p.length).foldl (fun acc j =>
      acc + (List.range (min j k + 1)).foldl (fun acc2 q =>
        acc2 + p.getD j 0 * (Nat.choose j q : ℤ) * (2 : ℤ) ^ q * (-1 : ℤ) ^ (j - q) *
          (Nat.choose k q : ℤ) * ((D9 / Nat.choose 9 q : ℕ) : ℤ)) 0) 0

private def colSum2 (row : List ℤ) (ts : List (List (List ℤ))) : List (List ℤ) :=
  match row, ts with
  | a :: as, t :: ts' =>
      let rest := colSum2 as ts'
      match rest with
      | [] => t.map (·.map (a * ·))
      | _ => List.zipWith (fun r1 r2 => List.zipWith (fun x y => a * x + y) r1 r2) t rest
  | _, _ => []

private def colSum1 (row : List ℤ) (rs : List (List ℤ)) : List ℤ :=
  match row, rs with
  | a :: as, r :: rs' =>
      let rest := colSum1 as rs'
      match rest with
      | [] => r.map (a * ·)
      | _ => List.zipWith (fun x y => a * x + y) r rest
  | _, _ => []

def matMul0 (M : List (List ℤ)) (T : List (List (List ℤ))) : List (List (List ℤ)) :=
  M.map fun row => colSum2 row T

def matMul1 (M : List (List ℤ)) (T : List (List (List ℤ))) : List (List (List ℤ)) :=
  T.map fun pl => M.map fun row => colSum1 row pl

def matMul2 (M : List (List ℤ)) (T : List (List (List ℤ))) : List (List (List ℤ)) :=
  T.map fun pl => pl.map fun rw => M.map fun mrow => dotList mrow rw

def initList : List (List (List ℤ)) :=
  matMul2 matValList (matMul1 matValList (matMul0 matDiffList DT.Lean17J.Data.profCoef))

def packRow (l : List ℤ) : ℕ :=
  l.foldr (fun v acc => (v + BInt).toNat + (acc <<< s2)) 0

def packPlane (pl : List (List ℤ)) : ℕ :=
  pl.foldr (fun rw acc => packRow rw + (acc <<< s1)) 0

def packTensor3 (t : List (List (List ℤ))) : ℕ :=
  t.foldr (fun pl acc => packPlane pl + (acc <<< s0)) 0

def initPacked : ℕ := packTensor3 initList

private lemma dotList_eq_sum : ∀ (as bs : List ℤ),
    as.length = bs.length →
    dotList as bs = ∑ p : Fin as.length, as.getD p.1 0 * bs.getD p.1 0
  | [], [], _ => by simp [dotList]
  | a :: as, b :: bs, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    rw [dotList, dotList_eq_sum as bs h]
    symm
    change ∑ p : Fin (as.length + 1), (a :: as).getD p.1 0 * (b :: bs).getD p.1 0 = _
    rw [Fin.sum_univ_succ]; simp

private lemma getElem?_zipWith_some {α β γ : Type} (f : α → β → γ)
    (l1 : List α) (l2 : List β) (k : ℕ) (h1 : k < l1.length) (h2 : k < l2.length) :
    (List.zipWith f l1 l2)[k]? = some (f (l1[k]'h1) (l2[k]'h2)) := by
  induction l1 generalizing l2 k with
  | nil => simp at h1
  | cons a as ih =>
    cases l2 with
    | nil => simp at h2
    | cons b bs =>
      cases k with
      | zero => simp
      | succ k' => exact ih bs k' (by simpa using h1) (by simpa using h2)

private lemma mem_zipWith_exists {α β γ : Type} {f : α → β → γ}
    {l1 : List α} {l2 : List β} {z : γ} (hz : z ∈ List.zipWith f l1 l2) :
    ∃ a b, a ∈ l1 ∧ b ∈ l2 ∧ f a b = z := by
  induction l1 generalizing l2 with
  | nil => simp at hz
  | cons a as ih =>
    cases l2 with
    | nil => simp at hz
    | cons b bs =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hrest
      · exact ⟨a, b, by simp, by simp, rfl⟩
      · rcases ih hrest with ⟨a', b', ha', hb', he⟩
        exact ⟨a', b', by simp [ha'], by simp [hb'], he⟩

private lemma foldl_range_add (n : ℕ) (f : ℕ → ℤ) :
    (List.range n).foldl (fun acc j => acc + f j) 0 = ∑ j ∈ Finset.range n, f j := by
  have hgen : ∀ (l : List ℕ) (init : ℤ),
      l.foldl (fun acc j => acc + f j) init = init + (l.map f).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons a l ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  rw [hgen, zero_add]
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Finset.sum_range_succ]

private lemma matDiffList_len : matDiffList.length = 9 := by simp [matDiffList]
private lemma matValList_len : matValList.length = 10 := by simp [matValList]
private lemma matDiffList_row_len (k : Fin 9) : (matDiffList.getD k.1 []).length = 10 := by
  simp [matDiffList, List.getD_eq_getElem?_getD, k.2]
private lemma matValList_row_len (k : Fin 10) : (matValList.getD k.1 []).length = 10 := by
  simp [matValList, List.getD_eq_getElem?_getD, k.2]

private lemma matDiffList_get (k : Fin 9) (i : Fin 10) :
    (matDiffList.getD k.1 []).getD i.1 0 = matDiff k i := by
  simp only [matDiffList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
    k.2, i.2, ↓reduceIte, Option.map_some, Option.getD_some, matDiff, monomCell]
  rw [foldl_range_add]; apply Finset.sum_congr rfl; intro j _; rw [foldl_range_add]

private lemma matValList_get (k : Fin 10) (i : Fin 10) :
    (matValList.getD k.1 []).getD i.1 0 = matVal k i := by
  simp only [matValList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range,
    k.2, i.2, ↓reduceIte, Option.map_some, Option.getD_some, matVal, monomCell]
  rw [foldl_range_add]; apply Finset.sum_congr rfl; intro j _; rw [foldl_range_add]

private lemma colSum1_len_get (row : List ℤ) (rs : List (List ℤ)) (w : ℕ)
    (h1 : row.length = rs.length) (h2 : ∀ r ∈ rs, r.length = w) (hw : 0 < w) :
    (row = [] ∧ colSum1 row rs = []) ∨
    ((colSum1 row rs).length = w ∧
      ∀ k < w, (colSum1 row rs).getD k 0 = dotList row (rs.map (·.getD k 0))) := by
  induction row generalizing rs with
  | nil => left; exact ⟨rfl, by simp [colSum1]⟩
  | cons a as ih =>
    cases rs with
    | nil => simp at h1
    | cons r rs' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h1
      have hr_len : r.length = w := h2 r (by simp)
      right
      rcases ih rs' h1 (fun r' hr' => h2 r' (by simp [hr'])) with ⟨hn, hnil⟩ | ⟨hl, hg⟩
      · subst hn; cases rs' with
        | nil =>
          refine ⟨by simp [colSum1, hnil, hr_len], fun k hk => ?_⟩
          simp [colSum1, hnil, dotList, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by omega : k < r.length)]
        | cons _ _ => simp at h1
      · have hne : colSum1 as rs' ≠ [] := by intro h'; rw [h'] at hl; simp at hl; omega
        have heq : colSum1 (a :: as) (r :: rs') =
            List.zipWith (fun x y => a * x + y) r (colSum1 as rs') := by
          change (match colSum1 as rs' with
            | [] => r.map (a * ·)
            | _ => List.zipWith (fun x y => a * x + y) r (colSum1 as rs')) = _
          cases h' : colSum1 as rs' with
          | nil => exact absurd h' hne | cons _ _ => rfl
        rw [heq]
        refine ⟨by simp [hr_len, hl], fun k hk => ?_⟩
        have hk1 : k < r.length := by omega
        have hk2 : k < (colSum1 as rs').length := by omega
        have := hg k hk
        simp only [dotList, List.map_cons, List.getD_eq_getElem?_getD,
          getElem?_zipWith_some _ _ _ _ hk1 hk2,
          List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2,
          Option.getD_some] at this ⊢
        rw [this]

private lemma colSum2_len_get (row : List ℤ) (ts : List (List (List ℤ))) (h w : ℕ)
    (h1 : row.length = ts.length)
    (h2 : ∀ t ∈ ts, t.length = h ∧ ∀ r ∈ t, r.length = w)
    (hh : 0 < h) (hw : 0 < w) :
    (row = [] ∧ colSum2 row ts = []) ∨
    ((colSum2 row ts).length = h ∧ (∀ r ∈ colSum2 row ts, r.length = w) ∧
      ∀ j < h, ∀ k < w,
        ((colSum2 row ts).getD j []).getD k 0 =
          dotList row (ts.map fun pl => (pl.getD j []).getD k 0)) := by
  induction row generalizing ts with
  | nil => left; exact ⟨rfl, by simp [colSum2]⟩
  | cons a as ih =>
    cases ts with
    | nil => simp at h1
    | cons t ts' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h1
      have ⟨ht_len, ht_r⟩ := h2 t (by simp)
      right
      rcases ih ts' h1 (fun t' ht' => h2 t' (by simp [ht'])) with ⟨hn, hnil⟩ | ⟨hl, hrl, hg⟩
      · subst hn; cases ts' with
        | nil =>
          refine ⟨by simp [colSum2, hnil, ht_len], ?_, ?_⟩
          · intro r hr; simp only [colSum2, hnil, List.mem_map] at hr
            rcases hr with ⟨r0, hr0, rfl⟩; simpa using ht_r r0 hr0
          · intro j hj k hk
            have hj1 : j < t.length := by omega
            have hk1 : k < t[j].length := by have := ht_r t[j] (List.getElem_mem hj1); omega
            simp [colSum2, hnil, dotList, List.getD_eq_getElem?_getD,
              List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hk1]
        | cons _ _ => simp at h1
      · have hne : colSum2 as ts' ≠ [] := by intro h'; rw [h'] at hl; simp at hl; omega
        have heq : colSum2 (a :: as) (t :: ts') =
            List.zipWith (fun r1 r2 => List.zipWith (fun x y => a * x + y) r1 r2) t (colSum2 as ts') := by
          change (match colSum2 as ts' with
            | [] => t.map (fun (r : List ℤ) => r.map (fun x => a * x))
            | _ => List.zipWith (fun r1 r2 => List.zipWith (fun x y => a * x + y) r1 r2) t (colSum2 as ts')) = _
          cases h' : colSum2 as ts' with
          | nil => exact absurd h' hne | cons _ _ => rfl
        rw [heq]
        refine ⟨by simp [ht_len, hl], ?_, ?_⟩
        · intro r hr
          rcases mem_zipWith_exists hr with ⟨r1, r2, hr1, hr2, rfl⟩
          simp [ht_r r1 hr1, hrl r2 hr2]
        · intro j hj k hk
          have hj1 : j < t.length := by omega
          have hj2 : j < (colSum2 as ts').length := by omega
          have hk1 : k < t[j].length := by have := ht_r t[j] (List.getElem_mem hj1); omega
          have hk2 : k < (colSum2 as ts')[j].length := by
            have := hrl (colSum2 as ts')[j] (List.getElem_mem hj2); omega
          have := hg j hj k hk
          simp only [dotList, List.map_cons, List.getD_eq_getElem?_getD,
            getElem?_zipWith_some _ _ _ _ hj1 hj2,
            getElem?_zipWith_some _ _ _ _ hk1 hk2,
            List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2,
            List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2,
            Option.getD_some] at this ⊢
          rw [this]

private lemma profCoef_shape :
    DT.Lean17J.Data.profCoef.length = 10 ∧
    (∀ pl ∈ DT.Lean17J.Data.profCoef, pl.length = 10 ∧ ∀ rw ∈ pl, rw.length = 10) :=
  ⟨by decide, by decide⟩

private lemma initList_shape :
    initList.length = 9 ∧
    (∀ pl ∈ initList, pl.length = 10 ∧ ∀ rw ∈ pl, rw.length = 10) := by
  have hp := profCoef_shape
  have hu : (matMul0 matDiffList DT.Lean17J.Data.profCoef).length = 9 ∧
      (∀ pl ∈ matMul0 matDiffList DT.Lean17J.Data.profCoef, pl.length = 10 ∧ ∀ rw ∈ pl, rw.length = 10) := by
    refine ⟨by simp [matMul0, matDiffList_len], fun pl hpl => ?_⟩
    simp only [matMul0, List.mem_map] at hpl
    rcases hpl with ⟨row, hrow, rfl⟩
    have hrlen : row.length = 10 := by
      simp only [matDiffList, List.mem_map, List.mem_range] at hrow; rcases hrow with ⟨_, _, rfl⟩; simp
    rcases colSum2_len_get row DT.Lean17J.Data.profCoef 10 10 (by omega) hp.2 (by decide) (by decide)
      with ⟨hn, _⟩ | ⟨hl, hrl, _⟩
    · simp [hn] at hrlen
    · exact ⟨hl, hrl⟩
  have hv : (matMul1 matValList (matMul0 matDiffList DT.Lean17J.Data.profCoef)).length = 9 ∧
      (∀ pl ∈ matMul1 matValList (matMul0 matDiffList DT.Lean17J.Data.profCoef), pl.length = 10 ∧ ∀ rw ∈ pl, rw.length = 10) := by
    refine ⟨by simp [matMul1, hu.1], fun pl hpl => ?_⟩
    simp only [matMul1, List.mem_map] at hpl
    rcases hpl with ⟨upl, hupl, rfl⟩
    have ⟨_, hurl⟩ := hu.2 upl hupl
    refine ⟨by simp [matValList_len], fun rw hrw => ?_⟩
    simp only [List.mem_map] at hrw; rcases hrw with ⟨row, hrow, rfl⟩
    have hrlen : row.length = 10 := by
      simp only [matValList, List.mem_map, List.mem_range] at hrow; rcases hrow with ⟨_, _, rfl⟩; simp
    rcases colSum1_len_get row upl 10 (by omega) hurl (by decide) with ⟨hn, _⟩ | ⟨hl, _⟩
    · simp [hn] at hrlen
    · exact hl
  refine ⟨by simp [initList, matMul2, hv.1], fun pl hpl => ?_⟩
  simp only [initList, matMul2, List.mem_map] at hpl
  rcases hpl with ⟨vpl, hvpl, rfl⟩
  exact ⟨by simp [(hv.2 vpl hvpl).1], fun rw hrw => by
    simp only [List.mem_map] at hrw; rcases hrw with ⟨_, _, rfl⟩; simp [matValList_len]⟩

private lemma initList_get (i : Fin 9) (j : Fin 10) (k : Fin 10) :
    ((initList.getD i.1 []).getD j.1 []).getD k.1 0 = initCoef i j k := by
  have hp := profCoef_shape
  set uL := matMul0 matDiffList DT.Lean17J.Data.profCoef
  set vL := matMul1 matValList uL
  have hu_get : ∀ (i0 : Fin 9) (j0 : Fin 10) (k0 : Fin 10),
      ((uL.getD i0.1 []).getD j0.1 []).getD k0.1 0 =
        actAxis0 matDiff (fun p q r => DT.Lean17J.profCoefAt p.1 q.1 r.1) i0 j0 k0 := by
    intro i0 j0 k0
    have hrlen := matDiffList_row_len i0
    have hueq : uL.getD i0.1 [] = colSum2 (matDiffList.getD i0.1 []) DT.Lean17J.Data.profCoef := by
      simp [uL, matMul0, List.getD_eq_getElem?_getD, List.getElem?_map,
        show i0.1 < matDiffList.length by rw [matDiffList_len]; exact i0.2]
    rw [hueq]
    rcases colSum2_len_get (matDiffList.getD i0.1 []) DT.Lean17J.Data.profCoef 10 10
      (by omega) hp.2 (by decide) (by decide) with ⟨hn, _⟩ | ⟨_, _, hg⟩
    · exact absurd (by rw [hn] at hrlen; exact hrlen : 0 = 10) (by decide)
    · rw [hg j0.1 j0.2 k0.1 k0.2, dotList_eq_sum _ _ (by simp only [List.length_map]; rw [hrlen, hp.1])]
      unfold actAxis0
      refine Finset.sum_bij (fun p _ => ⟨p.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p1 _ p2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro q _; exact ⟨⟨q.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro p _
        simp only [matDiffList_get i0 ⟨p.1, by omega⟩]
        congr 1
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega : p.1 < DT.Lean17J.Data.profCoef.length),
          Option.map_some, Option.getD_some, DT.Lean17J.profCoefAt]
  have hu_pl : ∀ i0 : Fin 9, (uL.getD i0.1 []).length = 10 ∧ ∀ rw ∈ uL.getD i0.1 [], rw.length = 10 := by
    intro i0; have hrlen := matDiffList_row_len i0
    have hueq : uL.getD i0.1 [] = colSum2 (matDiffList.getD i0.1 []) DT.Lean17J.Data.profCoef := by
      simp [uL, matMul0, List.getD_eq_getElem?_getD, List.getElem?_map,
        show i0.1 < matDiffList.length by rw [matDiffList_len]; exact i0.2]
    rw [hueq]
    rcases colSum2_len_get (matDiffList.getD i0.1 []) DT.Lean17J.Data.profCoef 10 10
      (by omega) hp.2 (by decide) (by decide) with ⟨hn, _⟩ | ⟨hl, hrl, _⟩
    · exact absurd (by rw [hn] at hrlen; exact hrlen : 0 = 10) (by decide)
    · exact ⟨hl, hrl⟩
  have hv_get : ∀ (i0 : Fin 9) (j0 : Fin 10) (k0 : Fin 10),
      ((vL.getD i0.1 []).getD j0.1 []).getD k0.1 0 =
        actAxis1 matVal (actAxis0 matDiff (fun p q r => DT.Lean17J.profCoefAt p.1 q.1 r.1)) i0 j0 k0 := by
    intro i0 j0 k0
    have hul : uL.length = 9 := by simp [uL, matMul0, matDiffList_len]
    have hveq : vL.getD i0.1 [] = matValList.map (fun row => colSum1 row (uL.getD i0.1 [])) := by
      simp [vL, matMul1, List.getD_eq_getElem?_getD, List.getElem?_map, show i0.1 < uL.length by omega]
    rw [hveq, show (matValList.map (fun row => colSum1 row (uL.getD i0.1 []))).getD j0.1 [] =
        colSum1 (matValList.getD j0.1 []) (uL.getD i0.1 []) by
      simp [List.getD_eq_getElem?_getD, List.getElem?_map,
        show j0.1 < matValList.length by rw [matValList_len]; exact j0.2]]
    have hrlen := matValList_row_len j0; have ⟨hupl, hurl⟩ := hu_pl i0
    rcases colSum1_len_get (matValList.getD j0.1 []) (uL.getD i0.1 []) 10 (by omega) hurl (by decide)
      with ⟨hn, _⟩ | ⟨_, hg⟩
    · exact absurd (by rw [hn] at hrlen; exact hrlen : 0 = 10) (by decide)
    · rw [hg k0.1 k0.2, dotList_eq_sum _ _ (by simp only [List.length_map]; rw [hrlen, hupl])]
      unfold actAxis1
      refine Finset.sum_bij (fun p _ => ⟨p.1, by omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p1 _ p2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
      · intro q _; exact ⟨⟨q.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
      · intro p _
        simp only [matValList_get j0 ⟨p.1, by omega⟩]
        congr 1
        have hget_m : (List.map (fun x : List ℤ => x.getD k0.1 0) (uL.getD i0.1 [])).getD p.1 0 =
            ((uL.getD i0.1 []).getD p.1 []).getD k0.1 0 := by
          have hp_lt : p.1 < (uL.getD i0.1 []).length := by omega
          have g (xs : List (List ℤ)) (i : ℕ) (hi : i < xs.length) :
              (xs.map fun x => x.getD k0.1 0).getD i 0 = (xs.getD i []).getD k0.1 0 := by
            simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some]
          exact g _ _ hp_lt


        rw [hget_m]
        exact hu_get i0 ⟨p.1, by omega⟩ k0
  have hul : uL.length = 9 := by simp [uL, matMul0, matDiffList_len]
  have hvl : vL.length = 9 := by simp [vL, matMul1, hul]
  have hv_pl : (vL.getD i.1 []).length = 10 := by
    simp [vL, matMul1, List.getD_eq_getElem?_getD, List.getElem?_map,
      show i.1 < uL.length by omega, matValList_len]
  have hv_rw : ((vL.getD i.1 []).getD j.1 []).length = 10 := by
    have hveq : vL.getD i.1 [] = matValList.map (fun row => colSum1 row (uL.getD i.1 [])) := by
      simp [vL, matMul1, List.getD_eq_getElem?_getD, List.getElem?_map, show i.1 < uL.length by omega]
    rw [hveq, show (matValList.map (fun row => colSum1 row (uL.getD i.1 []))).getD j.1 [] =
        colSum1 (matValList.getD j.1 []) (uL.getD i.1 []) by
      simp [List.getD_eq_getElem?_getD, List.getElem?_map,
        show j.1 < matValList.length by rw [matValList_len]; exact j.2]]
    have hrlen := matValList_row_len j; have ⟨hupl, hurl⟩ := hu_pl i
    rcases colSum1_len_get (matValList.getD j.1 []) (uL.getD i.1 []) 10 (by omega) hurl (by decide)
      with ⟨hn, _⟩ | ⟨hl, _⟩
    · exact absurd (by rw [hn] at hrlen; exact hrlen : 0 = 10) (by decide)
    · exact hl
  have hrlen_k := matValList_row_len k
  have hdot : dotList (matValList.getD k.1 []) ((vL.getD i.1 []).getD j.1 []) = initCoef i j k := by
    rw [dotList_eq_sum _ _ (by omega)]
    unfold initCoef actAxis2
    refine Finset.sum_bij (fun p _ => ⟨p.1, by omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p1 _ p2 _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
    · intro q _; exact ⟨⟨q.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro p _; rw [matValList_get k ⟨p.1, by omega⟩, hv_get i j ⟨p.1, by omega⟩]
  have hidx_eq : ((initList.getD i.1 []).getD j.1 []).getD k.1 0 =
      dotList (matValList.getD k.1 []) ((vL.getD i.1 []).getD j.1 []) := by
    have hi_vl : i.1 < vL.length := by omega
    have h1 : initList.getD i.1 [] = (vL.getD i.1 []).map (fun rw => matValList.map (fun mrow => dotList mrow rw)) := by
      change (vL.map (fun pl => pl.map (fun rw => matValList.map (fun mrow => dotList mrow rw)))).getD i.1 [] = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi_vl,
        Option.map_some, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_vl, Option.getD_some]
    have hj_vl : j.1 < (vL.getD i.1 []).length := by rw [hv_pl]; exact j.2
    have h2 : (initList.getD i.1 []).getD j.1 [] = matValList.map (fun mrow => dotList mrow ((vL.getD i.1 []).getD j.1 [])) := by
      have eq : (vL.getD i.1 []).getD j.1 [] = (vL.getD i.1 [])[j.1] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_vl, Option.getD_some]
      rw [h1, eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj_vl, Option.map_some, Option.getD_some]


    rw [h2]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [matValList_len]; exact k.2), Option.map_some, Option.getD_some]
  rw [hidx_eq, hdot]

private lemma packFold_prop (w : ℕ) (hw : 0 < w) {α : Type} (enc : α → ℕ) (l : List α)
    (hfit : ∀ x ∈ l, enc x < 2 ^ w) :
    l.foldr (fun x acc => enc x + (acc <<< w)) 0 < 2 ^ (l.length * w) ∧
    ∀ p, (l.foldr (fun x acc => enc x + (acc <<< w)) 0 / 2 ^ (p * w)) % 2 ^ w =
      if h : p < l.length then enc l[p] else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : enc a < 2 ^ w := hfit a (by simp)
    have ⟨htl, hget⟩ := ih (fun x hx => hfit x (by simp [hx]))
    set tail := l.foldr (fun x acc => enc x + (acc <<< w)) 0
    have hsh : tail <<< w = tail * 2 ^ w := Nat.shiftLeft_eq _ _
    constructor
    · simp only [List.foldr_cons, List.length_cons, hsh]
      rw [show (l.length + 1) * w = l.length * w + w by ring, Nat.pow_add]; nlinarith
    · intro p
      change ((enc a + tail <<< w) / 2 ^ (p * w)) % 2 ^ w =
        if h : p < (a :: l).length then enc (a :: l)[p] else 0
      rw [hsh]
      cases p with
      | zero =>
        simp only [Nat.zero_mul, pow_zero, Nat.div_one, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
          List.getElem_cons_zero]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
      | succ p' =>
        have hpow : 2 ^ ((p' + 1) * w) = 2 ^ w * 2 ^ (p' * w) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
        rw [hpow, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ w),
          Nat.div_eq_of_lt ha, Nat.zero_add, hget p']
        by_cases hp' : p' < l.length
        · simp [hp', List.getElem_cons_succ]
        · simp [hp', show ¬ p' + 1 < l.length + 1 by omega]

def checkInitRange : Bool :=
  initList.all fun pl => pl.all fun rw => rw.all fun v =>
    decide (0 ≤ v + BInt) && decide ((v + BInt).toNat < twoPowB1)

def checkInitSym : Bool :=
  initList.reverse.map (·.map List.reverse) == initList

/-! ## 5. 仅在此节启用大指数内核计算，闭合 `node640` / `Fast19.test` / `DerivativeBox` -/

def checkLeftHalf : Bool :=
  match split0Fast initPacked with
  | some (lx, _) => checkSwar 1 lx node640
  | none => false

section KernelCompute
set_option exponentiation.threshold 500000
set_option shiftLeft.threshold 500000
set_option maxHeartbeats 4000000

theorem checkInitSym_ok : checkInitSym = true := Eq.refl true
theorem checkInitRange_ok : checkInitRange = true := Eq.refl true
theorem node640_swar_ok : checkLeftHalf = true := Eq.refl true

end KernelCompute

theorem initCoef_rev02_sym : rev02 initCoef = initCoef := by
  have heq : initList.reverse.map (·.map List.reverse) = initList := by
    simpa [checkInitSym, beq_iff_eq] using checkInitSym_ok
  have hsh := initList_shape
  funext i j k
  have hi_l : i.1 < initList.length := by rw [hsh.1]; exact i.2
  have hi_r : i.rev.1 < initList.length := by rw [hsh.1]; exact i.rev.2
  have hpl_r_mem : initList[i.rev.1]'hi_r ∈ initList := List.getElem_mem hi_r
  have ⟨hpl_r_l, hrw_r_all⟩ := hsh.2 (initList[i.rev.1]'hi_r) hpl_r_mem
  have hj_r : j.1 < (initList[i.rev.1]'hi_r).length := by omega
  have hrw_r_mem : (initList[i.rev.1]'hi_r)[j.1]'hj_r ∈ initList[i.rev.1]'hi_r := List.getElem_mem hj_r
  have hrw_r_l : ((initList[i.rev.1]'hi_r)[j.1]'hj_r).length = 10 := hrw_r_all _ hrw_r_mem
  have hk_r : k.rev.1 < ((initList[i.rev.1]'hi_r)[j.1]'hj_r).length := by omega
  have hcell := congrArg (fun t => ((t.getD i.1 []).getD j.1 []).getD k.1 0) heq
  have hrev_i : initList.length - 1 - i.1 = i.rev.1 := by rw [hsh.1]; simp [Fin.val_rev]
  have hrev_k : ((initList[i.rev.1]'hi_r)[j.1]'hj_r).length - 1 - k.1 = k.rev.1 := by
    rw [hrw_r_l]; simp [Fin.val_rev]
  have hlhs_eq : (((initList.reverse.map (·.map List.reverse)).getD i.1 []).getD j.1 []).getD k.1 0 =
      ((initList[i.rev.1]'hi_r)[j.1]'hj_r)[k.rev.1]'hk_r := by
    have ha : (initList.reverse.map (·.map List.reverse)).getD i.1 [] =
        (initList[i.rev.1]'hi_r).map List.reverse := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_reverse hi_l,
        hrev_i, List.getElem?_eq_getElem hi_r]; rfl
    rw [ha]
    have hb : ((initList[i.rev.1]'hi_r).map List.reverse).getD j.1 [] =
        ((initList[i.rev.1]'hi_r)[j.1]'hj_r).reverse := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj_r]; rfl
    rw [hb]
    rw [List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega : k.1 < ((initList[i.rev.1]'hi_r)[j.1]'hj_r).length),
      hrev_k, List.getElem?_eq_getElem hk_r]; rfl
  rw [hlhs_eq] at hcell
  have h1 := initList_get i.rev j k.rev
  have h2 := initList_get i j k
  have h1a : initList.getD i.rev.1 [] = initList[i.rev.1]'hi_r := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_r, Option.getD_some]
  have h1b : (initList[i.rev.1]'hi_r).getD j.1 [] = (initList[i.rev.1]'hi_r)[j.1]'hj_r := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_r, Option.getD_some]
  have h1c : ((initList[i.rev.1]'hi_r)[j.1]'hj_r).getD k.rev.1 0 = ((initList[i.rev.1]'hi_r)[j.1]'hj_r)[k.rev.1]'hk_r := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_r, Option.getD_some]
  rw [h1a, h1b, h1c] at h1
  rw [rev02, ← h1, ← h2]
  exact hcell

private lemma extract3_div_mod (x w i j k : ℕ) (hj : j < 10) (hk : k < 10) :
    (x / 2 ^ (((i * 10 + j) * 10 + k) * w)) % 2 ^ w =
      (((x / 2 ^ (i * (100 * w))) % 2 ^ (100 * w) / 2 ^ (j * (10 * w))) % 2 ^ (10 * w) /
        2 ^ (k * w)) % 2 ^ w := by
  have hd_mod : ∀ (a p q r : ℕ), p + q + r = a →
      ((x / 2 ^ p) % 2 ^ (p + q + r)) = (x / 2 ^ p) % 2 ^ (p + q + r) := fun _ _ _ _ _ => rfl
  have hstep : ∀ (z u d m : ℕ), d + m ≤ u →
      ((z / 2 ^ d) % 2 ^ m) = ((z % 2 ^ u) / 2 ^ d) % 2 ^ m := by
    intro z u d m hle
    have hu : 2 ^ u = 2 ^ d * (2 ^ m * 2 ^ (u - d - m)) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hdm := Nat.div_add_mod z (2 ^ u)
    have hrew : z = z % 2 ^ u + (2 ^ m * 2 ^ (u - d - m) * (z / 2 ^ u)) * 2 ^ d := by
      calc z = 2 ^ u * (z / 2 ^ u) + z % 2 ^ u := hdm.symm
        _ = 2 ^ d * (2 ^ m * 2 ^ (u - d - m)) * (z / 2 ^ u) + z % 2 ^ u := by rw [hu]
        _ = z % 2 ^ u + (2 ^ m * 2 ^ (u - d - m) * (z / 2 ^ u)) * 2 ^ d := by ring
    conv_lhs => rw [hrew]
    rw [Nat.add_mul_div_right _ _ (by positivity),
      show 2 ^ m * 2 ^ (u - d - m) * (z / 2 ^ u) =
        2 ^ m * (2 ^ (u - d - m) * (z / 2 ^ u)) by ring,
      Nat.add_mul_mod_self_left]
  have hexp : ((i * 10 + j) * 10 + k) * w = i * (100 * w) + j * (10 * w) + k * w := by ring
  rw [hexp, Nat.pow_add, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  rw [hstep ((x / 2 ^ (i * (100 * w))) / 2 ^ (j * (10 * w))) (10 * w) (k * w) w (by nlinarith)]
  rw [hstep (x / 2 ^ (i * (100 * w))) (100 * w) (j * (10 * w)) (10 * w) (by nlinarith)]

theorem initPacked_rep : Rep initPacked initCoef := by
  have hchk := checkInitRange_ok
  simp only [checkInitRange, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hchk
  have hsh := initList_shape
  have hrow_fit : ∀ pl ∈ initList, ∀ rw ∈ pl, ∀ v ∈ rw, (v + BInt).toNat < 2 ^ s2 :=
    fun pl hpl rw hrw v hv => lt_trans (hchk pl hpl rw hrw v hv).2 twoPowB1_lt_twoPowW
  have hpl_fit : ∀ pl ∈ initList, packPlane pl < 2 ^ s0 := by
    intro pl hpl; have ⟨hpl_len, hrl⟩ := hsh.2 pl hpl
    have hfp := packFold_prop s1 (by unfold s1 W; decide) packRow pl (fun rw hrw => by
      have hfr := packFold_prop s2 (by unfold s2 W; decide) (fun v => (v + BInt).toNat) rw
        (hrow_fit pl hpl rw hrw)
      exact lt_of_lt_of_eq hfr.1 (by rw [hrl rw hrw]; unfold s1 s2; congr 1))
    exact lt_of_lt_of_eq hfp.1 (by rw [hpl_len]; unfold s0 s1; congr 1)
  have htop := packFold_prop s0 (by unfold s0 W; decide) packPlane initList hpl_fit
  refine ⟨lt_of_lt_of_eq htop.1 (by rw [hsh.1]; unfold s0 totalBits totalLanes; congr 1), ?_⟩
  intro i j k
  have hi_l : i.1 < initList.length := by rw [hsh.1]; exact i.2
  set pl := initList[i.1]'hi_l; have hpl_mem := List.getElem_mem hi_l
  have ⟨hpl_len, hrl⟩ := hsh.2 pl hpl_mem
  have hj_l : j.1 < pl.length := by omega
  set rw := pl[j.1]'hj_l; have hrw_mem := List.getElem_mem hj_l
  have hrw_len : rw.length = 10 := hrl rw hrw_mem
  have hk_l : k.1 < rw.length := by omega
  set v := rw[k.1]'hk_l; have hv_mem := List.getElem_mem hk_l
  have hget_pl : (initPacked / 2 ^ (i.1 * s0)) % 2 ^ s0 = packPlane pl := by
    have h := htop.2 i.1
    rw [dite_eq_left hi_l] at h
    exact h
  have hfp := packFold_prop s1 (by unfold s1 W; decide) packRow pl (fun rw' hrw' => by
    have hfr := packFold_prop s2 (by unfold s2 W; decide) (fun v' => (v' + BInt).toNat) rw'
      (hrow_fit pl hpl_mem rw' hrw')
    exact lt_of_lt_of_eq hfr.1 (by rw [hrl rw' hrw']; unfold s1 s2; congr 1))
  have hget_rw : (packPlane pl / 2 ^ (j.1 * s1)) % 2 ^ s1 = packRow rw := by
    have h := hfp.2 j.1
    rw [dite_eq_left hj_l] at h
    exact h
  have hfr := packFold_prop s2 (by unfold s2 W; decide) (fun v' => (v' + BInt).toNat) rw
    (hrow_fit pl hpl_mem rw hrw_mem)
  have hget_v : (packRow rw / 2 ^ (k.1 * s2)) % 2 ^ s2 = (v + BInt).toNat := by
    have h := hfr.2 k.1
    rw [dite_eq_left hk_l] at h
    exact h
  have hlane : getLane initPacked (laneIdx i j k) = (v + BInt).toNat := by
    change (initPacked / 2 ^ (((i.1 * 10 + j.1) * 10 + k.1) * W)) % 2 ^ W = (v + BInt).toNat
    rw [extract3_div_mod initPacked W i.1 j.1 k.1 j.2 k.2]
    change (((initPacked / 2 ^ (i.1 * s0)) % 2 ^ s0 / 2 ^ (j.1 * s1)) % 2 ^ s1 /
      2 ^ (k.1 * s2)) % 2 ^ s2 = (v + BInt).toNat
    rw [hget_pl, hget_rw, hget_v]
  have hv_eq : v = initCoef i j k := by
    have := initList_get i j k
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_l,
      List.getElem?_eq_getElem hj_l, List.getElem?_eq_getElem hk_l, pl, rw, v] using this
  have ⟨hpos, hlt⟩ := hchk pl hpl_mem rw hrw_mem v hv_mem
  rw [hlane, hv_eq]; rw [hv_eq] at hpos hlt
  exact ⟨by omega, hlt⟩

/-- **最终定理 1**：无条件证明 `DT.Fast19.test = true`。 -/
theorem test_eq_true : DT.Fast19.test = true := by
  apply test_of_node640 initCoef_rev02_sym
  have h := node640_swar_ok
  dsimp only [checkLeftHalf] at h
  rw [split0Fast_eq] at h
  cases hs : splitSpec ⟨0, by decide⟩ initPacked with
  | none => rw [hs] at h; exact Bool.noConfusion h
  | some p =>
    rw [hs] at h
    have ⟨hlr, _⟩ := splitSpec_sound ⟨0, by decide⟩ initPacked initCoef initPacked_rep hs
    exact checkSwar_sound hlr h

/-- **最终定理 2**：无条件闭合 `DT.Turn.DerivativeBox`。 -/
theorem derivativeBox : DT.Turn.DerivativeBox :=
  DT.Fast19.box_of_test test_eq_true

#print axioms node640_flip02_node1171
#print axioms initCoef_rev02_sym
#print axioms initPacked_rep
#print axioms checkSwar_sound
#print axioms node640_swar_ok
#print axioms test_eq_true
#print axioms derivativeBox

end DT.Lean20H
