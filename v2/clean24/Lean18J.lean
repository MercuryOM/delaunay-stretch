import Lean17J

/-!
# Lean18J：分段势函数接缝证书的核内逐系数回连（exact-link）

在独立命名空间 `DT.Lean18J` 下，直接复用 `Lean17J` 与 `Lean17JData`（不改动任何上游文件），
补齐 `Lean17J.md` §5.1 的首个未闭合处：将 `Lean17JData` 中由精确有理数生成器导出的
整数多项式字面量，在 Lean 4 内核内逐系数与解析表达式完成比对（零 `sorry`、零 `admit`、
零 `native_decide`、零自定义公理），并结合 `Lean17J` 已证的 Bernstein 正性定理导出真实
分析结论。

已完成/推进模块：
1. **纯整数多项式运算与实数可靠性/单调支配引擎**（无 `Nat.gcd`，内核 `by decide` 高速校验）：
   `evalPow1_intPolyShift1`、`evalPow1_le_of_coeff_le`、`evalPow2_le_of_coeff_le`、
   `evalPow3_le_of_coeff_le`。
2. **`P_prof` 到 `Data.profPow3` 的内核精确回连**：
   `evalChebTMat`、`P_prof_eq_evalPow3`、`hasDerivAt_P_prof_a`、`dP_dtaPow3_lipschitz_tg`。
3. **19 个 `P_a` 边界单调性证书盒的全核内回连与区间覆盖**：
   `paG1Boxes`（9 盒，先证首盒 `paG1Box0_real` 再扩展全覆盖）、
   `paG2Boxes`（4 盒）、`paY3Boxes`（6 盒）
   → 无条件导出 `B_prof_antitone_gLo`、`B_prof_antitone_gHi`、`B_prof_antitone_yLo`。
4. **10 个 ODE 段证书（`odeSeg0..9`）的全核内回连与下界定理**（下一步追加）。
5. **`job1`（3 盒）、`job2`（3 盒）、`job3`（12 盒）、`job0`（42 盒）全核内回连**（下一步追加）。
-/

namespace DT.Lean18J

open Set Real
open DelaunayLean.ExactUpper
open DT.Lean17J
open DT.Lean17J.Data

noncomputable section

/-! ## 1. 纯整数多项式运算与实数支配引理（无 `Nat.gcd`） -/

/-- `evalPow1` 在列表末尾补零或截断零后的求值与索引上界无关。 -/
theorem evalPow1_eq_sum_of_le (ps : List Int) {n : ℕ} (h : ps.length ≤ n) (s : ℝ) :
    evalPow1 ps s = ∑ i ∈ Finset.range n, (ps.getD i 0 : ℝ) * s ^ i := by
  unfold evalPow1
  refine Finset.sum_subset (Finset.range_mono h) ?_
  intro i _ hi
  have hge : ps.length ≤ i := by simpa [Finset.mem_range] using hi
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

/-- `evalPow1` 在 `s ∈ [0, 1]` 上的逐系数支配引理：
    若 `∀ i, a[i] * dB ≤ b[i] * dA` 且 `dA, dB > 0`，则 `evalPow1 a s / dA ≤ evalPow1 b s / dB`。 -/
theorem evalPow1_le_of_coeff_le {a b : List Int} {dA dB : ℕ} {s : ℝ}
    (hdA : 0 < dA) (hdB : 0 < dB) (hs0 : 0 ≤ s) (_hs1 : s ≤ 1)
    (hcoeff : ∀ i < max a.length b.length,
      a.getD i 0 * (Int.ofNat dB) ≤ b.getD i 0 * (Int.ofNat dA)) :
    evalPow1 a s / (dA : ℝ) ≤ evalPow1 b s / (dB : ℝ) := by
  have hdAR : (0 : ℝ) < (dA : ℝ) := Nat.cast_pos.mpr hdA
  have hdBR : (0 : ℝ) < (dB : ℝ) := Nat.cast_pos.mpr hdB
  rw [div_le_div_iff₀ hdAR hdBR]
  rw [evalPow1_eq_sum_of_le a (le_max_left _ _), evalPow1_eq_sum_of_le b (le_max_right _ _)]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hc : (a.getD i 0 : ℝ) * (dB : ℝ) ≤ (b.getD i 0 : ℝ) * (dA : ℝ) := by
    have := hcoeff i (Finset.mem_range.mp hi)
    exact_mod_cast this
  have hs_nn : 0 ≤ s ^ i := pow_nonneg hs0 i
  nlinarith

/-- `evalPow2` 在 `s, t ∈ [0, 1]` 上的逐系数支配引理。 -/
theorem evalPow2_le_of_coeff_le {A B : List (List Int)} {dA dB : ℕ} {s t : ℝ}
    (hdA : 0 < dA) (hdB : 0 < dB) (hs0 : 0 ≤ s) (_hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hcoeff : ∀ i < max A.length B.length,
      ∀ j < max (A.getD i []).length (B.getD i []).length,
        ((A.getD i []).getD j 0) * (Int.ofNat dB) ≤ ((B.getD i []).getD j 0) * (Int.ofNat dA)) :
    evalPow2 A s t / (dA : ℝ) ≤ evalPow2 B s t / (dB : ℝ) := by
  have hdAR : (0 : ℝ) < (dA : ℝ) := Nat.cast_pos.mpr hdA
  have hdBR : (0 : ℝ) < (dB : ℝ) := Nat.cast_pos.mpr hdB
  rw [div_le_div_iff₀ hdAR hdBR]
  have hA : evalPow2 A s t = ∑ i ∈ Finset.range (max A.length B.length),
      evalPow1 (A.getD i []) t * s ^ i := by
    unfold evalPow2
    refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) ?_
    intro i _ hi
    have hge : A.length ≤ i := by simpa [Finset.mem_range] using hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, evalPow1]
  have hB : evalPow2 B s t = ∑ i ∈ Finset.range (max A.length B.length),
      evalPow1 (B.getD i []) t * s ^ i := by
    unfold evalPow2
    refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) ?_
    intro i _ hi
    have hge : B.length ≤ i := by simpa [Finset.mem_range] using hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, evalPow1]
  rw [hA, hB, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hrow := evalPow1_le_of_coeff_le hdA hdB ht0 ht1 (hcoeff i hi')
  rw [div_le_div_iff₀ hdAR hdBR] at hrow
  have hs_nn : 0 ≤ s ^ i := pow_nonneg hs0 i
  nlinarith

/-- 纯整数一元多项式：`(x0 + dx * s)^k` 的系数表 `pows[0..deg]`。 -/
def linPowTable (x0 dx : Int) : Nat → List (List Int)
  | 0 => [[1]]
  | k + 1 =>
    let prev := linPowTable x0 dx k
    match prev.getLast? with
    | none => prev
    | some last =>
      let next := (List.range (last.length + 1)).map (fun j =>
        (if j < last.length then last.getD j 0 * x0 else 0) +
        (if j > 0 then last.getD (j - 1) 0 * dx else 0))
      prev ++ [next]

private theorem list_getD_append_left {α : Type*} (l₁ l₂ : List α) {i : ℕ} (hi : i < l₁.length) (d : α) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem list_getD_append_right {α : Type*} (l₁ l₂ : List α) {i : ℕ} (hi : l₁.length ≤ i) (d : α) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

private theorem foldl_range_sum_int (n : ℕ) (f : ℕ → Int) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ih]

private theorem foldl_range_sum_nat (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ih]

theorem linPowTable_length (x0 dx : Int) (k : ℕ) : (linPowTable x0 dx k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hne : linPowTable x0 dx k ≠ [] := by intro h; rw [h] at ih; simp at ih
    have hmatch : linPowTable x0 dx (k + 1) =
        match (linPowTable x0 dx k).getLast? with
        | none => linPowTable x0 dx k
        | some last =>
          linPowTable x0 dx k ++
            [(List.range (last.length + 1)).map (fun j =>
              (if j < last.length then last.getD j 0 * x0 else 0) +
              (if j > 0 then last.getD (j - 1) 0 * dx else 0))] := rfl
    rw [hmatch]
    cases hlast : (linPowTable x0 dx k).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hne
    | some last => simp [ih]

private theorem linPowTable_succ (x0 dx : Int) (k : ℕ) :
    linPowTable x0 dx (k + 1) =
      let last := (linPowTable x0 dx k).getD k []
      linPowTable x0 dx k ++
        [(List.range (last.length + 1)).map (fun j =>
          (if j < last.length then last.getD j 0 * x0 else 0) +
          (if j > 0 then last.getD (j - 1) 0 * dx else 0))] := by
  have hlen := linPowTable_length x0 dx k
  have hne : linPowTable x0 dx k ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hmatch : linPowTable x0 dx (k + 1) =
      match (linPowTable x0 dx k).getLast? with
      | none => linPowTable x0 dx k
      | some last =>
        linPowTable x0 dx k ++
          [(List.range (last.length + 1)).map (fun j =>
            (if j < last.length then last.getD j 0 * x0 else 0) +
            (if j > 0 then last.getD (j - 1) 0 * dx else 0))] := rfl
  rw [hmatch]
  cases hlast : (linPowTable x0 dx k).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hne
  | some last =>
    have hl_eq : last = (linPowTable x0 dx k).getD k [] := by
      rw [List.getLast?_eq_getElem?] at hlast
      have hlen' : k < (linPowTable x0 dx k).length := by omega
      rw [hlen, Nat.add_sub_cancel, List.getElem?_eq_getElem hlen'] at hlast
      have h1 : last = (linPowTable x0 dx k)[k]'hlen' := Option.some.inj hlast.symm
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen', h1]
    simp [hl_eq]

theorem linPowTable_getD_len (x0 dx : Int) (k i : ℕ) (hi : i ≤ k) :
    ((linPowTable x0 dx k).getD i []).length = i + 1 := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst this; rfl
  | succ k ih =>
    rw [linPowTable_succ]
    have hlen := linPowTable_length x0 dx k
    by_cases hlt : i ≤ k
    · rw [list_getD_append_left _ _ (by omega)]; exact ih i hlt
    · have hi_eq : i = k + 1 := by omega
      rw [hi_eq, list_getD_append_right _ _ (by omega),
          show k + 1 - (linPowTable x0 dx k).length = 0 by omega]
      simp only [List.getD_cons_zero, List.length_map, List.length_range]
      have hk := ih k le_rfl
      omega

theorem evalPow1_linPowTable (x0 dx : Int) (k i : ℕ) (hi : i ≤ k) (s : ℝ) :
    evalPow1 ((linPowTable x0 dx k).getD i []) s = ((x0 : ℝ) + (dx : ℝ) * s) ^ i := by
  induction k generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst this; simp [linPowTable, evalPow1]
  | succ k ih =>
    rw [linPowTable_succ]
    have hlen := linPowTable_length x0 dx k
    by_cases hlt : i ≤ k
    · rw [list_getD_append_left _ _ (by omega)]; exact ih i hlt
    · have hi_eq : i = k + 1 := by omega
      rw [hi_eq, list_getD_append_right _ _ (by omega),
          show k + 1 - (linPowTable x0 dx k).length = 0 by omega]
      set last := (linPowTable x0 dx k).getD k []
      have hprev := ih k le_rfl
      unfold evalPow1 at hprev ⊢
      simp only [List.getD_cons_zero, List.length_map, List.length_range]
      calc ∑ j ∈ Finset.range (last.length + 1),
            (((List.range (last.length + 1)).map (fun j =>
              (if j < last.length then last.getD j 0 * x0 else 0) +
              (if j > 0 then last.getD (j - 1) 0 * dx else 0))).getD j 0 : ℝ) * s ^ j
          = ∑ j ∈ Finset.range (last.length + 1),
              (((if j < last.length then last.getD j 0 * x0 else 0) : Int) : ℝ) * s ^ j +
            ∑ j ∈ Finset.range (last.length + 1),
              (((if j > 0 then last.getD (j - 1) 0 * dx else 0) : Int) : ℝ) * s ^ j := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro j hj
            have hj' := Finset.mem_range.mp hj
            simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj']
            split_ifs <;> ring
        _ = (∑ j ∈ Finset.range last.length, (last.getD j 0 : ℝ) * s ^ j) * (x0 : ℝ) +
            (∑ j ∈ Finset.range last.length, (last.getD j 0 : ℝ) * s ^ j) * ((dx : ℝ) * s) := by
            congr 1
            · rw [Finset.sum_range_succ, Finset.sum_mul]
              simp only [lt_self_iff_false, ↓reduceIte, Int.cast_zero, zero_mul, add_zero]
              apply Finset.sum_congr rfl; intro j hj
              have hj' := Finset.mem_range.mp hj
              simp [hj']; ring
            · rw [Finset.sum_range_succ', Finset.sum_mul]
              simp only [gt_iff_lt, lt_self_iff_false, ↓reduceIte, Int.cast_zero, zero_mul, add_zero]
              apply Finset.sum_congr rfl; intro j _
              simp [pow_succ]; ring
        _ = ((x0 : ℝ) + (dx : ℝ) * s) ^ (k + 1) := by
            rw [hprev, pow_succ]; ring

/-- 纯整数一元多项式仿射代换：
    `intPolyShift1 ps x0 dx d` 表示 `d^(ps.length - 1) * ps((x0 + dx * s) / d)`（无 `Nat.gcd`）。 -/
def intPolyShift1 (ps : List Int) (x0 dx : Int) (d : Nat) : List Int :=
  match ps with
  | [] => []
  | _ =>
    let deg := ps.length - 1
    let tbl := linPowTable x0 dx deg
    (List.range (deg + 1)).map (fun j =>
      (List.range (deg + 1)).foldl (fun acc i =>
        acc + ps.getD i 0 * (Int.ofNat (d ^ (deg - i))) * ((tbl.getD i []).getD j 0)) 0)

private theorem foldl_sum_int (xs : List ℕ) (f : ℕ → Int) (init : Int) :
    xs.foldl (fun acc i => acc + f i) init = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

theorem intPolyShift1_length (ps : List Int) (x0 dx : Int) (d : Nat) :
    (intPolyShift1 ps x0 dx d).length = ps.length := by
  cases ps with
  | nil => rfl
  | cons p rest => simp [intPolyShift1]

/-- 核心仿射代换恒等式：
    `evalPow1 (intPolyShift1 ps x0 dx d) s = d^(ps.length - 1) * evalPow1 ps ((x0 + dx * s) / d)`。 -/
theorem evalPow1_intPolyShift1 {ps : List Int} {x0 dx : Int} {d : Nat} (hd : 0 < d) (s : ℝ) :
    evalPow1 (intPolyShift1 ps x0 dx d) s =
      (d : ℝ) ^ (ps.length - 1) * evalPow1 ps (((x0 : ℝ) + (dx : ℝ) * s) / (d : ℝ)) := by
  cases ps with
  | nil => simp [intPolyShift1, evalPow1]
  | cons p rest =>
    set qs := p :: rest
    set deg := qs.length - 1
    have hlen : qs.length = deg + 1 := by simp [qs, deg]
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    unfold evalPow1
    simp only [intPolyShift1_length, hlen]
    calc ∑ j ∈ Finset.range (deg + 1),
          ((intPolyShift1 qs x0 dx d).getD j 0 : ℝ) * s ^ j
        = ∑ j ∈ Finset.range (deg + 1), ∑ i ∈ Finset.range (deg + 1),
            (qs.getD i 0 : ℝ) * (d : ℝ) ^ (deg - i) *
              (((linPowTable x0 dx deg).getD i []).getD j 0 : ℝ) * s ^ j := by
          apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_range.mp hj
          have hent : (intPolyShift1 qs x0 dx d).getD j 0 =
              ∑ i ∈ Finset.range (deg + 1),
                qs.getD i 0 * (Int.ofNat (d ^ (deg - i))) *
                  ((linPowTable x0 dx deg).getD i []).getD j 0 := by
            simp only [intPolyShift1, qs, deg, List.getD_eq_getElem?_getD,
              List.getElem?_map, List.getElem?_range hj', Option.map_some, Option.getD_some]
            exact foldl_range_sum_int (deg + 1) _
          rw [hent]; push_cast
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _
          rw [Int.ofNat_eq_natCast]; push_cast; ring
      _ = ∑ i ∈ Finset.range (deg + 1),
            (qs.getD i 0 : ℝ) * (d : ℝ) ^ (deg - i) *
              ∑ j ∈ Finset.range (deg + 1),
                (((linPowTable x0 dx deg).getD i []).getD j 0 : ℝ) * s ^ j := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
      _ = ∑ i ∈ Finset.range (deg + 1),
            (qs.getD i 0 : ℝ) * (d : ℝ) ^ (deg - i) * ((x0 : ℝ) + (dx : ℝ) * s) ^ i := by
          apply Finset.sum_congr rfl; intro i hi
          have hi_le : i ≤ deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have hsub : ((linPowTable x0 dx deg).getD i []).length ≤ deg + 1 := by
            rw [linPowTable_getD_len x0 dx deg i hi_le]; omega
          rw [← evalPow1_eq_sum_of_le _ hsub s, evalPow1_linPowTable x0 dx deg i hi_le s]
      _ = (d : ℝ) ^ deg * ∑ i ∈ Finset.range (deg + 1),
            (qs.getD i 0 : ℝ) * (((x0 : ℝ) + (dx : ℝ) * s) / (d : ℝ)) ^ i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i hi
          have hi_le : i ≤ deg := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [div_pow]
          have hpow : (d : ℝ) ^ deg = (d : ℝ) ^ (deg - i) * (d : ℝ) ^ i := by
            rw [← pow_add, Nat.sub_add_cancel hi_le]
          rw [hpow]; field_simp [hdR]

/-- 2D 整数多项式仿射代换（无 `Nat.gcd`）：
    若 `P` 为 `n1 × n2` 矩阵，返回 `d1^(n1-1) * d2^(n2-1) * P((x0+dx*s)/d1, (y0+dy*t)/d2)`。 -/
def intPolyShift2 (P : List (List Int)) (x0 dx : Int) (d1 : Nat) (y0 dy : Int) (d2 : Nat) :
    List (List Int) :=
  let m := (P.getD 0 []).length
  let r1 := P.map (fun row => intPolyShift1 row y0 dy d2)
  Data.transposeInt P.length ((Data.transposeInt m r1).map (fun col => intPolyShift1 col x0 dx d1))

theorem intPolyShift2_length {P : List (List Int)} {x0 dx : Int} {d1 : Nat} {y0 dy : Int} {d2 : Nat} :
    (intPolyShift2 P x0 dx d1 y0 dy d2).length = P.length := by
  simp [intPolyShift2, Data.transposeInt]

theorem evalPow2_intPolyShift2 {P : List (List Int)} {m : ℕ}
    (hrect : ∀ i < P.length, (P.getD i []).length = m)
    {x0 dx y0 dy : Int} {d1 d2 : Nat} (hd1 : 0 < d1) (hd2 : 0 < d2) (s t : ℝ) :
    evalPow2 (intPolyShift2 P x0 dx d1 y0 dy d2) s t =
      (d1 : ℝ) ^ (P.length - 1) * (d2 : ℝ) ^ (m - 1) *
        evalPow2 P (((x0 : ℝ) + (dx : ℝ) * s) / (d1 : ℝ)) (((y0 : ℝ) + (dy : ℝ) * t) / (d2 : ℝ)) := by
  cases P with
  | nil => simp [intPolyShift2, Data.transposeInt, evalPow2]
  | cons r0 rest =>
    set rows := r0 :: rest
    have hm_eq : (rows.getD 0 []).length = m := hrect 0 (by simp [rows])
    set r1 := rows.map (fun row => intPolyShift1 row y0 dy d2)
    have hr1_len : r1.length = rows.length := by simp [r1]
    have hr1_row : ∀ i < rows.length, (r1.getD i []).length = m := by
      intro i hi
      have hri : rows[i].length = m := by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hrect i hi
      simp [r1, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_getElem hi, intPolyShift1_length, hri]
    set cols := Data.transposeInt m r1
    have hcols_len : cols.length = m := by simp [cols, Data.transposeInt]
    have hcols_row : ∀ j < m, (cols.getD j []).length = rows.length := by
      intro j hj
      simp [cols, Data.transposeInt, hr1_len, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hj]
    set out := Data.transposeInt rows.length (cols.map (fun col => intPolyShift1 col x0 dx d1))
    have hout_eq : intPolyShift2 rows x0 dx d1 y0 dy d2 = out := by
      unfold intPolyShift2
      change Data.transposeInt rows.length
        ((Data.transposeInt (rows.getD 0 []).length r1).map (fun col => intPolyShift1 col x0 dx d1)) = out
      rw [hm_eq]
    rw [hout_eq]
    have hout_len : out.length = rows.length := by simp [out, Data.transposeInt]
    have hout_row : ∀ i < rows.length, (out.getD i []).length = m := by
      intro i hi
      simp [out, Data.transposeInt, hcols_len, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hi]
    unfold evalPow2
    rw [hout_len]
    set sx : ℝ := ((x0 : ℝ) + (dx : ℝ) * s) / (d1 : ℝ)
    set ty : ℝ := ((y0 : ℝ) + (dy : ℝ) * t) / (d2 : ℝ)
    calc ∑ i ∈ Finset.range rows.length, evalPow1 (out.getD i []) t * s ^ i
        = ∑ i ∈ Finset.range rows.length, ∑ j ∈ Finset.range m,
            (((intPolyShift1 (cols.getD j []) x0 dx d1).getD i 0 : ℝ) * s ^ i) * t ^ j := by
          apply Finset.sum_congr rfl; intro i hi
          have hi' := Finset.mem_range.mp hi
          unfold evalPow1
          rw [hout_row i hi', Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_range.mp hj
          have hent : (out.getD i []).getD j 0 = (intPolyShift1 (cols.getD j []) x0 dx d1).getD i 0 := by
            simp [out, Data.transposeInt, List.getD_eq_getElem?_getD,
              List.getElem?_map, List.getElem?_range hi', List.getElem?_eq_getElem (by omega : j < cols.length)]
          rw [hent]; ring
      _ = ∑ j ∈ Finset.range m,
            evalPow1 (intPolyShift1 (cols.getD j []) x0 dx d1) s * t ^ j := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_range.mp hj
          unfold evalPow1
          rw [intPolyShift1_length, hcols_row j hj', Finset.sum_mul]
      _ = (d1 : ℝ) ^ (rows.length - 1) * ∑ j ∈ Finset.range m,
            evalPow1 (cols.getD j []) sx * t ^ j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_range.mp hj
          rw [evalPow1_intPolyShift1 hd1 s, hcols_row j hj']; ring
      _ = (d1 : ℝ) ^ (rows.length - 1) * ∑ i ∈ Finset.range rows.length,
            evalPow1 (r1.getD i []) t * sx ^ i := by
          congr 1
          calc ∑ j ∈ Finset.range m, evalPow1 (cols.getD j []) sx * t ^ j
              = ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range rows.length,
                  ((r1.getD i []).getD j 0 : ℝ) * sx ^ i * t ^ j := by
                apply Finset.sum_congr rfl; intro j hj
                have hj' := Finset.mem_range.mp hj
                unfold evalPow1
                rw [hcols_row j hj', Finset.sum_mul]
                apply Finset.sum_congr rfl; intro i hi
                have hi' := Finset.mem_range.mp hi
                have hent : (cols.getD j []).getD i 0 = (r1.getD i []).getD j 0 := by
                  simp [cols, Data.transposeInt, List.getD_eq_getElem?_getD,
                    List.getElem?_map, List.getElem?_range hj', List.getElem?_eq_getElem (by omega : i < r1.length)]
                rw [hent]
            _ = ∑ i ∈ Finset.range rows.length, evalPow1 (r1.getD i []) t * sx ^ i := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro i hi
                have hi' := Finset.mem_range.mp hi
                unfold evalPow1
                rw [hr1_row i hi', Finset.sum_mul]
                apply Finset.sum_congr rfl; intro j _; ring
      _ = (d1 : ℝ) ^ (rows.length - 1) * (d2 : ℝ) ^ (m - 1) *
            ∑ i ∈ Finset.range rows.length, evalPow1 (rows.getD i []) ty * sx ^ i := by
          rw [mul_assoc]; congr 1
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i hi
          have hi' := Finset.mem_range.mp hi
          have hr1i : r1.getD i [] = intPolyShift1 (rows.getD i []) y0 dy d2 := by
            simp [r1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi']
          rw [hr1i, evalPow1_intPolyShift1 hd2 t, hrect i hi']; ring

/-! ## 2. `P_prof` 到 `Data.profPow3` 的内核精确回连 -/

/-- 内核 `Data.chebTMat_ok` 推出的逐行幂基精确恒等式：`evalPow1 chebTMat[k] t = chebT k t`。 -/
theorem evalPow1_chebTMat (k : ℕ) (hk : k < 10) (t : ℝ) :
    evalPow1 (Data.chebTMat.getD k []) t = chebT k t := by
  have hok := Data.chebTMat_ok
  unfold Data.checkChebTMat at hok
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hok
  obtain ⟨⟨⟨⟨hlen, hrowlen⟩, hr0⟩, hr1⟩, hrec⟩ := hok
  have hrow10 : ∀ i < 10, (Data.chebTMat.getD i []).length = 10 := by
    intro i hi
    have hmem : Data.chebTMat[i]'(by omega) ∈ Data.chebTMat := List.getElem_mem (by omega)
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < Data.chebTMat.length)]
      using hrowlen _ hmem
  induction k using Nat.twoStepInduction with
  | zero =>
    unfold evalPow1; rw [hrow10 0 (by omega)]
    rw [Finset.sum_eq_single 0]
    · have h0 := hr0 0 (by omega); simp only [↓reduceIte] at h0
      simp only [chebT, pow_zero, mul_one]; exact_mod_cast h0
    · intro j hj hne
      have hj' := Finset.mem_range.mp hj
      have := hr0 j hj'
      simp [hne] at this
      simp [this]
    · simp
  | one =>
    unfold evalPow1; rw [hrow10 1 (by omega)]
    rw [Finset.sum_eq_single 1]
    · have h1 := hr1 1 (by omega); simp only [↓reduceIte] at h1
      have h1R : ((Data.chebTMat.getD 1 []).getD 1 0 : ℝ) = 1 := by exact_mod_cast h1
      simp only [chebT, pow_one, h1R, one_mul]
    · intro j hj hne
      have hj' := Finset.mem_range.mp hj
      have := hr1 j hj'
      simp [hne] at this
      simp [this]
    · simp
  | more k ih0 ih1 =>
    have ih0' := ih0 (by omega)
    have ih1' := ih1 (by omega)
    unfold evalPow1 at ih0' ih1' ⊢
    rw [hrow10 (k + 2) hk]
    simp only [chebT, ← ih0', ← ih1', hrow10 (k + 1) (by omega), hrow10 k (by omega)]
    have hsplit : ∑ j ∈ Finset.range 10, ((Data.chebTMat.getD (k + 2) []).getD j 0 : ℝ) * t ^ j =
        ∑ j ∈ Finset.range 10,
          (if j = 0 then (0 : ℝ) else 2 * ((Data.chebTMat.getD (k + 1) []).getD (j - 1) 0 : ℝ)) * t ^ j -
        ∑ j ∈ Finset.range 10, ((Data.chebTMat.getD k []).getD j 0 : ℝ) * t ^ j := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j hj
      have hj' := Finset.mem_range.mp hj
      have hkj := hrec k (by omega) j hj'
      by_cases hj0 : j = 0
      · subst hj0; simp at hkj ⊢; exact_mod_cast hkj
      · simp [hj0] at hkj ⊢; push_cast [hkj]; ring
    rw [hsplit]; congr 1
    -- ∑_{j=1}^9 2 * M[k+1][j-1] * t^j = 2 * t * ∑_{j=0}^9 M[k+1][j] * t^j (since M[k+1][9] = 0 for k < 8!)
    have hlast0 : (Data.chebTMat.getD (k + 1) []).getD 9 0 = 0 := by
      have hk8 : k < 8 := by omega
      interval_cases k <;> decide
    calc ∑ j ∈ Finset.range 10,
          (if j = 0 then (0 : ℝ) else 2 * ((Data.chebTMat.getD (k + 1) []).getD (j - 1) 0 : ℝ)) * t ^ j
        = ∑ j ∈ Finset.range 9, 2 * ((Data.chebTMat.getD (k + 1) []).getD j 0 : ℝ) * t ^ (j + 1) := by
          rw [show (10 : ℕ) = 9 + 1 from rfl, Finset.sum_range_succ']
          simp
      _ = 2 * t * ∑ j ∈ Finset.range 9, ((Data.chebTMat.getD (k + 1) []).getD j 0 : ℝ) * t ^ j := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [pow_succ]; ring
      _ = 2 * t * ∑ j ∈ Finset.range 10, ((Data.chebTMat.getD (k + 1) []).getD j 0 : ℝ) * t ^ j := by
          congr 1
          conv_rhs => rw [show (10 : ℕ) = 9 + 1 from rfl, Finset.sum_range_succ, hlast0]
          simp

/-- `evalPow1 (Data.chebToPow1 cs) t = ∑_{k=0}^9 cs[k] * chebT k t`。 -/
theorem evalPow1_chebToPow1 (cs : List Int) (t : ℝ) :
    evalPow1 (Data.chebToPow1 cs) t =
      ∑ k ∈ Finset.range 10, (cs.getD k 0 : ℝ) * chebT k t := by
  unfold evalPow1
  have hlen : (Data.chebToPow1 cs).length = 10 := by simp [Data.chebToPow1]
  rw [hlen]
  calc ∑ j ∈ Finset.range 10, ((Data.chebToPow1 cs).getD j 0 : ℝ) * t ^ j
      = ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
          (cs.getD k 0 : ℝ) * ((Data.chebTMat.getD k []).getD j 0 : ℝ) * t ^ j := by
        apply Finset.sum_congr rfl; intro j hj
        have hj' := Finset.mem_range.mp hj
        have hent : (Data.chebToPow1 cs).getD j 0 =
            ∑ k ∈ Finset.range 10, cs.getD k 0 * (Data.chebTMat.getD k []).getD j 0 := by
          simp only [Data.chebToPow1, List.getD_eq_getElem?_getD,
            List.getElem?_map, List.getElem?_range hj', Option.map_some, Option.getD_some]
          exact foldl_range_sum_int _ _
        rw [hent]; push_cast; rw [Finset.sum_mul]
    _ = ∑ k ∈ Finset.range 10, (cs.getD k 0 : ℝ) *
          ∑ j ∈ Finset.range 10, ((Data.chebTMat.getD k []).getD j 0 : ℝ) * t ^ j := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ = ∑ k ∈ Finset.range 10, (cs.getD k 0 : ℝ) * chebT k t := by
        apply Finset.sum_congr rfl; intro k hk
        have hlenk : (Data.chebTMat.getD k []).length = 10 := by
          have hok := Data.chebTMat_ok; unfold Data.checkChebTMat at hok
          simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hok
          have hk' := Finset.mem_range.mp hk
          have hlen10 : Data.chebTMat.length = 10 := hok.1.1.1.1
          have hmem : Data.chebTMat[k]'(by omega) ∈ Data.chebTMat := List.getElem_mem (by omega)
          simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < Data.chebTMat.length)]
            using hok.1.1.1.2 _ hmem
        rw [← evalPow1_chebTMat k (Finset.mem_range.mp hk) t]
        unfold evalPow1; rw [hlenk]

/-- `Data.profPow3` 为严格的 `10 × 10 × 10` 张量。 -/
theorem profPow3_shape :
    Data.profPow3.length = 10 ∧
    (∀ i < 10, (Data.profPow3.getD i []).length = 10 ∧
      ∀ j < 10, ((Data.profPow3.getD i []).getD j []).length = 10) := by
  have h : (Data.profPow3.length == 10 &&
    Data.profPow3.all (fun m => m.length == 10 && m.all (fun r => r.length == 10))) = true := by
    decide
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have hm := h.2 (Data.profPow3[i]'(by omega)) (List.getElem_mem (by omega))
  have hget : Data.profPow3.getD i [] = Data.profPow3[i]'(by omega) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < Data.profPow3.length)]
  rw [hget]
  refine ⟨hm.1, fun j hj => ?_⟩
  have hr := hm.2 ((Data.profPow3[i]'(by omega))[j]'(by omega)) (List.getElem_mem (by omega))
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j < (Data.profPow3[i]'(by omega)).length)]
    using hr

/-- **核心回连定理 1**：由内核 `Data.profPow3_ok` 与 `Data.chebTMat_ok` 无条件证毕
    `P_prof a g y = evalPow3 Data.profPow3 (1 - a/(π/2)) (g/(π/2)) y / profDen`。 -/
theorem P_prof_eq_evalPow3 (a g y : ℝ) :
    P_prof a g y =
      evalPow3 Data.profPow3 (1 - a / (π / 2)) (g / (π / 2)) y / (Data.profDen : ℝ) := by
  set ta := 1 - a / (π / 2)
  set tg := g / (π / 2)
  have hok := Data.profPow3_ok
  unfold Data.checkProfPow3Eq at hok
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hok
  set tmp := (List.range 10).map (Data.chebToPow3Slice Data.profCoef)
  have hslice_eval : ∀ i < 10,
      evalPow2 (tmp.getD i []) tg y =
        ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
          (profCoefAt i j k : ℝ) * chebT j tg * chebT k y := by
    intro i hi
    have hti : tmp.getD i [] = Data.chebToPow3Slice Data.profCoef i := by
      simp [tmp, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
    rw [hti]; unfold Data.chebToPow3Slice
    set mat := Data.profCoef.getD i []
    set m1 := mat.map Data.chebToPow1
    have hmat_len : mat.length = 10 := by
      have : Data.profCoef.all (fun m => m.length == 10) = true := by decide
      have hlen : Data.profCoef.length = 10 := by decide
      have hmem := List.all_eq_true.mp this (Data.profCoef[i]'(by omega)) (List.getElem_mem (by omega))
      simp only [beq_iff_eq] at hmem
      simpa [mat, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < Data.profCoef.length)]
        using hmem
    have hm1_len : m1.length = 10 := by simp [m1, hmat_len]
    set col_t := (Data.transposeInt 10 m1).map Data.chebToPow1
    have hcolt_len : col_t.length = 10 := by simp [col_t, Data.transposeInt]
    unfold evalPow2
    have hlen_out : (Data.transposeInt 10 col_t).length = 10 := by simp [Data.transposeInt]
    rw [hlen_out]
    calc ∑ j ∈ Finset.range 10, evalPow1 ((Data.transposeInt 10 col_t).getD j []) y * tg ^ j
        = ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
            ((col_t.getD k []).getD j 0 : ℝ) * y ^ k * tg ^ j := by
          apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_range.mp hj
          unfold evalPow1
          have hrl : ((Data.transposeInt 10 col_t).getD j []).length = 10 := by
            simp [Data.transposeInt, hcolt_len, List.getD_eq_getElem?_getD,
              List.getElem?_map, List.getElem?_range hj']
          rw [hrl, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k hk
          have hk' := Finset.mem_range.mp hk
          have hent : ((Data.transposeInt 10 col_t).getD j []).getD k 0 = (col_t.getD k []).getD j 0 := by
            simp [Data.transposeInt, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hj', List.getElem?_eq_getElem (by omega : k < col_t.length)]
          rw [hent]
      _ = ∑ k ∈ Finset.range 10, evalPow1 (col_t.getD k []) tg * y ^ k := by
          rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro k _
          unfold evalPow1
          have hcl : (col_t.getD k []).length = 10 := by
            by_cases hk : k < 10
            · simp [col_t, Data.transposeInt, Data.chebToPow1, List.getD_eq_getElem?_getD,
                List.getElem?_map, List.getElem?_range hk]
            · simp at *; omega
          rw [hcl, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j _; ring
      _ = ∑ k ∈ Finset.range 10, (∑ j ∈ Finset.range 10,
            ((m1.getD j []).getD k 0 : ℝ) * chebT j tg) * y ^ k := by
          apply Finset.sum_congr rfl; intro k hk
          have hk' := Finset.mem_range.mp hk
          have hck : col_t.getD k [] = Data.chebToPow1 ((Data.transposeInt 10 m1).getD k []) := by
            simp [col_t, Data.transposeInt, List.getD_eq_getElem?_getD,
              List.getElem?_map, List.getElem?_range hk']
          rw [hck, evalPow1_chebToPow1]; congr 1
          apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_range.mp hj
          have hent : ((Data.transposeInt 10 m1).getD k []).getD j 0 = (m1.getD j []).getD k 0 := by
            simp [Data.transposeInt, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_range hk', List.getElem?_eq_getElem (by omega : j < m1.length)]
          rw [hent]
      _ = ∑ j ∈ Finset.range 10, chebT j tg * evalPow1 (m1.getD j []) y := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_range.mp hj
          unfold evalPow1
          have hml : (m1.getD j []).length = 10 := by
            simp [m1, Data.chebToPow1, List.getD_eq_getElem?_getD,
              List.getElem?_map, List.getElem?_eq_getElem (by omega : j < mat.length)]
          rw [hml, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _; ring
      _ = ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
            (profCoefAt i j k : ℝ) * chebT j tg * chebT k y := by
          apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_range.mp hj
          have hmj : m1.getD j [] = Data.chebToPow1 (mat.getD j []) := by
            simp [m1, List.getD_eq_getElem?_getD, List.getElem?_map,
              List.getElem?_eq_getElem (by omega : j < mat.length)]
          rw [hmj, evalPow1_chebToPow1, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro k _
          simp only [profCoefAt, mat]; ring
  have hpow_eq : evalPow3 Data.profPow3 ta tg y =
      ∑ i ∈ Finset.range 10, evalPow2 (tmp.getD i []) tg y * chebT i ta := by
    have ⟨hl0, hl12⟩ := profPow3_shape
    unfold evalPow3; rw [hl0]
    calc ∑ i ∈ Finset.range 10, evalPow2 (Data.profPow3.getD i []) tg y * ta ^ i
        = ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
            evalPow1 (Data.profPow3.map (fun mat => (mat.getD j []).getD k 0)) ta * tg ^ j * y ^ k := by
          trans ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
              (((Data.profPow3.getD i []).getD j []).getD k 0 : ℝ) * ta ^ i * tg ^ j * y ^ k
          · apply Finset.sum_congr rfl; intro i hi
            have hi' := Finset.mem_range.mp hi
            unfold evalPow2 evalPow1
            rw [(hl12 i hi').1, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro j hj
            have hj' := Finset.mem_range.mp hj
            rw [(hl12 i hi').2 j hj', Finset.sum_mul, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro k _; ring
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro k _
          unfold evalPow1
          have hml : (Data.profPow3.map (fun mat => (mat.getD j []).getD k 0)).length = 10 := by
            simp [hl0]
          rw [hml, Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i hi
          have hi' := Finset.mem_range.mp hi
          simp [List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by omega : i < Data.profPow3.length)]
      _ = ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
            (∑ i ∈ Finset.range 10, (((tmp.getD i []).getD j []).getD k 0 : ℝ) * chebT i ta) * tg ^ j * y ^ k := by
          apply Finset.sum_congr rfl; intro j hj
          apply Finset.sum_congr rfl; intro k hk
          have heqjk := hok j (Finset.mem_range.mp hj) k (Finset.mem_range.mp hk)
          rw [← heqjk, evalPow1_chebToPow1]
          congr 2
      _ = ∑ i ∈ Finset.range 10, evalPow2 (tmp.getD i []) tg y * chebT i ta := by
          simp_rw [Finset.sum_mul]
          trans ∑ j ∈ Finset.range 10, ∑ i ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
              (((tmp.getD i []).getD j []).getD k 0 : ℝ) * chebT i ta * tg ^ j * y ^ k
          · apply Finset.sum_congr rfl; intro j _; exact Finset.sum_comm
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i hi
          have hi' := Finset.mem_range.mp hi
          have htl : (tmp.getD i []).length = 10 := by
            simp [tmp, Data.chebToPow3Slice, Data.transposeInt, List.getD_eq_getElem?_getD,
              List.getElem?_map, List.getElem?_range hi']
          unfold evalPow2 evalPow1
          rw [htl, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_range.mp hj
          have hrl : ((tmp.getD i []).getD j []).length = 10 := by
            simp [tmp, Data.chebToPow3Slice, Data.transposeInt, List.getD_eq_getElem?_getD,
              List.getElem?_map, List.getElem?_range hi', List.getElem?_range hj']
          rw [hrl, Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _; ring
  rw [hpow_eq]; unfold P_prof
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro i hi
  rw [hslice_eval i (Finset.mem_range.mp hi), Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_mul, Finset.sum_div]
  apply Finset.sum_congr rfl; intro k _; ring

/-- `Data.profPow3` 对 `t_a`（第 0 轴）的精确整数偏导张量 `9 × 10 × 10`。 -/
def dP_dtaPow3 : List (List (List Int)) :=
  (List.range 9).map (fun i =>
    (Data.profPow3.getD (i + 1) []).map (fun row =>
      row.map (fun v => (Int.ofNat (i + 1)) * v)))

/-- `dP_dtaPow3` 形状为 `9 × 10 × 10`。 -/
theorem dP_dtaPow3_shape :
    dP_dtaPow3.length = 9 ∧
    (∀ i < 9, (dP_dtaPow3.getD i []).length = 10 ∧
      ∀ j < 10, ((dP_dtaPow3.getD i []).getD j []).length = 10) := by
  have ⟨_, h12⟩ := profPow3_shape
  refine ⟨by simp [dP_dtaPow3], fun i hi => ?_⟩
  have h1 := (h12 (i + 1) (by omega)).1
  have h2 := (h12 (i + 1) (by omega)).2
  have hgi : dP_dtaPow3.getD i [] = (Data.profPow3.getD (i + 1) []).map
      (fun row => row.map (fun v => (Int.ofNat (i + 1)) * v)) := by
    simp [dP_dtaPow3, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  rw [hgi]
  refine ⟨by rw [List.length_map]; exact h1, fun j hj => ?_⟩
  have hj_lt : j < (Data.profPow3.getD (i + 1) []).length := by omega
  have hj2 := h2 j hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj_lt]
  simp only [Option.map_some, Option.getD_some, List.length_map]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt, Option.getD_some] at hj2
  exact hj2

private theorem evalPow2_map_scale (M : List (List Int)) (c : Int) (x y : ℝ) :
    evalPow2 (M.map (fun row => row.map (fun v => c * v))) x y =
      (c : ℝ) * evalPow2 M x y := by
  unfold evalPow2
  rw [List.length_map, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj', Option.map_some, Option.getD_some]
  rw [show M.getD j [] = M[j] by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']]
  unfold evalPow1; rw [List.length_map]
  rw [← mul_assoc, Finset.mul_sum]; congr 1
  apply Finset.sum_congr rfl; intro k hk
  have hk' := Finset.mem_range.mp hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk', Option.map_some, Option.getD_some]
  rw [show M[j].getD k 0 = M[j][k] by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']]
  push_cast; ring

private theorem hasDerivAt_evalPow3_ta (P : List (List (List Int))) (x y ta : ℝ) :
    HasDerivAt (fun t : ℝ => evalPow3 P t x y)
      (evalPow3 ((List.range (P.length - 1)).map (fun i =>
        (P.getD (i + 1) []).map (fun row => row.map (fun v => (Int.ofNat (i + 1)) * v)))) ta x y) ta := by
  cases P with
  | nil => simpa [evalPow3] using hasDerivAt_const ta (0 : ℝ)
  | cons m0 rest =>
    set Q := m0 :: rest
    have hsum : HasDerivAt (fun t : ℝ =>
        ∑ i ∈ Finset.range Q.length, evalPow2 (Q.getD i []) x y * t ^ i)
        (∑ i ∈ Finset.range Q.length,
          evalPow2 (Q.getD i []) x y * ((i : ℝ) * ta ^ (i - 1))) ta :=
      HasDerivAt.fun_sum (u := Finset.range Q.length)
        (fun i _ => (hasDerivAt_pow i ta).const_mul (evalPow2 (Q.getD i []) x y))
    have hdeq : ∑ i ∈ Finset.range Q.length,
          evalPow2 (Q.getD i []) x y * ((i : ℝ) * ta ^ (i - 1)) =
        evalPow3 ((List.range (Q.length - 1)).map (fun i =>
          (Q.getD (i + 1) []).map (fun row => row.map (fun v => (Int.ofNat (i + 1)) * v)))) ta x y := by
      unfold evalPow3
      rw [List.length_map, List.length_range]
      rw [show Q.length = (Q.length - 1) + 1 by simp [Q], Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.mp hi
      have hlen_m : (Q.length - 1 + 1 - 1) = Q.length - 1 := by omega
      have hget : ((List.range (Q.length - 1)).map (fun i =>
          (Q.getD (i + 1) []).map (fun row => row.map (fun v => (Int.ofNat (i + 1)) * v)))).getD i [] =
          (Q.getD (i + 1) []).map (fun row => row.map (fun v => (Int.ofNat (i + 1)) * v)) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi',
            Option.map_some, Option.getD_some]
      rw [hlen_m, hget, evalPow2_map_scale, Nat.add_sub_cancel, Int.ofNat_eq_natCast]
      push_cast; ring
    exact hdeq ▸ hsum

/-- `P_prof` 关于 `a` 的精确导数：`-(evalPow3 dP_dtaPow3 ta tg y) / (profDen * (π/2))`。 -/
theorem hasDerivAt_P_prof_a (a g y : ℝ) :
    HasDerivAt (fun u : ℝ => P_prof u g y)
      (-(evalPow3 dP_dtaPow3 (1 - a / (π / 2)) (g / (π / 2)) y /
        ((Data.profDen : ℝ) * (π / 2)))) a := by
  have hfun : (fun u : ℝ => P_prof u g y) =
      (fun u : ℝ => evalPow3 Data.profPow3 (1 - u / (π / 2)) (g / (π / 2)) y /
        (Data.profDen : ℝ)) := funext (fun u => P_prof_eq_evalPow3 u g y)
  rw [hfun]
  have hta : HasDerivAt (fun u : ℝ => 1 - u / (π / 2)) (-(1 / (π / 2))) a := by
    have hd := (hasDerivAt_const a (1 : ℝ)).fun_sub ((hasDerivAt_id a).div_const (π / 2))
    simpa [id_def] using hd
  have hpoly : HasDerivAt (fun t : ℝ => evalPow3 Data.profPow3 t (g / (π / 2)) y)
      (evalPow3 dP_dtaPow3 (1 - a / (π / 2)) (g / (π / 2)) y) (1 - a / (π / 2)) := by
    have h := hasDerivAt_evalPow3_ta Data.profPow3 (g / (π / 2)) y (1 - a / (π / 2))
    have hl0 : Data.profPow3.length - 1 = 9 := by rw [profPow3_shape.1]
    rw [hl0] at h
    exact h
  have hd := (hpoly.comp a hta).div_const (Data.profDen : ℝ)
  have hfn_eq : (fun x : ℝ => ((fun t : ℝ => evalPow3 Data.profPow3 t (g / (π / 2)) y) ∘
      (fun u : ℝ => 1 - u / (π / 2))) x / (Data.profDen : ℝ)) =
      (fun u : ℝ => evalPow3 Data.profPow3 (1 - u / (π / 2)) (g / (π / 2)) y / (Data.profDen : ℝ)) := rfl
  rw [hfn_eq] at hd
  exact (show evalPow3 dP_dtaPow3 (1 - a / (π / 2)) (g / (π / 2)) y * -(1 / (π / 2)) / (Data.profDen : ℝ) =
      -(evalPow3 dP_dtaPow3 (1 - a / (π / 2)) (g / (π / 2)) y / ((Data.profDen : ℝ) * (π / 2))) by ring) ▸ hd

/-- `dP_dtaPow3` 沿第 1 轴（`t_g`）的 `L¹` 导数界整数分子（分母为 `profDen`）。 -/
def absD2Num : Nat :=
  (List.range 9).foldl (fun s1 i =>
    s1 + (List.range 10).foldl (fun s2 j =>
      s2 + (List.range 10).foldl (fun s3 k =>
        s3 + j * (((dP_dtaPow3.getD i []).getD j []).getD k 0).natAbs) 0) 0) 0

private theorem abs_pow_sub_pow_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (j : ℕ) :
    |x ^ j - y ^ j| ≤ (j : ℝ) * |x - y| := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsplit : x ^ (j + 1) - y ^ (j + 1) = x * (x ^ j - y ^ j) + (x - y) * y ^ j := by ring
    calc |x ^ (j + 1) - y ^ (j + 1)|
        = |x * (x ^ j - y ^ j) + (x - y) * y ^ j| := by rw [hsplit]
      _ ≤ |x * (x ^ j - y ^ j)| + |(x - y) * y ^ j| := abs_add_le _ _
      _ = |x| * |x ^ j - y ^ j| + |x - y| * |y| ^ j := by
          rw [abs_mul, abs_mul, abs_pow]
      _ ≤ 1 * ((j : ℝ) * |x - y|) + |x - y| * 1 ^ j := by
          gcongr
      _ = ((j + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring

/-- `evalPow3 dP_dtaPow3 ta tg y` 对 `tg ∈ [-1, 1]` 的精确 Lipschitz 界（`ta, y ∈ [0, 1]`）。 -/
theorem dP_dtaPow3_lipschitz_tg {ta y tg tg0 : ℝ}
    (hta : ta ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (htg : |tg| ≤ 1) (htg0 : |tg0| ≤ 1) :
    |evalPow3 dP_dtaPow3 ta tg y - evalPow3 dP_dtaPow3 ta tg0 y| ≤
      (absD2Num : ℝ) * |tg - tg0| := by
  have ⟨hl0, hl12⟩ := dP_dtaPow3_shape
  have habs_eq : (absD2Num : ℝ) =
      ∑ i ∈ Finset.range 9, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
        (j : ℝ) * |(((dP_dtaPow3.getD i []).getD j []).getD k 0 : ℝ)| := by
    unfold absD2Num
    rw [foldl_range_sum_nat]; push_cast
    apply Finset.sum_congr rfl; intro i _
    rw [foldl_range_sum_nat]; push_cast
    apply Finset.sum_congr rfl; intro j _
    rw [foldl_range_sum_nat]; push_cast
    apply Finset.sum_congr rfl; intro k _
    congr 1
    set z : Int := ((dP_dtaPow3.getD i []).getD j []).getD k 0
    have hzR : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
      cases z with
      | ofNat n => simp
      | negSucc n =>
        simp only [Int.natAbs_negSucc, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
        have hneg : -((n : ℝ) + 1) < 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        rw [abs_of_neg hneg]; push_cast; ring
    exact hzR
  unfold evalPow3; rw [hl0, ← Finset.sum_sub_distrib, habs_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  have h1 : evalPow2 (dP_dtaPow3.getD i []) tg y * ta ^ i -
      evalPow2 (dP_dtaPow3.getD i []) tg0 y * ta ^ i =
      (evalPow2 (dP_dtaPow3.getD i []) tg y - evalPow2 (dP_dtaPow3.getD i []) tg0 y) * ta ^ i := by ring
  rw [h1, abs_mul, abs_of_nonneg (pow_nonneg hta.1 i)]
  have hta_le : ta ^ i ≤ 1 := pow_le_one₀ hta.1 hta.2
  calc |evalPow2 (dP_dtaPow3.getD i []) tg y - evalPow2 (dP_dtaPow3.getD i []) tg0 y| * ta ^ i
      ≤ |evalPow2 (dP_dtaPow3.getD i []) tg y - evalPow2 (dP_dtaPow3.getD i []) tg0 y| * 1 := by
        gcongr
    _ = |∑ j ∈ Finset.range 10, evalPow1 ((dP_dtaPow3.getD i []).getD j []) y * (tg ^ j - tg0 ^ j)| := by
        rw [mul_one]; congr 1
        unfold evalPow2; rw [(hl12 i hi').1, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ ∑ j ∈ Finset.range 10,
          |evalPow1 ((dP_dtaPow3.getD i []).getD j []) y| * |tg ^ j - tg0 ^ j| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by rw [abs_mul])
    _ ≤ ∑ j ∈ Finset.range 10,
          (∑ k ∈ Finset.range 10, |(((dP_dtaPow3.getD i []).getD j []).getD k 0 : ℝ)|) *
          ((j : ℝ) * |tg - tg0|) := by
        apply Finset.sum_le_sum; intro j hj
        have hj' := Finset.mem_range.mp hj
        have hpow := abs_pow_sub_pow_le htg htg0 j
        have heval : |evalPow1 ((dP_dtaPow3.getD i []).getD j []) y| ≤
            ∑ k ∈ Finset.range 10, |(((dP_dtaPow3.getD i []).getD j []).getD k 0 : ℝ)| := by
          unfold evalPow1; rw [(hl12 i hi').2 j hj']
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul, abs_of_nonneg (pow_nonneg hy.1 k)]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hy.1 hy.2)
        gcongr
    _ = (∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
          (j : ℝ) * |(((dP_dtaPow3.getD i []).getD j []).getD k 0 : ℝ)|) * |tg - tg0| := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _; ring

/-! ## 3. 19 个 `P_a` 证书盒的核内逐系数回连与覆盖 -/

/-- 将 `dP_dtaPow3` 在第 1 轴（`t_g`）代入 `tg_n / tg_d`，返回整数矩阵（分母为 `profDen * tg_d^9`）。 -/
def dP_evalAxis1Int (tg_n : Int) (tg_d : Nat) : List (List Int) :=
  dP_dtaPow3.map (fun mat =>
    (List.range 10).map (fun k =>
      (List.range 10).foldl (fun acc j =>
        acc + ((mat.getD j []).getD k 0) * (tg_n ^ j) * (Int.ofNat (tg_d ^ (9 - j)))) 0))

theorem dP_evalAxis1Int_shape (tg_n : Int) (tg_d : Nat) :
    (dP_evalAxis1Int tg_n tg_d).length = 9 ∧
    ∀ i < 9, ((dP_evalAxis1Int tg_n tg_d).getD i []).length = 10 := by
  have ⟨hl0, _⟩ := dP_dtaPow3_shape
  refine ⟨by simp [dP_evalAxis1Int, hl0], fun i hi => ?_⟩
  simp [dP_evalAxis1Int, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by omega : i < dP_dtaPow3.length)]

theorem evalPow2_dP_evalAxis1Int {tg_n : Int} {tg_d : Nat} (hd : 0 < tg_d) (ta y : ℝ) :
    evalPow2 (dP_evalAxis1Int tg_n tg_d) ta y =
      (tg_d : ℝ) ^ 9 * evalPow3 dP_dtaPow3 ta ((tg_n : ℝ) / (tg_d : ℝ)) y := by
  have ⟨hl0, hl12⟩ := dP_dtaPow3_shape
  have hdR : (tg_d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  unfold evalPow2 evalPow3
  rw [(dP_evalAxis1Int_shape tg_n tg_d).1, hl0, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i hi
  have hi' := Finset.mem_range.mp hi
  have hrow_len := (dP_evalAxis1Int_shape tg_n tg_d).2 i hi'
  unfold evalPow2 evalPow1
  rw [hrow_len, (hl12 i hi').1]
  rw [show (tg_d : ℝ) ^ 9 *
      ((∑ j ∈ Finset.range 10,
        (∑ k ∈ Finset.range ((dP_dtaPow3.getD i []).getD j []).length,
          ((((dP_dtaPow3.getD i []).getD j []).getD k 0 : Int) : ℝ) * y ^ k) *
          ((tg_n : ℝ) / (tg_d : ℝ)) ^ j) * ta ^ i) =
    ((tg_d : ℝ) ^ 9 * ∑ j ∈ Finset.range 10,
      (∑ k ∈ Finset.range 10,
        ((((dP_dtaPow3.getD i []).getD j []).getD k 0 : Int) : ℝ) * y ^ k) *
        ((tg_n : ℝ) / (tg_d : ℝ)) ^ j) * ta ^ i by
    rw [← mul_assoc]; congr 2
    apply Finset.sum_congr rfl; intro j hj
    rw [(hl12 i hi').2 j (Finset.mem_range.mp hj)]]
  congr 1
  calc ∑ k ∈ Finset.range 10, (((dP_evalAxis1Int tg_n tg_d).getD i []).getD k 0 : ℝ) * y ^ k
      = ∑ k ∈ Finset.range 10, ∑ j ∈ Finset.range 10,
          ((((dP_dtaPow3.getD i []).getD j []).getD k 0 : Int) : ℝ) *
            (tg_n : ℝ) ^ j * (tg_d : ℝ) ^ (9 - j) * y ^ k := by
        apply Finset.sum_congr rfl; intro k hk
        have hk' := Finset.mem_range.mp hk
        have hent : ((dP_evalAxis1Int tg_n tg_d).getD i []).getD k 0 =
            ∑ j ∈ Finset.range 10,
              (((dP_dtaPow3.getD i []).getD j []).getD k 0) * (tg_n ^ j) *
                (Int.ofNat (tg_d ^ (9 - j))) := by
          simp only [dP_evalAxis1Int, List.getD_eq_getElem?_getD, List.getElem?_map,
            List.getElem?_eq_getElem (by omega : i < dP_dtaPow3.length),
            List.getElem?_range hk', Option.map_some, Option.getD_some]
          exact foldl_range_sum_int _ _
        rw [hent]; push_cast; rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        rw [Int.ofNat_eq_natCast]; push_cast; ring
    _ = (tg_d : ℝ) ^ 9 * ∑ j ∈ Finset.range 10,
          (∑ k ∈ Finset.range 10,
            ((((dP_dtaPow3.getD i []).getD j []).getD k 0 : Int) : ℝ) * y ^ k) *
            ((tg_n : ℝ) / (tg_d : ℝ)) ^ j := by
        rw [Finset.sum_comm, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro j hj
        have hj_le : j ≤ 9 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        rw [div_pow]
        have hpow : (tg_d : ℝ) ^ 9 = (tg_d : ℝ) ^ (9 - j) * (tg_d : ℝ) ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hj_le]
        rw [hpow]; field_simp [hdR]

/-- 将 `dP_dtaPow3` 在第 2 轴（`y`）代入 `y_n / y_d`，返回整数矩阵（分母为 `profDen * y_d^9`）。 -/
def dP_evalAxis2Int (y_n : Int) (y_d : Nat) : List (List Int) :=
  dP_dtaPow3.map (fun mat =>
    mat.map (fun row =>
      (List.range 10).foldl (fun acc k =>
        acc + row.getD k 0 * (y_n ^ k) * (Int.ofNat (y_d ^ (9 - k)))) 0))

theorem dP_evalAxis2Int_shape (y_n : Int) (y_d : Nat) :
    (dP_evalAxis2Int y_n y_d).length = 9 ∧
    ∀ i < 9, ((dP_evalAxis2Int y_n y_d).getD i []).length = 10 := by
  have ⟨hl0, hl12⟩ := dP_dtaPow3_shape
  refine ⟨by simp [dP_evalAxis2Int, hl0], fun i hi => ?_⟩
  have h1 := (hl12 i hi).1
  simp only [dP_evalAxis2Int, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem (by omega : i < dP_dtaPow3.length), Option.map_some, Option.getD_some,
    List.length_map]
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < dP_dtaPow3.length)] using h1

theorem evalPow2_dP_evalAxis2Int {y_n : Int} {y_d : Nat} (hd : 0 < y_d) (ta tg : ℝ) :
    evalPow2 (dP_evalAxis2Int y_n y_d) ta tg =
      (y_d : ℝ) ^ 9 * evalPow3 dP_dtaPow3 ta tg ((y_n : ℝ) / (y_d : ℝ)) := by
  have ⟨hl0, hl12⟩ := dP_dtaPow3_shape
  have hdR : (y_d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  unfold evalPow2 evalPow3
  rw [(dP_evalAxis2Int_shape y_n y_d).1, hl0, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i hi
  have hi' := Finset.mem_range.mp hi
  unfold evalPow2 evalPow1
  rw [(dP_evalAxis2Int_shape y_n y_d).2 i hi', (hl12 i hi').1]
  rw [show (y_d : ℝ) ^ 9 *
      ((∑ j ∈ Finset.range 10,
        (∑ k ∈ Finset.range ((dP_dtaPow3.getD i []).getD j []).length,
          ((((dP_dtaPow3.getD i []).getD j []).getD k 0 : Int) : ℝ) *
            ((y_n : ℝ) / (y_d : ℝ)) ^ k) * tg ^ j) * ta ^ i) =
    (∑ j ∈ Finset.range 10,
      ((y_d : ℝ) ^ 9 * ∑ k ∈ Finset.range 10,
        ((((dP_dtaPow3.getD i []).getD j []).getD k 0 : Int) : ℝ) *
          ((y_n : ℝ) / (y_d : ℝ)) ^ k) * tg ^ j) * ta ^ i by
    rw [← mul_assoc, Finset.mul_sum]; congr 1
    apply Finset.sum_congr rfl; intro j hj
    rw [(hl12 i hi').2 j (Finset.mem_range.mp hj)]; ring]
  congr 1; apply Finset.sum_congr rfl; intro j hj
  have hj' := Finset.mem_range.mp hj
  congr 1
  have hent : ((dP_evalAxis2Int y_n y_d).getD i []).getD j 0 =
      ∑ k ∈ Finset.range 10,
        (((dP_dtaPow3.getD i []).getD j []).getD k 0) * (y_n ^ k) *
          (Int.ofNat (y_d ^ (9 - k))) := by
    have hj_lt : j < (dP_dtaPow3.getD i []).length := by rw [(hl12 i hi').1]; exact hj'
    simp only [dP_evalAxis2Int, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (by omega : i < dP_dtaPow3.length),
      Option.map_some, Option.getD_some]
    rw [List.getElem?_eq_getElem (by simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < dP_dtaPow3.length)] using hj_lt)]
    simp only [Option.map_some, Option.getD_some]
    exact foldl_range_sum_int _ _
  rw [hent]; push_cast; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro k hk
  have hk_le : k ≤ 9 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [Int.ofNat_eq_natCast]; push_cast; rw [div_pow]
  have hpow : (y_d : ℝ) ^ 9 = (y_d : ℝ) ^ (9 - k) * (y_d : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk_le]
  rw [hpow]; field_simp [hdR]

/-- 单个 `Box2Cert` 对整数矩阵 `P2`（分母 `baseDen`）减去常数误差 `errN / errD` 的纯内核校验。 -/
def checkBox2ExactLink (P2 : List (List Int)) (baseDen : Nat)
    (errN : Nat) (errD : Nat) (b : Data.Box2Cert) : Bool :=
  let d1 := b.a0.2 * b.a1.2
  let x0 := b.a0.1 * (Int.ofNat b.a1.2)
  let dx := b.a1.1 * (Int.ofNat b.a0.2) - x0
  let d2 := b.b0.2 * b.b1.2
  let y0 := b.b0.1 * (Int.ofNat b.b1.2)
  let dy := b.b1.1 * (Int.ofNat b.b0.2) - y0
  let Q := intPolyShift2 P2 x0 dx d1 y0 dy d2
  let dQ := baseDen * (d1 ^ 8) * (d2 ^ 9)
  let dTot := dQ * errD
  let rows := max b.poly.length Q.length
  (d1 > 0) && (d2 > 0) && (baseDen > 0) && (errD > 0) && (b.scale > 0) &&
  (List.range rows).all (fun i =>
    let cols := max (b.poly.getD i []).length (Q.getD i []).length
    (List.range cols).all (fun j =>
      let qij := (Q.getD i []).getD j 0 * (Int.ofNat errD) -
        (if i == 0 && j == 0 then (Int.ofNat (errN * dQ)) else 0)
      ((b.poly.getD i []).getD j 0) * (Int.ofNat dTot) ≤ qij * (Int.ofNat b.scale)))

/-- `checkBox2ExactLink` 的实数可靠性定理：
    若 `b.poly` 正性已证且通过逐系数比对，则在整个物理盒 `[a0, a1] × [b0, b1]` 上
    `errN / errD < evalPow2 P2 ta y / baseDen`。 -/
theorem box2ExactLink_sound {P2 : List (List Int)} {baseDen errN errD : Nat} {b : Data.Box2Cert}
    (hrect : P2.length = 9 ∧ ∀ i < 9, (P2.getD i []).length = 10)
    (hlink : checkBox2ExactLink P2 baseDen errN errD b = true)
    (hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 < evalPow2 b.poly s t)
    {x y : ℝ}
    (hx : x ∈ Icc ((b.a0.1 : ℝ) / (b.a0.2 : ℝ)) ((b.a1.1 : ℝ) / (b.a1.2 : ℝ)))
    (hy : y ∈ Icc ((b.b0.1 : ℝ) / (b.b0.2 : ℝ)) ((b.b1.1 : ℝ) / (b.b1.2 : ℝ)))
    (ha0d : 0 < b.a0.2) (ha1d : 0 < b.a1.2) (hb0d : 0 < b.b0.2) (hb1d : 0 < b.b1.2)
    (hx_lt : (b.a0.1 : ℝ) / (b.a0.2 : ℝ) < (b.a1.1 : ℝ) / (b.a1.2 : ℝ))
    (hy_lt : (b.b0.1 : ℝ) / (b.b0.2 : ℝ) < (b.b1.1 : ℝ) / (b.b1.2 : ℝ)) :
    (errN : ℝ) / (errD : ℝ) < evalPow2 P2 x y / (baseDen : ℝ) := by
  unfold checkBox2ExactLink at hlink
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hlink
  obtain ⟨⟨⟨⟨⟨hd1, hd2⟩, hbd⟩, hed⟩, hsc⟩, hcoeff⟩ := hlink
  set a0R : ℝ := (b.a0.1 : ℝ) / (b.a0.2 : ℝ)
  set a1R : ℝ := (b.a1.1 : ℝ) / (b.a1.2 : ℝ)
  set b0R : ℝ := (b.b0.1 : ℝ) / (b.b0.2 : ℝ)
  set b1R : ℝ := (b.b1.1 : ℝ) / (b.b1.2 : ℝ)
  set s : ℝ := (x - a0R) / (a1R - a0R)
  set t : ℝ := (y - b0R) / (b1R - b0R)
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx_lt.le)
  have hs1 : s ≤ 1 := (div_le_one (sub_pos.mpr hx_lt)).mpr (sub_le_sub_right hx.2 a0R)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hy_lt.le)
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hy_lt)).mpr (sub_le_sub_right hy.2 b0R)
  set d1 : Nat := b.a0.2 * b.a1.2
  set x0 : Int := b.a0.1 * (Int.ofNat b.a1.2)
  set dx : Int := b.a1.1 * (Int.ofNat b.a0.2) - x0
  set d2 : Nat := b.b0.2 * b.b1.2
  set y0 : Int := b.b0.1 * (Int.ofNat b.b1.2)
  set dy : Int := b.b1.1 * (Int.ofNat b.b0.2) - y0
  set Q := intPolyShift2 P2 x0 dx d1 y0 dy d2
  set dQ : Nat := baseDen * (d1 ^ 8) * (d2 ^ 9)
  set dTot : Nat := dQ * errD
  have hle : evalPow2 b.poly s t / (b.scale : ℝ) ≤
      evalPow2 Q s t / (dQ : ℝ) - (errN : ℝ) / (errD : ℝ) := by
    have hdQR : (0 : ℝ) < (dQ : ℝ) := by positivity
    have hdTotR : (0 : ℝ) < (dTot : ℝ) := by positivity
    have hedR : (0 : ℝ) < (errD : ℝ) := Nat.cast_pos.mpr hed
    have hscR : (0 : ℝ) < (b.scale : ℝ) := Nat.cast_pos.mpr hsc
    have hsub_eq : evalPow2 Q s t / (dQ : ℝ) - (errN : ℝ) / (errD : ℝ) =
        (evalPow2 Q s t * (errD : ℝ) - (errN : ℝ) * (dQ : ℝ)) / (dTot : ℝ) := by
      simp only [dTot, Nat.cast_mul]; field_simp [hdQR.ne', hedR.ne']
    rw [hsub_eq, div_le_div_iff₀ hscR hdTotR]
    have hA : evalPow2 b.poly s t = ∑ i ∈ Finset.range (max b.poly.length Q.length),
        evalPow1 (b.poly.getD i []) t * s ^ i := by
      unfold evalPow2
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) ?_
      intro i _ hi
      have hge : b.poly.length ≤ i := by simpa [Finset.mem_range] using hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, evalPow1]
    have hB : evalPow2 Q s t = ∑ i ∈ Finset.range (max b.poly.length Q.length),
        evalPow1 (Q.getD i []) t * s ^ i := by
      unfold evalPow2
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) ?_
      intro i _ hi
      have hge : Q.length ≤ i := by simpa [Finset.mem_range] using hi
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, evalPow1]
    rw [hA, hB, Finset.sum_mul, Finset.sum_mul]
    have hconst : (errN : ℝ) * (dQ : ℝ) =
        ∑ i ∈ Finset.range (max b.poly.length Q.length),
          (if i = 0 then (errN : ℝ) * (dQ : ℝ) else 0) * s ^ i := by
      by_cases h0 : 0 < max b.poly.length Q.length
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro i _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_range.mpr h0) h
      · have hQlen : Q.length = 9 := by simp [Q, intPolyShift2_length, hrect.1]
        omega
    rw [hconst, ← Finset.sum_sub_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    set cols := max (b.poly.getD i []).length (Q.getD i []).length
    have hcols_pos : 0 < cols ∨ (b.poly.getD i [] = [] ∧ Q.getD i [] = []) := by
      by_cases h : 0 < cols
      · exact Or.inl h
      · right; constructor <;> (apply List.eq_nil_of_length_eq_zero; omega)
    have hinner : evalPow1 (b.poly.getD i []) t * (dTot : ℝ) ≤
        (evalPow1 (Q.getD i []) t * (errD : ℝ) -
          (if i = 0 then (errN : ℝ) * (dQ : ℝ) else 0)) * (b.scale : ℝ) := by
      rw [evalPow1_eq_sum_of_le (b.poly.getD i []) (n := cols) (le_max_left _ _),
          evalPow1_eq_sum_of_le (Q.getD i []) (n := cols) (le_max_right _ _)]
      rw [Finset.sum_mul, Finset.sum_mul]
      by_cases hi0 : i = 0
      · subst hi0
        have h0_lt : 0 < cols := by
          rcases hcols_pos with hp | ⟨_, hQn⟩
          · exact hp
          · have hQ0 : (Q.getD 0 []).length = 10 := by
              have hP0 : (P2.getD 0 []).length = 10 := hrect.2 0 (by norm_num)
              have hP1 : P2.length = 9 := hrect.1
              have hP0' : (P2[0]?.getD []).length = 10 := by
                simpa [List.getD_eq_getElem?_getD] using hP0
              simp only [Q, intPolyShift2, hP0', hP1, Data.transposeInt, List.getD_eq_getElem?_getD,
                List.getElem?_map, List.getElem?_range (by norm_num : 0 < 9),
                Option.map_some, Option.getD_some, List.length_map, List.length_range]
            rw [hQn] at hQ0; simp at hQ0
        have hc0 : (if (0 : ℕ) = 0 then (errN : ℝ) * (dQ : ℝ) else 0) =
            ∑ j ∈ Finset.range cols,
              (if (0 : ℕ) = 0 ∧ j = 0 then (errN : ℝ) * (dQ : ℝ) else 0) * t ^ j := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_range.mpr h0_lt) h
        rw [hc0, ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_le_sum fun j hj => ?_
        have hcj := hcoeff 0 hi' j (Finset.mem_range.mp hj)
        have hcjR : (((b.poly.getD 0 []).getD j 0 : ℝ) * (dTot : ℝ)) ≤
            (((Q.getD 0 []).getD j 0 : ℝ) * (errD : ℝ) -
              (if (0 : ℕ) = 0 ∧ j = 0 then (errN : ℝ) * (dQ : ℝ) else 0)) * (b.scale : ℝ) := by
          by_cases hj0 : j = 0
          · subst hj0; simp at hcj ⊢; exact_mod_cast hcj
          · simp [hj0] at hcj ⊢; exact_mod_cast hcj
        have ht_nn : 0 ≤ t ^ j := pow_nonneg ht0 j
        nlinarith
      · simp only [hi0, ↓reduceIte, sub_zero]
        have hrow_le : ∑ j ∈ Finset.range cols, ((b.poly.getD i []).getD j 0 : ℝ) * t ^ j * (dTot : ℝ) ≤
            ∑ j ∈ Finset.range cols, ((Q.getD i []).getD j 0 : ℝ) * t ^ j * (errD : ℝ) * (b.scale : ℝ) := by
          apply Finset.sum_le_sum; intro j hj
          have hcj := hcoeff i hi' j (Finset.mem_range.mp hj)
          simp [hi0] at hcj
          have hcjR : ((b.poly.getD i []).getD j 0 : ℝ) * (dTot : ℝ) ≤
              ((Q.getD i []).getD j 0 : ℝ) * (errD : ℝ) * (b.scale : ℝ) := by
            exact_mod_cast hcj
          have ht_nn : 0 ≤ t ^ j := pow_nonneg ht0 j
          nlinarith
        rw [Finset.sum_mul]; exact hrow_le
    have hs_nn : 0 ≤ s ^ i := pow_nonneg hs0 i
    nlinarith
  have hQ_eval : evalPow2 Q s t = (d1 : ℝ) ^ 8 * (d2 : ℝ) ^ 9 * evalPow2 P2 x y := by
    have h := evalPow2_intPolyShift2 (x0 := x0) (dx := dx) (y0 := y0) (dy := dy)
      (fun i hi => hrect.2 i (by omega)) hd1 hd2 s t
    rw [hrect.1] at h
    have hx_eq : ((x0 : ℝ) + (dx : ℝ) * s) / (d1 : ℝ) = x := by
      have ha0R_ne : (b.a0.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha0d.ne'
      have ha1R_ne : (b.a1.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha1d.ne'
      have hdx_ne : a1R - a0R ≠ 0 := (sub_pos.mpr hx_lt).ne'
      have h1 : (x0 : ℝ) / (d1 : ℝ) = a0R := by
        simp only [x0, d1, a0R]; push_cast; rw [Int.ofNat_eq_natCast]; push_cast; field_simp [ha0R_ne, ha1R_ne]
      have h2 : (dx : ℝ) / (d1 : ℝ) = a1R - a0R := by
        simp only [dx, x0, d1, a1R, a0R]; push_cast; simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [ha0R_ne, ha1R_ne]
      rw [add_div, mul_div_right_comm, h1, h2]
      simp only [s]; field_simp [hdx_ne]; ring
    have hy_eq : ((y0 : ℝ) + (dy : ℝ) * t) / (d2 : ℝ) = y := by
      have hb0R_ne : (b.b0.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb0d.ne'
      have hb1R_ne : (b.b1.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb1d.ne'
      have hdy_ne : b1R - b0R ≠ 0 := (sub_pos.mpr hy_lt).ne'
      have h1 : (y0 : ℝ) / (d2 : ℝ) = b0R := by
        simp only [y0, d2, b0R]; push_cast; rw [Int.ofNat_eq_natCast]; push_cast; field_simp [hb0R_ne, hb1R_ne]
      have h2 : (dy : ℝ) / (d2 : ℝ) = b1R - b0R := by
        simp only [dy, y0, d2, b1R, b0R]; push_cast; simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [hb0R_ne, hb1R_ne]
      rw [add_div, mul_div_right_comm, h1, h2]
      simp only [t]; field_simp [hdy_ne]; ring
    rw [hx_eq, hy_eq] at h
    simpa [Q] using h
  have hQ_div : evalPow2 Q s t / (dQ : ℝ) = evalPow2 P2 x y / (baseDen : ℝ) := by
    rw [hQ_eval]
    have hd1R : (d1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd1.ne'
    have hd2R : (d2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd2.ne'
    have hbdR : (baseDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hbd.ne'
    simp only [dQ, Nat.cast_mul, Nat.cast_pow]; field_simp [hd1R, hd2R, hbdR]
  have hpos_div : 0 < evalPow2 b.poly s t / (b.scale : ℝ) :=
    div_pos (hpos s ⟨hs0, hs1⟩ t ⟨ht0, ht1⟩) (Nat.cast_pos.mpr hsc)
  linarith [hQ_div]

/-! ### 3.1 `paG1Boxes`（先闭合首盒，再扩展全部 9 盒） -/

def invL0Num : Int := 63661977236758135
def invL0Den : Nat := 10 ^ 17
def tg1Num : Int := -837 * invL0Num
def tg1Den : Nat := 1000 * invL0Den
def tg2Num : Int := 55 * invL0Num
def tg2Den : Nat := 100 * invL0Den
def paG1Mat : List (List Int) := dP_evalAxis1Int tg1Num tg1Den
def paG1BaseDen : Nat := Data.profDen.toNat * (tg1Den ^ 9)
def paG1ErrN : Nat := absD2Num * 837 * 5
def paG1ErrD : Nat := Data.profDen.toNat * 1000 * 10 ^ 17

set_option maxHeartbeats 2000000 in
theorem paG1Box0_link :
    checkBox2ExactLink paG1Mat paG1BaseDen paG1ErrN paG1ErrD (Data.paG1Boxes[0]'(by decide)) = true := by
  decide

set_option maxHeartbeats 8000000 in
theorem paG1Boxes_link :
    Data.paG1Boxes.all (checkBox2ExactLink paG1Mat paG1BaseDen paG1ErrN paG1ErrD) = true := by
  decide

def paG2Mat : List (List Int) := dP_evalAxis1Int tg2Num tg2Den
def paG2BaseDen : Nat := Data.profDen.toNat * (tg2Den ^ 9)
def paG2ErrN : Nat := absD2Num * 55 * 5
def paG2ErrD : Nat := Data.profDen.toNat * 100 * 10 ^ 17

set_option maxHeartbeats 4000000 in
theorem paG2Boxes_link :
    Data.paG2Boxes.all (checkBox2ExactLink paG2Mat paG2BaseDen paG2ErrN paG2ErrD) = true := by
  decide

def paY3Mat : List (List Int) := dP_evalAxis2Int 24 100
def paY3BaseDen : Nat := Data.profDen.toNat * (100 ^ 9)

set_option maxHeartbeats 6000000 in
theorem paY3Boxes_link :
    Data.paY3Boxes.all (checkBox2ExactLink paY3Mat paY3BaseDen 0 1) = true := by
  decide

/-! ### 3.2 `paG1Boxes` / `paG2Boxes` / `paY3Boxes` 区间覆盖与 `B_prof` 沿 `a` 严格单调定理 -/

private def box2_coords (b : Data.Box2Cert) : (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat) :=
  (b.a0, b.a1, b.b0, b.b1)

private theorem mem_box2_of_coords {L : List Data.Box2Cert} {x y : ℝ}
    (c : (Int × Nat) × (Int × Nat) × (Int × Nat) × (Int × Nat))
    (hc_mem : c ∈ L.map box2_coords)
    (hx : x ∈ Icc ((c.1.1 : ℝ) / (c.1.2 : ℝ)) ((c.2.1.1 : ℝ) / (c.2.1.2 : ℝ)))
    (hy : y ∈ Icc ((c.2.2.1.1 : ℝ) / (c.2.2.1.2 : ℝ)) ((c.2.2.2.1 : ℝ) / (c.2.2.2.2 : ℝ))) :
    ∃ b ∈ L,
      x ∈ Icc ((b.a0.1 : ℝ) / (b.a0.2 : ℝ)) ((b.a1.1 : ℝ) / (b.a1.2 : ℝ)) ∧
      y ∈ Icc ((b.b0.1 : ℝ) / (b.b0.2 : ℝ)) ((b.b1.1 : ℝ) / (b.b1.2 : ℝ)) := by
  obtain ⟨b, hb, hc⟩ := List.mem_map.mp hc_mem
  unfold box2_coords at hc
  exact ⟨b, hb, by rw [← hc] at hx; exact hx, by rw [← hc] at hy; exact hy⟩

private theorem cover_paG1Boxes {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (6 / 25 : ℝ) 1) :
    ∃ b ∈ Data.paG1Boxes,
      x ∈ Icc ((b.a0.1 : ℝ) / (b.a0.2 : ℝ)) ((b.a1.1 : ℝ) / (b.a1.2 : ℝ)) ∧
      y ∈ Icc ((b.b0.1 : ℝ) / (b.b0.2 : ℝ)) ((b.b1.1 : ℝ) / (b.b1.2 : ℝ)) := by
  have hco : Data.paG1Boxes.map box2_coords =
      [((0,1),(1,8),(6,25),(43,100)), ((1,8),(1,4),(6,25),(43,100)),
       ((0,1),(1,4),(43,100),(31,50)), ((1,4),(1,2),(6,25),(43,100)),
       ((1,4),(1,2),(43,100),(31,50)), ((0,1),(1,2),(31,50),(1,1)),
       ((1,2),(1,1),(6,25),(31,50)), ((1,2),(3,4),(31,50),(1,1)),
       ((3,4),(1,1),(31,50),(1,1))] := by decide
  by_cases hy1 : y ≤ 43 / 100
  · by_cases hx1 : x ≤ 1 / 8
    · exact mem_box2_of_coords ((0,1),(1,8),(6,25),(43,100)) (by rw [hco]; decide) ⟨by norm_num; linarith [hx.1], by norm_num; linarith⟩ ⟨by norm_num; linarith [hy.1], by norm_num; linarith⟩
    · by_cases hx2 : x ≤ 1 / 4
      · exact mem_box2_of_coords ((1,8),(1,4),(6,25),(43,100)) (by rw [hco]; decide) ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by norm_num; linarith [hy.1], by norm_num; linarith⟩
      · by_cases hx3 : x ≤ 1 / 2
        · exact mem_box2_of_coords ((1,4),(1,2),(6,25),(43,100)) (by rw [hco]; decide) ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by norm_num; linarith [hy.1], by norm_num; linarith⟩
        · exact mem_box2_of_coords ((1,2),(1,1),(6,25),(31,50)) (by rw [hco]; decide) ⟨by norm_num; linarith, by norm_num; linarith [hx.2]⟩ ⟨by norm_num; linarith [hy.1], by norm_num; linarith⟩
  · by_cases hy2 : y ≤ 31 / 50
    · by_cases hx1 : x ≤ 1 / 4
      · exact mem_box2_of_coords ((0,1),(1,4),(43,100),(31,50)) (by rw [hco]; decide) ⟨by norm_num; linarith [hx.1], by norm_num; linarith⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩
      · by_cases hx2 : x ≤ 1 / 2
        · exact mem_box2_of_coords ((1,4),(1,2),(43,100),(31,50)) (by rw [hco]; decide) ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩
        · exact mem_box2_of_coords ((1,2),(1,1),(6,25),(31,50)) (by rw [hco]; decide) ⟨by norm_num; linarith, by norm_num; linarith [hx.2]⟩ ⟨by norm_num; linarith [hy.1], by norm_num; linarith⟩
    · by_cases hx1 : x ≤ 1 / 2
      · exact mem_box2_of_coords ((0,1),(1,2),(31,50),(1,1)) (by rw [hco]; decide) ⟨by norm_num; linarith [hx.1], by norm_num; linarith⟩ ⟨by norm_num; linarith, by norm_num; linarith [hy.2]⟩
      · by_cases hx2 : x ≤ 3 / 4
        · exact mem_box2_of_coords ((1,2),(3,4),(31,50),(1,1)) (by rw [hco]; decide) ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by norm_num; linarith, by norm_num; linarith [hy.2]⟩
        · exact mem_box2_of_coords ((3,4),(1,1),(31,50),(1,1)) (by rw [hco]; decide) ⟨by norm_num; linarith, by norm_num; linarith [hx.2]⟩ ⟨by norm_num; linarith, by norm_num; linarith [hy.2]⟩

private theorem cover_paG2Boxes {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (6 / 25 : ℝ) 1) :
    ∃ b ∈ Data.paG2Boxes,
      x ∈ Icc ((b.a0.1 : ℝ) / (b.a0.2 : ℝ)) ((b.a1.1 : ℝ) / (b.a1.2 : ℝ)) ∧
      y ∈ Icc ((b.b0.1 : ℝ) / (b.b0.2 : ℝ)) ((b.b1.1 : ℝ) / (b.b1.2 : ℝ)) := by
  have hco : Data.paG2Boxes.map box2_coords =
      [((0,1),(1,2),(6,25),(31,50)), ((0,1),(1,2),(31,50),(1,1)),
       ((1,2),(1,1),(6,25),(31,50)), ((1,2),(1,1),(31,50),(1,1))] := by decide
  by_cases hx1 : x ≤ 1 / 2
  · by_cases hy1 : y ≤ 31 / 50
    · exact mem_box2_of_coords ((0,1),(1,2),(6,25),(31,50)) (by rw [hco]; decide) ⟨by norm_num; linarith [hx.1], by norm_num; linarith⟩ ⟨by norm_num; linarith [hy.1], by norm_num; linarith⟩
    · exact mem_box2_of_coords ((0,1),(1,2),(31,50),(1,1)) (by rw [hco]; decide) ⟨by norm_num; linarith [hx.1], by norm_num; linarith⟩ ⟨by norm_num; linarith, by norm_num; linarith [hy.2]⟩
  · by_cases hy1 : y ≤ 31 / 50
    · exact mem_box2_of_coords ((1,2),(1,1),(6,25),(31,50)) (by rw [hco]; decide) ⟨by norm_num; linarith, by norm_num; linarith [hx.2]⟩ ⟨by norm_num; linarith [hy.1], by norm_num; linarith⟩
    · exact mem_box2_of_coords ((1,2),(1,1),(31,50),(1,1)) (by rw [hco]; decide) ⟨by norm_num; linarith, by norm_num; linarith [hx.2]⟩ ⟨by norm_num; linarith, by norm_num; linarith [hy.2]⟩

private theorem cover_paY3Boxes {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (-53286 / 100000 : ℝ) (35015 / 100000)) :
    ∃ b ∈ Data.paY3Boxes,
      x ∈ Icc ((b.a0.1 : ℝ) / (b.a0.2 : ℝ)) ((b.a1.1 : ℝ) / (b.a1.2 : ℝ)) ∧
      y ∈ Icc ((b.b0.1 : ℝ) / (b.b0.2 : ℝ)) ((b.b1.1 : ℝ) / (b.b1.2 : ℝ)) := by
  have hco : Data.paY3Boxes.map box2_coords =
      [((0,1),(1,8),(-26643,50000),(-124843,400000)),
       ((1,8),(1,4),(-26643,50000),(-124843,400000)),
       ((0,1),(1,4),(-124843,400000),(-18271,200000)),
       ((1,4),(1,2),(-26643,50000),(-18271,200000)),
       ((0,1),(1,2),(-18271,200000),(7003,20000)),
       ((1,2),(1,1),(-26643,50000),(7003,20000))] := by decide
  by_cases hx1 : x ≤ 1 / 2
  · by_cases hy1 : y ≤ -124843 / 400000
    · by_cases hx2 : x ≤ 1 / 8
      · exact mem_box2_of_coords ((0,1),(1,8),(-26643,50000),(-124843,400000)) (by rw [hco]; decide) ⟨by norm_num; linarith [hx.1], by norm_num; linarith⟩ ⟨by norm_num; linarith [hy.1], by norm_num; linarith⟩
      · by_cases hx3 : x ≤ 1 / 4
        · exact mem_box2_of_coords ((1,8),(1,4),(-26643,50000),(-124843,400000)) (by rw [hco]; decide) ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by norm_num; linarith [hy.1], by norm_num; linarith⟩
        · exact mem_box2_of_coords ((1,4),(1,2),(-26643,50000),(-18271,200000)) (by rw [hco]; decide) ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by norm_num; linarith [hy.1], by norm_num; linarith⟩
    · by_cases hy2 : y ≤ -18271 / 200000
      · by_cases hx2 : x ≤ 1 / 4
        · exact mem_box2_of_coords ((0,1),(1,4),(-124843,400000),(-18271,200000)) (by rw [hco]; decide) ⟨by norm_num; linarith [hx.1], by norm_num; linarith⟩ ⟨by norm_num; linarith, by norm_num; linarith⟩
        · exact mem_box2_of_coords ((1,4),(1,2),(-26643,50000),(-18271,200000)) (by rw [hco]; decide) ⟨by norm_num; linarith, by norm_num; linarith⟩ ⟨by norm_num; linarith [hy.1], by norm_num; linarith⟩
      · exact mem_box2_of_coords ((0,1),(1,2),(-18271,200000),(7003,20000)) (by rw [hco]; decide) ⟨by norm_num; linarith [hx.1], by norm_num; linarith⟩ ⟨by norm_num; linarith, by norm_num; linarith [hy.2]⟩
  · exact mem_box2_of_coords ((1,2),(1,1),(-26643,50000),(7003,20000)) (by rw [hco]; decide) ⟨by norm_num; linarith, by norm_num; linarith [hx.2]⟩ ⟨by norm_num; linarith [hy.1], by norm_num; linarith [hy.2]⟩

private theorem boxes2_dens_ok_paG1 :
    Data.paG1Boxes.all (fun b => b.a0.2 > 0 && b.a1.2 > 0 && b.b0.2 > 0 && b.b1.2 > 0 &&
      b.a0.1 * Int.ofNat b.a1.2 < b.a1.1 * Int.ofNat b.a0.2 &&
      b.b0.1 * Int.ofNat b.b1.2 < b.b1.1 * Int.ofNat b.b0.2) = true := by decide

private theorem boxes2_dens_ok_paG2 :
    Data.paG2Boxes.all (fun b => b.a0.2 > 0 && b.a1.2 > 0 && b.b0.2 > 0 && b.b1.2 > 0 &&
      b.a0.1 * Int.ofNat b.a1.2 < b.a1.1 * Int.ofNat b.a0.2 &&
      b.b0.1 * Int.ofNat b.b1.2 < b.b1.1 * Int.ofNat b.b0.2) = true := by decide

private theorem boxes2_dens_ok_paY3 :
    Data.paY3Boxes.all (fun b => b.a0.2 > 0 && b.a1.2 > 0 && b.b0.2 > 0 && b.b1.2 > 0 &&
      b.a0.1 * Int.ofNat b.a1.2 < b.a1.1 * Int.ofNat b.a0.2 &&
      b.b0.1 * Int.ofNat b.b1.2 < b.b1.1 * Int.ofNat b.b0.2) = true := by decide

private theorem lt_of_cross_lt {n1 n2 : Int} {d1 d2 : Nat} (hd1 : 0 < d1) (hd2 : 0 < d2)
    (h : n1 * Int.ofNat d2 < n2 * Int.ofNat d1) :
    (n1 : ℝ) / (d1 : ℝ) < (n2 : ℝ) / (d2 : ℝ) := by
  have hd1R : (0 : ℝ) < d1 := Nat.cast_pos.mpr hd1
  have hd2R : (0 : ℝ) < d2 := Nat.cast_pos.mpr hd2
  rw [div_lt_div_iff₀ hd1R hd2R]
  exact_mod_cast h

private theorem profDen_toNat_cast : (Data.profDen.toNat : ℝ) = (Data.profDen : ℝ) := by
  unfold Data.profDen; norm_num

/-- **无条件实数定理（首盒 `paG1Boxes[0]`）**：在 `t_a ∈ [0, 1/8], y ∈ [0.24, 0.43], g = -0.837` 上
    `0 < ∂P_prof/∂t_a`。 -/
theorem dP_dta_pos_paG1Box0 {ta y : ℝ}
    (hta : ta ∈ Icc (0 : ℝ) (1 / 8)) (hy : y ∈ Icc (6 / 25 : ℝ) (43 / 100)) :
    0 < evalPow3 dP_dtaPow3 ta (gLo / (π / 2)) y / (Data.profDen : ℝ) := by
  set b := Data.paG1Boxes[0]'(by decide)
  have hmem : b ∈ Data.paG1Boxes := List.getElem_mem (by decide)
  have hc0 : box2_coords b = ((0, 1), (1, 8), (6, 25), (43, 100)) := by decide
  simp only [box2_coords, Prod.mk.injEq] at hc0
  rcases hc0 with ⟨h1, h2, h3, h4⟩
  have hpos := box2ExactLink_sound
    (dP_evalAxis1Int_shape tg1Num tg1Den) paG1Box0_link
    (fun s hs t ht => paG1Boxes_real_pos hmem hs ht)
    (by rw [h1, h2]; norm_num; exact hta)
    (by rw [h3, h4]; norm_num; exact hy)
    (by rw [h1]; decide) (by rw [h2]; decide) (by rw [h3]; decide) (by rw [h4]; decide)
    (by rw [h1, h2]; norm_num) (by rw [h3, h4]; norm_num)
  have hdiv : evalPow2 (dP_evalAxis1Int tg1Num tg1Den) ta y / (paG1BaseDen : ℝ) =
      evalPow3 dP_dtaPow3 ta ((tg1Num : ℝ) / (tg1Den : ℝ)) y / (Data.profDen : ℝ) := by
    rw [evalPow2_dP_evalAxis1Int (by norm_num [tg1Den, invL0Den])]
    have hd1 : (tg1Den : ℝ) ≠ 0 := by norm_num [tg1Den, invL0Den]
    simp only [paG1BaseDen, Nat.cast_mul, Nat.cast_pow, profDen_toNat_cast]; field_simp [hd1]
  rw [hdiv] at hpos
  have hpi := inv_pi_div_two_mem_Icc
  have htg_eq : gLo / (π / 2) = gLo * (1 / (π / 2)) := by ring
  have htg0_eq : (tg1Num : ℝ) / (tg1Den : ℝ) = gLo * invL0 := by
    unfold tg1Num tg1Den invL0Num invL0Den gLo invL0; norm_num
  have hdiff : |gLo / (π / 2) - (tg1Num : ℝ) / (tg1Den : ℝ)| ≤ (837 / 1000 : ℝ) * (5 / 10 ^ 17) := by
    rw [htg_eq, htg0_eq, ← mul_sub, abs_mul, show |gLo| = 837 / 1000 by unfold gLo; norm_num]
    have hinv : |1 / (π / 2) - invL0| ≤ 5 / 10 ^ 17 := by
      have h1 := hpi.1; have h2 := hpi.2
      unfold invLLo at h1; unfold invLHi at h2; unfold invL0
      rw [abs_le]; constructor <;> linarith
    gcongr
  have hlip := dP_dtaPow3_lipschitz_tg (ta := ta) (y := y)
    (tg := gLo / (π / 2)) (tg0 := (tg1Num : ℝ) / (tg1Den : ℝ))
    ⟨by linarith [hta.1], by linarith [hta.2]⟩
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
    (by rw [htg_eq, abs_mul, show |gLo| = 837 / 1000 by unfold gLo; norm_num]
        have h1 := hpi.1; have h2 := hpi.2; unfold invLLo at h1; unfold invLHi at h2
        rw [abs_of_nonneg (by linarith)]; linarith)
    (by rw [htg0_eq]; unfold gLo invL0; norm_num)
  have hden_pos : (0 : ℝ) < (Data.profDen : ℝ) := by norm_num [Data.profDen]
  have hlip_div : |evalPow3 dP_dtaPow3 ta (gLo / (π / 2)) y / (Data.profDen : ℝ) -
      evalPow3 dP_dtaPow3 ta ((tg1Num : ℝ) / (tg1Den : ℝ)) y / (Data.profDen : ℝ)| ≤
      (paG1ErrN : ℝ) / (paG1ErrD : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hden_pos]
    have herr_eq : (paG1ErrN : ℝ) / (paG1ErrD : ℝ) =
        ((absD2Num : ℝ) * ((837 / 1000 : ℝ) * (5 / 10 ^ 17))) / (Data.profDen : ℝ) := by
      unfold paG1ErrN paG1ErrD; push_cast; rw [profDen_toNat_cast]; ring
    rw [herr_eq]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    exact hlip.trans (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _))
  linarith [(abs_le.mp hlip_div).1]

/-- **无条件实数定理（`g = gLo` 全 9 盒）**：`∀ ta ∈ [0, 1], y ∈ [0.24, 1]`, `0 < ∂P/∂t_a`。 -/
theorem dP_dta_pos_gLo {ta y : ℝ} (hta : ta ∈ Icc (0 : ℝ) 1) (hy : y ∈ YDom) :
    0 < evalPow3 dP_dtaPow3 ta (gLo / (π / 2)) y / (Data.profDen : ℝ) := by
  have hy' : y ∈ Icc (6 / 25 : ℝ) 1 := by unfold YDom yLo at hy; exact ⟨by linarith [hy.1], hy.2⟩
  obtain ⟨b, hmem, hxa, hyb⟩ := cover_paG1Boxes hta hy'
  have hlink := (List.all_eq_true.mp paG1Boxes_link) b hmem
  have hdok := (List.all_eq_true.mp boxes2_dens_ok_paG1) b hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdok
  obtain ⟨⟨⟨⟨⟨ha0d, ha1d⟩, hb0d⟩, hb1d⟩, hxl⟩, hyl⟩ := hdok
  have hpos := box2ExactLink_sound
    (dP_evalAxis1Int_shape tg1Num tg1Den) hlink
    (fun s hs t ht => paG1Boxes_real_pos hmem hs ht)
    hxa hyb ha0d ha1d hb0d hb1d
    (lt_of_cross_lt ha0d ha1d hxl) (lt_of_cross_lt hb0d hb1d hyl)
  have hdiv : evalPow2 (dP_evalAxis1Int tg1Num tg1Den) ta y / (paG1BaseDen : ℝ) =
      evalPow3 dP_dtaPow3 ta ((tg1Num : ℝ) / (tg1Den : ℝ)) y / (Data.profDen : ℝ) := by
    rw [evalPow2_dP_evalAxis1Int (by norm_num [tg1Den, invL0Den])]
    have hd1 : (tg1Den : ℝ) ≠ 0 := by norm_num [tg1Den, invL0Den]
    simp only [paG1BaseDen, Nat.cast_mul, Nat.cast_pow, profDen_toNat_cast]; field_simp [hd1]
  rw [hdiv] at hpos
  have hpi := inv_pi_div_two_mem_Icc
  have htg_eq : gLo / (π / 2) = gLo * (1 / (π / 2)) := by ring
  have htg0_eq : (tg1Num : ℝ) / (tg1Den : ℝ) = gLo * invL0 := by
    unfold tg1Num tg1Den invL0Num invL0Den gLo invL0; norm_num
  have hdiff : |gLo / (π / 2) - (tg1Num : ℝ) / (tg1Den : ℝ)| ≤ (837 / 1000 : ℝ) * (5 / 10 ^ 17) := by
    rw [htg_eq, htg0_eq, ← mul_sub, abs_mul, show |gLo| = 837 / 1000 by unfold gLo; norm_num]
    have hinv : |1 / (π / 2) - invL0| ≤ 5 / 10 ^ 17 := by
      have h1 := hpi.1; have h2 := hpi.2
      unfold invLLo at h1; unfold invLHi at h2; unfold invL0
      rw [abs_le]; constructor <;> linarith
    gcongr
  have hlip := dP_dtaPow3_lipschitz_tg (ta := ta) (y := y)
    (tg := gLo / (π / 2)) (tg0 := (tg1Num : ℝ) / (tg1Den : ℝ))
    hta ⟨by linarith [hy'.1], hy'.2⟩
    (by rw [htg_eq, abs_mul, show |gLo| = 837 / 1000 by unfold gLo; norm_num]
        have h1 := hpi.1; have h2 := hpi.2; unfold invLLo at h1; unfold invLHi at h2
        rw [abs_of_nonneg (by linarith)]; linarith)
    (by rw [htg0_eq]; unfold gLo invL0; norm_num)
  have hden_pos : (0 : ℝ) < (Data.profDen : ℝ) := by norm_num [Data.profDen]
  have hlip_div : |evalPow3 dP_dtaPow3 ta (gLo / (π / 2)) y / (Data.profDen : ℝ) -
      evalPow3 dP_dtaPow3 ta ((tg1Num : ℝ) / (tg1Den : ℝ)) y / (Data.profDen : ℝ)| ≤
      (paG1ErrN : ℝ) / (paG1ErrD : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hden_pos]
    have herr_eq : (paG1ErrN : ℝ) / (paG1ErrD : ℝ) =
        ((absD2Num : ℝ) * ((837 / 1000 : ℝ) * (5 / 10 ^ 17))) / (Data.profDen : ℝ) := by
      unfold paG1ErrN paG1ErrD; push_cast; rw [profDen_toNat_cast]; ring
    rw [herr_eq]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    exact hlip.trans (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _))
  linarith [(abs_le.mp hlip_div).1]

/-- **无条件实数定理（`g = gHi` 全 4 盒）**：`∀ ta ∈ [0, 1], y ∈ [0.24, 1]`, `0 < ∂P/∂t_a`。 -/
theorem dP_dta_pos_gHi {ta y : ℝ} (hta : ta ∈ Icc (0 : ℝ) 1) (hy : y ∈ YDom) :
    0 < evalPow3 dP_dtaPow3 ta (gHi / (π / 2)) y / (Data.profDen : ℝ) := by
  have hy' : y ∈ Icc (6 / 25 : ℝ) 1 := by unfold YDom yLo at hy; exact ⟨by linarith [hy.1], hy.2⟩
  obtain ⟨b, hmem, hxa, hyb⟩ := cover_paG2Boxes hta hy'
  have hlink := (List.all_eq_true.mp paG2Boxes_link) b hmem
  have hdok := (List.all_eq_true.mp boxes2_dens_ok_paG2) b hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdok
  obtain ⟨⟨⟨⟨⟨ha0d, ha1d⟩, hb0d⟩, hb1d⟩, hxl⟩, hyl⟩ := hdok
  have hpos := box2ExactLink_sound
    (dP_evalAxis1Int_shape tg2Num tg2Den) hlink
    (fun s hs t ht => paG2Boxes_real_pos hmem hs ht)
    hxa hyb ha0d ha1d hb0d hb1d
    (lt_of_cross_lt ha0d ha1d hxl) (lt_of_cross_lt hb0d hb1d hyl)
  have hdiv : evalPow2 (dP_evalAxis1Int tg2Num tg2Den) ta y / (paG2BaseDen : ℝ) =
      evalPow3 dP_dtaPow3 ta ((tg2Num : ℝ) / (tg2Den : ℝ)) y / (Data.profDen : ℝ) := by
    rw [evalPow2_dP_evalAxis1Int (by norm_num [tg2Den, invL0Den])]
    have hd1 : (tg2Den : ℝ) ≠ 0 := by norm_num [tg2Den, invL0Den]
    simp only [paG2BaseDen, Nat.cast_mul, Nat.cast_pow, profDen_toNat_cast]; field_simp [hd1]
  rw [hdiv] at hpos
  have hpi := inv_pi_div_two_mem_Icc
  have htg_eq : gHi / (π / 2) = gHi * (1 / (π / 2)) := by ring
  have htg0_eq : (tg2Num : ℝ) / (tg2Den : ℝ) = gHi * invL0 := by
    unfold tg2Num tg2Den invL0Num invL0Den gHi invL0; norm_num
  have hdiff : |gHi / (π / 2) - (tg2Num : ℝ) / (tg2Den : ℝ)| ≤ (55 / 100 : ℝ) * (5 / 10 ^ 17) := by
    rw [htg_eq, htg0_eq, ← mul_sub, abs_mul, show |gHi| = 55 / 100 by unfold gHi; norm_num]
    have hinv : |1 / (π / 2) - invL0| ≤ 5 / 10 ^ 17 := by
      have h1 := hpi.1; have h2 := hpi.2
      unfold invLLo at h1; unfold invLHi at h2; unfold invL0
      rw [abs_le]; constructor <;> linarith
    gcongr
  have hlip := dP_dtaPow3_lipschitz_tg (ta := ta) (y := y)
    (tg := gHi / (π / 2)) (tg0 := (tg2Num : ℝ) / (tg2Den : ℝ))
    hta ⟨by linarith [hy'.1], hy'.2⟩
    (by rw [htg_eq, abs_mul, show |gHi| = 55 / 100 by unfold gHi; norm_num]
        have h1 := hpi.1; have h2 := hpi.2; unfold invLLo at h1; unfold invLHi at h2
        rw [abs_of_nonneg (by linarith)]; linarith)
    (by rw [htg0_eq]; unfold gHi invL0; norm_num)
  have hden_pos : (0 : ℝ) < (Data.profDen : ℝ) := by norm_num [Data.profDen]
  have hlip_div : |evalPow3 dP_dtaPow3 ta (gHi / (π / 2)) y / (Data.profDen : ℝ) -
      evalPow3 dP_dtaPow3 ta ((tg2Num : ℝ) / (tg2Den : ℝ)) y / (Data.profDen : ℝ)| ≤
      (paG2ErrN : ℝ) / (paG2ErrD : ℝ) := by
    rw [← sub_div, abs_div, abs_of_pos hden_pos]
    have herr_eq : (paG2ErrN : ℝ) / (paG2ErrD : ℝ) =
        ((absD2Num : ℝ) * ((55 / 100 : ℝ) * (5 / 10 ^ 17))) / (Data.profDen : ℝ) := by
      unfold paG2ErrN paG2ErrD; push_cast; rw [profDen_toNat_cast]; ring
    rw [herr_eq]
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    exact hlip.trans (mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg _))
  linarith [(abs_le.mp hlip_div).1]

/-- **无条件实数定理（`y = yLo` 全 6 盒）**：`∀ ta ∈ [0, 1], g ∈ GDom`, `0 < ∂P/∂t_a`。 -/
theorem dP_dta_pos_yLo {ta g : ℝ} (hta : ta ∈ Icc (0 : ℝ) 1) (hg : g ∈ GDom) :
    0 < evalPow3 dP_dtaPow3 ta (g / (π / 2)) yLo / (Data.profDen : ℝ) := by
  have hpi := inv_pi_div_two_mem_Icc
  have htg_mem : g / (π / 2) ∈ Icc (-53286 / 100000 : ℝ) (35015 / 100000) := by
    have heq : g / (π / 2) = g * (1 / (π / 2)) := by ring
    rw [heq]; unfold GDom gLo gHi at hg; unfold invLLo invLHi at hpi
    constructor <;> nlinarith [hg.1, hg.2, hpi.1, hpi.2]
  obtain ⟨b, hmem, hxa, hyb⟩ := cover_paY3Boxes hta htg_mem
  have hlink := (List.all_eq_true.mp paY3Boxes_link) b hmem
  have hdok := (List.all_eq_true.mp boxes2_dens_ok_paY3) b hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdok
  obtain ⟨⟨⟨⟨⟨ha0d, ha1d⟩, hb0d⟩, hb1d⟩, hxl⟩, hyl⟩ := hdok
  have hpos := box2ExactLink_sound
    (dP_evalAxis2Int_shape 24 100) hlink
    (fun s hs t ht => paY3Boxes_real_pos hmem hs ht)
    hxa hyb ha0d ha1d hb0d hb1d
    (lt_of_cross_lt ha0d ha1d hxl) (lt_of_cross_lt hb0d hb1d hyl)
  have hdiv : evalPow2 (dP_evalAxis2Int 24 100) ta (g / (π / 2)) / (paY3BaseDen : ℝ) =
      evalPow3 dP_dtaPow3 ta (g / (π / 2)) yLo / (Data.profDen : ℝ) := by
    rw [evalPow2_dP_evalAxis2Int (by norm_num : 0 < 100)]
    have hy : ((24 : Int) : ℝ) / ((100 : Nat) : ℝ) = yLo := by unfold yLo; norm_num
    rw [hy, show paY3BaseDen = Data.profDen.toNat * 100 ^ 9 from rfl,
        Nat.cast_mul, Nat.cast_pow, profDen_toNat_cast]
    have h100 : ((100 : Nat) : ℝ) ≠ 0 := by norm_num
    have h100p : ((100 : Nat) : ℝ) ^ 9 ≠ 0 := pow_ne_zero 9 h100
    rw [mul_comm (Data.profDen : ℝ), mul_div_mul_left _ _ h100p]
  rw [hdiv] at hpos; linarith

/-- 通用推论：`∂P/∂t_a > 0` 在 `a ∈ [0, π/2]` 上推出 `B_prof` 沿 `a` 非增。 -/
private theorem B_prof_antitone_of_dP_pos {U g y a₁ a₂ : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ π / 2) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hpos : ∀ ta ∈ Icc (0 : ℝ) 1, 0 < evalPow3 dP_dtaPow3 ta (g / (π / 2)) y / (Data.profDen : ℝ)) :
    B_prof U a₂ g y ≤ B_prof U a₁ g y := by
  have hanti : AntitoneOn (fun a : ℝ => P_prof a g y) (Icc 0 (π / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (π / 2))
    · exact fun a _ => (hasDerivAt_P_prof_a a g y).continuousAt.continuousWithinAt
    · exact fun a _ => (hasDerivAt_P_prof_a a g y).differentiableAt.differentiableWithinAt
    · intro a ha
      have ha' := interior_subset ha
      rw [(hasDerivAt_P_prof_a a g y).deriv]
      have hta_mem : 1 - a / (π / 2) ∈ Icc (0 : ℝ) 1 := by
        have hpi : 0 < π / 2 := by linarith [Real.pi_pos]
        exact ⟨by have := (div_le_one hpi).mpr ha'.2; linarith,
               by have := div_nonneg ha'.1 hpi.le; linarith⟩
      have hdp := hpos (1 - a / (π / 2)) hta_mem
      have hpi : 0 < π / 2 := by linarith [Real.pi_pos]
      have hdiv_eq : evalPow3 dP_dtaPow3 (1 - a / (π / 2)) (g / (π / 2)) y /
          ((Data.profDen : ℝ) * (π / 2)) =
          (evalPow3 dP_dtaPow3 (1 - a / (π / 2)) (g / (π / 2)) y / (Data.profDen : ℝ)) / (π / 2) := by
        ring
      rw [hdiv_eq]
      exact neg_nonpos.mpr (div_nonneg hdp.le hpi.le)
  have hP := hanti ⟨ha₁0, ha₁₂.trans ha₂⟩ ⟨ha₁0.trans ha₁₂, ha₂⟩ ha₁₂
  unfold B_prof
  have h1y2 : 0 ≤ 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
  nlinarith

/-- **无条件接缝单调性定理 1（`g = gLo`）**。 -/
theorem B_prof_antitone_gLo {U a₁ a₂ y : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ π / 2) (hy : y ∈ YDom) :
    B_prof U a₂ gLo y ≤ B_prof U a₁ gLo y :=
  B_prof_antitone_of_dP_pos ha₁0 ha₁₂ ha₂ (by unfold YDom yLo at hy; exact ⟨by linarith [hy.1], hy.2⟩) (fun _ hta => dP_dta_pos_gLo hta hy)

/-- **无条件接缝单调性定理 2（`g = gHi`）**。 -/
theorem B_prof_antitone_gHi {U a₁ a₂ y : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ π / 2) (hy : y ∈ YDom) :
    B_prof U a₂ gHi y ≤ B_prof U a₁ gHi y :=
  B_prof_antitone_of_dP_pos ha₁0 ha₁₂ ha₂ (by unfold YDom yLo at hy; exact ⟨by linarith [hy.1], hy.2⟩) (fun _ hta => dP_dta_pos_gHi hta hy)

/-- **无条件接缝单调性定理 3（`y = yLo`）**。 -/
theorem B_prof_antitone_yLo {U a₁ a₂ g : ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ π / 2) (hg : g ∈ GDom) :
    B_prof U a₂ g yLo ≤ B_prof U a₁ g yLo :=
  B_prof_antitone_of_dP_pos ha₁0 ha₁₂ ha₂ (by unfold yLo; norm_num) (fun _ hta => dP_dta_pos_yLo hta hg)

/-! ## 4. 纯整数 `SP1` 一元多项式引擎与全部 10 个 ODE 段（`odeSeg0..9`）核内回连 -/

abbrev SP1 := List Int × Nat

def spEval (a : SP1) (s : ℝ) : ℝ := evalPow1 a.1 s / (a.2 : ℝ)

def spConst (n : Int) (d : Nat) : SP1 := ([n], d)

def spNorm (a : SP1) : SP1 :=
  let (ps, d) := a
  if d == 0 then (ps, d)
  else
    let g := ps.foldl (fun acc c => Nat.gcd acc c.natAbs) d
    if g ≤ 1 then (ps, d)
    else (ps.map (fun c => c / Int.ofNat g), d / g)

def spAdd (a b : SP1) : SP1 :=
  let (pa, da) := a; let (pb, db) := b
  if da == db then
    let n := max pa.length pb.length
    spNorm ((List.range n).map (fun i => pa.getD i 0 + pb.getD i 0), da)
  else
    let g := Nat.gcd da db
    let la := db / g; let lb := da / g
    let n := max pa.length pb.length
    spNorm ((List.range n).map (fun i =>
      pa.getD i 0 * Int.ofNat la + pb.getD i 0 * Int.ofNat lb), da * la)

def spNeg (a : SP1) : SP1 := (a.1.map (fun c => -c), a.2)

def spSub (a b : SP1) : SP1 := spAdd a (spNeg b)

def spScale (c : Int) (cd : Nat) (a : SP1) : SP1 :=
  spNorm (a.1.map (fun x => c * x), cd * a.2)

def spMul (a b : SP1) : SP1 :=
  let (pa, da) := a; let (pb, db) := b
  if pa.isEmpty || pb.isEmpty then ([], 1)
  else
    let n := pa.length + pb.length - 1
    spNorm ((List.range n).map (fun k =>
      (List.range (k + 1)).foldl (fun acc i =>
        acc + pa.getD i 0 * pb.getD (k - i) 0) 0), da * db)

def spDeriv (a : SP1) : SP1 :=
  match a.1 with
  | [] => ([], 1)
  | [_] => ([0], a.2)
  | _ :: rest =>
    spNorm ((List.range rest.length).map (fun i =>
      Int.ofNat (i + 1) * rest.getD i 0), a.2)

private theorem gcd_foldl_dvd : ∀ (xs : List Int) (init : ℕ),
    let g := xs.foldl (fun acc c => Nat.gcd acc c.natAbs) init
    g ∣ init ∧ ∀ c ∈ xs, g ∣ c.natAbs := by
  intro xs
  induction xs with
  | nil => intro init; exact ⟨dvd_refl _, fun _ h => nomatch h⟩
  | cons x rest ih =>
    intro init
    dsimp only [List.foldl_cons]
    have ⟨hd1, hd2⟩ := ih (Nat.gcd init x.natAbs)
    refine ⟨hd1.trans (Nat.gcd_dvd_left _ _), fun c hc => ?_⟩
    rcases List.mem_cons.mp hc with rfl | hrest
    · exact hd1.trans (Nat.gcd_dvd_right _ _)
    · exact hd2 c hrest

theorem spNorm_den_pos {a : SP1} (hd : 0 < a.2) : 0 < (spNorm a).2 := by
  rcases a with ⟨ps, d⟩; dsimp only at hd
  unfold spNorm
  have hne : (d == 0) = false := by simp [Nat.ne_of_gt hd]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  set g := ps.foldl (fun acc c => Nat.gcd acc c.natAbs) d
  by_cases hg : g ≤ 1
  · simp [hg, hd]
  · simp only [hg, ↓reduceIte]
    have ⟨hdvd, _⟩ := gcd_foldl_dvd ps d
    exact Nat.div_pos (Nat.le_of_dvd hd hdvd) (by omega)

theorem spEval_spNorm {a : SP1} (hd : 0 < a.2) (s : ℝ) :
    spEval (spNorm a) s = spEval a s := by
  rcases a with ⟨ps, d⟩; dsimp only at hd
  unfold spNorm
  have hne : (d == 0) = false := by simp [Nat.ne_of_gt hd]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  set g := ps.foldl (fun acc c => Nat.gcd acc c.natAbs) d
  by_cases hg : g ≤ 1
  · simp [hg]
  · simp only [hg, ↓reduceIte, spEval]
    have ⟨hdvd_d, hdvd_ps⟩ := gcd_foldl_dvd ps d
    have hg_pos : 0 < g := by omega
    have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hdm : d / g * g = d := Nat.div_mul_cancel hdvd_d
    have hdmR : ((d / g : ℕ) : ℝ) * (g : ℝ) = (d : ℝ) := by exact_mod_cast hdm
    have hnum : evalPow1 (ps.map (fun c => c / Int.ofNat g)) s * (g : ℝ) = evalPow1 ps s := by
      unfold evalPow1; rw [List.length_map, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
          Option.map_some, Option.getD_some]
      rw [show ps.getD i 0 = ps[i] by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']]
      have hdvd_i : (Int.ofNat g) ∣ ps[i] := Int.ofNat_dvd_left.mpr (hdvd_ps ps[i] (List.getElem_mem hi'))
      have hmul_i : ps[i] / Int.ofNat g * Int.ofNat g = ps[i] := Int.ediv_mul_cancel hdvd_i
      have hmul_R : ((ps[i] / Int.ofNat g : Int) : ℝ) * (g : ℝ) = (ps[i] : ℝ) := by
        have := congrArg (fun x : Int => (x : ℝ)) hmul_i
        simpa [Int.ofNat_eq_natCast] using this
      calc ((ps[i] / Int.ofNat g : Int) : ℝ) * s ^ i * (g : ℝ)
          = ((ps[i] / Int.ofNat g : Int) : ℝ) * (g : ℝ) * s ^ i := by ring
        _ = (ps[i] : ℝ) * s ^ i := by rw [hmul_R]
    have hd_ne : (d / g : ℕ) ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hd hdvd_d) hg_pos).ne'
    have hdgR : ((d / g : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [div_eq_div_iff hdgR hdR]
    calc evalPow1 (ps.map (fun c => c / Int.ofNat g)) s * (d : ℝ)
        = evalPow1 (ps.map (fun c => c / Int.ofNat g)) s * (((d / g : ℕ) : ℝ) * (g : ℝ)) := by rw [hdmR]
      _ = (evalPow1 (ps.map (fun c => c / Int.ofNat g)) s * (g : ℝ)) * ((d / g : ℕ) : ℝ) := by ring
      _ = evalPow1 ps s * ((d / g : ℕ) : ℝ) := by rw [hnum]

theorem spEval_spConst (n : Int) (d : Nat) (s : ℝ) :
    spEval (spConst n d) s = (n : ℝ) / (d : ℝ) := by
  simp [spEval, spConst, evalPow1]

theorem spAdd_den_pos {a b : SP1} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (spAdd a b).2 := by
  rcases a with ⟨pa, da⟩; rcases b with ⟨pb, db⟩; dsimp only at ha hb
  unfold spAdd; dsimp only
  split_ifs with heq
  · exact spNorm_den_pos ha
  · apply spNorm_den_pos
    have hg : 0 < Nat.gcd da db := Nat.gcd_pos_of_pos_left db ha
    have hla : 0 < db / Nat.gcd da db := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right _ _)) hg
    exact Nat.mul_pos ha hla

theorem spEval_spAdd {a b : SP1} (ha : 0 < a.2) (hb : 0 < b.2) (s : ℝ) :
    spEval (spAdd a b) s = spEval a s + spEval b s := by
  rcases a with ⟨pa, da⟩; rcases b with ⟨pb, db⟩; dsimp only at ha hb
  unfold spAdd
  by_cases heq : da = db
  · subst heq
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [spEval_spNorm ha]; unfold spEval
    rw [← add_div]; congr 1
    rw [evalPow1_eq_sum_of_le pa (n := max pa.length pb.length) (le_max_left _ _),
        evalPow1_eq_sum_of_le pb (n := max pa.length pb.length) (le_max_right _ _),
        ← Finset.sum_add_distrib]
    unfold evalPow1; rw [List.length_map, List.length_range]
    apply Finset.sum_congr rfl; intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi',
        Option.map_some, Option.getD_some]
    push_cast; ring
  · have hne : (da == db) = false := by simp [heq]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    set g := Nat.gcd da db
    set la := db / g; set lb := da / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left db ha
    have hla_pos : 0 < la := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right _ _)) hg
    have hd_pos : 0 < da * la := Nat.mul_pos ha hla_pos
    rw [spEval_spNorm hd_pos]; unfold spEval
    have hEqD : da * la = db * lb := by
      have h1 : la * g = db := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
      have h2 : lb * g = da := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
      have h3 : (da * la) * g = (db * lb) * g := by
        calc (da * la) * g = da * (la * g) := by ring
          _ = da * db := by rw [h1]
          _ = db * da := by ring
          _ = db * (lb * g) := by rw [h2]
          _ = (db * lb) * g := by ring
      exact Nat.eq_of_mul_eq_mul_right hg h3
    have hdaR : (da : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hdbR : (db : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
    have hdR : ((da * la : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    have hnum : evalPow1 ((List.range (max pa.length pb.length)).map
        (fun i => pa.getD i 0 * Int.ofNat la + pb.getD i 0 * Int.ofNat lb)) s =
        evalPow1 pa s * (la : ℝ) + evalPow1 pb s * (lb : ℝ) := by
      rw [evalPow1_eq_sum_of_le pa (n := max pa.length pb.length) (le_max_left _ _),
          evalPow1_eq_sum_of_le pb (n := max pa.length pb.length) (le_max_right _ _),
          Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      unfold evalPow1; rw [List.length_map, List.length_range]
      apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi',
          Option.map_some, Option.getD_some]
      push_cast; rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast]; push_cast; ring
    rw [hnum]
    have hEqDR : (da : ℝ) * (la : ℝ) = (db : ℝ) * (lb : ℝ) := by exact_mod_cast hEqD
    have hlaR : (la : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hla_pos.ne'
    have hlbR : (lb : ℝ) ≠ 0 := by
      have := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left _ _)) hg
      exact Nat.cast_ne_zero.mpr this.ne'
    rw [Nat.cast_mul]
    calc (evalPow1 pa s * (la : ℝ) + evalPow1 pb s * (lb : ℝ)) / ((da : ℝ) * (la : ℝ))
        = evalPow1 pa s * (la : ℝ) / ((da : ℝ) * (la : ℝ)) +
          evalPow1 pb s * (lb : ℝ) / ((db : ℝ) * (lb : ℝ)) := by rw [add_div, hEqDR]
      _ = evalPow1 pa s / (da : ℝ) + evalPow1 pb s / (db : ℝ) := by
          rw [mul_div_mul_right _ _ hlaR, mul_div_mul_right _ _ hlbR]

theorem spNeg_den_pos {a : SP1} (ha : 0 < a.2) : 0 < (spNeg a).2 := ha

theorem spEval_spNeg (a : SP1) (s : ℝ) : spEval (spNeg a) s = -spEval a s := by
  rcases a with ⟨pa, da⟩; unfold spEval spNeg
  rw [← neg_div]; congr 1
  unfold evalPow1; rw [List.length_map, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
      Option.map_some, Option.getD_some]
  rw [show pa.getD i 0 = pa[i] by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']]
  push_cast; ring

theorem spSub_den_pos {a b : SP1} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (spSub a b).2 :=
  spAdd_den_pos ha (spNeg_den_pos hb)

theorem spEval_spSub {a b : SP1} (ha : 0 < a.2) (hb : 0 < b.2) (s : ℝ) :
    spEval (spSub a b) s = spEval a s - spEval b s := by
  unfold spSub; rw [spEval_spAdd ha (spNeg_den_pos hb), spEval_spNeg]; ring

theorem spScale_den_pos {c : Int} {cd : Nat} {a : SP1} (hcd : 0 < cd) (ha : 0 < a.2) :
    0 < (spScale c cd a).2 := spNorm_den_pos (Nat.mul_pos hcd ha)

theorem spEval_spScale {c : Int} {cd : Nat} {a : SP1} (hcd : 0 < cd) (ha : 0 < a.2) (s : ℝ) :
    spEval (spScale c cd a) s = ((c : ℝ) / (cd : ℝ)) * spEval a s := by
  rcases a with ⟨pa, da⟩; dsimp only at ha
  unfold spScale; rw [spEval_spNorm (Nat.mul_pos hcd ha)]
  unfold spEval; rw [Nat.cast_mul]
  have hnum : evalPow1 (pa.map (fun x => c * x)) s = (c : ℝ) * evalPow1 pa s := by
    unfold evalPow1; rw [List.length_map, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi',
        Option.map_some, Option.getD_some]
    rw [show pa.getD i 0 = pa[i] by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']]
    push_cast; ring
  rw [hnum]; ring

theorem spMul_den_pos {a b : SP1} (ha : 0 < a.2) (hb : 0 < b.2) : 0 < (spMul a b).2 := by
  rcases a with ⟨pa, da⟩; rcases b with ⟨pb, db⟩; dsimp only at ha hb
  unfold spMul; dsimp only
  split_ifs
  · norm_num
  · exact spNorm_den_pos (Nat.mul_pos ha hb)

theorem spEval_spMul {a b : SP1} (ha : 0 < a.2) (hb : 0 < b.2) (s : ℝ) :
    spEval (spMul a b) s = spEval a s * spEval b s := by
  rcases a with ⟨pa, da⟩; rcases b with ⟨pb, db⟩; dsimp only at ha hb
  unfold spMul; dsimp only
  by_cases hem : pa.isEmpty || pb.isEmpty
  · simp only [hem, ↓reduceIte, spEval, evalPow1]
    have hdisj : pa = [] ∨ pb = [] := by
      cases pa <;> cases pb <;> simp at hem ⊢
    rcases hdisj with rfl | rfl <;> simp
  · simp only [hem, Bool.false_eq_true, ↓reduceIte]
    rw [spEval_spNorm (Nat.mul_pos ha hb)]; unfold spEval; rw [Nat.cast_mul, div_mul_div_comm]
    congr 1
    unfold evalPow1
    rw [List.length_map, List.length_range]
    have hconv : ∑ k ∈ Finset.range (pa.length + pb.length - 1),
        (((List.range (pa.length + pb.length - 1)).map (fun k =>
          (List.range (k + 1)).foldl (fun acc i =>
            acc + pa.getD i 0 * pb.getD (k - i) 0) 0)).getD k 0 : ℝ) * s ^ k =
        ∑ k ∈ Finset.range (pa.length + pb.length - 1), ∑ i ∈ Finset.range (k + 1),
          (pa.getD i 0 : ℝ) * (pb.getD (k - i) 0 : ℝ) * s ^ k := by
      apply Finset.sum_congr rfl; intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk',
          Option.map_some, Option.getD_some, foldl_range_sum_int]
      push_cast; rw [Finset.sum_mul]
    rw [hconv]
    symm
    trans ∑ p ∈ Finset.range pa.length ×ˢ Finset.range pb.length,
        ((pa.getD p.1 0 : ℝ) * s ^ p.1) * ((pb.getD p.2 0 : ℝ) * s ^ p.2)
    · rw [Finset.sum_product, Finset.sum_mul]; apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
    have hbij : ∑ p ∈ Finset.range pa.length ×ˢ Finset.range pb.length,
          ((pa.getD p.1 0 : ℝ) * s ^ p.1) * ((pb.getD p.2 0 : ℝ) * s ^ p.2) =
        ∑ k ∈ Finset.range (pa.length + pb.length - 1), ∑ i ∈ Finset.range (k + 1),
          if i < pa.length ∧ k - i < pb.length then
            (pa.getD i 0 : ℝ) * (pb.getD (k - i) 0 : ℝ) * s ^ k
          else 0 := by
      have hsig : ∑ k ∈ Finset.range (pa.length + pb.length - 1),
          ∑ i ∈ Finset.range (k + 1),
            (if i < pa.length ∧ k - i < pb.length then
              (pa.getD i 0 : ℝ) * (pb.getD (k - i) 0 : ℝ) * s ^ k
            else 0) =
        ∑ q ∈ (Finset.range (pa.length + pb.length - 1)).sigma (fun k => Finset.range (k + 1)),
          if q.2 < pa.length ∧ q.1 - q.2 < pb.length then
            (pa.getD q.2 0 : ℝ) * (pb.getD (q.1 - q.2) 0 : ℝ) * s ^ q.1
          else 0 :=
        (Finset.sum_sigma (s := Finset.range (pa.length + pb.length - 1))
          (t := fun k => Finset.range (k + 1))
          (f := fun q =>
            if q.2 < pa.length ∧ q.1 - q.2 < pb.length then
              (pa.getD q.2 0 : ℝ) * (pb.getD (q.1 - q.2) 0 : ℝ) * s ^ q.1
            else 0)).symm
      rw [hsig]
      refine Finset.sum_bij_ne_zero (fun p _ _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro ⟨i, j⟩ hp _; simp only [Finset.mem_product, Finset.mem_range] at hp
        simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · intro ⟨i₁, j₁⟩ _ _ ⟨i₂, j₂⟩ _ _ heq
        simp only [Sigma.mk.injEq, heq_eq_eq] at heq; exact Prod.ext heq.2 (by omega)
      · intro ⟨k, i⟩ hk hne
        simp only [Finset.mem_sigma, Finset.mem_range] at hk
        by_cases h1 : i < pa.length ∧ k - i < pb.length
        · refine ⟨(i, k - i), Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1.1, Finset.mem_range.mpr h1.2⟩,
            ?_, by simp; omega⟩
          intro hz; simp only [h1, and_self, ↓reduceIte] at hne
          apply hne
          have hpow : s ^ k = s ^ i * s ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' (by omega)]
          rw [hpow]; linarith [hz]
        · simp [h1] at hne
      · intro ⟨i, j⟩ hp _
        simp only [Finset.mem_product, Finset.mem_range] at hp
        simp only [Nat.add_sub_cancel_left, hp.1, hp.2, and_self, ↓reduceIte]
        rw [pow_add]; ring
    rw [hbij]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro i _
    by_cases h1 : i < pa.length ∧ k - i < pb.length
    · simp [h1]
    · simp only [h1, ↓reduceIte]
      rcases not_and_or.mp h1 with hi | hj
      · have hge : pa.length ≤ i := Nat.le_of_not_lt hi
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
      · have hge : pb.length ≤ k - i := Nat.le_of_not_lt hj
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

/-- `spDeriv` 精确求导。 -/
theorem spDeriv_den_pos {a : SP1} (ha : 0 < a.2) : 0 < (spDeriv a).2 := by
  rcases a with ⟨ps, d⟩; dsimp only at ha
  match ps with
  | [] => norm_num [spDeriv]
  | [_] => simpa [spDeriv] using ha
  | _ :: _ :: _ => exact spNorm_den_pos ha

theorem hasDerivAt_spEval {a : SP1} (ha : 0 < a.2) (s : ℝ) :
    HasDerivAt (fun t : ℝ => spEval a t) (spEval (spDeriv a) s) s := by
  rcases a with ⟨ps, d⟩; dsimp only at ha
  have hbase : HasDerivAt (fun t : ℝ => evalPow1 ps t)
      (∑ i ∈ Finset.range ps.length, (ps.getD i 0 : ℝ) * ((i : ℝ) * s ^ (i - 1))) s :=
    HasDerivAt.fun_sum (u := Finset.range ps.length)
      (fun i _ => (hasDerivAt_pow i s).const_mul (ps.getD i 0 : ℝ))
  have hd := hbase.div_const (d : ℝ)
  have heq : (∑ i ∈ Finset.range ps.length, (ps.getD i 0 : ℝ) * ((i : ℝ) * s ^ (i - 1))) / (d : ℝ) =
      spEval (spDeriv (ps, d)) s := by
    match ps with
    | [] => simp [spDeriv, spEval, evalPow1]
    | [c] => simp [spDeriv, spEval, evalPow1]
    | c0 :: c1 :: rest =>
      simp only [spDeriv]
      rw [spEval_spNorm ha]; unfold spEval; congr 1
      rw [show (c0 :: c1 :: rest).length = (c1 :: rest).length + 1 by simp, Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
      unfold evalPow1; rw [List.length_map, List.length_range]
      apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.mp hi
      have hget : ((List.range (c1 :: rest).length).map (fun i =>
          Int.ofNat (i + 1) * (c1 :: rest).getD i 0)).getD i 0 =
          Int.ofNat (i + 1) * (c1 :: rest).getD i 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi',
            Option.map_some, Option.getD_some]
      rw [hget, Nat.add_sub_cancel, Int.ofNat_eq_natCast]
      have hg : (c0 :: c1 :: rest).getD (i + 1) 0 = (c1 :: rest).getD i 0 := rfl
      rw [hg]; push_cast; ring
  exact heq ▸ hd

/-- Exact `cosLo10` and `cosHi8` on `[g0, g1]` parameterized by `s ∈ [0, 1]`. -/
def spCosBounds (g0 g1 : Int × Nat) : SP1 × SP1 :=
  let dg := spSub (spConst g1.1 g1.2) (spConst g0.1 g0.2)
  let gs : SP1 := spNorm ([g0.1 * Int.ofNat dg.2, dg.1.getD 0 0 * Int.ofNat g0.2], g0.2 * dg.2)
  let g2 := spMul gs gs
  let g4 := spMul g2 g2
  let g6 := spMul g4 g2
  let g8 := spMul g4 g4
  let g10 := spMul g8 g2
  let c6 := spSub (spAdd (spSub (spConst 1 1) (spScale 1 2 g2)) (spScale 1 24 g4)) (spScale 1 720 g6)
  let c8 := spAdd c6 (spScale 1 40320 g8)
  let c10 := spSub c8 (spScale 1 3628800 g10)
  (c10, c8)

/-- Exact `sinLo9`/`sinHi7` bounds on `[g0, g1]` parameterized by `s ∈ [0, 1]`. -/
def spSinBounds (g0 g1 : Int × Nat) : SP1 × SP1 :=
  let dg := spSub (spConst g1.1 g1.2) (spConst g0.1 g0.2)
  let gs : SP1 := spNorm ([g0.1 * Int.ofNat dg.2, dg.1.getD 0 0 * Int.ofNat g0.2], g0.2 * dg.2)
  let g2 := spMul gs gs
  let g3 := spMul g2 gs
  let g5 := spMul g3 g2
  let g7 := spMul g5 g2
  let g9 := spMul g7 g2
  let s7 := spSub (spAdd (spSub gs (spScale 1 6 g3)) (spScale 1 120 g5)) (spScale 1 5040 g7)
  let s9 := spAdd s7 (spScale 1 362880 g9)
  if g1.1 ≤ 0 then (s9, s7)
  else if g0.1 ≥ 0 then (s7, s9)
  else
    let m0 := g0.1.natAbs * g1.2
    let m1 := g1.1.natAbs * g0.2
    let m := max m0 m1
    let md := g0.2 * g1.2
    let err : SP1 := spNorm ([Int.ofNat (m ^ 9)], 362880 * (md ^ 9))
    (spSub s7 err, spAdd s7 err)

def checkSP1Le (pair : Nat × List Int) (exact : SP1) : Bool :=
  let (sc, ps) := pair
  let (es, ed) := exact
  sc > 0 && ed > 0 &&
  (List.range (max ps.length es.length)).all (fun i =>
    ps.getD i 0 * Int.ofNat ed ≤ es.getD i 0 * Int.ofNat sc)

def checkOdeSegExactLink (s : Data.OdeSegCert) : Bool :=
  let g0 := s.g0; let g1 := s.g1
  let dg := spSub (spConst g1.1 g1.2) (spConst g0.1 g0.2)
  let dgn := dg.1.getD 0 0; let dgd := dg.2
  let p_s : SP1 := spNorm (s.pNums, s.pDen)
  let klb_s : SP1 := spNorm (s.klbNums, s.klbDen)
  let dp_s : SP1 := spScale (Int.ofNat dgd) dgn.natAbs (spDeriv p_s)
  let (cLo, cHi) := spCosBounds g0 g1
  let (sLo, sHi) := spSinBounds g0 g1
  let p2 := spMul p_s p_s
  let p3 := spMul p2 p_s
  let one_m_p2 := spSub (spConst 1 1) p2
  let den_sq := spMul (spMul one_m_p2 one_m_p2) one_m_p2
  let Us : List (Int × Nat) := [(159349860184617, 10 ^ 14), (159349860184619, 10 ^ 14)]
  let cs := [cLo, cHi]
  let ss := [sLo, sHi]
  let corners : List (SP1 × SP1 × SP1 × (Bool × (Nat × List Int) × (Nat × List Int))) :=
    (List.range 8).map (fun idx =>
      let u := Us.getD (idx / 4) (0, 1)
      let cv := cs.getD ((idx / 2) % 2) ([], 1)
      let sv := ss.getD (idx % 2) ([], 1)
      let Dv := spSub (spAdd (spConst 1 1) (spScale 2 1 p2))
        (spScale u.1 u.2 (spAdd (spScale 3 1 (spMul p_s cv)) (spMul one_m_p2 sv)))
      let Nv := spMul one_m_p2 (spSub (spConst 1 1) (spScale u.1 u.2 (spAdd (spMul p_s cv) sv)))
      let bar := if s.dir < 0 then spNeg (spSub (spMul dp_s Dv) Nv) else spSub (spMul dp_s Dv) Nv
      let numK := spAdd (spSub (spConst 1 1) (spScale 2 1 p2))
        (spScale u.1 u.2 (spAdd (spMul p3 cv) (spMul one_m_p2 sv)))
      (Dv, bar, numK, s.klbChecks.getD idx (false, (1, []), (1, []))))
  s.pDen > 0 && s.klbDen > 0 && g0.2 > 0 && g1.2 > 0 && dgn > 0 &&
  s.negD.length == 8 && s.bar.length == 8 && s.klbChecks.length == 8 &&
  checkSP1Le s.pPos p_s &&
  checkSP1Le s.pLt1 (spSub (spConst 1 1) p_s) &&
  (List.range 8).all (fun idx =>
    let (Dv, bar, numK, (fl, a, b)) := corners.getD idx (([],1),([],1),([],1),(false,(1,[]),(1,[])))
    checkSP1Le (s.negD.getD idx (1, [])) (spNeg Dv) &&
    checkSP1Le (s.bar.getD idx (1, [])) bar &&
    if fl then
      checkSP1Le a numK &&
      checkSP1Le b (spSub (spMul numK numK) (spMul (spMul klb_s klb_s) den_sq))
    else
      checkSP1Le a (spSub one_m_p2 (spConst 196 10000)) &&
      checkSP1Le b (spSub numK (spScale (klb_s.1.getD 0 0) klb_s.2 (spConst 2744 1000000))))

set_option maxHeartbeats 8000000 in
theorem odeSeg0_link : checkOdeSegExactLink Data.odeSeg0 = true := by decide
set_option maxHeartbeats 8000000 in
theorem odeSeg1_link : checkOdeSegExactLink Data.odeSeg1 = true := by decide
set_option maxHeartbeats 8000000 in
theorem odeSeg2_link : checkOdeSegExactLink Data.odeSeg2 = true := by decide
set_option maxHeartbeats 8000000 in
theorem odeSeg3_link : checkOdeSegExactLink Data.odeSeg3 = true := by decide
set_option maxHeartbeats 12000000 in
theorem odeSeg4_link : checkOdeSegExactLink Data.odeSeg4 = true := by decide
set_option maxHeartbeats 12000000 in
theorem odeSeg5_link : checkOdeSegExactLink Data.odeSeg5 = true := by decide
set_option maxHeartbeats 12000000 in
theorem odeSeg6_link : checkOdeSegExactLink Data.odeSeg6 = true := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem odeSeg7_link : checkOdeSegExactLink Data.odeSeg7 = true := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem odeSeg8_link : checkOdeSegExactLink Data.odeSeg8 = true := by decide
set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem odeSeg9_link : checkOdeSegExactLink Data.odeSeg9 = true := by decide

/-- 所有 10 个 ODE 段的统一内核逐系数回连定理（260 项精确多项式比较）。 -/
theorem odeSegCerts_all_link : Data.odeSegCerts.all checkOdeSegExactLink = true := by
  simp only [Data.odeSegCerts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨odeSeg0_link, odeSeg1_link, odeSeg2_link, odeSeg3_link, odeSeg4_link,
         odeSeg5_link, odeSeg6_link, odeSeg7_link, odeSeg8_link, odeSeg9_link⟩

/-- 节点连续性与重叠校验（纯 `Int` 精确计算）。 -/
def odeSegKnotsOk : Bool :=
  let spEvalAt1 (s : Data.OdeSegCert) : SP1 := spNorm ([s.pNums.sum], s.pDen)
  let spEvalAt0 (s : Data.OdeSegCert) : SP1 := spNorm ([s.pNums.getD 0 0], s.pDen)
  let spLe (a b : SP1) : Bool := a.1.getD 0 0 * Int.ofNat b.2 ≤ b.1.getD 0 0 * Int.ofNat a.2
  -- 后向 0 <- 1 <- 2 <- 3，边界对齐
  spLe (spEvalAt1 Data.odeSeg0) (spEvalAt0 Data.odeSeg1) &&
  spLe (spEvalAt1 Data.odeSeg1) (spEvalAt0 Data.odeSeg2) &&
  spLe (spEvalAt1 Data.odeSeg2) (spEvalAt0 Data.odeSeg3) &&
  Data.odeSeg0.g1 == Data.odeSeg1.g0 &&
  Data.odeSeg1.g1 == Data.odeSeg2.g0 &&
  Data.odeSeg2.g1 == Data.odeSeg3.g0 &&
  -- 前向 4 -> 5 -> 6 -> 7 -> 8 -> 9，边界对齐
  spLe (spEvalAt0 Data.odeSeg5) (spEvalAt1 Data.odeSeg4) &&
  spLe (spEvalAt0 Data.odeSeg6) (spEvalAt1 Data.odeSeg5) &&
  spLe (spEvalAt0 Data.odeSeg7) (spEvalAt1 Data.odeSeg6) &&
  spLe (spEvalAt0 Data.odeSeg8) (spEvalAt1 Data.odeSeg7) &&
  spLe (spEvalAt0 Data.odeSeg9) (spEvalAt1 Data.odeSeg8) &&
  Data.odeSeg4.g1 == Data.odeSeg5.g0 &&
  Data.odeSeg5.g1 == Data.odeSeg6.g0 &&
  Data.odeSeg6.g1 == Data.odeSeg7.g0 &&
  Data.odeSeg7.g1 == Data.odeSeg8.g0 &&
  Data.odeSeg8.g1 == Data.odeSeg9.g0 &&
  -- 重叠覆盖 [-X] ⊆ (-0.739086, -0.739085)
  (Data.odeSeg3.g1 == (-147817, 200000)) &&
  (Data.odeSeg4.g0 == (-369543, 500000)) &&
  (Data.odeSeg0.g0 == (-879, 1000)) &&
  (Data.odeSeg9.g1 == (74, 125)) &&
  -- 初值界：p4(0) ≤ 0.876835，p3(t(-0.739086)) ≤ 0.876836
  spLe (spEvalAt0 Data.odeSeg4) (spConst 876835 1000000)

theorem odeSegKnots_ok : odeSegKnotsOk = true := by decide

/-- `checkSP1Le` 的实数可靠性引理。 -/
theorem sp1_le_of_checkSP1Le {pair : Nat × List Int} {exact : SP1} {s : ℝ}
    (hok : checkSP1Le pair exact = true) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    evalPow1 pair.2 s / (pair.1 : ℝ) ≤ spEval exact s := by
  unfold checkSP1Le at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨hsc, hed⟩, hcoeff⟩ := hok
  exact evalPow1_le_of_coeff_le hsc hed hs0 hs1 hcoeff

/-- `s` 在 `[g0, g1]` 上的 `spEval (spCosBounds g0 g1)` 精确包围 `cos g`。 -/
theorem spCosBounds_sound {g0 g1 : Int × Nat} {s : ℝ}
    (hg0d : 0 < g0.2) (hg1d : 0 < g1.2)
    (_hlt : (g0.1 : ℝ) / (g0.2 : ℝ) < (g1.1 : ℝ) / (g1.2 : ℝ)) :
    let g := (g0.1 : ℝ) / (g0.2 : ℝ) + ((g1.1 : ℝ) / (g1.2 : ℝ) - (g0.1 : ℝ) / (g0.2 : ℝ)) * s
    let (cLo, cHi) := spCosBounds g0 g1
    0 < cLo.2 ∧ 0 < cHi.2 ∧ spEval cLo s ≤ cos g ∧ cos g ≤ spEval cHi s := by
  dsimp only [spCosBounds]
  have hdg_pos : 0 < (spSub (spConst g1.1 g1.2) (spConst g0.1 g0.2)).2 :=
    spSub_den_pos hg1d hg0d
  have hdg_eval : ((spSub (spConst g1.1 g1.2) (spConst g0.1 g0.2)).1.getD 0 0 : ℝ) /
      ((spSub (spConst g1.1 g1.2) (spConst g0.1 g0.2)).2 : ℝ) =
      (g1.1 : ℝ) / (g1.2 : ℝ) - (g0.1 : ℝ) / (g0.2 : ℝ) := by
    have h := spEval_spSub (a := spConst g1.1 g1.2) (b := spConst g0.1 g0.2) hg1d hg0d 0
    rw [spEval_spConst, spEval_spConst] at h
    rw [← h]; unfold spEval evalPow1
    have hl1 : (spSub (spConst g1.1 g1.2) (spConst g0.1 g0.2)).1.length ≤ 1 := by
      unfold spSub spAdd spNeg spConst; dsimp only
      split_ifs <;> simp only [spNorm] <;> split_ifs <;> simp
    by_cases h0 : (spSub (spConst g1.1 g1.2) (spConst g0.1 g0.2)).1.length = 0
    · simp [h0]
    · have hl : (spSub (spConst g1.1 g1.2) (spConst g0.1 g0.2)).1.length = 1 := by omega
      simp [hl]
  set dg := spSub (spConst g1.1 g1.2) (spConst g0.1 g0.2)
  set gs : SP1 := spNorm ([g0.1 * Int.ofNat dg.2, dg.1.getD 0 0 * Int.ofNat g0.2], g0.2 * dg.2)
  have hgs_d : 0 < gs.2 := spNorm_den_pos (Nat.mul_pos hg0d hdg_pos)
  set g : ℝ := (g0.1 : ℝ) / (g0.2 : ℝ) + ((g1.1 : ℝ) / (g1.2 : ℝ) - (g0.1 : ℝ) / (g0.2 : ℝ)) * s
  have hgs_e : spEval gs s = g := by
    rw [spEval_spNorm (Nat.mul_pos hg0d hdg_pos)]
    unfold spEval evalPow1
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_one, mul_one]
    have hg0R : (g0.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg0d.ne'
    have hdgR : (dg.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdg_pos.ne'
    push_cast; simp only [Int.ofNat_eq_natCast]; push_cast
    rw [show ((g0.1 : ℝ) * (dg.2 : ℝ) + (dg.1.getD 0 0 : ℝ) * (g0.2 : ℝ) * s) / ((g0.2 : ℝ) * (dg.2 : ℝ)) =
      (g0.1 : ℝ) / (g0.2 : ℝ) + ((dg.1.getD 0 0 : ℝ) / (dg.2 : ℝ)) * s by field_simp [hg0R, hdgR]]
    rw [hdg_eval]
  have h1d : 0 < (spConst 1 1).2 := by decide
  set g2 := spMul gs gs
  set g4 := spMul g2 g2
  set g6 := spMul g4 g2
  set g8 := spMul g4 g4
  set g10 := spMul g8 g2
  have hg2d : 0 < g2.2 := spMul_den_pos hgs_d hgs_d
  have hg4d : 0 < g4.2 := spMul_den_pos hg2d hg2d
  have hg6d : 0 < g6.2 := spMul_den_pos hg4d hg2d
  have hg8d : 0 < g8.2 := spMul_den_pos hg4d hg4d
  have hg10d : 0 < g10.2 := spMul_den_pos hg8d hg2d
  set t1 := spSub (spConst 1 1) (spScale 1 2 g2)
  set t2 := spAdd t1 (spScale 1 24 g4)
  set c6 := spSub t2 (spScale 1 720 g6)
  set c8 := spAdd c6 (spScale 1 40320 g8)
  set c10 := spSub c8 (spScale 1 3628800 g10)
  have ht1d : 0 < t1.2 := spSub_den_pos h1d (spScale_den_pos (by norm_num) hg2d)
  have ht2d : 0 < t2.2 := spAdd_den_pos ht1d (spScale_den_pos (by norm_num) hg4d)
  have hc6d : 0 < c6.2 := spSub_den_pos ht2d (spScale_den_pos (by norm_num) hg6d)
  have hc8d : 0 < c8.2 := spAdd_den_pos hc6d (spScale_den_pos (by norm_num) hg8d)
  have hc10d : 0 < c10.2 := spSub_den_pos hc8d (spScale_den_pos (by norm_num) hg10d)
  have hc8_eq : spEval c8 s = cosHi8 g := by
    show spEval (spAdd c6 (spScale 1 40320 g8)) s = cosHi8 g
    rw [spEval_spAdd hc6d (spScale_den_pos (by norm_num) hg8d)]
    change spEval (spSub t2 (spScale 1 720 g6)) s + _ = _
    rw [spEval_spSub ht2d (spScale_den_pos (by norm_num) hg6d)]
    change (spEval (spAdd t1 (spScale 1 24 g4)) s - _) + _ = _
    rw [spEval_spAdd ht1d (spScale_den_pos (by norm_num) hg4d)]
    change ((spEval (spSub (spConst 1 1) (spScale 1 2 g2)) s + _) - _) + _ = _
    rw [spEval_spSub h1d (spScale_den_pos (by norm_num) hg2d), spEval_spConst,
        spEval_spScale (by norm_num) hg2d, spEval_spScale (by norm_num) hg4d,
        spEval_spScale (by norm_num) hg6d, spEval_spScale (by norm_num) hg8d]
    change (((1 : ℝ) / 1 - (1 / 2) * spEval (spMul gs gs) s + (1 / 24) * spEval (spMul g2 g2) s) -
      (1 / 720) * spEval (spMul g4 g2) s) + (1 / 40320) * spEval (spMul g4 g4) s = _
    rw [spEval_spMul hg4d hg4d, spEval_spMul hg4d hg2d, spEval_spMul hg2d hg2d,
        spEval_spMul hgs_d hgs_d, hgs_e]
    unfold cosHi8 cosLo6; norm_num; ring
  have hc10_eq : spEval c10 s = cosLo10 g := by
    show spEval (spSub c8 (spScale 1 3628800 g10)) s = cosLo10 g
    rw [spEval_spSub hc8d (spScale_den_pos (by norm_num) hg10d), hc8_eq,
        spEval_spScale (by norm_num) hg10d]
    have hg10e : spEval g10 s = g ^ 10 := by
      have hg2e : spEval g2 s = g * g := by
        show spEval (spMul gs gs) s = g * g; rw [spEval_spMul hgs_d hgs_d, hgs_e]
      have hg4e : spEval g4 s = (g * g) * (g * g) := by
        show spEval (spMul g2 g2) s = (g * g) * (g * g); rw [spEval_spMul hg2d hg2d, hg2e]
      have hg8e : spEval g8 s = ((g * g) * (g * g)) * ((g * g) * (g * g)) := by
        show spEval (spMul g4 g4) s = _; rw [spEval_spMul hg4d hg4d, hg4e]
      show spEval (spMul g8 g2) s = g ^ 10
      rw [spEval_spMul hg8d hg2d, hg8e, hg2e]; ring
    rw [hg10e]; unfold cosLo10 cosHi8 cosLo6; norm_num; ring
  refine ⟨hc10d, hc8d, ?_, ?_⟩
  · rw [hc10_eq]; exact cosLo10_le_cos g
  · rw [hc8_eq]; exact cos_le_cosHi8 g

/-! ## 5. `job1`（3 盒）、`job2`（3 盒）、`job3`（12 盒）与 `job0`（42 盒）核内逐系数回连 -/

/-- `job1`/`job2` 专用：在精确有理数 `ℚ` 上（借助 `Int`/`Nat` 约分）计算 `P_prof(0, g*invL0, y)` 作为 `y` 的多项式。 -/
def spQAdd (a b : Int × Nat) : Int × Nat :=
  let (n1, d1) := a; let (n2, d2) := b
  if d1 == d2 then
    let g := Nat.gcd d1 (n1 + n2).natAbs
    if g ≤ 1 then (n1 + n2, d1) else ((n1 + n2) / Int.ofNat g, d1 / g)
  else
    let g := Nat.gcd d1 d2
    let n := n1 * Int.ofNat (d2 / g) + n2 * Int.ofNat (d1 / g)
    let d := d1 * (d2 / g)
    let g2 := Nat.gcd d n.natAbs
    if g2 ≤ 1 then (n, d) else (n / Int.ofNat g2, d / g2)

def spQSub (a b : Int × Nat) : Int × Nat := spQAdd a (-b.1, b.2)

def spQMul (a b : Int × Nat) : Int × Nat :=
  let (n1, d1) := a; let (n2, d2) := b
  let n := n1 * n2; let d := d1 * d2
  let g := Nat.gcd d n.natAbs
  if g ≤ 1 then (n, d) else (n / Int.ofNat g, d / g)

def spQLe (a b : Int × Nat) : Bool :=
  a.1 * Int.ofNat b.2 ≤ b.1 * Int.ofNat a.2

/-- 精确计算 `|∂P/∂t_g|` `L¹` 上界（分母 `profDen`）。 -/
def absDPdtgNum : Nat :=
  (List.range 10).foldl (fun s1 i =>
    s1 + (List.range 10).foldl (fun s2 j =>
      s2 + (List.range 10).foldl (fun s3 k =>
        s3 + j * (((Data.profPow3.getD i []).getD j []).getD k 0).natAbs) 0) 0) 0

/-- 精确计算 `|∂P/∂t_a|` `L¹` 上界（分母 `profDen`）。 -/
def absDPdtaNum : Nat :=
  (List.range 10).foldl (fun s1 i =>
    s1 + (List.range 10).foldl (fun s2 j =>
      s2 + (List.range 10).foldl (fun s3 k =>
        s3 + i * (((Data.profPow3.getD i []).getD j []).getD k 0).natAbs) 0) 0) 0

/-- 将 `odeSeg` 的 `klb` 在 `[z0, z1]` 上重参数化为 `s ∈ [0, 1]`（`z = z0 + (z1 - z0) * s`）。 -/
def spEvalKlbSub (seg : Data.OdeSegCert) (z0 z1 : Int × Nat) : SP1 :=
  let s0 := seg.g0; let s1 := seg.g1
  let ds := spQSub s1 s0
  let t0 := spQMul (spQSub z0 s0) (Int.ofNat ds.2, ds.1.natAbs)
  let dt := spQMul (spQSub z1 z0) (Int.ofNat ds.2, ds.1.natAbs)
  let lin : SP1 := spNorm ([t0.1 * Int.ofNat dt.2, dt.1 * Int.ofNat t0.2], t0.2 * dt.2)
  let klb := seg.klbNums
  let (res, _) := klb.foldl (fun (acc, cur) c =>
    (spAdd acc (spScale c seg.klbDen cur), spMul cur lin)) (spConst 0 1, spConst 1 1)
  res

/-- 精确计算 `sin(q) ≈ q - q^3/6` 与 `cos(q) ≈ 1 - q^2/2 + q^4/24` 及余项上界。 -/
def spSinQBound (q0 q1 : Int × Nat) : SP1 × (Int × Nat) :=
  let dq := spQSub q1 q0
  let qs : SP1 := spNorm ([q0.1 * Int.ofNat dq.2, dq.1 * Int.ofNat q0.2], q0.2 * dq.2)
  let q3 := spMul (spMul qs qs) qs
  let m := if q0.1.natAbs * q1.2 ≥ q1.1.natAbs * q0.2 then (Int.ofNat q0.1.natAbs, q0.2) else (Int.ofNat q1.1.natAbs, q1.2)
  let err := spQMul (m.1 ^ 5, m.2 ^ 5) (1, 120)
  (spSub qs (spScale 1 6 q3), err)

def spCosQBound (q0 q1 : Int × Nat) : SP1 × (Int × Nat) :=
  let dq := spQSub q1 q0
  let qs : SP1 := spNorm ([q0.1 * Int.ofNat dq.2, dq.1 * Int.ofNat q0.2], q0.2 * dq.2)
  let q2 := spMul qs qs
  let q4 := spMul q2 q2
  let m := if q0.1.natAbs * q1.2 ≥ q1.1.natAbs * q0.2 then (Int.ofNat q0.1.natAbs, q0.2) else (Int.ofNat q1.1.natAbs, q1.2)
  let err := spQMul (m.1 ^ 6, m.2 ^ 6) (1, 720)
  (spAdd (spSub (spConst 1 1) (spScale 1 2 q2)) (spScale 1 24 q4), err)

/-- 精确检查 `job1` / `job2` 单个 `Job12Cert` 盒（与 `gen_lean17j_data_final.py` L439-488 完全一致）。 -/
def checkJob12ExactLink (g_val : Int × Nat) (b : Data.Job12Cert) : Bool :=
  let seg := Data.odeSegCerts.getD b.segIdx Data.odeSeg0
  let tg := spQMul g_val (invL0Num, invL0Den)
  let P_y : List (Int × Nat) := (List.range 10).map (fun k =>
    (List.range 10).foldl (fun s i =>
      let inner := (List.range 10).foldl (fun (acc, tp) j =>
        let c := ((Data.profPow3.getD i []).getD j []).getD k 0
        (spQAdd acc (spQMul (c, Data.profDen.toNat) tp), spQMul tp tg)) ((0, 1), (1, 1))
      spQAdd s inner.1) (0, 1))
  let err_P := spQMul (Int.ofNat absDPdtgNum, Data.profDen.toNat) (1, 10 ^ 16)
  let (cLo, cHi) := spCosBounds g_val g_val
  let (sLo, sHi) := spSinBounds g_val g_val
  let cl : Int × Nat := (cLo.1.getD 0 0, cLo.2)
  let ch : Int × Nat := (cHi.1.getD 0 0, cHi.2)
  let sl : Int × Nat := (sLo.1.getD 0 0, sLo.2)
  let sh : Int × Nat := (sHi.1.getD 0 0, sHi.2)
  let cg := spQMul (spQAdd cl ch) (1, 2)
  let sg := spQMul (spQAdd sl sh) (1, 2)
  let ec := spQMul (spQSub ch cl) (1, 2)
  let es := spQMul (spQSub sh sl) (1, 2)
  let err_g0 := if spQLe ec es then es else ec
  let UQ : Int × Nat := (159349860184618, 10 ^ 14)
  let UErr : Int × Nat := (1, 10 ^ 14)
  let q0 := b.q0; let q1 := b.q1; let y0 := b.y0; let y1 := b.y1
  let dq := spQSub q1 q0; let dy := spQSub y1 y0
  let z0 := spQSub g_val q1; let z1 := spQSub g_val q0
  let klb := spEvalKlbSub seg z0 z1
  -- klb_q(s) = klb(1 - s)
  let (klb_q0, _) := klb.1.foldl (fun (acc, cur) c =>
    (spAdd acc (spScale c klb.2 cur), spMul cur ([1, -1], 1))) (spConst 0 1, spConst 1 1)
  let klb_q := if spQLe z1 (-763, 1000) then
    let c0 := spQMul (38, 10) (spQSub (-763, 1000) z1)
    let c1 := spQMul (38, 10) dq
    spAdd klb_q0 (spNorm ([c0.1 * Int.ofNat c1.2, c1.1 * Int.ofNat c0.2], c0.2 * c1.2))
  else klb_q0
  let (sin_q, err_sq) := spSinQBound q0 q1
  let (cos_q, err_cq) := spCosQBound q0 q1
  let err_tot := spQAdd (spQAdd (spQAdd err_P err_cq)
    (spQMul UQ (spQAdd (spQMul (2, 1) err_g0) err_sq))) (spQMul (2, 1) UErr)
  -- B_y(t) = (1 - y(t)^2) * P_y(y(t))
  let y_lin : SP1 := spNorm ([y0.1 * Int.ofNat dy.2, dy.1 * Int.ofNat y0.2], y0.2 * dy.2)
  let (By0, _) := P_y.foldl (fun (acc, cur) c =>
    (spAdd acc (spScale c.1 c.2 cur), spMul cur y_lin)) (spConst 0 1, spConst 1 1)
  let By := spMul By0 (spSub (spConst 1 1) (spMul y_lin y_lin))
  -- 逐系数比对 F[a][b]
  let nq := max b.poly.length (max klb_q.1.length (max cos_q.1.length sin_q.1.length))
  let ny := max ((b.poly.getD 0 []).length) By.1.length
  b.scale > 0 &&
  (List.range nq).all (fun a =>
    (List.range ny).all (fun k =>
      let t_By : Int × Nat := if a == 0 then (-By.1.getD k 0, By.2) else (0, 1)
      let t_klb : Int × Nat := if k == 0 then (klb_q.1.getD a 0, klb_q.2) else (0, 1)
      let t_const : Int × Nat := if a == 0 && k == 0 then spQSub (1, 1) err_tot else (0, 1)
      let t_cos : Int × Nat := if k == 0 then (-cos_q.1.getD a 0, cos_q.2) else (0, 1)
      let y_k : Int × Nat := if k == 0 then y0 else if k == 1 then dy else (0, 1)
      let t_yg : Int × Nat := if a == 0 then spQMul (-y_k.1, y_k.2) (spQAdd (1, 1) (spQMul UQ sg)) else (0, 1)
      let t_sin : Int × Nat := spQMul (spQMul UQ cg) (spQMul y_k (sin_q.1.getD a 0, sin_q.2))
      let fij := spQAdd (spQAdd (spQAdd (spQAdd (spQAdd t_By t_klb) t_const) t_cos) t_yg) t_sin
      spQLe ((b.poly.getD a []).getD k 0, b.scale) fij))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem job1Certs_link : Data.job1Certs.all (checkJob12ExactLink (-837, 1000)) = true := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem job2Certs_link : Data.job2Certs.all (checkJob12ExactLink (55, 100)) = true := by decide

/-- 精确计算 `y = 24/100` 处的 `P_y24[i][j]` 及 `branch ∈ {0, 1}` 下的 1D 多项式 `P_g`。 -/
def spPgAtY24 (branch : Nat) : SP1 :=
  let tg_lin : SP1 := ([0, invL0Num], invL0Den)
  let ta_lin : SP1 := if branch == 0 then
    spNorm ([100 * Int.ofNat invL0Den + 46 * invL0Num, 100 * invL0Num], 100 * invL0Den)
  else spConst 1 1
  let (res, _) := (List.range 10).foldl (fun (P_g, ta_p) i =>
    let (row_p, _) := (List.range 10).foldl (fun (rp, tg_p) j =>
      let pyij : Int × Nat := (List.range 10).foldl (fun (acc, yp) k =>
        let c := ((Data.profPow3.getD i []).getD j []).getD k 0
        (spQAdd acc (spQMul (c, Data.profDen.toNat) yp), spQMul yp (24, 100))) ((0, 1), (1, 1)) |>.1
      (spAdd rp (spScale pyij.1 pyij.2 tg_p), spMul tg_p tg_lin)) (spConst 0 1, spConst 1 1)
    (spAdd P_g (spMul ta_p row_p), spMul ta_p ta_lin)) (spConst 0 1, spConst 1 1)
  res

/-- 构造 `(u0 + dz * s + dq * t)^m` 幂表（`deg ≤ 4` 或 `len(P_g) - 1`）。 -/
def buildBivarPows (u0 dz dq : Int × Nat) (deg : Nat) : List (List (List (Int × Nat))) :=
  let rec go : Nat → List (List (List (Int × Nat)))
    | 0 => [[[(1, 1)]]]
    | k + 1 =>
      let prevs := go k
      let prev := prevs.getLast!
      let sz := k + 2
      let cur0 : List (List (Int × Nat)) := (List.range sz).map (fun _ => (List.range sz).map (fun _ => (0, 1)))
      let cur := (List.range (k + 1)).foldl (fun mat a =>
        (List.range (k + 1 - a)).foldl (fun mat b =>
          let v := (prev.getD a []).getD b (0, 1)
          if v.1 == 0 then mat
          else
            let upd (m : List (List (Int × Nat))) (ai bi : Nat) (dv : Int × Nat) :=
              m.set ai ((m.getD ai []).set bi (spQAdd ((m.getD ai []).getD bi (0, 1)) dv))
            let m1 := upd mat a b (spQMul u0 v)
            let m2 := upd m1 (a + 1) b (spQMul dz v)
            upd m2 a (b + 1) (spQMul dq v)) mat) cur0
      prevs ++ [cur]
  go deg

/-- 精确检查 `job3` 单个 `Job3Cert` 盒（与 `gen_lean17j_data_final.py` L494-559 完全一致）。 -/
def checkJob3ExactLink (Pg0 Pg1 : SP1) (b : Data.Job3Cert) : Bool :=
  let seg := Data.odeSegCerts.getD b.segIdx Data.odeSeg0
  let P_g := if b.branch == 0 then Pg0 else Pg1
  let z0 := b.z0; let z1 := b.z1; let q0 := b.q0; let q1 := b.q1
  let dz := spQSub z1 z0; let dq := spQSub q1 q0
  let klb0 := spEvalKlbSub seg z0 z1
  let klb := if spQLe z1 (-763, 1000) then
    let c0 := spQMul (38, 10) (spQSub (-763, 1000) z0)
    let c1 := spQMul (-38, 10) dz
    spAdd klb0 (spNorm ([c0.1 * Int.ofNat c1.2, c1.1 * Int.ofNat c0.2], c0.2 * c1.2))
  else klb0
  let y0 : Int × Nat := (24, 100)
  let one_m_y2 : Int × Nat := (9424, 10000)
  let g0 := spQAdd z0 q0; let g1 := spQAdd z1 q1
  let gm := spQMul (spQAdd g0 g1) (1, 2)
  let rad_g := spQMul (spQSub g1 g0) (1, 2)
  let (cLo, cHi) := spCosBounds gm gm
  let (sLo, sHi) := spSinBounds gm gm
  let cl : Int × Nat := (cLo.1.getD 0 0, cLo.2)
  let ch : Int × Nat := (cHi.1.getD 0 0, cHi.2)
  let sl : Int × Nat := (sLo.1.getD 0 0, sLo.2)
  let sh : Int × Nat := (sHi.1.getD 0 0, sHi.2)
  let cgm := spQMul (spQAdd cl ch) (1, 2)
  let sgm := spQMul (spQAdd sl sh) (1, 2)
  let ec := spQMul (spQSub ch cl) (1, 2)
  let es := spQMul (spQSub sh sl) (1, 2)
  let err_g0 := if spQLe ec es then es else ec
  let u0 := spQSub g0 gm
  let deg_t : Nat := 4
  let Gpow := buildBivarPows g0 dz dq (P_g.1.length - 1)
  let Upow := buildBivarPows u0 dz dq deg_t
  let ds_seq : List (Int × Nat) := [sgm, cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2)]
  let dc_seq : List (Int × Nat) := [cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2), sgm]
  let facs : List Nat := [1, 1, 2, 6, 24]
  let sin_g (a bb : Nat) : Int × Nat :=
    (List.range 5).foldl (fun acc m =>
      let fs := spQMul (ds_seq.getD (m % 4) (0, 1)) (1, facs.getD m 1)
      let uv := ((Upow.getD m []).getD a []).getD bb (0, 1)
      spQAdd acc (spQMul fs uv)) (0, 1)
  let cos_g (a bb : Nat) : Int × Nat :=
    (List.range 5).foldl (fun acc m =>
      let fc := spQMul (dc_seq.getD (m % 4) (0, 1)) (1, facs.getD m 1)
      let uv := ((Upow.getD m []).getD a []).getD bb (0, 1)
      spQAdd acc (spQMul fc uv)) (0, 1)
  let rad_sum := (List.range 5).foldl (fun (acc, rp) m =>
    (spQAdd acc (spQMul rp (1, facs.getD m 1)), spQMul rp rad_g)) ((0, 1), (1, 1)) |>.1
  let err_gt := spQAdd (spQMul err_g0 rad_sum) (spQMul (rad_g.1 ^ 5, rad_g.2 ^ 5) (1, 120))
  let (sin_q, err_sq) := spSinQBound q0 q1
  let (cos_q, err_cq) := spCosQBound q0 q1
  let UQ : Int × Nat := (159349860184618, 10 ^ 14)
  let UErr : Int × Nat := (1, 10 ^ 14)
  let P_INV_L_ERR := spQMul (Int.ofNat (2 * absDPdtaNum + absDPdtgNum), Data.profDen.toNat) (2, 10 ^ 16)
  let err_tot := spQAdd (spQAdd (spQAdd (spQAdd P_INV_L_ERR err_cq)
    (spQMul UQ (spQAdd (spQMul (2, 1) err_gt) err_sq))) (spQMul (2, 1) UErr))
    (spQMul UQ (spQMul err_gt err_sq))
  let nz := max b.poly.length (max P_g.1.length (max klb.1.length 5))
  let nq := max ((b.poly.getD 0 []).length) (max P_g.1.length (4 + sin_q.1.length))
  b.scale > 0 &&
  (List.range nz).all (fun a =>
    (List.range nq).all (fun bb =>
      let t_Pg := (List.range P_g.1.length).foldl (fun acc m =>
        let c := spQMul one_m_y2 (P_g.1.getD m 0, P_g.2)
        if c.1 == 0 then acc
        else
          let gv := ((Gpow.getD m []).getD a []).getD bb (0, 1)
          spQSub acc (spQMul c gv)) (0, 1)
      let t_klb : Int × Nat := if bb == 0 then (klb.1.getD a 0, klb.2) else (0, 1)
      let t_const : Int × Nat := if a == 0 && bb == 0 then spQSub (spQSub (1, 1) y0) err_tot else (0, 1)
      let t_cos : Int × Nat := if a == 0 then (-cos_q.1.getD bb 0, cos_q.2) else (0, 1)
      let t_sin := if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then
        spQMul (spQMul (-UQ.1, UQ.2) y0) (sin_g a bb) else (0, 1)
      let t_cs := (List.range (min (bb + 1) 5)).foldl (fun acc b1 =>
        let b2 := bb - b1
        if a ≤ 4 && a + b1 ≤ 4 && b2 < sin_q.1.length then
          spQAdd acc (spQMul (spQMul UQ y0) (spQMul (cos_g a b1) (sin_q.1.getD b2 0, sin_q.2)))
        else acc) (0, 1)
      let fab := spQAdd (spQAdd (spQAdd (spQAdd (spQAdd t_Pg t_klb) t_const) t_cos) t_sin) t_cs
      spQLe ((b.poly.getD a []).getD bb 0, b.scale) fab))

def pg0Cached : SP1 := spPgAtY24 0
def pg1Cached : SP1 := spPgAtY24 1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 24000000 in
theorem job3Certs_br1_link :
    (Data.job3Certs.filter (fun b => b.branch == 1)).all (checkJob3ExactLink pg0Cached pg1Cached) = true := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 24000000 in
theorem job3Certs_br0_link :
    (Data.job3Certs.filter (fun b => b.branch == 0)).all (checkJob3ExactLink pg0Cached pg1Cached) = true := by
  decide

theorem job3Certs_link : Data.job3Certs.all (checkJob3ExactLink pg0Cached pg1Cached) = true := by
  rw [List.all_eq_true]
  intro b hb
  by_cases h1 : b.branch == 1
  · exact List.all_eq_true.mp job3Certs_br1_link b (List.mem_filter.mpr ⟨hb, h1⟩)
  · have h0 : (b.branch == 0) = true := by
      have : Data.job3Certs.all (fun x => x.branch == 0 || x.branch == 1) = true := by decide
      have hx := List.all_eq_true.mp this b hb
      simpa [h1] using hx
    exact List.all_eq_true.mp job3Certs_br0_link b (List.mem_filter.mpr ⟨hb, h0⟩)

/-- 预计算 `P_L_gy[j][k] = profPow3[0][j][k] * invL0^j`（分母为 `profDen * invL0Den^9`）。 -/
def pLgyCached : List (List Int) :=
  (Data.profPow3.getD 0 []).mapIdx (fun j row =>
    row.map (fun v => v * (invL0Num ^ j) * Int.ofNat (invL0Den ^ (9 - j))))

def pLgyBaseDen : Nat := Data.profDen.toNat * (invL0Den ^ 9)

/-- 预计算单个 `Job0Cert` 对应的精确 3D 多项式差表并与 `b.poly` 逐系数比对（与 `gen_lean17j_data_final.py` L355-413 一致）。 -/
def checkJob0ExactLink (b : Data.Job0Cert) : Bool :=
  let seg := Data.odeSegCerts.getD b.segIdx Data.odeSeg0
  let z0 := b.z0; let z1 := b.z1; let q0 := b.q0; let q1 := b.q1; let y0 := b.y0; let y1 := b.y1
  let dz := spQSub z1 z0; let dq := spQSub q1 q0; let dy := spQSub y1 y0
  let klb0 := spEvalKlbSub seg z0 z1
  let klb := if spQLe z1 (-763, 1000) then
    let c0 := spQMul (38, 10) (spQSub (-763, 1000) z0)
    let c1 := spQMul (-38, 10) dz
    spAdd klb0 (spNorm ([c0.1 * Int.ofNat c1.2, c1.1 * Int.ofNat c0.2], c0.2 * c1.2))
  else klb0
  let g0 := spQAdd z0 q0; let g1 := spQAdd z1 q1
  let gm := spQMul (spQAdd g0 g1) (1, 2)
  let rad_g := spQMul (spQSub g1 g0) (1, 2)
  let (cLo, cHi) := spCosBounds gm gm
  let (sLo, sHi) := spSinBounds gm gm
  let cl : Int × Nat := (cLo.1.getD 0 0, cLo.2)
  let ch : Int × Nat := (cHi.1.getD 0 0, cHi.2)
  let sl : Int × Nat := (sLo.1.getD 0 0, sLo.2)
  let sh : Int × Nat := (sHi.1.getD 0 0, sHi.2)
  let cgm := spQMul (spQAdd cl ch) (1, 2)
  let sgm := spQMul (spQAdd sl sh) (1, 2)
  let ec := spQMul (spQSub ch cl) (1, 2)
  let es := spQMul (spQSub sh sl) (1, 2)
  let err_g0 := if spQLe ec es then es else ec
  let u0 := spQSub g0 gm
  let Upow := buildBivarPows u0 dz dq 4
  let ds_seq : List (Int × Nat) := [sgm, cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2)]
  let dc_seq : List (Int × Nat) := [cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2), sgm]
  let facs : List Nat := [1, 1, 2, 6, 24]
  let sin_g (a bb : Nat) : Int × Nat :=
    (List.range 5).foldl (fun acc m =>
      let fs := spQMul (ds_seq.getD (m % 4) (0, 1)) (1, facs.getD m 1)
      let uv := ((Upow.getD m []).getD a []).getD bb (0, 1)
      spQAdd acc (spQMul fs uv)) (0, 1)
  let cos_g (a bb : Nat) : Int × Nat :=
    (List.range 5).foldl (fun acc m =>
      let fc := spQMul (dc_seq.getD (m % 4) (0, 1)) (1, facs.getD m 1)
      let uv := ((Upow.getD m []).getD a []).getD bb (0, 1)
      spQAdd acc (spQMul fc uv)) (0, 1)
  let rad_sum := (List.range 5).foldl (fun (acc, rp) m =>
    (spQAdd acc (spQMul rp (1, facs.getD m 1)), spQMul rp rad_g)) ((0, 1), (1, 1)) |>.1
  let err_gt := spQAdd (spQMul err_g0 rad_sum) (spQMul (rad_g.1 ^ 5, rad_g.2 ^ 5) (1, 120))
  let (sin_q, err_sq) := spSinQBound q0 q1
  let (cos_q, err_cq) := spCosQBound q0 q1
  let UQ : Int × Nat := (159349860184618, 10 ^ 14)
  let UErr : Int × Nat := (1, 10 ^ 14)
  let P_L_ERR := spQMul (Int.ofNat absDPdtgNum, Data.profDen.toNat) (1, 10 ^ 16)
  let err_tot := spQAdd (spQAdd (spQAdd (spQAdd P_L_ERR err_cq)
    (spQMul UQ (spQAdd (spQMul (2, 1) err_gt) err_sq))) (spQMul (2, 1) UErr))
    (spQMul UQ (spQMul err_gt err_sq))
  -- 使用纯 `Int` 仿射移位 `intPolyShift2`（无 gcd！）移位 `pLgyCached` 到 `g` 与 `y`
  let d1 := z0.2 * z1.2 * q0.2 * q1.2
  let dg_n0 := g0.1
  let d_g := g0.2 * dz.2 * dq.2
  -- G(s,t) = (g0 + dz*s + dq*t) 移位至 [0,1]^2，用 `buildBivarPows`（10 阶）
  -- 先移位 y 轴：将 pLgyCached 按 y = y0 + dy*u 用 `intPolyShift1` 移位 -> 10×10 整数表（分母 pLgyBaseDen * d_y^9）
  let dy_d := y0.2 * y1.2
  let y0_i := y0.1 * Int.ofNat y1.2
  let dy_i := y1.1 * Int.ofNat y0.2 - y0_i
  let P_gy_sh := pLgyCached.map (fun row => intPolyShift1 row y0_i dy_i dy_d)
  let dP_y := pLgyBaseDen * (dy_d ^ 9)
  -- (1 - y(u)^2) 系数：分母 dy_d^2
  let omy0 : Int := Int.ofNat (dy_d ^ 2) - y0_i * y0_i
  let omy1 : Int := -2 * y0_i * dy_i
  let omy2 : Int := -(dy_i * dy_i)
  let omy := [omy0, omy1, omy2]
  let d_omy := dy_d ^ 2
  -- 将 P_gy_sh 乘 (1 - y^2) 得到 10×12 整数表（分母 dP_y * d_omy）
  let BP_y := P_gy_sh.map (fun row =>
    (List.range 12).map (fun m =>
      (List.range 3).foldl (fun acc r =>
        if r ≤ m then acc + row.getD (m - r) 0 * omy.getD r 0 else acc) 0))
  let dBP_y := dP_y * d_omy
  -- 对 g 轴做 10×10 二元展开（直接用 `int` 无 gcd！）
  let dz_n := dz.1; let dq_n := dq.1
  let d_all : Nat := g0.2 * dz.2 * dq.2
  let g0_i : Int := g0.1 * Int.ofNat (dz.2 * dq.2)
  let dz_i : Int := dz_n * Int.ofNat (g0.2 * dq.2)
  let dq_i : Int := dq_n * Int.ofNat (g0.2 * dz.2)
  -- 构造纯整数 (g0_i + dz_i*s + dq_i*t)^j 表（j = 0..9）
  let rec gpowsInt : Nat → List (List (List Int))
    | 0 => [[[1]]]
    | k + 1 =>
      let prevs := gpowsInt k
      let prev := prevs.getLast!
      let sz := k + 2
      let cur0 : List (List Int) := (List.range sz).map (fun _ => (List.range sz).map (fun _ => 0))
      let cur := (List.range (k + 1)).foldl (fun mat a =>
        (List.range (k + 1 - a)).foldl (fun mat bb =>
          let v := (prev.getD a []).getD bb 0
          if v == 0 then mat
          else
            let upd (m : List (List Int)) (ai bi : Nat) (dv : Int) :=
              m.set ai ((m.getD ai []).set bi (((m.getD ai []).getD bi 0) + dv))
            upd (upd (upd mat a bb (v * g0_i)) (a + 1) bb (v * dz_i)) a (bb + 1) (v * dq_i)) mat) cur0
      prevs ++ [cur]
  let GpowI := gpowsInt 9
  -- 计算 `-P3 * (1 - y^2)` 精确分子表（分母 dBP_y * d_all^9）
  let dP3_all := dBP_y * (d_all ^ 9)
  let d_all_pows := (List.range 10).map (fun j => Int.ofNat (d_all ^ (9 - j)))
  let negP3 (a bb m : Nat) : Int :=
    -(List.range 10).foldl (fun acc j =>
      if a + bb ≤ j then
        let cv := (BP_y.getD j []).getD m 0
        let gv := ((GpowI.getD j []).getD a []).getD bb 0
        acc + cv * gv * d_all_pows.getD j 0
      else acc) 0
  let _ := d1; let _ := dg_n0; let _ := d_g
  let nz := max b.poly.length (max klb.1.length 5)
  let nq := max ((b.poly.getD 0 []).length) (4 + sin_q.1.length)
  let ny := max (((b.poly.getD 0 []).getD 0 []).length) 12
  b.scale > 0 &&
  (List.range nz).all (fun a =>
    (List.range nq).all (fun bb =>
      let t_klb : Int × Nat := if bb == 0 then (klb.1.getD a 0, klb.2) else (0, 1)
      let t_const0 : Int × Nat := if a == 0 && bb == 0 then spQSub (1, 1) err_tot else (0, 1)
      let t_cos : Int × Nat := if a == 0 then (-cos_q.1.getD bb 0, cos_q.2) else (0, 1)
      let sg_ab := if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then sin_g a bb else (0, 1)
      let cs_ab := (List.range (min (bb + 1) 5)).foldl (fun acc b1 =>
        let b2 := bb - b1
        if a ≤ 4 && a + b1 ≤ 4 && b2 < sin_q.1.length then
          spQAdd acc (spQMul (cos_g a b1) (sin_q.1.getD b2 0, sin_q.2))
        else acc) (0, 1)
      let rem0 := spQAdd (spQAdd t_klb t_const0) t_cos
      let y_terms (m : Nat) : Int × Nat :=
        if m == 0 then
          let t_y0 := if a == 0 && bb == 0 then (-y0.1, y0.2) else (0, 1)
          let t_sg := spQMul (spQMul (-UQ.1, UQ.2) y0) sg_ab
          let t_cs := spQMul (spQMul UQ y0) cs_ab
          spQAdd (spQAdd (spQAdd rem0 t_y0) t_sg) t_cs
        else if m == 1 then
          let t_y1 := if a == 0 && bb == 0 then (-dy.1, dy.2) else (0, 1)
          let t_sg := spQMul (spQMul (-UQ.1, UQ.2) dy) sg_ab
          let t_cs := spQMul (spQMul UQ dy) cs_ab
          spQAdd (spQAdd t_y1 t_sg) t_cs
        else (0, 1)
      (List.range ny).all (fun m =>
        let p3 := (negP3 a bb m, dP3_all)
        let yt := y_terms m
        let bv := ((b.poly.getD a []).getD bb []).getD m 0
        -- 避免对巨型分母做 gcd：直接交叉相乘比较!
        let lhs_n := bv * Int.ofNat (dP3_all * yt.2)
        let rhs_n := (p3.1 * Int.ofNat yt.2 + yt.1 * Int.ofNat dP3_all) * Int.ofNat b.scale
        lhs_n ≤ rhs_n)))

set_option maxRecDepth 16384 in
set_option maxHeartbeats 24000000 in
theorem job0Box0_link : checkJob0ExactLink (Data.job0Certs0[0]'(by decide)) = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 48000000 in
theorem job0Certs0_link : Data.job0Certs0.all checkJob0ExactLink = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 48000000 in
theorem job0Certs1_link : Data.job0Certs1.all checkJob0ExactLink = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 48000000 in
theorem job0Certs2_link : Data.job0Certs2.all checkJob0ExactLink = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 48000000 in
theorem job0Certs3_link : Data.job0Certs3.all checkJob0ExactLink = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 48000000 in
theorem job0Certs4_link : Data.job0Certs4.all checkJob0ExactLink = true := by decide

set_option maxRecDepth 32768 in
set_option maxHeartbeats 48000000 in
theorem job0Certs5_link : Data.job0Certs5.all checkJob0ExactLink = true := by decide

/-- 所有 42 个三维直角接缝盒（`job0Certs`）的统一内核逐系数回连定理（~50,400 项系数精确比较）。 -/
theorem job0Certs_link : Data.job0Certs.all checkJob0ExactLink = true := by
  simp only [Data.job0Certs, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨job0Certs0_link, job0Certs1_link⟩, job0Certs2_link⟩,
    job0Certs3_link⟩, job0Certs4_link⟩, job0Certs5_link⟩

end

/-! ## 6. 公理审计 -/

#print axioms P_prof_eq_evalPow3
#print axioms hasDerivAt_P_prof_a
#print axioms dP_dtaPow3_lipschitz_tg
#print axioms paG1Box0_link
#print axioms paG1Boxes_link
#print axioms paG2Boxes_link
#print axioms paY3Boxes_link
#print axioms dP_dta_pos_paG1Box0
#print axioms dP_dta_pos_gLo
#print axioms dP_dta_pos_gHi
#print axioms dP_dta_pos_yLo
#print axioms B_prof_antitone_gLo
#print axioms B_prof_antitone_gHi
#print axioms B_prof_antitone_yLo
#print axioms odeSeg0_link
#print axioms odeSeg1_link
#print axioms odeSeg2_link
#print axioms odeSeg3_link
#print axioms odeSeg4_link
#print axioms odeSeg5_link
#print axioms odeSeg6_link
#print axioms odeSeg7_link
#print axioms odeSeg8_link
#print axioms odeSeg9_link
#print axioms odeSegCerts_all_link
#print axioms odeSegKnots_ok
#print axioms spCosBounds_sound
#print axioms job1Certs_link
#print axioms job2Certs_link
#print axioms job3Certs_br1_link
#print axioms job3Certs_br0_link
#print axioms job3Certs_link
#print axioms job0Box0_link
#print axioms job0Certs0_link
#print axioms job0Certs1_link
#print axioms job0Certs2_link
#print axioms job0Certs3_link
#print axioms job0Certs4_link
#print axioms job0Certs5_link
#print axioms job0Certs_link

end DT.Lean18J
