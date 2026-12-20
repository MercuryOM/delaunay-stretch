import TrigFit23

open DT.Safe23 DT.Lean17J DT.Turn DT.Path19 DT.Lean18J DelaunayLean.ExactUpper Real Set

namespace DT.Lean23B
noncomputable section

/-! ## 1. 第一类 Chebyshev 多项式及其导数界 -/

/-- 对任意 `n : ℕ` 和 `θ : ℝ`，`chebT n (cos θ) = cos (n * θ)`。 -/
theorem chebT_cos (n : ℕ) (θ : ℝ) : chebT n (cos θ) = cos ((n : ℝ) * θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebT]
  | one => simp [chebT]
  | more n ih0 ih1 =>
    simp only [chebT, ih0, ih1]
    have hadd : cos (((n + 1 : ℕ) : ℝ) * θ + θ) =
        cos (((n + 1 : ℕ) : ℝ) * θ) * cos θ - sin (((n + 1 : ℕ) : ℝ) * θ) * sin θ :=
      Real.cos_add _ _
    have hsub : cos (((n + 1 : ℕ) : ℝ) * θ - θ) =
        cos (((n + 1 : ℕ) : ℝ) * θ) * cos θ + sin (((n + 1 : ℕ) : ℝ) * θ) * sin θ :=
      Real.cos_sub _ _
    have h1 : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have h2 : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1, h2] at *
    linarith [hadd, hsub]

/-- 对任意 `n : ℕ` 和 `x ∈ [-1, 1]`，`|chebT n x| ≤ 1`。 -/
theorem abs_chebT_le_one (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |chebT n x| ≤ 1 := by
  have hc : cos (arccos x) = x := Real.cos_arccos hx.1 hx.2
  rw [← hc, chebT_cos]
  exact Real.abs_cos_le_one _

/-- 对任意 `n : ℕ` 和 `θ : ℝ`，`sin θ * dT n (cos θ) = n * sin (n * θ)`。 -/
theorem sin_mul_dT_cos (n : ℕ) (θ : ℝ) :
    sin θ * dT n (cos θ) = (n : ℝ) * sin ((n : ℝ) * θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [dT]
  | one => simp [dT]
  | more n ih0 ih1 =>
    simp only [dT, chebT_cos]
    have hadd : sin (((n + 1 : ℕ) : ℝ) * θ + θ) =
        sin (((n + 1 : ℕ) : ℝ) * θ) * cos θ + cos (((n + 1 : ℕ) : ℝ) * θ) * sin θ :=
      Real.sin_add _ _
    have hsub : sin (((n + 1 : ℕ) : ℝ) * θ - θ) =
        sin (((n + 1 : ℕ) : ℝ) * θ) * cos θ - cos (((n + 1 : ℕ) : ℝ) * θ) * sin θ :=
      Real.sin_sub _ _
    have h1 : ((n + 2 : ℕ) : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
    have h2 : (n : ℝ) * θ = ((n + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
    rw [h1]
    have hlin : sin θ * (2 * cos (((n + 1 : ℕ) : ℝ) * θ) +
          2 * cos θ * dT (n + 1) (cos θ) - dT n (cos θ)) =
        2 * sin θ * cos (((n + 1 : ℕ) : ℝ) * θ) +
          2 * cos θ * (sin θ * dT (n + 1) (cos θ)) - (sin θ * dT n (cos θ)) := by ring
    rw [hlin, ih1, ih0, h2]
    push_cast at hadd hsub ⊢
    linear_combination -((n : ℝ) + 2) * hadd - (n : ℝ) * hsub

/-- 对任意 `n : ℕ` 和 `θ : ℝ`，`|sin (n * θ)| ≤ n * |sin θ|`。 -/
theorem abs_sin_nat_mul_le (n : ℕ) (θ : ℝ) :
    |sin ((n : ℝ) * θ)| ≤ (n : ℝ) * |sin θ| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : ((n + 1 : ℕ) : ℝ) * θ = (n : ℝ) * θ + θ := by push_cast; ring
    rw [h1, Real.sin_add]
    have ht : |sin ((n : ℝ) * θ) * cos θ + cos ((n : ℝ) * θ) * sin θ| ≤
        |sin ((n : ℝ) * θ)| * |cos θ| + |cos ((n : ℝ) * θ)| * |sin θ| := by
      simpa only [abs_mul] using
        abs_add_le (sin ((n : ℝ) * θ) * cos θ) (cos ((n : ℝ) * θ) * sin θ)
    have hb1 : |sin ((n : ℝ) * θ)| * |cos θ| ≤ |sin ((n : ℝ) * θ)| * 1 :=
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)
    have hb2 : |cos ((n : ℝ) * θ)| * |sin θ| ≤ 1 * |sin θ| :=
      mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
    push_cast
    linarith

/-- `chebT n` 处处连续。 -/
theorem continuous_chebT (n : ℕ) : Continuous (chebT n) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [show chebT 0 = fun _ => (1 : ℝ) by funext x; rfl] using continuous_const
  | one => simpa only [show chebT 1 = fun x => x by funext x; rfl] using (continuous_id' : Continuous (fun x : ℝ => x))
  | more n ih0 ih1 =>
    exact ((continuous_const.mul continuous_id).mul ih1).sub ih0

/-- `dT n` 处处连续。 -/
theorem continuous_dT (n : ℕ) : Continuous (dT n) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [show dT 0 = fun _ => (0 : ℝ) by funext x; rfl] using continuous_const
  | one => simpa only [show dT 1 = fun _ => (1 : ℝ) by funext x; rfl] using continuous_const
  | more n ih0 ih1 =>
    exact (((continuous_const.mul (continuous_chebT (n + 1))).add
      ((continuous_const.mul continuous_id).mul ih1)).sub ih0)

/-- 开区间 `(-1, 1)` 上的导数界：`|dT n x| ≤ n²`。 -/
theorem abs_dT_le_sq_of_mem_Ioo (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    |dT n x| ≤ (n : ℝ) ^ 2 := by
  set θ := arccos x
  have hcos : cos θ = x := Real.cos_arccos hx.1.le hx.2.le
  have hsin_sq : sin θ ^ 2 = 1 - x ^ 2 := by
    have h := Real.sin_sq_add_cos_sq θ
    rw [hcos] at h
    linarith
  have hsin_pos : 0 < |sin θ| := by
    have hne : sin θ ≠ 0 := by
      intro h0
      rw [h0] at hsin_sq
      nlinarith [hx.1, hx.2]
    exact abs_pos.mpr hne
  have hid := sin_mul_dT_cos n θ
  rw [hcos] at hid
  have hmul : |sin θ| * |dT n x| ≤ |sin θ| * (n : ℝ) ^ 2 := by
    calc |sin θ| * |dT n x|
        = |sin θ * dT n x| := (abs_mul _ _).symm
      _ = |(n : ℝ) * sin ((n : ℝ) * θ)| := by rw [hid]
      _ = (n : ℝ) * |sin ((n : ℝ) * θ)| := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      _ ≤ (n : ℝ) * ((n : ℝ) * |sin θ|) :=
          mul_le_mul_of_nonneg_left (abs_sin_nat_mul_le n θ) (Nat.cast_nonneg n)
      _ = |sin θ| * (n : ℝ) ^ 2 := by ring
  exact le_of_mul_le_mul_left hmul hsin_pos

/-- 闭区间 `[-1, 1]` 上的导数界（由开区间界与连续性延拓）：`|dT n x| ≤ n²`。 -/
theorem abs_dT_le_sq (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    |dT n x| ≤ (n : ℝ) ^ 2 := by
  have hcl : IsClosed {t : ℝ | |dT n t| ≤ (n : ℝ) ^ 2} :=
    isClosed_le (continuous_dT n).abs continuous_const
  have hsub : Ioo (-1 : ℝ) 1 ⊆ {t : ℝ | |dT n t| ≤ (n : ℝ) ^ 2} :=
    fun _ ht => abs_dT_le_sq_of_mem_Ioo n ht
  have hbar : closure (Ioo (-1 : ℝ) 1) ⊆ {t : ℝ | |dT n t| ≤ (n : ℝ) ^ 2} :=
    closure_minimal hsub hcl
  have hx' : x ∈ closure (Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact hx
  exact hbar hx'

/-! ## 2. `dT` 的精确 Chebyshev 基展开（用于得到紧的系数 L¹ 界） -/

/-- `T_n'(x) = ∑_{r < 10} dTCheb n r * T_r(x)`（`n < 10`）的精确整数系数。 -/
def dTCheb (n r : ℕ) : Int :=
  if r < n && (n - 1 - r) % 2 == 0 then
    if r == 0 then Int.ofNat n else Int.ofNat (2 * n)
  else 0

/-- 对 `n < 10` 与任意 `x : ℝ`，`dT n x = ∑_{r < 10} dTCheb n r * chebT r x`。 -/
theorem dT_eq_sum_dTCheb (n : ℕ) (hn : n < 10) (x : ℝ) :
    dT n x = ∑ r ∈ Finset.range 10, (dTCheb n r : ℝ) * chebT r x := by
  interval_cases n <;>
    simp [dT, chebT, dTCheb, Finset.sum_range_succ] <;>
    ring

/-! ## 3. 纯整数系数变换与绝对值和（由内核 `by decide` 验证） -/

/-- 一维长度 10 整数向量的 `dT` → `T` 线性变换。 -/
def dTCheb1 (xs : List Int) : List Int :=
  (List.range 10).map (fun r =>
    (List.range 10).foldl (fun acc i => acc + xs.getD i 0 * dTCheb i r) 0)

/-- 整数列表绝对值和。 -/
def sumAbs1 (xs : List Int) : Nat :=
  xs.foldl (fun acc v => acc + v.natAbs) 0

/-- 3D 整数张量所有元素的绝对值和。 -/
def sumAbs3List (T : List (List (List Int))) : Nat :=
  T.foldl (fun acc m => acc + m.foldl (fun acc r => acc + sumAbs1 r) 0) 0

/-- `P` 沿 `y`（第 2 轴）求导后的 Chebyshev 系数张量。 -/
def profDY : List (List (List Int)) :=
  Data.profCoef.map (fun m => m.map dTCheb1)

/-- `P` 沿 `tg`（第 1 轴）求导后的 Chebyshev 系数张量（轴序 `(i, k, r)`）。 -/
def profDG : List (List (List Int)) :=
  Data.profCoef.map (fun m => (Data.transposeInt 10 m).map dTCheb1)

/-- `P` 沿 `ta`（第 0 轴）求导后的 Chebyshev 系数张量（轴序 `(j, k, r)`）。 -/
def profDA : List (List (List Int)) :=
  (List.range 10).map (fun j =>
    (Data.transposeInt 10 (Data.profCoef.map (fun m => m.getD j []))).map dTCheb1)

/-- 四个精确整数绝对值和（内核 `by decide` 直接判定上界）。 -/
def sumAbsP : Nat := sumAbs3List Data.profCoef
def sumAbsDA : Nat := sumAbs3List profDA
def sumAbsDG : Nat := sumAbs3List profDG
def sumAbsDY : Nat := sumAbs3List profDY

private theorem foldl_sum_int (xs : List ℕ) (f : ℕ → Int) (init : Int) :
    xs.foldl (fun acc i => acc + f i) init = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

private theorem foldl_range_sum_int (n : ℕ) (f : ℕ → Int) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ih]

private theorem foldl_sum_nat_list {α : Type*} (xs : List α) (f : α → Nat) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + (xs.map f).sum := by
  induction xs generalizing init with
  | nil => simp
  | cons x rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

private theorem list_sum_nat_eq_finset {α : Type*} (xs : List α) (n : ℕ) (hn : xs.length = n)
    (f : α → Nat) (d : α) :
    (xs.map f).sum = ∑ i ∈ Finset.range n, f (xs.getD i d) := by
  induction n generalizing xs with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero hn
    subst this; simp
  | succ n ih =>
    cases xs with
    | nil => simp at hn
    | cons a rest =>
      simp only [List.length_cons, Nat.succ.injEq] at hn
      rw [List.map_cons, List.sum_cons, Finset.sum_range_succ', ih rest hn]
      simp [add_comm]

private theorem sumAbs1_eq_sum (xs : List Int) (n : ℕ) (hn : xs.length = n) :
    sumAbs1 xs = ∑ i ∈ Finset.range n, (xs.getD i 0).natAbs := by
  unfold sumAbs1
  rw [foldl_sum_nat_list, zero_add]
  exact list_sum_nat_eq_finset xs n hn Int.natAbs 0

private theorem sumAbs3List_eq_sum (T : List (List (List Int)))
    (h0 : T.length = 10)
    (h1 : ∀ i < 10, (T.getD i []).length = 10)
    (h2 : ∀ i < 10, ∀ j < 10, ((T.getD i []).getD j []).length = 10) :
    sumAbs3List T =
      ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
        (((T.getD i []).getD j []).getD k 0).natAbs := by
  unfold sumAbs3List
  rw [foldl_sum_nat_list, zero_add, list_sum_nat_eq_finset T 10 h0 _ []]
  apply Finset.sum_congr rfl; intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [foldl_sum_nat_list, zero_add, list_sum_nat_eq_finset _ 10 (h1 i hi') _ []]
  apply Finset.sum_congr rfl; intro j hj
  have hj' := Finset.mem_range.mp hj
  exact sumAbs1_eq_sum _ 10 (h2 i hi' j hj')

private theorem profCoef_shape :
    Data.profCoef.length = 10 ∧
    (∀ i < 10, (Data.profCoef.getD i []).length = 10) ∧
    (∀ i < 10, ∀ j < 10, ((Data.profCoef.getD i []).getD j []).length = 10) := by
  have h : (Data.profCoef.length == 10 &&
      Data.profCoef.all (fun m => m.length == 10 && m.all (fun r => r.length == 10))) = true := by
    decide
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun i hi => ?_, fun i hi j hj => ?_⟩
  · have hm := h.2 (Data.profCoef[i]'(by omega)) (List.getElem_mem (by omega))
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : i < Data.profCoef.length)]
      using hm.1
  · have hm := h.2 (Data.profCoef[i]'(by omega)) (List.getElem_mem (by omega))
    have hr := hm.2 ((Data.profCoef[i]'(by omega))[j]'(by omega)) (List.getElem_mem (by omega))
    simpa [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i < Data.profCoef.length),
      List.getElem?_eq_getElem (by omega : j < (Data.profCoef[i]'(by omega)).length)]
      using hr

private theorem dTCheb1_len (xs : List Int) : (dTCheb1 xs).length = 10 := by
  simp [dTCheb1]

private theorem dTCheb1_getD (xs : List Int) {r : ℕ} (hr : r < 10) :
    (dTCheb1 xs).getD r 0 = ∑ i ∈ Finset.range 10, xs.getD i 0 * dTCheb i r := by
  simp only [dTCheb1, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hr, Option.map_some, Option.getD_some]
  exact foldl_range_sum_int 10 _

private theorem profDY_entry {i j r : ℕ} (hi : i < 10) (hj : j < 10) (hr : r < 10) :
    ((profDY.getD i []).getD j []).getD r 0 =
      ∑ k ∈ Finset.range 10, profCoefAt i j k * dTCheb k r := by
  obtain ⟨h0, h1, _⟩ := profCoef_shape
  have hi' : i < Data.profCoef.length := by omega
  have hj' : j < (Data.profCoef[i]'hi').length := by
    have := h1 i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some] at this
    omega
  have hent : (profDY.getD i []).getD j [] = dTCheb1 ((Data.profCoef.getD i []).getD j []) := by
    simp [profDY, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj']
  rw [hent, dTCheb1_getD _ hr]
  rfl

private theorem profDG_entry {i k r : ℕ} (hi : i < 10) (hk : k < 10) (hr : r < 10) :
    ((profDG.getD i []).getD k []).getD r 0 =
      ∑ j ∈ Finset.range 10, profCoefAt i j k * dTCheb j r := by
  obtain ⟨h0, h1, _⟩ := profCoef_shape
  have hi' : i < Data.profCoef.length := by omega
  have hmlen : (Data.profCoef[i]'hi').length = 10 := by
    have := h1 i hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi'] using this
  have hent : (profDG.getD i []).getD k [] =
      dTCheb1 ((Data.transposeInt 10 (Data.profCoef.getD i [])).getD k []) := by
    simp [profDG, Data.transposeInt, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi', List.getElem?_range hk]
  rw [hent, dTCheb1_getD _ hr]
  apply Finset.sum_congr rfl; intro j hj
  have hj' := Finset.mem_range.mp hj
  have hget : ((Data.transposeInt 10 (Data.profCoef.getD i [])).getD k []).getD j 0 =
      profCoefAt i j k := by
    simp [Data.transposeInt, profCoefAt, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hk,
      List.getElem?_eq_getElem hi', List.getElem?_eq_getElem (by omega : j < (Data.profCoef[i]'hi').length)]
  rw [hget]

private theorem profDA_entry {j k r : ℕ} (hj : j < 10) (hk : k < 10) (hr : r < 10) :
    ((profDA.getD j []).getD k []).getD r 0 =
      ∑ i ∈ Finset.range 10, profCoefAt i j k * dTCheb i r := by
  obtain ⟨h0, _, _⟩ := profCoef_shape
  have hent : (profDA.getD j []).getD k [] =
      dTCheb1 ((Data.transposeInt 10 (Data.profCoef.map (fun m => m.getD j []))).getD k []) := by
    simp [profDA, Data.transposeInt, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hj, List.getElem?_range hk]
  rw [hent, dTCheb1_getD _ hr]
  apply Finset.sum_congr rfl; intro i hi
  have hi' := Finset.mem_range.mp hi
  have hget : ((Data.transposeInt 10 (Data.profCoef.map (fun m => m.getD j []))).getD k []).getD i 0 =
      profCoefAt i j k := by
    simp [Data.transposeInt, profCoefAt, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hk,
      List.getElem?_eq_getElem (by omega : i < Data.profCoef.length)]
  rw [hget]

private theorem sumAbsP_eq_sum :
    sumAbsP = ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
      (profCoefAt i j k).natAbs := by
  obtain ⟨h0, h1, h2⟩ := profCoef_shape
  exact sumAbs3List_eq_sum Data.profCoef h0 h1 h2

private theorem sumAbsDY_eq_sum :
    sumAbsDY = ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ r ∈ Finset.range 10,
      (∑ k ∈ Finset.range 10, profCoefAt i j k * dTCheb k r).natAbs := by
  obtain ⟨h0, h1, _⟩ := profCoef_shape
  have h0' : profDY.length = 10 := by simp [profDY, h0]
  have h1' : ∀ i < 10, (profDY.getD i []).length = 10 := by
    intro i hi
    have hi' : i < Data.profCoef.length := by omega
    have hmi := h1 i hi
    simp [profDY, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi'] at hmi ⊢
    exact hmi
  have h2' : ∀ i < 10, ∀ j < 10, ((profDY.getD i []).getD j []).length = 10 := by
    intro i hi j hj
    have hi' : i < Data.profCoef.length := by omega
    have hj' : j < (Data.profCoef[i]'hi').length := by
      have := h1 i hi
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some] at this
      omega
    simp [profDY, dTCheb1_len, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi', List.getElem?_eq_getElem hj']
  rw [sumAbsDY, sumAbs3List_eq_sum profDY h0' h1' h2']
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro j hj
  apply Finset.sum_congr rfl; intro r hr
  rw [profDY_entry (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (Finset.mem_range.mp hr)]

private theorem sumAbsDG_eq_sum :
    sumAbsDG = ∑ i ∈ Finset.range 10, ∑ k ∈ Finset.range 10, ∑ r ∈ Finset.range 10,
      (∑ j ∈ Finset.range 10, profCoefAt i j k * dTCheb j r).natAbs := by
  obtain ⟨h0, _, _⟩ := profCoef_shape
  have h0' : profDG.length = 10 := by simp [profDG, h0]
  have h1' : ∀ i < 10, (profDG.getD i []).length = 10 := by
    intro i hi
    have hi' : i < Data.profCoef.length := by omega
    simp [profDG, Data.transposeInt, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi']
  have h2' : ∀ i < 10, ∀ k < 10, ((profDG.getD i []).getD k []).length = 10 := by
    intro i hi k hk
    have hi' : i < Data.profCoef.length := by omega
    simp [profDG, Data.transposeInt, dTCheb1_len, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hi', List.getElem?_range hk]
  rw [sumAbsDG, sumAbs3List_eq_sum profDG h0' h1' h2']
  apply Finset.sum_congr rfl; intro i hi
  apply Finset.sum_congr rfl; intro k hk
  apply Finset.sum_congr rfl; intro r hr
  rw [profDG_entry (Finset.mem_range.mp hi) (Finset.mem_range.mp hk) (Finset.mem_range.mp hr)]

private theorem sumAbsDA_eq_sum :
    sumAbsDA = ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10, ∑ r ∈ Finset.range 10,
      (∑ i ∈ Finset.range 10, profCoefAt i j k * dTCheb i r).natAbs := by
  have h0' : profDA.length = 10 := by simp [profDA]
  have h1' : ∀ j < 10, (profDA.getD j []).length = 10 := by
    intro j hj
    simp [profDA, Data.transposeInt, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hj]
  have h2' : ∀ j < 10, ∀ k < 10, ((profDA.getD j []).getD k []).length = 10 := by
    intro j hj k hk
    simp [profDA, Data.transposeInt, dTCheb1_len, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hj, List.getElem?_range hk]
  rw [sumAbsDA, sumAbs3List_eq_sum profDA h0' h1' h2']
  apply Finset.sum_congr rfl; intro j hj
  apply Finset.sum_congr rfl; intro k hk
  apply Finset.sum_congr rfl; intro r hr
  rw [profDA_entry (Finset.mem_range.mp hj) (Finset.mem_range.mp hk) (Finset.mem_range.mp hr)]

/-! ### 内核判定的精确整数和上界（零 `native_decide`） -/

theorem sumAbsP_eq : sumAbsP = 30955932152464 := by decide
theorem sumAbsDA_eq : sumAbsDA = 87727833640833 := by decide
theorem sumAbsDG_eq : sumAbsDG = 52095702871224 := by decide
theorem sumAbsDY_eq : sumAbsDY = 259932951012967 := by decide

theorem sumAbsP_le : (sumAbsP : ℝ) / (Data.profDen : ℝ) ≤ 2 := by
  rw [sumAbsP_eq]; norm_num [Data.profDen]

theorem sumAbsDA_le : (sumAbsDA : ℝ) / (Data.profDen : ℝ) ≤ 5 := by
  rw [sumAbsDA_eq]; norm_num [Data.profDen]

theorem sumAbsDG_le : (sumAbsDG : ℝ) / (Data.profDen : ℝ) ≤ 3 := by
  rw [sumAbsDG_eq]; norm_num [Data.profDen]

theorem sumAbsDY_le : (sumAbsDY : ℝ) / (Data.profDen : ℝ) ≤ 15 := by
  rw [sumAbsDY_eq]; norm_num [Data.profDen]

/-! ## 4. 四个实数统一上界定理 -/

private theorem abs_sum3_cheb_le (f : ℕ → ℕ → ℕ → Int) {x g y : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hg : g ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
      ((f i j k : ℝ) / (Data.profDen : ℝ)) * chebT i x * chebT j g * chebT k y| ≤
      ((∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
        (f i j k).natAbs : Nat) : ℝ) / (Data.profDen : ℝ) := by
  have hd : (0 : ℝ) < (Data.profDen : ℝ) := by norm_num [Data.profDen]
  calc |∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
        ((f i j k : ℝ) / (Data.profDen : ℝ)) * chebT i x * chebT j g * chebT k y|
      ≤ ∑ i ∈ Finset.range 10,
          |∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
            ((f i j k : ℝ) / (Data.profDen : ℝ)) * chebT i x * chebT j g * chebT k y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10,
          |∑ k ∈ Finset.range 10,
            ((f i j k : ℝ) / (Data.profDen : ℝ)) * chebT i x * chebT j g * chebT k y| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
          |((f i j k : ℝ) / (Data.profDen : ℝ)) * chebT i x * chebT j g * chebT k y| :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
          ((f i j k).natAbs : ℝ) / (Data.profDen : ℝ) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        apply Finset.sum_le_sum; intro k _
        have h1 := abs_chebT_le_one i hx
        have h2 := abs_chebT_le_one j hg
        have h3 := abs_chebT_le_one k hy
        have hprod : |chebT i x * chebT j g * chebT k y| ≤ 1 := by
          simp only [abs_mul]
          have h12 : |chebT i x| * |chebT j g| ≤ 1 :=
            (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
          exact (mul_le_mul h12 h3 (abs_nonneg _) (by norm_num)).trans (by norm_num)
        have hterm : |((f i j k : ℝ) / (Data.profDen : ℝ)) * chebT i x * chebT j g * chebT k y| =
            (((f i j k).natAbs : ℝ) / (Data.profDen : ℝ)) * |chebT i x * chebT j g * chebT k y| := by
          rw [mul_assoc, mul_assoc, abs_mul, abs_div, abs_of_pos hd]
          rw [show chebT i x * (chebT j g * chebT k y) = chebT i x * chebT j g * chebT k y by ring]
          congr 2
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [hterm]
        have hc_nn : 0 ≤ ((f i j k).natAbs : ℝ) / (Data.profDen : ℝ) :=
          div_nonneg (Nat.cast_nonneg _) hd.le
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hprod hc_nn
    _ = ((∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
          (f i j k).natAbs : Nat) : ℝ) / (Data.profDen : ℝ) := by
        push_cast
        simp only [Finset.sum_div]

private theorem ta_mem_Icc {a : ℝ} (ha : a ∈ Icc (0 : ℝ) (π / 2)) :
    1 - a / (π / 2) ∈ Icc (-1 : ℝ) 1 := by
  have hp : 0 < π / 2 := by positivity
  refine ⟨?_, ?_⟩
  · have : a / (π / 2) ≤ 1 := (div_le_one hp).mpr ha.2
    linarith
  · have : 0 ≤ a / (π / 2) := div_nonneg ha.1 hp.le
    linarith

private theorem tg_mem_Icc {g : ℝ} (hg : g ∈ Icc (-(π / 2)) (π / 2)) :
    g / (π / 2) ∈ Icc (-1 : ℝ) 1 := by
  have hp : 0 < π / 2 := by positivity
  exact ⟨(le_div_iff₀ hp).mpr (by linarith [hg.1]), (div_le_iff₀ hp).mpr (by linarith [hg.2])⟩

private theorem inv_halfPi_le_two_thirds : 1 / (π / 2) ≤ (2 : ℝ) / 3 := by
  have hp : (3 : ℝ) < π := Real.pi_gt_three
  have hpos : 0 < π / 2 := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num)]
  linarith

/-- `|P_prof a g y| ≤ 2`。 -/
theorem abs_P_prof_le_two {a g y : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (π / 2)) (hg : g ∈ Icc (-(π / 2)) (π / 2)) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |P_prof a g y| ≤ 2 := by
  have h := abs_sum3_cheb_le profCoefAt (ta_mem_Icc ha) (tg_mem_Icc hg) hy
  rw [← sumAbsP_eq_sum] at h
  exact h.trans sumAbsP_le

/-- `|P_prof_a a g y| ≤ 4`（精确界 `(2/π) · (sumAbsDA / profDen) ≤ (2/3) · 5 = 10/3 ≤ 4`）。 -/
theorem abs_P_prof_a_le_four {a g y : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (π / 2)) (hg : g ∈ Icc (-(π / 2)) (π / 2)) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |P_prof_a a g y| ≤ 4 := by
  set ta := 1 - a / (π / 2)
  set tg := g / (π / 2)
  have hp : 0 < π / 2 := by positivity
  have hrew : tensor dT ta tg y =
      ∑ r ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
        (((∑ i ∈ Finset.range 10, profCoefAt i j k * dTCheb i r : Int) : ℝ) / (Data.profDen : ℝ)) *
          chebT r ta * chebT j tg * chebT k y := by
    unfold tensor
    calc ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
            ((profCoefAt i j k : ℝ) / (Data.profDen : ℝ)) * dT i ta * chebT j tg * chebT k y
        = ∑ i ∈ Finset.range 10, ∑ r ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
            ((profCoefAt i j k : ℝ) / (Data.profDen : ℝ)) *
              ((dTCheb i r : ℝ) * chebT r ta) * chebT j tg * chebT k y := by
          apply Finset.sum_congr rfl; intro i hi
          trans ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10, ∑ r ∈ Finset.range 10,
              ((profCoefAt i j k : ℝ) / (Data.profDen : ℝ)) *
                ((dTCheb i r : ℝ) * chebT r ta) * chebT j tg * chebT k y
          · apply Finset.sum_congr rfl; intro j _
            apply Finset.sum_congr rfl; intro k _
            rw [dT_eq_sum_dTCheb i (Finset.mem_range.mp hi) ta]
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
          · trans ∑ j ∈ Finset.range 10, ∑ r ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
                ((profCoefAt i j k : ℝ) / (Data.profDen : ℝ)) *
                  ((dTCheb i r : ℝ) * chebT r ta) * chebT j tg * chebT k y
            · apply Finset.sum_congr rfl; intro j _; exact Finset.sum_comm
            · exact Finset.sum_comm
      _ = ∑ r ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
            ∑ i ∈ Finset.range 10,
              ((profCoefAt i j k : ℝ) / (Data.profDen : ℝ)) *
                ((dTCheb i r : ℝ) * chebT r ta) * chebT j tg * chebT k y := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro r _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          exact Finset.sum_comm
      _ = _ := by
          apply Finset.sum_congr rfl; intro r _
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro k _
          push_cast
          simp only [Finset.sum_div, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _; ring
  have hbound : |tensor dT ta tg y| ≤ (sumAbsDA : ℝ) / (Data.profDen : ℝ) := by
    rw [hrew]
    have h := abs_sum3_cheb_le
      (fun r j k => ∑ i ∈ Finset.range 10, profCoefAt i j k * dTCheb i r)
      (ta_mem_Icc ha) (tg_mem_Icc hg) hy
    have hsum_eq :
        (∑ r ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
          (∑ i ∈ Finset.range 10, profCoefAt i j k * dTCheb i r).natAbs) = sumAbsDA := by
      rw [sumAbsDA_eq_sum]
      trans ∑ j ∈ Finset.range 10, ∑ r ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
          (∑ i ∈ Finset.range 10, profCoefAt i j k * dTCheb i r).natAbs
      · exact Finset.sum_comm
      · apply Finset.sum_congr rfl; intro j _
        exact Finset.sum_comm
    rw [hsum_eq] at h
    exact h
  unfold P_prof_a
  rw [abs_mul, abs_neg, abs_of_pos (one_div_pos.mpr hp)]
  have h1 := mul_le_mul inv_halfPi_le_two_thirds (hbound.trans sumAbsDA_le)
    (abs_nonneg _) (by norm_num)
  exact h1.trans (by norm_num)

/-- `|P_prof_g a g y| ≤ 3`（事实上 `≤ (2/3) · 3 = 2 ≤ 3`）。 -/
theorem abs_P_prof_g_le_three {a g y : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (π / 2)) (hg : g ∈ Icc (-(π / 2)) (π / 2)) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |P_prof_g a g y| ≤ 3 := by
  set ta := 1 - a / (π / 2)
  set tg := g / (π / 2)
  have hp : 0 < π / 2 := by positivity
  have hrew :
      (∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
        ((profCoefAt i j k : ℝ) / (Data.profDen : ℝ)) * chebT i ta * dT j tg * chebT k y) =
      ∑ i ∈ Finset.range 10, ∑ k ∈ Finset.range 10, ∑ r ∈ Finset.range 10,
        (((∑ j ∈ Finset.range 10, profCoefAt i j k * dTCheb j r : Int) : ℝ) / (Data.profDen : ℝ)) *
          chebT i ta * chebT k y * chebT r tg := by
    apply Finset.sum_congr rfl; intro i _
    trans ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10, ∑ r ∈ Finset.range 10,
        ((profCoefAt i j k : ℝ) / (Data.profDen : ℝ)) * chebT i ta *
          ((dTCheb j r : ℝ) * chebT r tg) * chebT k y
    · apply Finset.sum_congr rfl; intro j hj
      apply Finset.sum_congr rfl; intro k _
      rw [dT_eq_sum_dTCheb j (Finset.mem_range.mp hj) tg]
      rw [Finset.mul_sum, Finset.sum_mul]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro k _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      push_cast
      simp only [Finset.sum_div, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro j _; ring
  have hbound :
      |∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
        ((profCoefAt i j k : ℝ) / (Data.profDen : ℝ)) * chebT i ta * dT j tg * chebT k y| ≤
      (sumAbsDG : ℝ) / (Data.profDen : ℝ) := by
    rw [hrew]
    have h := abs_sum3_cheb_le
      (fun i k r => ∑ j ∈ Finset.range 10, profCoefAt i j k * dTCheb j r)
      (ta_mem_Icc ha) hy (tg_mem_Icc hg)
    rw [← sumAbsDG_eq_sum] at h
    exact h
  unfold P_prof_g
  rw [abs_mul, abs_of_pos (one_div_pos.mpr hp)]
  have h1 := mul_le_mul inv_halfPi_le_two_thirds (hbound.trans sumAbsDG_le)
    (abs_nonneg _) (by norm_num)
  exact h1.trans (by norm_num)

/-- `|P_prof_y a g y| ≤ 15`。 -/
theorem abs_P_prof_y_le_fifteen {a g y : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (π / 2)) (hg : g ∈ Icc (-(π / 2)) (π / 2)) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |P_prof_y a g y| ≤ 15 := by
  set ta := 1 - a / (π / 2)
  set tg := g / (π / 2)
  have hrew : P_prof_y a g y =
      ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ r ∈ Finset.range 10,
        (((∑ k ∈ Finset.range 10, profCoefAt i j k * dTCheb k r : Int) : ℝ) / (Data.profDen : ℝ)) *
          chebT i ta * chebT j tg * chebT r y := by
    unfold P_prof_y
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    trans ∑ k ∈ Finset.range 10, ∑ r ∈ Finset.range 10,
        ((profCoefAt i j k : ℝ) / (Data.profDen : ℝ)) * chebT i ta * chebT j tg *
          ((dTCheb k r : ℝ) * chebT r y)
    · apply Finset.sum_congr rfl; intro k hk
      rw [dT_eq_sum_dTCheb k (Finset.mem_range.mp hk) y, Finset.mul_sum]
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro r _
      push_cast
      simp only [Finset.sum_div, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro k _; ring
  rw [hrew]
  have h := abs_sum3_cheb_le
    (fun i j r => ∑ k ∈ Finset.range 10, profCoefAt i j k * dTCheb k r)
    (ta_mem_Icc ha) (tg_mem_Icc hg) hy
  rw [← sumAbsDY_eq_sum] at h
  exact h.trans sumAbsDY_le

/-- 总汇定理：闭盒 `[0, π/2] × [-π/2, π/2] × [-1, 1]` 上的四个精确界。 -/
theorem P_prof_bounds {a g y : ℝ}
    (ha : a ∈ Icc (0 : ℝ) (π / 2)) (hg : g ∈ Icc (-(π / 2)) (π / 2)) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |P_prof a g y| ≤ 2 ∧ |P_prof_a a g y| ≤ 4 ∧
      |P_prof_g a g y| ≤ 3 ∧ |P_prof_y a g y| ≤ 15 :=
  ⟨abs_P_prof_le_two ha hg hy, abs_P_prof_a_le_four ha hg hy,
   abs_P_prof_g_le_three ha hg hy, abs_P_prof_y_le_fifteen ha hg hy⟩

/-- 归一化坐标 `(s, u, z, t)` 上的推论（直接衔接 `DT.Safe23.Domain` 与 A/C 组）。 -/
theorem P_prof_bounds_on_Domain (s : ℤ) (sg : DT.Safe23.sign s)
    (u z t : ℝ) (hu : u ∈ Domain) (hz : z ∈ Domain) (ht : t ∈ Domain) :
    let a := halfPi * u
    let g := (s : ℝ) * halfPi * (1 - z)
    let y := 1 - 2 * t
    |P_prof a g y| ≤ 2 ∧ |P_prof_a a g y| ≤ 4 ∧
      |P_prof_g a g y| ≤ 3 ∧ |P_prof_y a g y| ≤ 15 := by
  have hp : 0 ≤ halfPi := by unfold halfPi; positivity
  have ha : halfPi * u ∈ Icc (0 : ℝ) (π / 2) := by
    refine ⟨mul_nonneg hp hu.1, ?_⟩
    simpa only [halfPi, mul_one] using mul_le_mul_of_nonneg_left hu.2 hp
  have hg : (s : ℝ) * halfPi * (1 - z) ∈ Icc (-(π / 2)) (π / 2) := by
    have h1z0 : 0 ≤ 1 - z := by linarith [hz.2]
    have h1z1 : 1 - z ≤ 1 := by linarith [hz.1]
    rcases sg with rfl | rfl
    · simp only [Int.cast_one, one_mul]
      exact ⟨by linarith [mul_nonneg hp h1z0, pi_pos], by
        unfold halfPi at *; nlinarith [pi_pos, h1z1]⟩
    · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      exact ⟨by unfold halfPi at *; nlinarith [pi_pos, h1z1],
        by linarith [mul_nonneg hp h1z0, pi_pos]⟩
  have hy : 1 - 2 * t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact P_prof_bounds ha hg hy

#print axioms chebT_cos
#print axioms abs_chebT_le_one
#print axioms sin_mul_dT_cos
#print axioms abs_dT_le_sq
#print axioms dT_eq_sum_dTCheb
#print axioms sumAbsP_eq
#print axioms sumAbsDA_eq
#print axioms sumAbsDG_eq
#print axioms sumAbsDY_eq
#print axioms abs_P_prof_le_two
#print axioms abs_P_prof_a_le_four
#print axioms abs_P_prof_g_le_three
#print axioms abs_P_prof_y_le_fifteen
#print axioms P_prof_bounds
#print axioms P_prof_bounds_on_Domain

end
end DT.Lean23B
