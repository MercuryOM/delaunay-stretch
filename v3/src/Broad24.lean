import FitError24
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

open DT.Lean23B
noncomputable section
-- The coefficient majorant remains valid while 1-a/(π/2) is in [-1,1].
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

private theorem sumAbsP_eq_sum :
    sumAbsP = ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
      (profCoefAt i j k).natAbs := by
  obtain ⟨h0, h1, h2⟩ := profCoef_shape
  exact sumAbs3List_eq_sum Data.profCoef h0 h1 h2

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


theorem profile_bound {u x y : ℝ} (l : 0 ≤ u) (h : u ≤ 3/2) (gx : |x| ≤ 1) (vy : |y| ≤ 1) :
    |P_prof (L0*u) (L0*x) y| ≤ 2 := by
  unfold P_prof
  unfold L0
  rw [mul_div_cancel_left₀ _ (by positivity : π/2 ≠ 0),
      mul_div_cancel_left₀ _ (by positivity : π/2 ≠ 0)]
  have t := abs_sum3_cheb_le profCoefAt
    (show 1-u ∈ Icc (-1:ℝ) 1 by constructor <;>linarith) (abs_le.mp gx) (abs_le.mp vy)
  rw [← sumAbsP_eq_sum] at t
  exact t.trans sumAbsP_le
#print axioms profile_bound
end

end DT.Fast24
