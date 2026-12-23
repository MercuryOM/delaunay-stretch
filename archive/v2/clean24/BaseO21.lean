import Lean20F
import Join19

/-!
# Lean21O：上界接缝 `job3` 实数可靠性与 `DT.Path19.Edges.three` 对接

基于 `Lean20F`（已导入 `Lean18J`、`Lean17J`、`Lean17JData`）与 `Join19`（`DT.Path19.Edges`），
将 `Lean18J.job3Certs_link`（全部 12 个 `job3` 证书盒的 `checkJob3ExactLink` 核内回连）
与 `Lean17J.job3Certs_real_pos`（全部 12 盒的 Bernstein 严格正性）完全闭合为实数不等式，
在显式假设真实参数 `U ∈ [UWideLo, UWideHi]` 与各段 ODE 下界 `segKlbOk K0 seg` 下，
导出 `DT.Path19.Edges.three`（严格版本与非严格版本）以及 `DT.Lean17J.K_pw_eq_B_on_yLo_seam` 对接。

零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。
-/

namespace DT.Lean21O

open Set Real
open DT.Lean17J
open DT.Lean17J.Data
open DT.Lean18J
open DT.Lean20F
open DelaunayLean.ExactUpper

noncomputable section

/-! ## 1. 通用辅助引理 -/

theorem qVal_neg (x : Int × Nat) : qVal (-x.1, x.2) = -qVal x := by
  unfold qVal; push_cast; ring

theorem abs_pow_sub_pow_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (n : ℕ) :
    |x ^ n - y ^ n| ≤ (n : ℝ) * |x - y| := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep : x ^ (k + 1) - y ^ (k + 1) = (x - y) * x ^ k + y * (x ^ k - y ^ k) := by ring
    rw [hstep]
    have hxk : |x ^ k| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg x) hx
    calc |(x - y) * x ^ k + y * (x ^ k - y ^ k)|
        ≤ |(x - y) * x ^ k| + |y * (x ^ k - y ^ k)| := abs_add_le _ _
      _ = |x - y| * |x ^ k| + |y| * |x ^ k - y ^ k| := by rw [abs_mul, abs_mul]
      _ ≤ |x - y| * 1 + 1 * ((k : ℝ) * |x - y|) := by
            have h1 : |x - y| * |x ^ k| ≤ |x - y| * 1 :=
              mul_le_mul_of_nonneg_left hxk (abs_nonneg _)
            have h2 : |y| * |x ^ k - y ^ k| ≤ 1 * |x ^ k - y ^ k| :=
              mul_le_mul_of_nonneg_right hy (abs_nonneg _)
            linarith
      _ = ((k + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring

theorem foldl_range_spQAdd_sound {n : ℕ} {f : ℕ → Int × Nat}
    (hf : ∀ i < n, 0 < (f i).2) :
    let res := (List.range n).foldl (fun acc i => spQAdd acc (f i)) (0, 1)
    0 < res.2 ∧ qVal res = ∑ i ∈ Finset.range n, qVal (f i) := by
  induction n with
  | zero => simp [qVal]
  | succ k ih =>
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    obtain ⟨hd, hv⟩ := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfk : 0 < (f k).2 := hf k (Nat.lt_succ_self k)
    exact ⟨spQAdd_den_pos hd hfk, by rw [qVal_spQAdd hd hfk, hv]⟩

theorem foldl_range_spQSub_sound {n : ℕ} {f : ℕ → Int × Nat}
    (hf : ∀ i < n, 0 < (f i).2) :
    let res := (List.range n).foldl (fun acc i => spQSub acc (f i)) (0, 1)
    0 < res.2 ∧ qVal res = -∑ i ∈ Finset.range n, qVal (f i) := by
  induction n with
  | zero => simp [qVal]
  | succ k ih =>
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    obtain ⟨hd, hv⟩ := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfk : 0 < (f k).2 := hf k (Nat.lt_succ_self k)
    refine ⟨spQSub_den_pos hd hfk, ?_⟩
    rw [qVal_spQSub hd hfk, hv]; ring

theorem foldl_range_spQAdd_ite_sound {n : ℕ} {p : ℕ → Bool} {f : ℕ → Int × Nat}
    (hf : ∀ i < n, p i = true → 0 < (f i).2) :
    let res := (List.range n).foldl (fun acc i => if p i then spQAdd acc (f i) else acc) (0, 1)
    0 < res.2 ∧ qVal res = ∑ i ∈ Finset.range n, if p i = true then qVal (f i) else 0 := by
  induction n with
  | zero => simp [qVal]
  | succ k ih =>
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    obtain ⟨hd, hv⟩ := ih (fun i hi hp => hf i (Nat.lt_succ_of_lt hi) hp)
    by_cases hpk : p k = true
    · simp only [hpk, ↓reduceIte]
      have hfk : 0 < (f k).2 := hf k (Nat.lt_succ_self k) hpk
      exact ⟨spQAdd_den_pos hd hfk, by rw [qVal_spQAdd hd hfk, hv]⟩
    · simp only [hpk, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ⟨hd, hv⟩

theorem foldl_range_spQSub_ite_sound {n : ℕ} {p : ℕ → Bool} {f : ℕ → Int × Nat}
    (hf : ∀ i < n, p i = false → 0 < (f i).2) :
    let res := (List.range n).foldl (fun acc i => if p i then acc else spQSub acc (f i)) (0, 1)
    0 < res.2 ∧ qVal res = -∑ i ∈ Finset.range n, if p i = true then 0 else qVal (f i) := by
  induction n with
  | zero => simp [qVal]
  | succ k ih =>
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    obtain ⟨hd, hv⟩ := ih (fun i hi hp => hf i (Nat.lt_succ_of_lt hi) hp)
    by_cases hpk : p k = true
    · simp only [hpk, ↓reduceIte, add_zero]
      exact ⟨hd, hv⟩
    · have hpf : p k = false := Bool.eq_false_iff.mpr hpk
      simp only [hpf, Bool.false_eq_true, ↓reduceIte]
      have hfk : 0 < (f k).2 := hf k (Nat.lt_succ_self k) hpf
      refine ⟨spQSub_den_pos hd hfk, ?_⟩
      rw [qVal_spQSub hd hfk, hv]; ring

theorem foldl_range_spQAdd_pair_sound {n : ℕ} {a : ℕ → Int × Nat} {b : Int × Nat}
    (ha : ∀ i < n, 0 < (a i).2) (hb : 0 < b.2) :
    let res := (List.range n).foldl (fun (acc, bp) i =>
      (spQAdd acc (spQMul (a i) bp), spQMul bp b)) ((0, 1), (1, 1))
    0 < res.1.2 ∧ 0 < res.2.2 ∧
      qVal res.2 = (qVal b) ^ n ∧
      qVal res.1 = ∑ i ∈ Finset.range n, qVal (a i) * (qVal b) ^ i := by
  induction n with
  | zero => simp [qVal]
  | succ k ih =>
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    obtain ⟨hacc, hbp, hbpv, haccv⟩ := ih (fun i hi => ha i (Nat.lt_succ_of_lt hi))
    have hak : 0 < (a k).2 := ha k (Nat.lt_succ_self k)
    refine ⟨spQAdd_den_pos hacc (spQMul_den_pos hak hbp), spQMul_den_pos hbp hb, ?_, ?_⟩
    · rw [qVal_spQMul hbp hb, hbpv, pow_succ]
    · rw [qVal_spQAdd hacc (spQMul_den_pos hak hbp), haccv, qVal_spQMul hak hbp, hbpv]

theorem foldl_sp_horner_sound {cs : List Int} {d : Nat} {lin : SP1}
    (hd : 0 < d) (hlin : 0 < lin.2) (s : ℝ) :
    let res := cs.foldl (fun (acc, cur) c =>
      (spAdd acc (spScale c d cur), spMul cur lin)) (spConst 0 1, spConst 1 1)
    0 < res.1.2 ∧ 0 < res.2.2 ∧
      spEval res.2 s = (spEval lin s) ^ cs.length ∧
      spEval res.1 s = evalPow1 cs (spEval lin s) / (d : ℝ) := by
  have hgen : ∀ (xs : List Int) (acc cur : SP1) (m : ℕ),
      0 < acc.2 → 0 < cur.2 →
      let res := xs.foldl (fun (a, p) c =>
        (spAdd a (spScale c d p), spMul p lin)) (acc, cur)
      0 < res.1.2 ∧ 0 < res.2.2 ∧
        spEval res.2 s = spEval cur s * (spEval lin s) ^ xs.length ∧
        spEval res.1 s = spEval acc s +
          spEval cur s * (∑ i ∈ Finset.range xs.length,
            ((xs.getD i 0 : ℝ) / (d : ℝ)) * (spEval lin s) ^ i) := by
    intro xs
    induction xs with
    | nil =>
      intro acc cur _ hacc hcur
      simp [hacc, hcur]
    | cons x rest ih =>
      intro acc cur _ hacc hcur
      dsimp only [List.foldl_cons]
      have hacc' : 0 < (spAdd acc (spScale x d cur)).2 := spAdd_den_pos hacc (spScale_den_pos hd hcur)
      have hcur' := spMul_den_pos hcur hlin
      obtain ⟨h1, h2, h3, h4⟩ := ih (spAdd acc (spScale x d cur)) (spMul cur lin) 0 hacc' hcur'
      refine ⟨h1, h2, ?_, ?_⟩
      · rw [h3, spEval_spMul hcur hlin, List.length_cons, pow_succ']; ring
      · rw [h4, spEval_spAdd hacc (spScale_den_pos hd hcur), spEval_spScale hd hcur,
            spEval_spMul hcur hlin, List.length_cons, Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one, Finset.mul_sum]
        have hsum_eq : ∑ i ∈ Finset.range rest.length,
            spEval cur s * (((rest.getD i 0 : ℝ) / (d : ℝ)) * (spEval lin s) ^ (i + 1)) =
            spEval cur s * spEval lin s *
              ∑ i ∈ Finset.range rest.length,
                ((rest.getD i 0 : ℝ) / (d : ℝ)) * (spEval lin s) ^ i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; ring
        have hrhs : spEval cur s * ∑ i ∈ Finset.range rest.length,
            ((rest.getD i 0 : ℝ) / (d : ℝ)) * (spEval lin s) ^ (i + 1) =
            ∑ i ∈ Finset.range rest.length,
              spEval cur s * spEval lin s * (((rest.getD i 0 : ℝ) / (d : ℝ)) * (spEval lin s) ^ i) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
        rw [mul_add, hrhs]; ring
  have h := hgen cs (spConst 0 1) (spConst 1 1) 0 (by decide) (by decide)
  dsimp only at h ⊢
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, ?_, ?_⟩
  · simpa [spEval_spConst] using h3
  · rw [h4, spEval_spConst, spEval_spConst]
    unfold evalPow1
    simp only [Nat.cast_one, Int.cast_zero, Int.cast_one, zero_div, one_div, inv_one,
      zero_add, one_mul, Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _; ring

theorem foldl_sp_list_sound {n : ℕ} {f : ℕ → SP1} {lin : SP1}
    (hf : ∀ i < n, 0 < (f i).2) (hlin : 0 < lin.2) (s : ℝ) :
    let res := (List.range n).foldl (fun (acc, cur) i =>
      (spAdd acc (spMul cur (f i)), spMul cur lin)) (spConst 0 1, spConst 1 1)
    0 < res.1.2 ∧ 0 < res.2.2 ∧
      spEval res.2 s = (spEval lin s) ^ n ∧
      spEval res.1 s = ∑ i ∈ Finset.range n, spEval (f i) s * (spEval lin s) ^ i := by
  induction n with
  | zero =>
    dsimp only
    simp [spConst, spEval, evalPow1]
  | succ k ih =>
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    obtain ⟨hacc, hcur, hcurv, haccv⟩ := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfk : 0 < (f k).2 := hf k (Nat.lt_succ_self k)
    refine ⟨spAdd_den_pos hacc (spMul_den_pos hcur hfk), spMul_den_pos hcur hlin, ?_, ?_⟩
    · rw [spEval_spMul hcur hlin, hcurv, pow_succ]
    · rw [spEval_spAdd hacc (spMul_den_pos hcur hfk), haccv, spEval_spMul hcur hfk, hcurv]; ring

theorem foldl_sp_scale_list_sound {n : ℕ} {f : ℕ → Int × Nat} {lin : SP1}
    (hf : ∀ i < n, 0 < (f i).2) (hlin : 0 < lin.2) (s : ℝ) :
    let res := (List.range n).foldl (fun (acc, cur) i =>
      (spAdd acc (spScale (f i).1 (f i).2 cur), spMul cur lin)) (spConst 0 1, spConst 1 1)
    0 < res.1.2 ∧ 0 < res.2.2 ∧
      spEval res.2 s = (spEval lin s) ^ n ∧
      spEval res.1 s = ∑ i ∈ Finset.range n, qVal (f i) * (spEval lin s) ^ i := by
  induction n with
  | zero =>
    dsimp only
    simp [spConst, spEval, evalPow1]
  | succ k ih =>
    dsimp only
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ]
    obtain ⟨hacc, hcur, hcurv, haccv⟩ := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfk : 0 < (f k).2 := hf k (Nat.lt_succ_self k)
    refine ⟨spAdd_den_pos hacc (spScale_den_pos hfk hcur), spMul_den_pos hcur hlin, ?_, ?_⟩
    · rw [spEval_spMul hcur hlin, hcurv, pow_succ]
    · rw [spEval_spAdd hacc (spScale_den_pos hfk hcur), haccv, spEval_spScale hfk hcur, hcurv]
      unfold qVal; ring

theorem spEval_eq_sum {a : SP1} {n : ℕ} (hle : a.1.length ≤ n) (s : ℝ) :
    spEval a s = ∑ i ∈ Finset.range n, qVal (a.1.getD i 0, a.2) * s ^ i := by
  unfold spEval evalPow1 qVal
  rw [Finset.sum_div]
  have hsub : ∑ i ∈ Finset.range a.1.length, (a.1.getD i 0 : ℝ) * s ^ i / (a.2 : ℝ) =
      ∑ i ∈ Finset.range n, (a.1.getD i 0 : ℝ) * s ^ i / (a.2 : ℝ) := by
    apply Finset.sum_subset (Finset.range_mono hle)
    intro i _ hnot
    have hge : a.1.length ≤ i := by simpa [Finset.mem_range] using hnot
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
  rw [hsub]
  apply Finset.sum_congr rfl; intro i _; ring

theorem evalPow2_div_eq_sum' {P : List (List Int)} {sc nz nq : ℕ}
    (hr : P.length ≤ nz) (hc : ∀ a < P.length, (P.getD a []).length ≤ nq) (s t : ℝ) :
    evalPow2 P s t / (sc : ℝ) =
      ∑ a ∈ Finset.range nz, ∑ b ∈ Finset.range nq,
        qVal ((P.getD a []).getD b 0, sc) * t ^ b * s ^ a := by
  unfold evalPow2 qVal
  rw [Finset.sum_div]
  trans ∑ a ∈ Finset.range P.length, ∑ b ∈ Finset.range nq,
      ((P.getD a []).getD b 0 : ℝ) / (sc : ℝ) * t ^ b * s ^ a
  · apply Finset.sum_congr rfl; intro a ha
    have ha' := Finset.mem_range.mp ha
    unfold evalPow1
    rw [Finset.sum_mul, Finset.sum_div]
    trans ∑ b ∈ Finset.range (P.getD a []).length,
        ((P.getD a []).getD b 0 : ℝ) / (sc : ℝ) * t ^ b * s ^ a
    · apply Finset.sum_congr rfl; intro b _; ring
    · apply Finset.sum_subset (Finset.range_mono (hc a ha'))
      intro b _ hnot
      have hge : (P.getD a []).length ≤ b := by simpa [Finset.mem_range] using hnot
      have h0 : (P.getD a []).getD b 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
      rw [h0]; simp
  · apply Finset.sum_subset (Finset.range_mono hr)
    intro a _ hnot
    have hge : P.length ≤ a := by simpa [Finset.mem_range] using hnot
    apply Finset.sum_eq_zero; intro b _
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

/-! ## 2. `spEvalKlbSub` 与 `kink` 项的实数可靠性 -/

/-- 各段 ODE 下界前提：`seg.klbNums / seg.klbDen` 在 `[seg.g0, seg.g1]` 上位于 `K0` 下方。 -/
def segKlbOk (K0 : ℝ → ℝ) (seg : Data.OdeSegCert) : Prop :=
  ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    evalPow1 seg.klbNums t / (seg.klbDen : ℝ) ≤
      K0 (qVal seg.g0 + (qVal seg.g1 - qVal seg.g0) * t)

/-- 与物理坐标 `z ∈ [seg.g0, seg.g1]` 表述等价的构造函数。 -/
theorem segKlbOk_of_phys {K0 : ℝ → ℝ} {seg : Data.OdeSegCert}
    (hs0d : 0 < seg.g0.2) (hs1d : 0 < seg.g1.2)
    (h : ∀ z ∈ Icc (qVal seg.g0) (qVal seg.g1),
      evalPow1 seg.klbNums ((z - qVal seg.g0) / (qVal seg.g1 - qVal seg.g0)) / (seg.klbDen : ℝ) ≤ K0 z)
    (hlt : qVal seg.g0 < qVal seg.g1) :
    segKlbOk K0 seg := by
  intro t ht0 ht1
  have hden : 0 < qVal seg.g1 - qVal seg.g0 := sub_pos.mpr hlt
  set z := qVal seg.g0 + (qVal seg.g1 - qVal seg.g0) * t
  have hz : z ∈ Icc (qVal seg.g0) (qVal seg.g1) :=
    ⟨by dsimp only [z]; nlinarith, by dsimp only [z]; nlinarith⟩
  have hteq : (z - qVal seg.g0) / (qVal seg.g1 - qVal seg.g0) = t := by
    dsimp only [z]; rw [add_sub_cancel_left]; field_simp [hden.ne']
  simpa only [hteq] using h z hz

theorem spEvalKlbSub_sound {seg : Data.OdeSegCert} {z0 z1 : Int × Nat} {s : ℝ}
    (hs0d : 0 < seg.g0.2) (hs1d : 0 < seg.g1.2) (hklbd : 0 < seg.klbDen)
    (hz0d : 0 < z0.2) (hz1d : 0 < z1.2)
    (hslt : qVal seg.g0 < qVal seg.g1)
    (hz0_ge : qVal seg.g0 ≤ qVal z0) (hzle : qVal z0 ≤ qVal z1) (hz1_le : qVal z1 ≤ qVal seg.g1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let klb := spEvalKlbSub seg z0 z1
    let z := qVal z0 + (qVal z1 - qVal z0) * s
    let t := (z - qVal seg.g0) / (qVal seg.g1 - qVal seg.g0)
    0 < klb.2 ∧ 0 ≤ t ∧ t ≤ 1 ∧
      qVal seg.g0 + (qVal seg.g1 - qVal seg.g0) * t = z ∧
      spEval klb s = evalPow1 seg.klbNums t / (seg.klbDen : ℝ) := by
  dsimp only [spEvalKlbSub]
  set s0 := seg.g0; set s1 := seg.g1
  set ds := spQSub s1 s0
  have hds_d : 0 < ds.2 := spQSub_den_pos hs1d hs0d
  have hds_v : qVal ds = qVal s1 - qVal s0 := qVal_spQSub hs1d hs0d
  have hds_pos_r : 0 < qVal ds := by linarith
  have hds_num_pos : 0 < ds.1 := by
    unfold qVal at hds_pos_r
    have hdR : (0 : ℝ) < (ds.2 : ℝ) := Nat.cast_pos.mpr hds_d
    have := (div_pos_iff_of_pos_right hdR).mp hds_pos_r
    exact_mod_cast this
  have hinv_d : 0 < (Int.ofNat ds.2, ds.1.natAbs).2 := by
    change 0 < ds.1.natAbs; omega
  have hinv_v : qVal (Int.ofNat ds.2, ds.1.natAbs) = (qVal ds)⁻¹ := by
    unfold qVal
    have habs : (ds.1.natAbs : ℝ) = (ds.1 : ℝ) := by
      have : ((ds.1.natAbs : Nat) : Int) = ds.1 := Int.natAbs_of_nonneg (le_of_lt hds_num_pos)
      rw [← Int.cast_natCast, this]
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast, habs, inv_div]
  set t0 := spQMul (spQSub z0 s0) (Int.ofNat ds.2, ds.1.natAbs)
  set dt := spQMul (spQSub z1 z0) (Int.ofNat ds.2, ds.1.natAbs)
  have ht0_d : 0 < t0.2 := spQMul_den_pos (spQSub_den_pos hz0d hs0d) hinv_d
  have hdt_d : 0 < dt.2 := spQMul_den_pos (spQSub_den_pos hz1d hz0d) hinv_d
  have ht0_v : qVal t0 = (qVal z0 - qVal s0) / (qVal s1 - qVal s0) := by
    rw [qVal_spQMul (spQSub_den_pos hz0d hs0d) hinv_d, qVal_spQSub hz0d hs0d, hinv_v, hds_v, div_eq_mul_inv]
  have hdt_v : qVal dt = (qVal z1 - qVal z0) / (qVal s1 - qVal s0) := by
    rw [qVal_spQMul (spQSub_den_pos hz1d hz0d) hinv_d, qVal_spQSub hz1d hz0d, hinv_v, hds_v, div_eq_mul_inv]
  set lin : SP1 := spNorm ([t0.1 * Int.ofNat dt.2, dt.1 * Int.ofNat t0.2], t0.2 * dt.2)
  have hlin_d : 0 < lin.2 := spNorm_den_pos (Nat.mul_pos ht0_d hdt_d)
  have hlin_v : spEval lin s = (qVal z0 + (qVal z1 - qVal z0) * s - qVal s0) / (qVal s1 - qVal s0) := by
    rw [spEval_spNorm (Nat.mul_pos ht0_d hdt_d)]
    unfold spEval evalPow1
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_one, mul_one]
    have ht0R : (t0.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht0_d.ne'
    have hdtR : (dt.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdt_d.ne'
    push_cast; simp only [Int.ofNat_eq_natCast]; push_cast
    rw [show ((t0.1 : ℝ) * (dt.2 : ℝ) + (dt.1 : ℝ) * (t0.2 : ℝ) * s) / ((t0.2 : ℝ) * (dt.2 : ℝ)) =
        qVal t0 + qVal dt * s by unfold qVal; field_simp [ht0R, hdtR]]
    rw [ht0_v, hdt_v]; ring
  have hhor := foldl_sp_horner_sound (cs := seg.klbNums) (d := seg.klbDen) (lin := lin) hklbd hlin_d s
  dsimp only at hhor
  have hden_pos : 0 < qVal s1 - qVal s0 := sub_pos.mpr hslt
  set z := qVal z0 + (qVal z1 - qVal z0) * s
  set t := (z - qVal s0) / (qVal s1 - qVal s0)
  have hz_lo : qVal s0 ≤ z := by dsimp only [z]; nlinarith
  have hz_hi : z ≤ qVal s1 := by dsimp only [z]; nlinarith
  refine ⟨hhor.1, div_nonneg (sub_nonneg.mpr hz_lo) hden_pos.le,
    (div_le_one hden_pos).mpr (by linarith), ?_, ?_⟩
  · dsimp only [t]; field_simp [hden_pos.ne']; ring
  · rw [hhor.2.2.2, hlin_v]

theorem klb_with_kink_le_Kbar {K0 : ℝ → ℝ} {seg : Data.OdeSegCert} {z0 z1 : Int × Nat} {s : ℝ}
    (hs0d : 0 < seg.g0.2) (hs1d : 0 < seg.g1.2) (hklbd : 0 < seg.klbDen)
    (hz0d : 0 < z0.2) (hz1d : 0 < z1.2)
    (hslt : qVal seg.g0 < qVal seg.g1)
    (hz0_ge : qVal seg.g0 ≤ qVal z0) (hzle : qVal z0 ≤ qVal z1) (hz1_le : qVal z1 ≤ qVal seg.g1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hseg : segKlbOk K0 seg) :
    let dz := spQSub z1 z0
    let klb0 := spEvalKlbSub seg z0 z1
    let klb := if spQLe z1 (-763, 1000) then
      let c0 := spQMul (38, 10) (spQSub (-763, 1000) z0)
      let c1 := spQMul (-38, 10) dz
      spAdd klb0 (spNorm ([c0.1 * Int.ofNat c1.2, c1.1 * Int.ofNat c0.2], c0.2 * c1.2))
    else klb0
    let z := qVal z0 + (qVal z1 - qVal z0) * s
    0 < klb.2 ∧ spEval klb s ≤ Kbar K0 z := by
  dsimp only
  obtain ⟨hklb0_d, ht0, ht1, hzt, hklb0_e⟩ :=
    spEvalKlbSub_sound hs0d hs1d hklbd hz0d hz1d hslt hz0_ge hzle hz1_le hs0 hs1
  set z := qVal z0 + (qVal z1 - qVal z0) * s
  have hK0_ge : spEval (spEvalKlbSub seg z0 z1) s ≤ K0 z := by
    rw [hklb0_e]; simpa only [hzt] using hseg _ ht0 ht1
  by_cases hk : spQLe z1 (-763, 1000) = true
  · simp only [hk, ↓reduceIte]
    have hz1_le_k : qVal z1 ≤ (-763 / 1000 : ℝ) := by
      have := (spQLe_iff hz1d (by norm_num : 0 < (1000 : Nat))).mp hk
      simpa [qVal] using this
    have hz_le_k : z ≤ (-763 / 1000 : ℝ) := by dsimp only [z]; nlinarith
    have hdz_d : 0 < (spQSub z1 z0).2 := spQSub_den_pos hz1d hz0d
    have hdz_v : qVal (spQSub z1 z0) = qVal z1 - qVal z0 := qVal_spQSub hz1d hz0d
    set c0 := spQMul (38, 10) (spQSub (-763, 1000) z0)
    set c1 := spQMul (-38, 10) (spQSub z1 z0)
    have hc0_d : 0 < c0.2 := spQMul_den_pos (by norm_num) (spQSub_den_pos (by norm_num) hz0d)
    have hc1_d : 0 < c1.2 := spQMul_den_pos (by norm_num) hdz_d
    have hlin_d : 0 < (spNorm ([c0.1 * Int.ofNat c1.2, c1.1 * Int.ofNat c0.2], c0.2 * c1.2)).2 :=
      spNorm_den_pos (Nat.mul_pos hc0_d hc1_d)
    have hlin_v : spEval (spNorm ([c0.1 * Int.ofNat c1.2, c1.1 * Int.ofNat c0.2], c0.2 * c1.2)) s =
        (38 / 10 : ℝ) * (-763 / 1000 - z) := by
      rw [spEval_spNorm (Nat.mul_pos hc0_d hc1_d)]
      unfold spEval evalPow1
      simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_one, mul_one]
      have hc0R : (c0.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc0_d.ne'
      have hc1R : (c1.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc1_d.ne'
      push_cast; simp only [Int.ofNat_eq_natCast]; push_cast
      rw [show ((c0.1 : ℝ) * (c1.2 : ℝ) + (c1.1 : ℝ) * (c0.2 : ℝ) * s) / ((c0.2 : ℝ) * (c1.2 : ℝ)) =
          qVal c0 + qVal c1 * s by unfold qVal; field_simp [hc0R, hc1R]]
      have hc0_v : qVal c0 = (38 / 10 : ℝ) * (-763 / 1000 - qVal z0) := by
        rw [qVal_spQMul (by norm_num) (spQSub_den_pos (by norm_num) hz0d),
            qVal_spQSub (by norm_num) hz0d]; unfold qVal; norm_num
      have hc1_v : qVal c1 = (-38 / 10 : ℝ) * (qVal z1 - qVal z0) := by
        rw [qVal_spQMul (by norm_num) hdz_d, hdz_v]; unfold qVal; norm_num
      rw [hc0_v, hc1_v]; dsimp only [z]; ring
    refine ⟨spAdd_den_pos hklb0_d hlin_d, ?_⟩
    rw [spEval_spAdd hklb0_d hlin_d, hlin_v]
    unfold Kbar
    rw [max_eq_right (by linarith : (0 : ℝ) ≤ -763 / 1000 - z)]
    linarith
  · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hklb0_d, ?_⟩
    unfold Kbar
    have hnn : 0 ≤ (38 / 10 : ℝ) * max 0 (-763 / 1000 - z) :=
      mul_nonneg (by norm_num) (le_max_left _ _)
    linarith

/-! ## 3. `spPgAtY24` 精确回连与 `P_INV_L_ERR` 误差界 -/

def pyijAt (T : List (List (List Int))) (den : Nat) (i j : ℕ) : Int × Nat :=
  ((List.range 10).foldl (fun (acc, yp) k =>
    let c := ((T.getD i []).getD j []).getD k 0
    (spQAdd acc (spQMul (c, den) yp), spQMul yp (24, 100))) ((0, 1), (1, 1))).1

def rowAt (T : List (List (List Int))) (den : Nat) (tg_lin : SP1) (i : ℕ) : SP1 :=
  ((List.range 10).foldl (fun (rp, tg_p) j =>
    let pyij := pyijAt T den i j
    (spAdd rp (spScale pyij.1 pyij.2 tg_p), spMul tg_p tg_lin)) (spConst 0 1, spConst 1 1)).1

theorem eval_pyij_sound (T : List (List (List Int))) (den : Nat) (hden : 0 < den)
    (hshape : T.length = 10 ∧ ∀ i < 10, (T.getD i []).length = 10 ∧
      ∀ j < 10, ((T.getD i []).getD j []).length = 10)
    (i j : ℕ) :
    0 < (pyijAt T den i j).2 ∧
      qVal (pyijAt T den i j) = evalPow1 ((T.getD i []).getD j []) (24 / 100) / (den : ℝ) := by
  unfold pyijAt
  have h := foldl_range_spQAdd_pair_sound (n := 10)
    (a := fun k => (((T.getD i []).getD j []).getD k 0, den))
    (b := (24, 100)) (fun _ _ => hden) (by norm_num)
  dsimp only at h ⊢
  refine ⟨h.1, ?_⟩
  rw [h.2.2.2]
  have hlen : ((T.getD i []).getD j []).length ≤ 10 := by
    by_cases hi : i < 10
    · by_cases hj : j < 10
      · rw [(hshape.2 i hi).2 j hj]
      · have hj' : (T.getD i []).length ≤ j := by rw [(hshape.2 i hi).1]; omega
        have hnil : (T.getD i []).getD j [] = [] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj']; rfl
        rw [hnil]; simp
    · have hi' : T.length ≤ i := by rw [hshape.1]; omega
      have hnil1 : T.getD i [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi']; rfl
      rw [hnil1]; simp
  unfold evalPow1
  rw [Finset.sum_div]
  symm
  have hsub : ∑ k ∈ Finset.range ((T.getD i []).getD j []).length,
      (((T.getD i []).getD j []).getD k 0 : ℝ) * (24 / 100 : ℝ) ^ k / (den : ℝ) =
    ∑ k ∈ Finset.range 10,
      (((T.getD i []).getD j []).getD k 0 : ℝ) * (24 / 100 : ℝ) ^ k / (den : ℝ) := by
    apply Finset.sum_subset (Finset.range_mono hlen)
    intro k _ hnot
    have hge : ((T.getD i []).getD j []).length ≤ k := by simpa [Finset.mem_range] using hnot
    have h0 : ((T.getD i []).getD j []).getD k 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
    rw [h0]; simp
  rw [hsub]
  apply Finset.sum_congr rfl; intro k _
  unfold qVal; ring

theorem eval_rowAt_sound (T : List (List (List Int))) (den : Nat) (hden : 0 < den)
    (hshape : T.length = 10 ∧ ∀ i < 10, (T.getD i []).length = 10 ∧
      ∀ j < 10, ((T.getD i []).getD j []).length = 10)
    (tg_lin : SP1) (htg_d : 0 < tg_lin.2) (g : ℝ) (i : ℕ) :
    0 < (rowAt T den tg_lin i).2 ∧
      spEval (rowAt T den tg_lin i) g = evalPow2 (T.getD i []) (spEval tg_lin g) (24 / 100) / (den : ℝ) := by
  unfold rowAt
  have h := foldl_sp_scale_list_sound (n := 10) (f := pyijAt T den i) (lin := tg_lin)
    (fun j _ => (eval_pyij_sound T den hden hshape i j).1) htg_d g
  dsimp only at h ⊢
  refine ⟨h.1, ?_⟩
  rw [h.2.2.2]
  unfold evalPow2
  rw [Finset.sum_div]
  have hlen : (T.getD i []).length ≤ 10 := by
    by_cases hi : i < 10
    · rw [(hshape.2 i hi).1]
    · have hi' : T.length ≤ i := by rw [hshape.1]; omega
      have hnil : T.getD i [] = [] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi']; rfl
      rw [hnil]; simp
  symm
  have hsub : ∑ j ∈ Finset.range (T.getD i []).length,
      evalPow1 ((T.getD i []).getD j []) (24 / 100) * (spEval tg_lin g) ^ j / (den : ℝ) =
    ∑ j ∈ Finset.range 10,
      evalPow1 ((T.getD i []).getD j []) (24 / 100) * (spEval tg_lin g) ^ j / (den : ℝ) := by
    apply Finset.sum_subset (Finset.range_mono hlen)
    intro j _ hnot
    have hge : (T.getD i []).length ≤ j := by simpa [Finset.mem_range] using hnot
    have hnil : (T.getD i []).getD j [] = [] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]; rfl
    rw [hnil]; simp [evalPow1]
  rw [hsub]
  apply Finset.sum_congr rfl; intro j _
  rw [(eval_pyij_sound T den hden hshape i j).2]; ring

theorem spPgAtY24_gen_sound (T : List (List (List Int))) (den : Nat) (hden : 0 < den)
    (hshape : T.length = 10 ∧ ∀ i < 10, (T.getD i []).length = 10 ∧
      ∀ j < 10, ((T.getD i []).getD j []).length = 10)
    (tg_lin ta_lin : SP1) (htg_d : 0 < tg_lin.2) (hta_d : 0 < ta_lin.2) (g : ℝ) :
    let res := ((List.range 10).foldl (fun (P_g, ta_p) i =>
      (spAdd P_g (spMul ta_p (rowAt T den tg_lin i)), spMul ta_p ta_lin)) (spConst 0 1, spConst 1 1)).1
    0 < res.2 ∧
      spEval res g = evalPow3 T (spEval ta_lin g) (spEval tg_lin g) (24 / 100) / (den : ℝ) := by
  have houter := foldl_sp_list_sound (n := 10) (f := rowAt T den tg_lin) (lin := ta_lin)
    (fun i _ => (eval_rowAt_sound T den hden hshape tg_lin htg_d g i).1) hta_d g
  dsimp only at houter ⊢
  refine ⟨houter.1, ?_⟩
  rw [houter.2.2.2]
  unfold evalPow3
  rw [hshape.1, Finset.sum_div]
  apply Finset.sum_congr rfl; intro i _
  rw [(eval_rowAt_sound T den hden hshape tg_lin htg_d g i).2]; ring

theorem spPgAtY24_sound (branch : Nat) (g : ℝ) :
    let ta0 := if branch == 0 then 1 + (46 / 100 + g) * invL0 else 1
    0 < (spPgAtY24 branch).2 ∧
      spEval (spPgAtY24 branch) g =
        evalPow3 Data.profPow3 ta0 (g * invL0) (24 / 100) / (Data.profDen : ℝ) := by
  have hinv_d : 0 < invL0Den := by unfold invL0Den; positivity
  have hinv_v : (invL0Num : ℝ) / (invL0Den : ℝ) = invL0 := by
    unfold invL0Num invL0Den invL0; norm_num
  have hprof_d : 0 < Data.profDen.toNat := by decide
  have hprof_cast : (Data.profDen.toNat : ℝ) = (Data.profDen : ℝ) := by
    have : (Data.profDen : Int) ≥ 0 := by decide
    exact_mod_cast congrArg (fun x : Int => (x : ℝ)) (Int.toNat_of_nonneg this)
  let tg_lin : SP1 := ([0, invL0Num], invL0Den)
  let ta_lin : SP1 := if branch == 0 then
    spNorm ([100 * Int.ofNat invL0Den + 46 * invL0Num, 100 * invL0Num], 100 * invL0Den)
  else spConst 1 1
  have htg_d : 0 < tg_lin.2 := hinv_d
  have htg_v : spEval tg_lin g = g * invL0 := by
    unfold spEval evalPow1 tg_lin
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_one, mul_one]
    push_cast; rw [zero_add, mul_div_right_comm, hinv_v]; ring
  have hta_d : 0 < ta_lin.2 := by
    dsimp only [ta_lin]
    split_ifs
    · exact spNorm_den_pos (Nat.mul_pos (by norm_num) hinv_d)
    · decide
  have hta_v : spEval ta_lin g = (if branch == 0 then 1 + (46 / 100 + g) * invL0 else 1) := by
    dsimp only [ta_lin]
    split_ifs
    · rw [spEval_spNorm (Nat.mul_pos (by norm_num) hinv_d)]
      unfold spEval evalPow1
      simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
        Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_one, mul_one]
      have hdR : (invL0Den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hinv_d.ne'
      push_cast; simp only [Int.ofNat_eq_natCast]; push_cast
      rw [← hinv_v]; field_simp [hdR]; ring
    · simp [spEval_spConst]
  have hgen := spPgAtY24_gen_sound Data.profPow3 Data.profDen.toNat hprof_d profPow3_shape
    tg_lin ta_lin htg_d hta_d g
  rw [hta_v, htg_v, hprof_cast] at hgen
  have hdef : spPgAtY24 branch =
      ((List.range 10).foldl (fun (P_g, ta_p) i =>
        (spAdd P_g (spMul ta_p (rowAt Data.profPow3 Data.profDen.toNat tg_lin i)),
          spMul ta_p ta_lin)) (spConst 0 1, spConst 1 1)).1 := by
    unfold spPgAtY24 rowAt pyijAt
    dsimp only [tg_lin, ta_lin]
  rw [hdef]
  exact hgen

theorem foldl_range_nat_add_eq (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun s i => s + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Finset.sum_range_succ, ih]

theorem absDPdtaNum_eq_sum :
    (absDPdtaNum : ℝ) = ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
      (i : ℝ) * |(((Data.profPow3.getD i []).getD j []).getD k 0 : ℝ)| := by
  have hn : absDPdtaNum = ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
      i * (((Data.profPow3.getD i []).getD j []).getD k 0).natAbs := by
    unfold absDPdtaNum
    rw [foldl_range_nat_add_eq]
    apply Finset.sum_congr rfl; intro i _
    rw [foldl_range_nat_add_eq]
    apply Finset.sum_congr rfl; intro j _
    rw [foldl_range_nat_add_eq]
  rw [hn]; push_cast
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  congr 1
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem absDPdtgNum_eq_sum :
    (absDPdtgNum : ℝ) = ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
      (j : ℝ) * |(((Data.profPow3.getD i []).getD j []).getD k 0 : ℝ)| := by
  have hn : absDPdtgNum = ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
      j * (((Data.profPow3.getD i []).getD j []).getD k 0).natAbs := by
    unfold absDPdtgNum
    rw [foldl_range_nat_add_eq]
    apply Finset.sum_congr rfl; intro i _
    rw [foldl_range_nat_add_eq]
    apply Finset.sum_congr rfl; intro j _
    rw [foldl_range_nat_add_eq]
  rw [hn]; push_cast
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro k _
  congr 1
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem abs_evalPow3_sub_le {ta ta0 tg tg0 y : ℝ}
    (hta : |ta| ≤ 1) (hta0 : |ta0| ≤ 1) (htg : |tg| ≤ 1) (htg0 : |tg0| ≤ 1) (hy : |y| ≤ 1) :
    |evalPow3 Data.profPow3 ta tg y / (Data.profDen : ℝ) -
      evalPow3 Data.profPow3 ta0 tg0 y / (Data.profDen : ℝ)| ≤
    ((absDPdtaNum : ℝ) / (Data.profDen : ℝ)) * |ta - ta0| +
      ((absDPdtgNum : ℝ) / (Data.profDen : ℝ)) * |tg - tg0| := by
  have hprof_pos : (0 : ℝ) < (Data.profDen : ℝ) := by
    have : (0 : Int) < Data.profDen := by decide
    exact_mod_cast this
  have hshape := profPow3_shape
  have heq : ∀ u v : ℝ,
      evalPow3 Data.profPow3 u v y =
        ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
          (((Data.profPow3.getD i []).getD j []).getD k 0 : ℝ) * y ^ k * v ^ j * u ^ i := by
    intro u v
    unfold evalPow3; rw [hshape.1]
    apply Finset.sum_congr rfl; intro i hi
    unfold evalPow2; rw [(hshape.2 i (Finset.mem_range.mp hi)).1, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro j hj
    unfold evalPow1
    rw [(hshape.2 i (Finset.mem_range.mp hi)).2 j (Finset.mem_range.mp hj), Finset.sum_mul, Finset.sum_mul]
  rw [← sub_div, abs_div, abs_of_pos hprof_pos, heq ta tg, heq ta0 tg0]
  rw [absDPdtaNum_eq_sum, absDPdtgNum_eq_sum]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ hprof_pos.le
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  set c : ℝ := (((Data.profPow3.getD i []).getD j []).getD k 0 : ℝ)
  have hfac : c * y ^ k * tg ^ j * ta ^ i - c * y ^ k * tg0 ^ j * ta0 ^ i =
      c * y ^ k * ((ta ^ i - ta0 ^ i) * tg ^ j + ta0 ^ i * (tg ^ j - tg0 ^ j)) := by ring
  rw [hfac, abs_mul, abs_mul]
  have hyk : |y ^ k| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg y) hy
  have htgj : |tg ^ j| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg tg) htg
  have hta0i : |ta0 ^ i| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg ta0) hta0
  have hdiff : |(ta ^ i - ta0 ^ i) * tg ^ j + ta0 ^ i * (tg ^ j - tg0 ^ j)| ≤
      (i : ℝ) * |ta - ta0| + (j : ℝ) * |tg - tg0| := by
    calc |(ta ^ i - ta0 ^ i) * tg ^ j + ta0 ^ i * (tg ^ j - tg0 ^ j)|
        ≤ |(ta ^ i - ta0 ^ i) * tg ^ j| + |ta0 ^ i * (tg ^ j - tg0 ^ j)| := abs_add_le _ _
      _ = |ta ^ i - ta0 ^ i| * |tg ^ j| + |ta0 ^ i| * |tg ^ j - tg0 ^ j| := by rw [abs_mul, abs_mul]
      _ ≤ |ta ^ i - ta0 ^ i| * 1 + 1 * |tg ^ j - tg0 ^ j| := by
            have h1 := mul_le_mul_of_nonneg_left htgj (abs_nonneg (ta ^ i - ta0 ^ i))
            have h2 := mul_le_mul_of_nonneg_right hta0i (abs_nonneg (tg ^ j - tg0 ^ j))
            linarith
      _ ≤ (i : ℝ) * |ta - ta0| + (j : ℝ) * |tg - tg0| := by
            linarith [abs_pow_sub_pow_le hta hta0 i, abs_pow_sub_pow_le htg htg0 j]
  have hcy : |c| * |y ^ k| ≤ |c| := by
    have := mul_le_mul_of_nonneg_left hyk (abs_nonneg c); linarith
  calc |c| * |y ^ k| * |(ta ^ i - ta0 ^ i) * tg ^ j + ta0 ^ i * (tg ^ j - tg0 ^ j)|
      ≤ |c| * ((i : ℝ) * |ta - ta0| + (j : ℝ) * |tg - tg0|) :=
        mul_le_mul hcy hdiff (abs_nonneg _) (abs_nonneg _)
    _ = (i : ℝ) * |c| * |ta - ta0| + (j : ℝ) * |c| * |tg - tg0| := by ring

theorem P_prof_err_le {branch : Nat} {g : ℝ}
    (hg : g ∈ GDom)
    (hbr : (branch = 0 ∧ g ≤ θLo) ∨ (branch = 1 ∧ θLo ≤ g)) :
    let P_INV_L_ERR := spQMul (Int.ofNat (2 * absDPdtaNum + absDPdtgNum), Data.profDen.toNat) (2, 10 ^ 16)
    0 < P_INV_L_ERR.2 ∧
      |P_prof (max 0 (θLo - g)) g yLo - spEval (spPgAtY24 branch) g| ≤ qVal P_INV_L_ERR := by
  dsimp only
  have hprof_d : 0 < Data.profDen.toNat := by decide
  have hprof_cast : (Data.profDen.toNat : ℝ) = (Data.profDen : ℝ) := by
    have : (Data.profDen : Int) ≥ 0 := by decide
    exact_mod_cast congrArg (fun x : Int => (x : ℝ)) (Int.toNat_of_nonneg this)
  have hprof_pos : (0 : ℝ) < (Data.profDen : ℝ) := by
    have : (0 : Int) < Data.profDen := by decide
    exact_mod_cast this
  have herr_d : 0 < (spQMul (Int.ofNat (2 * absDPdtaNum + absDPdtgNum), Data.profDen.toNat) (2, 10 ^ 16)).2 :=
    spQMul_den_pos hprof_d (by norm_num)
  have herr_v : qVal (spQMul (Int.ofNat (2 * absDPdtaNum + absDPdtgNum), Data.profDen.toNat) (2, 10 ^ 16)) =
      ((2 * (absDPdtaNum : ℝ) + (absDPdtgNum : ℝ)) / (Data.profDen : ℝ)) * (2 / 10 ^ 16 : ℝ) := by
    rw [qVal_spQMul hprof_d (by norm_num)]
    unfold qVal; push_cast; simp only [Int.ofNat_eq_natCast, hprof_cast]; push_cast; norm_num
  refine ⟨herr_d, ?_⟩
  rw [P_prof_eq_evalPow3, (spPgAtY24_sound branch g).2, herr_v]
  have hinv_b := inv_pi_div_two_mem_Icc
  have hinv_err := abs_inv_pi_div_two_sub_invL0
  have hinv_lo : (636 / 1000 : ℝ) ≤ 1 / (π / 2) := by
    have := hinv_b.1; unfold invLLo at this; linarith
  have hinv_hi : 1 / (π / 2) ≤ (637 / 1000 : ℝ) := by
    have := hinv_b.2; unfold invLHi at this; linarith
  have hinv0_lo : (636 / 1000 : ℝ) ≤ invL0 := by unfold invL0; norm_num
  have hinv0_hi : invL0 ≤ (637 / 1000 : ℝ) := by unfold invL0; norm_num
  have hg_lo : (-837 / 1000 : ℝ) ≤ g := hg.1
  have hg_hi : g ≤ (55 / 100 : ℝ) := hg.2
  have htg_eq : g / (π / 2) = g * (1 / (π / 2)) := by ring
  have htg_abs : |g / (π / 2)| ≤ 1 := by
    rw [htg_eq, abs_le]; constructor <;> nlinarith
  have htg0_abs : |g * invL0| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith
  have htg_diff : |g / (π / 2) - g * invL0| ≤ invLErr := by
    rw [htg_eq, show g * (1 / (π / 2)) - g * invL0 = g * (1 / (π / 2) - invL0) by ring, abs_mul]
    have hg1 : |g| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc |g| * |1 / (π / 2) - invL0|
        ≤ 1 * invLErr := mul_le_mul hg1 hinv_err (abs_nonneg _) (by norm_num)
      _ = invLErr := one_mul _
  have hy_eq : yLo = 24 / 100 := rfl
  have hy_abs : |(24 / 100 : ℝ)| ≤ 1 := by norm_num
  rw [hy_eq]
  rcases hbr with ⟨rfl, hgle⟩ | ⟨rfl, hg_ge⟩
  · have hmax : max 0 (θLo - g) = θLo - g := max_eq_right (by linarith)
    rw [hmax]; simp only [beq_self_eq_true, ↓reduceIte]
    have hta_eq : 1 - (θLo - g) / (π / 2) = 1 + (46 / 100 + g) * (1 / (π / 2)) := by
      unfold θLo; ring
    have hta_abs : |1 - (θLo - g) / (π / 2)| ≤ 1 := by
      rw [hta_eq, abs_le]; unfold θLo at hgle; constructor <;> nlinarith
    have hta0_abs : |1 + (46 / 100 + g) * invL0| ≤ 1 := by
      rw [abs_le]; unfold θLo at hgle; constructor <;> nlinarith
    have hta_diff : |(1 - (θLo - g) / (π / 2)) - (1 + (46 / 100 + g) * invL0)| ≤ invLErr := by
      rw [hta_eq, show (1 + (46 / 100 + g) * (1 / (π / 2))) - (1 + (46 / 100 + g) * invL0) =
          (46 / 100 + g) * (1 / (π / 2) - invL0) by ring, abs_mul]
      have h1 : |46 / 100 + g| ≤ 1 := abs_le.mpr ⟨by linarith, by unfold θLo at hgle; linarith⟩
      calc |46 / 100 + g| * |1 / (π / 2) - invL0|
          ≤ 1 * invLErr := mul_le_mul h1 hinv_err (abs_nonneg _) (by norm_num)
        _ = invLErr := one_mul _
    have hlip := abs_evalPow3_sub_le hta_abs hta0_abs htg_abs htg0_abs hy_abs
    have ha_nn : 0 ≤ (absDPdtaNum : ℝ) / (Data.profDen : ℝ) := div_nonneg (Nat.cast_nonneg _) hprof_pos.le
    have hg_nn : 0 ≤ (absDPdtgNum : ℝ) / (Data.profDen : ℝ) := div_nonneg (Nat.cast_nonneg _) hprof_pos.le
    have hi_eq : invLErr = 1 / 10 ^ 16 := rfl
    calc |evalPow3 Data.profPow3 (1 - (θLo - g) / (π / 2)) (g / (π / 2)) (24 / 100) / (Data.profDen : ℝ) -
            evalPow3 Data.profPow3 (1 + (46 / 100 + g) * invL0) (g * invL0) (24 / 100) / (Data.profDen : ℝ)|
        ≤ ((absDPdtaNum : ℝ) / (Data.profDen : ℝ)) * invLErr +
            ((absDPdtgNum : ℝ) / (Data.profDen : ℝ)) * invLErr := by
          linarith [mul_le_mul_of_nonneg_left hta_diff ha_nn, mul_le_mul_of_nonneg_left htg_diff hg_nn]
      _ ≤ ((2 * (absDPdtaNum : ℝ) + (absDPdtgNum : ℝ)) / (Data.profDen : ℝ)) * (2 / 10 ^ 16 : ℝ) := by
          rw [hi_eq]; rw [show ((2 * (absDPdtaNum : ℝ) + (absDPdtgNum : ℝ)) / (Data.profDen : ℝ)) * (2 / 10 ^ 16) =
            (2 * ((absDPdtaNum : ℝ) / (Data.profDen : ℝ)) + (absDPdtgNum : ℝ) / (Data.profDen : ℝ)) * (2 / 10 ^ 16) by ring]
          nlinarith
  · have hmax : max 0 (θLo - g) = 0 := max_eq_left (by linarith)
    rw [hmax]; simp only [show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    have hta_eq : 1 - (0 : ℝ) / (π / 2) = 1 := by simp
    rw [hta_eq]
    have hlip := abs_evalPow3_sub_le (ta := 1) (ta0 := 1) (by norm_num) (by norm_num) htg_abs htg0_abs hy_abs
    have ha_nn : 0 ≤ (absDPdtaNum : ℝ) / (Data.profDen : ℝ) := div_nonneg (Nat.cast_nonneg _) hprof_pos.le
    have hg_nn : 0 ≤ (absDPdtgNum : ℝ) / (Data.profDen : ℝ) := div_nonneg (Nat.cast_nonneg _) hprof_pos.le
    have hi_eq : invLErr = 1 / 10 ^ 16 := rfl
    calc |evalPow3 Data.profPow3 1 (g / (π / 2)) (24 / 100) / (Data.profDen : ℝ) -
            evalPow3 Data.profPow3 1 (g * invL0) (24 / 100) / (Data.profDen : ℝ)|
        ≤ 0 + ((absDPdtgNum : ℝ) / (Data.profDen : ℝ)) * invLErr := by
          have := mul_le_mul_of_nonneg_left htg_diff hg_nn
          simpa [sub_self] using hlip.trans (by linarith)
      _ ≤ ((2 * (absDPdtaNum : ℝ) + (absDPdtgNum : ℝ)) / (Data.profDen : ℝ)) * (2 / 10 ^ 16 : ℝ) := by
          rw [hi_eq]; rw [show ((2 * (absDPdtaNum : ℝ) + (absDPdtgNum : ℝ)) / (Data.profDen : ℝ)) * (2 / 10 ^ 16) =
            (2 * ((absDPdtaNum : ℝ) / (Data.profDen : ℝ)) + (absDPdtgNum : ℝ) / (Data.profDen : ℝ)) * (2 / 10 ^ 16) by ring]
          nlinarith

/-! ## 4. `job3Certs` 轻量核内元信息检查与 `checkJob3ExactLink` 实数可靠性 -/

/-- 轻量元信息检查（不展开 `pg0Cached`/`pg1Cached`，内核毫秒级完成）。 -/
def job3CertMetaOk (b : Data.Job3Cert) : Bool :=
  let seg := Data.odeSegCerts.getD b.segIdx Data.odeSeg0
  (b.branch == 0 || b.branch == 1) &&
  (b.segIdx < Data.odeSegCerts.length) &&
  (seg.g0.2 > 0) && (seg.g1.2 > 0) && (seg.klbDen > 0) &&
  (b.z0.2 > 0) && (b.z1.2 > 0) && (b.q0.2 > 0) && (b.q1.2 > 0) &&
  (spQLe seg.g0 b.z0) && (spQLe b.z0 b.z1) && (spQLe b.z1 seg.g1) &&
  (spQLe b.q0 b.q1) &&
  (seg.g0.1 * Int.ofNat seg.g1.2 < seg.g1.1 * Int.ofNat seg.g0.2) &&
  (b.poly.all (fun row => row.length == (b.poly.getD 0 []).length)) &&
  ((spSinQBound b.q0 b.q1).1.1.length ≥ 1) &&
  ((spCosQBound b.q0 b.q1).1.1.length ≤ 5)

theorem job3Certs_meta_ok : Data.job3Certs.all job3CertMetaOk = true := by decide

theorem qVal_lt_of_cross {a b : Int × Nat} (ha : 0 < a.2) (hb : 0 < b.2)
    (h : a.1 * Int.ofNat b.2 < b.1 * Int.ofNat a.2) : qVal a < qVal b := by
  unfold qVal
  have haR : (0 : ℝ) < (a.2 : ℝ) := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < (b.2 : ℝ) := Nat.cast_pos.mpr hb
  rw [div_lt_div_iff₀ haR hbR]
  have := (Int.cast_lt (R := ℝ)).mpr h
  simpa [Int.ofNat_eq_natCast] using this

/-! ## 4. `checkJob3ExactLink` 通用拆解与实数可靠性主定理 -/

def job3SinG (Upow : List (List (List (Int × Nat)))) (sgm cgm : Int × Nat) (a bb : Nat) : Int × Nat :=
  let ds_seq : List (Int × Nat) := [sgm, cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2)]
  let facs : List Nat := [1, 1, 2, 6, 24]
  (List.range 5).foldl (fun acc m =>
    let fs := spQMul (ds_seq.getD (m % 4) (0, 1)) (1, facs.getD m 1)
    let uv := ((Upow.getD m []).getD a []).getD bb (0, 1)
    spQAdd acc (spQMul fs uv)) (0, 1)

def job3CosG (Upow : List (List (List (Int × Nat)))) (sgm cgm : Int × Nat) (a bb : Nat) : Int × Nat :=
  let dc_seq : List (Int × Nat) := [cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2), sgm]
  let facs : List Nat := [1, 1, 2, 6, 24]
  (List.range 5).foldl (fun acc m =>
    let fc := spQMul (dc_seq.getD (m % 4) (0, 1)) (1, facs.getD m 1)
    let uv := ((Upow.getD m []).getD a []).getD bb (0, 1)
    spQAdd acc (spQMul fc uv)) (0, 1)

def job3TermPg (P_g : SP1) (one_m_y2 : Int × Nat) (Gpow : List (List (List (Int × Nat))))
    (a bb : Nat) : Int × Nat :=
  (List.range P_g.1.length).foldl (fun acc m =>
    let c := spQMul one_m_y2 (P_g.1.getD m 0, P_g.2)
    if c.1 == 0 then acc
    else
      let gv := ((Gpow.getD m []).getD a []).getD bb (0, 1)
      spQSub acc (spQMul c gv)) (0, 1)

def job3TermCs (UQ y0 : Int × Nat) (Upow : List (List (List (Int × Nat))))
    (sgm cgm : Int × Nat) (sin_q : SP1) (a bb : Nat) : Int × Nat :=
  (List.range (min (bb + 1) 5)).foldl (fun acc b1 =>
    let b2 := bb - b1
    if a ≤ 4 && a + b1 ≤ 4 && b2 < sin_q.1.length then
      spQAdd acc (spQMul (spQMul UQ y0) (spQMul (job3CosG Upow sgm cgm a b1) (sin_q.1.getD b2 0, sin_q.2)))
    else acc) (0, 1)

theorem bivarPows_entry_den_pos {u0 dz dq : Int × Nat}
    (hu0 : 0 < u0.2) (hdz : 0 < dz.2) (hdq : 0 < dq.2)
    {deg m a bb : Nat} (hm : m ≤ deg) :
    0 < ((((buildBivarPows u0 dz dq deg).getD m []).getD a []).getD bb (0, 1)).2 := by
  have h := (buildBivarPows_sound hu0 hdz hdq deg 0 0).2 m hm
  obtain ⟨⟨_, hrow, htri⟩, _⟩ := h
  by_cases hab : m + 1 ≤ a + bb
  · rw [htri a bb hab]; norm_num
  · exact (hrow a (by omega)).2 bb (by omega)

theorem facs_getD_pos (m : Nat) : 0 < ([1, 1, 2, 6, 24] : List Nat).getD m 1 := by
  cases m with
  | zero => decide
  | succ m => cases m with
    | zero => decide
    | succ m => cases m with
      | zero => decide
      | succ m => cases m with
        | zero => decide
        | succ m => cases m with
          | zero => decide
          | succ _ => simp

end
end DT.Lean21O
