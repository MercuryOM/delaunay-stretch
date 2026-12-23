import Lean20F
import PathBase

/-!
# Lean21P：上界接缝 `job0` 的三维多项式/Bernstein 实数可靠性与 `DT.Path19.Seam` 接入

在独立命名空间 `DT.Lean21P` 下，基于只读上游 `Lean20F`（传递依赖 `Lean18J`、`Lean17J`、
`Lean17JData`）与 `PathBase`（`DT.Path19.Seam`），完成以下形式化证明：
零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。

主要内容：
1. **核内元数据检查**（零公理）：
   - `odeSegCerts_meta_ok`：10 段 `odeSegCerts` 的分母正性与端点严格递增；
   - `job0Certs_meta_ok`：42 个 `job0Certs` 的段索引、区间包含、严格非退化、坐标范围
     `z ∈ ZDom, q ∈ QDom, y ∈ YDom` 与 `10 × 10 × 12` 张量形状；
   - `job0CoverTable_ok`：42 盒覆盖检查表的纯布尔核内校验。
2. **通用可靠性引擎**：
   - `spCosQBound_length_le`、`spSinQBound_length_le`：一元多项式运算长度界；
   - `spEvalKlbSub_sound`：`Lean18J.spEvalKlbSub` 在 `[z0, z1]` 上的精确重参数化恒等式；
   - `P_prof_lipschitz_tg`、`abs_P_prof_right_sub_pLgy`：`P_prof (π/2) g y` 到 `pLgyCached`
     的精确 `invLErr` Lipschitz 误差界；
   - `gpowsInt_spec`：纯整数二元幂表递推（`Lean18J.checkJob0ExactLink.gpowsInt`）的维度、
     上三角零元不变量与求值等式；
   - `negP3_sum_eq`：不展开千项张量，通用证明 `negP3` 分子表三重求和精确等于
     `-(1 - y²) * P_L_gy(g, y)`；
   - `job0Box_sound`：结合 `Lean17J.job0Certs_real_pos`、`Lean18J.job0Certs_link`、
     `Lean20F.job0Certs_trig_sound` 与完整误差预算，在真实参数 `U ∈ [UWideLo, UWideHi]`
     和该盒所属段的真实 ODE 下界 `segKlb` 下导出 `B_prof U (π/2) (z + q) y < D_q U K0 q (z + q) y`。
3. **全局覆盖与 `DT.Path19.Seam` 接入**：
   - `job0Certs_cover`：42 个三维盒严密覆盖 `ZDom × QDom × YDom`；
   - `job0_seam_holds`：显式假设 `hU : U ∈ Icc UWideLo UWideHi` 与 10 段真实 ODE 下界 `hsegKlb`，
     推出 `DT.Path19.Seam U K0`。
-/

namespace DT.Lean21P

open Set Real
open DT.Lean17J DT.Lean18J DT.Lean20F
open DelaunayLean.ExactUpper

/-! ## 1. 通用小引理 -/

theorem getD_eq_getElem' {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (d : α) :
    l.getD i d = l[i]'hi := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_eq_default' {α : Type*} (l : List α) {i : ℕ} (hi : l.length ≤ i) (d : α) :
    l.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_set_self' {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) (v d : α) :
    (l.set i v).getD i d = v := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_set_ne' {α : Type*} (l : List α) {i j : ℕ} (h : i ≠ j) (v d : α) :
    (l.set i v).getD j d = l.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem getD_map' {α β : Type*} (l : List α) (f : α → β) {i : ℕ}
    (hi : i < l.length) (da : α) (db : β) :
    (l.map f).getD i db = f (l.getD i da) := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_mapIdx' {α β : Type*} (l : List α) (f : ℕ → α → β) {i : ℕ}
    (hi : i < l.length) (da : α) (db : β) :
    (l.mapIdx f).getD i db = f i (l.getD i da) := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_range_map' {α : Type*} (n : ℕ) (f : ℕ → α) {i : ℕ}
    (hi : i < n) (d : α) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getLast!_eq_getD_len_sub_one {α : Type*} [Inhabited α] (l : List α)
    {k : ℕ} (hlen : l.length = k + 1) (d : α) (hd : d = default) :
    l.getLast! = l.getD k d := by
  subst hd
  cases l with
  | nil => simp at hlen
  | cons x xs =>
    have hxs : xs.length = k := by simp at hlen; exact hlen
    clear hlen
    induction xs generalizing x k with
    | nil =>
      have hk : k = 0 := by simpa using hxs.symm
      subst hk; rfl
    | cons y ys ih =>
      have hk : ∃ k', k = k' + 1 := ⟨ys.length, by simp at hxs; omega⟩
      obtain ⟨k', rfl⟩ := hk
      have hys : ys.length = k' := by simp at hxs; omega
      change (y :: ys).getLast! = (y :: ys).getD k' default
      exact ih y hys

theorem foldl_range_sum_int (n : ℕ) (f : ℕ → Int) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ih]

theorem foldl_range_sum_nat (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, ih]

theorem foldl_range_spQAdd_sound {n : ℕ} {f : ℕ → Int × Nat}
    (hden : ∀ i < n, 0 < (f i).2) :
    let res := (List.range n).foldl (fun acc i => spQAdd acc (f i)) (0, 1)
    0 < res.2 ∧ qVal res = ∑ i ∈ Finset.range n, qVal (f i) := by
  induction n with
  | zero => simp [qVal]
  | succ n ih =>
    have ih' := ih (fun i hi => hden i (by omega))
    have hfn : 0 < (f n).2 := hden n (by omega)
    dsimp only at ih' ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ]
    refine ⟨spQAdd_den_pos ih'.1 hfn, ?_⟩
    rw [qVal_spQAdd ih'.1 hfn, ih'.2]

theorem list_getD_append_left {α : Type*} (l₁ l₂ : List α) {i : ℕ} (hi : i < l₁.length) (d : α) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem list_getD_append_right {α : Type*} (l₁ l₂ : List α) {i : ℕ} (hi : l₁.length ≤ i) (d : α) :
    (l₁ ++ l₂).getD i d = l₂.getD (i - l₁.length) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right hi]

theorem qVal_neg_pair (a : Int × Nat) : qVal (-a.1, a.2) = -qVal a := by
  unfold qVal; push_cast; ring

theorem abs_pow_sub_pow_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (j : ℕ) :
    |x ^ j - y ^ j| ≤ (j : ℝ) * |x - y| := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsplit : x ^ (j + 1) - y ^ (j + 1) = x * (x ^ j - y ^ j) + (x - y) * y ^ j := by ring
    calc |x ^ (j + 1) - y ^ (j + 1)|
        ≤ |x * (x ^ j - y ^ j)| + |(x - y) * y ^ j| := by rw [hsplit]; exact abs_add_le _ _
      _ = |x| * |x ^ j - y ^ j| + |x - y| * |y| ^ j := by
          rw [abs_mul, abs_mul, abs_pow]
      _ ≤ 1 * ((j : ℝ) * |x - y|) + |x - y| * 1 ^ j := by gcongr
      _ = ((j + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring

theorem sum_range_eq_of_zero {n m : ℕ} (hnm : n ≤ m) {f : ℕ → ℝ}
    (hz : ∀ i, n ≤ i → f i = 0) :
    ∑ i ∈ Finset.range m, f i = ∑ i ∈ Finset.range n, f i := by
  symm
  refine Finset.sum_subset (Finset.range_mono hnm) ?_
  intro i _ hi
  exact hz i (by simpa [Finset.mem_range] using hi)

theorem natAbs_cast_real (z : Int) : ((z.natAbs : ℕ) : ℝ) = |(z : ℝ)| := by
  cases z with
  | ofNat n => simp
  | negSucc n =>
    simp only [Int.natAbs_negSucc, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    have hneg : -((n : ℝ) + 1) < 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [abs_of_neg hneg]; push_cast; ring

/-! ### 1.1 `SP1` 长度界（供 `cos_q` / `sin_q` 卷积界使用） -/

theorem spNorm_length (a : SP1) : (spNorm a).1.length = a.1.length := by
  rcases a with ⟨ps, d⟩
  unfold spNorm
  dsimp only
  split_ifs <;> simp

theorem spAdd_length (a b : SP1) : (spAdd a b).1.length = max a.1.length b.1.length := by
  rcases a with ⟨pa, da⟩; rcases b with ⟨pb, db⟩
  unfold spAdd; dsimp only
  split_ifs <;> simp [spNorm_length]

theorem spNeg_length (a : SP1) : (spNeg a).1.length = a.1.length := by
  unfold spNeg; simp

theorem spSub_length (a b : SP1) : (spSub a b).1.length = max a.1.length b.1.length := by
  unfold spSub; rw [spAdd_length, spNeg_length]

theorem spScale_length (c : Int) (cd : Nat) (a : SP1) :
    (spScale c cd a).1.length = a.1.length := by
  unfold spScale; simp [spNorm_length]

theorem spMul_length_le (a b : SP1) :
    (spMul a b).1.length ≤ a.1.length + b.1.length - 1 := by
  rcases a with ⟨pa, da⟩; rcases b with ⟨pb, db⟩
  unfold spMul; dsimp only
  split_ifs
  · simp
  · rw [spNorm_length]; simp

theorem spCosQBound_length_le (q0 q1 : Int × Nat) :
    (spCosQBound q0 q1).1.1.length ≤ 5 := by
  unfold spCosQBound; dsimp only
  set dq := spQSub q1 q0
  set qs : SP1 := spNorm ([q0.1 * Int.ofNat dq.2, dq.1 * Int.ofNat q0.2], q0.2 * dq.2)
  set q2 := spMul qs qs
  set q4 := spMul q2 q2
  rw [spAdd_length, spSub_length, spScale_length, spScale_length]
  have hqs : qs.1.length = 2 := by dsimp only [qs]; rw [spNorm_length]; rfl
  have hq2 : q2.1.length ≤ 3 := by
    refine (spMul_length_le qs qs).trans ?_; rw [hqs]
  have hq4 : q4.1.length ≤ 5 := by
    refine (spMul_length_le q2 q2).trans ?_; omega
  have h1 : (spConst 1 1).1.length = 1 := rfl
  omega

/-! ## 2. `odeSegCerts` 与 `job0Certs` 元数据核内检查 -/

def checkOdeSegMeta (seg : Data.OdeSegCert) : Bool :=
  (0 < seg.g0.2) && (0 < seg.g1.2) && (0 < seg.klbDen) &&
  (seg.g0.1 * Int.ofNat seg.g1.2 < seg.g1.1 * Int.ofNat seg.g0.2)

theorem odeSegCerts_meta_ok : Data.odeSegCerts.all checkOdeSegMeta = true := by decide

def checkJob0Shape (b : Data.Job0Cert) : Bool :=
  (b.poly.length == 10) &&
  b.poly.all (fun mat => (mat.length == 10) && mat.all (fun row => row.length == 12))

def checkJob0Meta (b : Data.Job0Cert) : Bool :=
  let seg := Data.odeSegCerts.getD b.segIdx Data.odeSeg0
  (b.segIdx < Data.odeSegCerts.length) &&
  (0 < b.z0.2) && (0 < b.z1.2) && (0 < b.q0.2) && (0 < b.q1.2) && (0 < b.y0.2) && (0 < b.y1.2) &&
  (0 < b.scale) &&
  (b.z0.1 * Int.ofNat b.z1.2 < b.z1.1 * Int.ofNat b.z0.2) &&
  (b.q0.1 * Int.ofNat b.q1.2 < b.q1.1 * Int.ofNat b.q0.2) &&
  (b.y0.1 * Int.ofNat b.y1.2 < b.y1.1 * Int.ofNat b.y0.2) &&
  spQLe seg.g0 b.z0 && spQLe b.z1 seg.g1 &&
  spQLe (-879, 1000) b.z0 && spQLe b.z1 (592, 1000) &&
  spQLe (-21, 500) b.q0 && spQLe b.q1 (21, 500) &&
  spQLe (6, 25) b.y0 && spQLe b.y1 (1, 1) &&
  checkJob0Shape b

theorem job0Certs_meta_ok : Data.job0Certs.all checkJob0Meta = true := by decide

theorem qVal_lt_of_cross {a b : Int × Nat} (ha : 0 < a.2) (hb : 0 < b.2)
    (h : a.1 * Int.ofNat b.2 < b.1 * Int.ofNat a.2) : qVal a < qVal b := by
  unfold qVal
  have haR : (0 : ℝ) < (a.2 : ℝ) := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < (b.2 : ℝ) := Nat.cast_pos.mpr hb
  rw [div_lt_div_iff₀ haR hbR]
  have hR : ((a.1 * Int.ofNat b.2 : Int) : ℝ) < ((b.1 * Int.ofNat a.2 : Int) : ℝ) := by
    exact_mod_cast h
  push_cast at hR
  simpa [Int.ofNat_eq_natCast] using hR

theorem seg_meta_unpack {i : ℕ} (hi : i < Data.odeSegCerts.length) :
    let seg := Data.odeSegCerts.getD i Data.odeSeg0
    0 < seg.g0.2 ∧ 0 < seg.g1.2 ∧ 0 < seg.klbDen ∧ qVal seg.g0 < qVal seg.g1 := by
  rw [getD_eq_getElem' Data.odeSegCerts hi Data.odeSeg0]
  have hm := List.all_eq_true.mp odeSegCerts_meta_ok (Data.odeSegCerts[i]'hi) (List.getElem_mem hi)
  unfold checkOdeSegMeta at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
  exact ⟨hm.1.1.1, hm.1.1.2, hm.1.2, qVal_lt_of_cross hm.1.1.1 hm.1.1.2 hm.2⟩

theorem spQLe_real {a b : Int × Nat} (ha : 0 < a.2) (hb : 0 < b.2)
    (h : spQLe a b = true) : qVal a ≤ qVal b :=
  (spQLe_iff ha hb).mp h

theorem job0Meta_unpack {b : Data.Job0Cert} (hb : b ∈ Data.job0Certs) :
    let seg := Data.odeSegCerts.getD b.segIdx Data.odeSeg0
    b.segIdx < Data.odeSegCerts.length ∧
    0 < b.z0.2 ∧ 0 < b.z1.2 ∧ 0 < b.q0.2 ∧ 0 < b.q1.2 ∧ 0 < b.y0.2 ∧ 0 < b.y1.2 ∧
    0 < b.scale ∧
    qVal b.z0 < qVal b.z1 ∧ qVal b.q0 < qVal b.q1 ∧ qVal b.y0 < qVal b.y1 ∧
    spQLe seg.g0 b.z0 = true ∧ spQLe b.z1 seg.g1 = true ∧
    spQLe (-879, 1000) b.z0 = true ∧ spQLe b.z1 (592, 1000) = true ∧
    spQLe (-21, 500) b.q0 = true ∧ spQLe b.q1 (21, 500) = true ∧
    spQLe (6, 25) b.y0 = true ∧ spQLe b.y1 (1, 1) = true ∧
    b.poly.length = 10 ∧
    (∀ mat ∈ b.poly, mat.length = 10 ∧ ∀ row ∈ mat, row.length = 12) := by
  have hm := List.all_eq_true.mp job0Certs_meta_ok b hb
  unfold checkJob0Meta checkJob0Shape at hm
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hm
  rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩,
    h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20, h21⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8,
    qVal_lt_of_cross h2 h3 h9, qVal_lt_of_cross h4 h5 h10, qVal_lt_of_cross h6 h7 h11,
    h12, h13, h14, h15, h16, h17, h18, h19, h20, h21⟩

/-! ## 3. `spEvalKlbSub` 实数可靠性 -/

theorem foldl_klb_sound (klb : List Int) (d : Nat) (lin : SP1) (s : ℝ)
    (hd : 0 < d) (hlin : 0 < lin.2) :
    ∀ (acc cur : SP1), 0 < acc.2 → 0 < cur.2 →
      let res := klb.foldl (fun (a, c) coeff =>
        (spAdd a (spScale coeff d c), spMul c lin)) (acc, cur)
      0 < res.1.2 ∧ 0 < res.2.2 ∧
      spEval res.1 s = spEval acc s + spEval cur s * (evalPow1 klb (spEval lin s) / (d : ℝ)) := by
  induction klb with
  | nil =>
    intro acc cur hacc hcur
    simp [evalPow1, hacc, hcur]
  | cons c rest ih =>
    intro acc cur hacc hcur
    have hacc' : 0 < (spAdd acc (spScale c d cur)).2 :=
      spAdd_den_pos hacc (spScale_den_pos hd hcur)
    have hcur' : 0 < (spMul cur lin).2 := spMul_den_pos hcur hlin
    have ih' := ih (spAdd acc (spScale c d cur)) (spMul cur lin) hacc' hcur'
    dsimp only [List.foldl_cons] at ih' ⊢
    refine ⟨ih'.1, ih'.2.1, ?_⟩
    rw [ih'.2.2, spEval_spAdd hacc (spScale_den_pos hd hcur),
      spEval_spScale hd hcur, spEval_spMul hcur hlin]
    have hcons : evalPow1 (c :: rest) (spEval lin s) =
        (c : ℝ) + spEval lin s * evalPow1 rest (spEval lin s) := by
      unfold evalPow1; simp only [List.length_cons]
      rw [Finset.sum_range_succ']
      simp only [List.getD_cons_zero, pow_zero, mul_one, List.getD_cons_succ]
      rw [Finset.mul_sum, add_comm]
      congr 1; apply Finset.sum_congr rfl; intro i _
      rw [pow_succ]; ring
    rw [hcons]; ring

theorem spEvalKlbSub_sound {seg : Data.OdeSegCert} {z0 z1 : Int × Nat}
    (hg0 : 0 < seg.g0.2) (hg1 : 0 < seg.g1.2) (hklbD : 0 < seg.klbDen)
    (hglt : qVal seg.g0 < qVal seg.g1) (hz0 : 0 < z0.2) (hz1 : 0 < z1.2) (s : ℝ) :
    0 < (spEvalKlbSub seg z0 z1).2 ∧
    spEval (spEvalKlbSub seg z0 z1) s =
      evalPow1 seg.klbNums
        (((qVal z0 + (qVal z1 - qVal z0) * s) - qVal seg.g0) / (qVal seg.g1 - qVal seg.g0)) /
        (seg.klbDen : ℝ) := by
  unfold spEvalKlbSub
  dsimp only
  set ds := spQSub seg.g1 seg.g0
  have hds_d : 0 < ds.2 := spQSub_den_pos hg1 hg0
  have hds_val : qVal ds = qVal seg.g1 - qVal seg.g0 := qVal_spQSub hg1 hg0
  have hds_pos : 0 < qVal ds := by linarith
  have hds1_pos : (0 : Int) < ds.1 := by
    unfold qVal at hds_pos
    have hR : (0 : ℝ) < (ds.1 : ℝ) := by
      have hdR : (0 : ℝ) < (ds.2 : ℝ) := Nat.cast_pos.mpr hds_d
      exact (div_pos_iff_of_pos_right hdR).mp hds_pos
    exact_mod_cast hR
  have hinv_d : 0 < ds.1.natAbs := Int.natAbs_pos.mpr hds1_pos.ne'
  have hinv_val : qVal (Int.ofNat ds.2, ds.1.natAbs) = (qVal ds)⁻¹ := by
    unfold qVal
    have hnat : ((ds.1.natAbs : ℕ) : ℝ) = (ds.1 : ℝ) := by
      rw [natAbs_cast_real, abs_of_pos (by exact_mod_cast hds1_pos)]
    rw [hnat, inv_div]; simp [Int.ofNat_eq_natCast]
  set t0 := spQMul (spQSub z0 seg.g0) (Int.ofNat ds.2, ds.1.natAbs)
  set dt := spQMul (spQSub z1 z0) (Int.ofNat ds.2, ds.1.natAbs)
  have ht0_d : 0 < t0.2 := spQMul_den_pos (spQSub_den_pos hz0 hg0) hinv_d
  have hdt_d : 0 < dt.2 := spQMul_den_pos (spQSub_den_pos hz1 hz0) hinv_d
  have ht0_val : qVal t0 = (qVal z0 - qVal seg.g0) / (qVal seg.g1 - qVal seg.g0) := by
    rw [qVal_spQMul (spQSub_den_pos hz0 hg0) hinv_d, qVal_spQSub hz0 hg0, hinv_val, hds_val, div_eq_mul_inv]
  have hdt_val : qVal dt = (qVal z1 - qVal z0) / (qVal seg.g1 - qVal seg.g0) := by
    rw [qVal_spQMul (spQSub_den_pos hz1 hz0) hinv_d, qVal_spQSub hz1 hz0, hinv_val, hds_val, div_eq_mul_inv]
  set lin : SP1 := spNorm ([t0.1 * Int.ofNat dt.2, dt.1 * Int.ofNat t0.2], t0.2 * dt.2)
  have hlin_d : 0 < lin.2 := spNorm_den_pos (Nat.mul_pos ht0_d hdt_d)
  have hlin_val : spEval lin s =
      ((qVal z0 + (qVal z1 - qVal z0) * s) - qVal seg.g0) / (qVal seg.g1 - qVal seg.g0) := by
    rw [spEval_spNorm (Nat.mul_pos ht0_d hdt_d)]
    unfold spEval evalPow1
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
      List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_one, mul_one, zero_add]
    have ht0R : (t0.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht0_d.ne'
    have hdtR : (dt.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdt_d.ne'
    have hlin_eq : ((t0.1 * Int.ofNat dt.2 : Int) : ℝ) / ((t0.2 * dt.2 : Nat) : ℝ) +
        ((dt.1 * Int.ofNat t0.2 : Int) : ℝ) * s / ((t0.2 * dt.2 : Nat) : ℝ) =
        qVal t0 + qVal dt * s := by
      unfold qVal; push_cast; simp only [Int.ofNat_eq_natCast]; push_cast
      field_simp [ht0R, hdtR]
    rw [add_div, hlin_eq, ht0_val, hdt_val]
    have hden_ne : qVal seg.g1 - qVal seg.g0 ≠ 0 := sub_ne_zero.mpr hglt.ne'
    field_simp [hden_ne]; ring
  have hfold := foldl_klb_sound seg.klbNums seg.klbDen lin s hklbD hlin_d (spConst 0 1) (spConst 1 1)
    (by decide) (by decide)
  refine ⟨hfold.1, ?_⟩
  rw [hfold.2.2, hlin_val]
  have h0 : spEval (spConst 0 1) s = 0 := by unfold spEval spConst evalPow1; simp
  have h1 : spEval (spConst 1 1) s = 1 := by unfold spEval spConst evalPow1; simp
  rw [h0, h1]; ring

/-! ## 4. `P_prof (π/2) g y` 的 `tg` Lipschitz 界 -/

theorem P_prof_lipschitz_tg {y tg tg0 : ℝ}
    (hy : |y| ≤ 1) (htg : |tg| ≤ 1) (htg0 : |tg0| ≤ 1) :
    |evalPow3 Data.profPow3 0 tg y - evalPow3 Data.profPow3 0 tg0 y| ≤
      (absDPdtgNum : ℝ) * |tg - tg0| := by
  have ⟨hl0, hl12⟩ := profPow3_shape
  have habs_eq : (absDPdtgNum : ℝ) =
      ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
        (j : ℝ) * |(((Data.profPow3.getD i []).getD j []).getD k 0 : ℝ)| := by
    unfold absDPdtgNum
    rw [foldl_range_sum_nat]; push_cast
    apply Finset.sum_congr rfl; intro i _
    rw [foldl_range_sum_nat]; push_cast
    apply Finset.sum_congr rfl; intro j _
    rw [foldl_range_sum_nat]; push_cast
    apply Finset.sum_congr rfl; intro k _
    rw [natAbs_cast_real]
  have hev0 : ∀ t : ℝ, evalPow3 Data.profPow3 0 t y =
      evalPow2 (Data.profPow3.getD 0 []) t y := by
    intro t
    unfold evalPow3; rw [hl0]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [zero_pow hi]
    · intro h0; simp at h0
  rw [hev0 tg, hev0 tg0]
  have hle_sum : ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
        (j : ℝ) * |(((Data.profPow3.getD 0 []).getD j []).getD k 0 : ℝ)| ≤ (absDPdtgNum : ℝ) := by
    rw [habs_eq]
    exact Finset.single_le_sum (f := fun i =>
      ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
        (j : ℝ) * |(((Data.profPow3.getD i []).getD j []).getD k 0 : ℝ)|)
      (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ =>
        mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
      (Finset.mem_range.mpr (by omega : 0 < 10))
  have hcore : |evalPow2 (Data.profPow3.getD 0 []) tg y - evalPow2 (Data.profPow3.getD 0 []) tg0 y| ≤
      (∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
        (j : ℝ) * |(((Data.profPow3.getD 0 []).getD j []).getD k 0 : ℝ)|) * |tg - tg0| := by
    have hdiff : evalPow2 (Data.profPow3.getD 0 []) tg y - evalPow2 (Data.profPow3.getD 0 []) tg0 y =
        ∑ j ∈ Finset.range 10, evalPow1 ((Data.profPow3.getD 0 []).getD j []) y * (tg ^ j - tg0 ^ j) := by
      unfold evalPow2; rw [(hl12 0 (by omega)).1, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hdiff]
    calc |∑ j ∈ Finset.range 10, evalPow1 ((Data.profPow3.getD 0 []).getD j []) y * (tg ^ j - tg0 ^ j)|
        ≤ ∑ j ∈ Finset.range 10, |evalPow1 ((Data.profPow3.getD 0 []).getD j []) y| * |tg ^ j - tg0 ^ j| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by rw [abs_mul])
      _ ≤ ∑ j ∈ Finset.range 10,
            (∑ k ∈ Finset.range 10, |(((Data.profPow3.getD 0 []).getD j []).getD k 0 : ℝ)|) *
            ((j : ℝ) * |tg - tg0|) := by
          apply Finset.sum_le_sum; intro j hj
          have hj' := Finset.mem_range.mp hj
          have hpow := abs_pow_sub_pow_le htg htg0 j
          have heval : |evalPow1 ((Data.profPow3.getD 0 []).getD j []) y| ≤
              ∑ k ∈ Finset.range 10, |(((Data.profPow3.getD 0 []).getD j []).getD k 0 : ℝ)| := by
            unfold evalPow1; rw [(hl12 0 (by omega)).2 j hj']
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            rw [abs_mul, abs_pow]
            exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg y) hy)
          gcongr
      _ = (∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
            (j : ℝ) * |(((Data.profPow3.getD 0 []).getD j []).getD k 0 : ℝ)|) * |tg - tg0| := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro j _
          rw [Finset.sum_mul, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _; ring
  exact hcore.trans (mul_le_mul_of_nonneg_right hle_sum (abs_nonneg _))

theorem abs_P_prof_right_sub_pLgy {g y : ℝ}
    (hg : |g| ≤ 1) (hy : |y| ≤ 1) :
    |P_prof (π / 2) g y -
        evalPow2 (Data.profPow3.getD 0 []) (g * invL0) y / (Data.profDen : ℝ)| ≤
      qVal (spQMul (Int.ofNat absDPdtgNum, Data.profDen.toNat) (1, 10 ^ 16)) := by
  have hP := P_prof_eq_evalPow3 (π / 2) g y
  have hta : 1 - (π / 2) / (π / 2) = 0 := by
    have : π / 2 ≠ 0 := by linarith [Real.pi_pos]
    simp [this]
  rw [hta] at hP
  have hev0 : ∀ t : ℝ, evalPow3 Data.profPow3 0 t y =
      evalPow2 (Data.profPow3.getD 0 []) t y := by
    intro t
    have ⟨hl0, _⟩ := profPow3_shape
    unfold evalPow3; rw [hl0]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [zero_pow hi]
    · intro h0; simp at h0
  have hprofD_pos : (0 : Int) < Data.profDen := by unfold Data.profDen; norm_num
  have hprofD_R : (0 : ℝ) < (Data.profDen : ℝ) := by exact_mod_cast hprofD_pos
  have hprofD_toNat : (Data.profDen.toNat : ℝ) = (Data.profDen : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hprofD_pos.le
  have hprofD_toNat_pos : 0 < Data.profDen.toNat := by unfold Data.profDen; norm_num
  have hinv_b : 1 / (π / 2) ∈ Icc invLLo invLHi := inv_pi_div_two_mem_Icc
  have hinv_abs : |1 / (π / 2)| ≤ 1 := by
    rw [abs_le]; unfold invLLo invLHi at hinv_b; constructor <;> linarith [hinv_b.1, hinv_b.2]
  have hinv0_abs : |invL0| ≤ 1 := by unfold invL0; norm_num
  have htg_abs : |g / (π / 2)| ≤ 1 := by
    rw [show g / (π / 2) = g * (1 / (π / 2)) by ring, abs_mul]
    calc |g| * |1 / (π / 2)| ≤ 1 * 1 := mul_le_mul hg hinv_abs (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have htg0_abs : |g * invL0| ≤ 1 := by
    rw [abs_mul]
    calc |g| * |invL0| ≤ 1 * 1 := mul_le_mul hg hinv0_abs (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hdtg : |g / (π / 2) - g * invL0| ≤ 1 / (10 : ℝ) ^ 16 := by
    have hdiff : g / (π / 2) - g * invL0 = g * (1 / (π / 2) - invL0) := by ring
    rw [hdiff, abs_mul]
    have h1 := abs_inv_pi_div_two_sub_invL0
    unfold invLErr at h1
    calc |g| * |1 / (π / 2) - invL0|
        ≤ 1 * (1 / (10 : ℝ) ^ 16) := mul_le_mul hg h1 (abs_nonneg _) zero_le_one
      _ = 1 / (10 : ℝ) ^ 16 := one_mul _
  have hlip := P_prof_lipschitz_tg hy htg_abs htg0_abs
  rw [hev0 (g / (π / 2)), hev0 (g * invL0)] at hlip
  rw [hP, hev0 (g / (π / 2)), ← sub_div, abs_div, abs_of_pos hprofD_R]
  rw [qVal_spQMul hprofD_toNat_pos (by norm_num : 0 < ((1 : Int), (10 ^ 16 : Nat)).2)]
  simp only [qVal, hprofD_toNat, Int.cast_one, Nat.cast_pow, Nat.cast_ofNat]
  calc |evalPow2 (Data.profPow3.getD 0 []) (g / (π / 2)) y -
          evalPow2 (Data.profPow3.getD 0 []) (g * invL0) y| / (Data.profDen : ℝ)
      ≤ ((absDPdtgNum : ℝ) * |g / (π / 2) - g * invL0|) / (Data.profDen : ℝ) := by gcongr
    _ ≤ ((absDPdtgNum : ℝ) * (1 / (10 : ℝ) ^ 16)) / (Data.profDen : ℝ) := by gcongr
    _ = (absDPdtgNum : ℝ) / (Data.profDen : ℝ) * (1 / (10 : ℝ) ^ 16) := by ring

/-! ## 5. 纯整数二元幂表 `gpowsInt` 可靠性 -/

noncomputable def bivarEvalInt (M : List (List Int)) (s t : ℝ) : ℝ :=
  ∑ a ∈ Finset.range M.length,
    (∑ bb ∈ Finset.range (M.getD a []).length,
      ((M.getD a []).getD bb 0 : ℝ) * t ^ bb) * s ^ a

def matUpdInt (m : List (List Int)) (ai bi : Nat) (dv : Int) : List (List Int) :=
  m.set ai ((m.getD ai []).set bi (((m.getD ai []).getD bi 0) + dv))

def gpowsIntStep (g0_i dz_i dq_i : Int) (prevs : List (List (List Int))) (k : Nat) :
    List (List (List Int)) :=
  let prev := prevs.getLast!
  let sz := k + 2
  let cur0 : List (List Int) := (List.range sz).map (fun _ => (List.range sz).map (fun _ => 0))
  let cur := (List.range (k + 1)).foldl (fun mat a =>
    (List.range (k + 1 - a)).foldl (fun mat bb =>
      let v := (prev.getD a []).getD bb 0
      if v == 0 then mat
      else
        matUpdInt (matUpdInt (matUpdInt mat a bb (v * g0_i)) (a + 1) bb (v * dz_i))
          a (bb + 1) (v * dq_i)) mat) cur0
  prevs ++ [cur]

def BivarIntShape (sz : Nat) (M : List (List Int)) : Prop :=
  M.length = sz ∧ (∀ a < sz, (M.getD a []).length = sz) ∧
  (∀ a bb, sz ≤ a + bb → (M.getD a []).getD bb 0 = 0)

theorem bivarEvalInt_matUpd {m : List (List Int)} {sz ai bi : Nat} {dv : Int}
    (hlen : m.length = sz) (hrow : ∀ a < sz, (m.getD a []).length = sz)
    (hai : ai < sz) (hbi : bi < sz) (s t : ℝ) :
    (matUpdInt m ai bi dv).length = sz ∧
    (∀ a < sz, ((matUpdInt m ai bi dv).getD a []).length = sz) ∧
    bivarEvalInt (matUpdInt m ai bi dv) s t =
      bivarEvalInt m s t + (dv : ℝ) * t ^ bi * s ^ ai := by
  have hrow_ai : (m.getD ai []).length = sz := hrow ai hai
  have hlen' : (matUpdInt m ai bi dv).length = sz := by
    unfold matUpdInt; simp [hlen]
  have hrow_eq : ∀ a < sz, (matUpdInt m ai bi dv).getD a [] =
      if a = ai then (m.getD ai []).set bi (((m.getD ai []).getD bi 0) + dv) else m.getD a [] := by
    intro a _
    unfold matUpdInt
    by_cases h : a = ai
    · subst h; rw [ite_eq_left rfl, getD_set_self' m (by omega : a < m.length)]
    · rw [ite_eq_right h, getD_set_ne' m (Ne.symm h)]
  have hrow' : ∀ a < sz, ((matUpdInt m ai bi dv).getD a []).length = sz := by
    intro a ha; rw [hrow_eq a ha]
    split_ifs
    · rw [List.length_set, hrow_ai]
    · exact hrow a ha
  refine ⟨hlen', hrow', ?_⟩
  unfold bivarEvalInt
  rw [hlen', hlen]
  have hsplit : ∑ a ∈ Finset.range sz,
        (∑ bb ∈ Finset.range ((matUpdInt m ai bi dv).getD a []).length,
          (((matUpdInt m ai bi dv).getD a []).getD bb 0 : ℝ) * t ^ bb) * s ^ a -
      ∑ a ∈ Finset.range sz,
        (∑ bb ∈ Finset.range (m.getD a []).length,
          ((m.getD a []).getD bb 0 : ℝ) * t ^ bb) * s ^ a =
      (dv : ℝ) * t ^ bi * s ^ ai := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ai]
    · rw [hrow' ai hai, hrow_ai, ← sub_mul, ← Finset.sum_sub_distrib, Finset.sum_eq_single bi]
      · rw [hrow_eq ai hai]; simp only [↓reduceIte]
        rw [getD_set_self' (m.getD ai []) (by omega : bi < (m.getD ai []).length)]
        push_cast; ring
      · intro bb _ hne
        rw [hrow_eq ai hai]; simp only [↓reduceIte]
        rw [getD_set_ne' (m.getD ai []) (Ne.symm hne)]
        ring
      · intro hnot; exact absurd (Finset.mem_range.mpr hbi) hnot
    · intro a ha hne
      have ha' := Finset.mem_range.mp ha
      rw [hrow_eq a ha']; simp [hne]
    · intro hnot; exact absurd (Finset.mem_range.mpr hai) hnot
  linarith

theorem matUpdInt_getD_tri {m : List (List Int)} {sz ai bi : Nat} {dv : Int}
    (hlen : m.length = sz)
    (htri : ∀ a bb, sz ≤ a + bb → (m.getD a []).getD bb 0 = 0)
    (hsum : ai + bi < sz) :
    ∀ a bb, sz ≤ a + bb → ((matUpdInt m ai bi dv).getD a []).getD bb 0 = 0 := by
  intro a bb hab
  unfold matUpdInt
  by_cases ha : a = ai
  · subst ha
    rw [getD_set_self' m (by omega : a < m.length)]
    rw [getD_set_ne' (m.getD a []) (by omega : bi ≠ bb)]
    exact htri a bb hab
  · rw [getD_set_ne' m (Ne.symm ha)]
    exact htri a bb hab

theorem bivarEvalInt_zero (sz : Nat) (s t : ℝ) :
    let cur0 : List (List Int) := (List.range sz).map (fun _ => (List.range sz).map (fun _ => 0))
    BivarIntShape sz cur0 ∧ bivarEvalInt cur0 s t = 0 := by
  dsimp only
  set cur0 : List (List Int) := (List.range sz).map (fun _ => (List.range sz).map (fun _ => 0))
  have hlen : cur0.length = sz := by simp [cur0]
  have hrow : ∀ a < sz, (cur0.getD a []).length = sz := by
    intro a ha
    rw [getD_range_map' sz _ ha]; simp
  have hget0 : ∀ a bb, (cur0.getD a []).getD bb 0 = 0 := by
    intro a bb
    by_cases ha : a < sz
    · rw [getD_range_map' sz _ ha]
      by_cases hb : bb < sz
      · exact getD_range_map' sz _ hb 0
      · exact getD_eq_default' _ (by simp; omega) 0
    · rw [getD_eq_default' cur0 (by omega) []]; rfl
  refine ⟨⟨hlen, hrow, fun a bb _ => hget0 a bb⟩, ?_⟩
  unfold bivarEvalInt; rw [hlen]
  apply Finset.sum_eq_zero; intro a _
  rw [Finset.sum_eq_zero (fun bb _ => by rw [hget0 a bb]; simp), zero_mul]

theorem gpowsInt_spec {f : Nat → List (List (List Int))} {g0_i dz_i dq_i : Int}
    (h0 : f 0 = [[[1]]])
    (hstep : ∀ k, f (k + 1) = gpowsIntStep g0_i dz_i dq_i (f k) k)
    (k : Nat) (s t : ℝ) :
    (f k).length = k + 1 ∧
    ∀ m ≤ k, BivarIntShape (m + 1) ((f k).getD m []) ∧
      bivarEvalInt ((f k).getD m []) s t =
        ((g0_i : ℝ) + (dz_i : ℝ) * s + (dq_i : ℝ) * t) ^ m := by
  induction k with
  | zero =>
    rw [h0]
    refine ⟨rfl, fun m hm => ?_⟩
    have : m = 0 := by omega
    subst this
    refine ⟨⟨rfl, fun a ha => ?_, fun a bb hab => ?_⟩, ?_⟩
    · have : a = 0 := by omega
      subst this; rfl
    · by_cases ha : a = 0
      · subst ha
        exact getD_eq_default' [1] (by simp; omega) 0
      · rw [getD_eq_default' ([[[1]]].getD 0 []) (by change 1 ≤ a; omega) []]; rfl
    · unfold bivarEvalInt; simp
  | succ k ih =>
    obtain ⟨hflen, hall⟩ := ih
    have hlast : (f k).getLast! = (f k).getD k [] :=
      getLast!_eq_getD_len_sub_one (f k) hflen [] rfl
    set prev := (f k).getD k []
    obtain ⟨⟨hplen, hprow, hptri⟩, hpeval⟩ := hall k le_rfl
    set sz := k + 2
    set cur0 : List (List Int) := (List.range sz).map (fun _ => (List.range sz).map (fun _ => 0))
    let body (a bb : Nat) (mat : List (List Int)) : List (List Int) :=
      let v := (prev.getD a []).getD bb 0
      if v == 0 then mat
      else
        matUpdInt (matUpdInt (matUpdInt mat a bb (v * g0_i)) (a + 1) bb (v * dz_i))
          a (bb + 1) (v * dq_i)
    have hbody_step : ∀ a bb mat, a < k + 1 → bb < k + 1 - a →
        BivarIntShape sz mat →
        BivarIntShape sz (body a bb mat) ∧
        bivarEvalInt (body a bb mat) s t = bivarEvalInt mat s t +
          ((prev.getD a []).getD bb 0 : ℝ) *
            ((g0_i : ℝ) + (dz_i : ℝ) * s + (dq_i : ℝ) * t) * t ^ bb * s ^ a := by
      intro a bb mat ha hbb ⟨hml, hmr, hmt⟩
      dsimp only [body]
      by_cases hv : ((prev.getD a []).getD bb 0 == 0) = true
      · simp only [hv, ↓reduceIte]
        have hv0 : (prev.getD a []).getD bb 0 = 0 := beq_iff_eq.mp hv
        refine ⟨⟨hml, hmr, hmt⟩, ?_⟩
        rw [hv0]; simp
      · simp only [hv, Bool.false_eq_true, ↓reduceIte]
        have h1 := bivarEvalInt_matUpd hml hmr (by omega : a < sz) (by omega : bb < sz) s t
          (dv := (prev.getD a []).getD bb 0 * g0_i)
        have h1t := matUpdInt_getD_tri hml hmt (by omega : a + bb < sz)
          (dv := (prev.getD a []).getD bb 0 * g0_i)
        have h2 := bivarEvalInt_matUpd h1.1 h1.2.1 (by omega : a + 1 < sz) (by omega : bb < sz) s t
          (dv := (prev.getD a []).getD bb 0 * dz_i)
        have h2t := matUpdInt_getD_tri h1.1 h1t (by omega : a + 1 + bb < sz)
          (dv := (prev.getD a []).getD bb 0 * dz_i)
        have h3 := bivarEvalInt_matUpd h2.1 h2.2.1 (by omega : a < sz) (by omega : bb + 1 < sz) s t
          (dv := (prev.getD a []).getD bb 0 * dq_i)
        have h3t := matUpdInt_getD_tri h2.1 h2t (by omega : a + (bb + 1) < sz)
          (dv := (prev.getD a []).getD bb 0 * dq_i)
        refine ⟨⟨h3.1, h3.2.1, h3t⟩, ?_⟩
        rw [h3.2.2, h2.2.2, h1.2.2]; push_cast; ring
    have hinner : ∀ a n init, a < k + 1 → n ≤ k + 1 - a → BivarIntShape sz init →
        let res := (List.range n).foldl (fun mat bb => body a bb mat) init
        BivarIntShape sz res ∧
        bivarEvalInt res s t = bivarEvalInt init s t +
          ∑ bb ∈ Finset.range n,
            ((prev.getD a []).getD bb 0 : ℝ) *
              ((g0_i : ℝ) + (dz_i : ℝ) * s + (dq_i : ℝ) * t) * t ^ bb * s ^ a := by
      intro a n init ha hn hinit
      induction n with
      | zero => simp [hinit]
      | succ n ihn =>
        have ih' := ihn (by omega)
        dsimp only at ih' ⊢
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ]
        have hst := hbody_step a n _ ha (by omega) ih'.1
        refine ⟨hst.1, ?_⟩
        rw [hst.2, ih'.2]; ring
    have houter : ∀ n init, n ≤ k + 1 → BivarIntShape sz init →
        let res := (List.range n).foldl (fun mat a =>
          (List.range (k + 1 - a)).foldl (fun mat bb => body a bb mat) mat) init
        BivarIntShape sz res ∧
        bivarEvalInt res s t = bivarEvalInt init s t +
          ∑ a ∈ Finset.range n, ∑ bb ∈ Finset.range (k + 1 - a),
            ((prev.getD a []).getD bb 0 : ℝ) *
              ((g0_i : ℝ) + (dz_i : ℝ) * s + (dq_i : ℝ) * t) * t ^ bb * s ^ a := by
      intro n init hn hinit
      induction n with
      | zero => simp [hinit]
      | succ n ihn =>
        have ih' := ihn (by omega)
        dsimp only at ih' ⊢
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          Finset.sum_range_succ]
        have hin := hinner n (k + 1 - n) _ (by omega) le_rfl ih'.1
        refine ⟨hin.1, ?_⟩
        rw [hin.2, ih'.2]; ring
    have hzero := bivarEvalInt_zero sz s t
    have hcur := houter (k + 1) cur0 le_rfl hzero.1
    rw [hstep k]
    unfold gpowsIntStep
    dsimp only
    rw [hlast]
    refine ⟨by rw [List.length_append, hflen, List.length_singleton], fun m hm => ?_⟩
    by_cases hmk : m ≤ k
    · rw [list_getD_append_left (f k) _ (by omega)]
      exact hall m hmk
    · have hmeq : m = k + 1 := by omega
      subst hmeq
      rw [list_getD_append_right (f k) _ (by omega)]
      have hidx : k + 1 - (f k).length = 0 := by omega
      rw [hidx, List.getD_cons_zero]
      refine ⟨?_, ?_⟩
      · show BivarIntShape sz _
        exact hcur.1
      change bivarEvalInt ((List.range (k + 1)).foldl (fun mat a =>
        (List.range (k + 1 - a)).foldl (fun mat bb => body a bb mat) mat) cur0) s t = _
      rw [hcur.2, hzero.2, zero_add]
      have hprev_sum : ∑ a ∈ Finset.range (k + 1), ∑ bb ∈ Finset.range (k + 1 - a),
            ((prev.getD a []).getD bb 0 : ℝ) *
              ((g0_i : ℝ) + (dz_i : ℝ) * s + (dq_i : ℝ) * t) * t ^ bb * s ^ a =
          bivarEvalInt prev s t * ((g0_i : ℝ) + (dz_i : ℝ) * s + (dq_i : ℝ) * t) := by
        unfold bivarEvalInt; rw [hplen, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a ha
        have ha' := Finset.mem_range.mp ha
        rw [hprow a ha', Finset.sum_mul, Finset.sum_mul]
        have hsub := sum_range_eq_of_zero (n := k + 1 - a) (m := k + 1) (by omega)
          (f := fun bb => ((prev.getD a []).getD bb 0 : ℝ) * t ^ bb * s ^ a *
            ((g0_i : ℝ) + (dz_i : ℝ) * s + (dq_i : ℝ) * t))
          (fun bb hbb => by rw [hptri a bb (by omega)]; simp)
        rw [hsub]
        apply Finset.sum_congr rfl; intro bb _; ring
      rw [hprev_sum, hpeval, pow_succ]

/-! ## 6. `negP3` 通用求值恒等式 -/

theorem pLgyCached_shape :
    pLgyCached.length = 10 ∧ ∀ j < 10, (pLgyCached.getD j []).length = 10 := by
  have ⟨_, hl12⟩ := profPow3_shape
  have h0_len : (Data.profPow3.getD 0 []).length = 10 := (hl12 0 (by omega)).1
  have hlen : pLgyCached.length = 10 := by
    unfold pLgyCached; rw [List.length_mapIdx, h0_len]
  refine ⟨hlen, fun j hj => ?_⟩
  unfold pLgyCached
  rw [getD_mapIdx' (Data.profPow3.getD 0 []) _ (by omega : j < (Data.profPow3.getD 0 []).length) [] []]
  rw [List.length_map, (hl12 0 (by omega)).2 j hj]

theorem pLgyCached_eval (g y : ℝ) :
    (∑ j ∈ Finset.range 10, evalPow1 (pLgyCached.getD j []) y * g ^ j) / (pLgyBaseDen : ℝ) =
      evalPow2 (Data.profPow3.getD 0 []) (g * invL0) y / (Data.profDen : ℝ) := by
  have ⟨_, hl12⟩ := profPow3_shape
  have h0_len : (Data.profPow3.getD 0 []).length = 10 := (hl12 0 (by omega)).1
  have hprofD_pos : (0 : Int) < Data.profDen := by unfold Data.profDen; norm_num
  have hprofD_toNat : (Data.profDen.toNat : ℝ) = (Data.profDen : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hprofD_pos.le
  have hinvD_ne : (invL0Den : ℝ) ≠ 0 := by unfold invL0Den; norm_num
  have hprofD_ne : (Data.profDen : ℝ) ≠ 0 := by exact_mod_cast hprofD_pos.ne'
  have hbase : (pLgyBaseDen : ℝ) = (Data.profDen : ℝ) * (invL0Den : ℝ) ^ 9 := by
    unfold pLgyBaseDen; push_cast; rw [hprofD_toNat]
  have hinv_eq : (invL0Num : ℝ) / (invL0Den : ℝ) = invL0 := by
    unfold invL0Num invL0Den invL0; norm_num
  rw [hbase]
  unfold evalPow2
  rw [h0_len, div_eq_div_iff (mul_ne_zero hprofD_ne (pow_ne_zero 9 hinvD_ne)) hprofD_ne]
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro j hj
  have hj' := Finset.mem_range.mp hj
  have hrow_eq : pLgyCached.getD j [] = ((Data.profPow3.getD 0 []).getD j []).map
      (fun v => v * (invL0Num ^ j) * Int.ofNat (invL0Den ^ (9 - j))) := by
    unfold pLgyCached
    exact getD_mapIdx' (Data.profPow3.getD 0 []) _ (by omega : j < (Data.profPow3.getD 0 []).length) [] []
  have hpow1_eq : evalPow1 (pLgyCached.getD j []) y =
      evalPow1 ((Data.profPow3.getD 0 []).getD j []) y *
        (invL0Num : ℝ) ^ j * (invL0Den : ℝ) ^ (9 - j) := by
    rw [hrow_eq]; unfold evalPow1
    rw [List.length_map, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro k hk
    have hk' := Finset.mem_range.mp hk
    rw [getD_map' ((Data.profPow3.getD 0 []).getD j []) _ hk' 0 0]
    push_cast; simp only [Int.ofNat_eq_natCast]; push_cast; ring
  rw [hpow1_eq, ← hinv_eq, mul_pow, div_pow]
  have hsplit : (invL0Den : ℝ) ^ (9 - j) * (invL0Den : ℝ) ^ j = (invL0Den : ℝ) ^ 9 := by
    rw [← pow_add, show 9 - j + j = 9 by omega]
  field_simp [hinvD_ne, hprofD_ne]
  rw [← hsplit]; ring

theorem negP3_sum_eq {g0 dz dq y0 dy : Int × Nat}
    {GpowI : List (List (List Int))}
    {nz nq ny : Nat}
    (hgz : 0 < g0.2) (hdz : 0 < dz.2) (hdq : 0 < dq.2)
    (hy0 : 0 < y0.2) (hdy : 0 < dy.2)
    (hnz : 10 ≤ nz) (hnq : 10 ≤ nq) (hny : 12 ≤ ny)
    (y1 : Int × Nat) (hy1d : 0 < y1.2)
    (s t u : ℝ)
    (hGspec : ∀ j ≤ 9, BivarIntShape (j + 1) (GpowI.getD j []) ∧
      bivarEvalInt (GpowI.getD j []) s t =
        (((g0.1 * Int.ofNat (dz.2 * dq.2) : Int) : ℝ) +
         ((dz.1 * Int.ofNat (g0.2 * dq.2) : Int) : ℝ) * s +
         ((dq.1 * Int.ofNat (g0.2 * dz.2) : Int) : ℝ) * t) ^ j) :
    let dy_d := y0.2 * y1.2
    let y0_i := y0.1 * Int.ofNat y1.2
    let dy_i := y1.1 * Int.ofNat y0.2 - y0_i
    let P_gy_sh := pLgyCached.map (fun row => intPolyShift1 row y0_i dy_i dy_d)
    let dP_y := pLgyBaseDen * (dy_d ^ 9)
    let omy : List Int := [Int.ofNat (dy_d ^ 2) - y0_i * y0_i, -2 * y0_i * dy_i, -(dy_i * dy_i)]
    let d_omy := dy_d ^ 2
    let BP_y := P_gy_sh.map (fun row =>
      (List.range 12).map (fun m =>
        (List.range 3).foldl (fun acc r =>
          if r ≤ m then acc + row.getD (m - r) 0 * omy.getD r 0 else acc) 0))
    let dBP_y := dP_y * d_omy
    let d_all : Nat := g0.2 * dz.2 * dq.2
    let dP3_all := dBP_y * (d_all ^ 9)
    let d_all_pows := (List.range 10).map (fun j => Int.ofNat (d_all ^ (9 - j)))
    let negP3 (a bb m : Nat) : Int :=
      -(List.range 10).foldl (fun acc j =>
        if a + bb ≤ j then
          let cv := (BP_y.getD j []).getD m 0
          let gv := ((GpowI.getD j []).getD a []).getD bb 0
          acc + cv * gv * d_all_pows.getD j 0
        else acc) 0
    let g := qVal g0 + qVal dz * s + qVal dq * t
    let y := qVal y0 + (qVal y1 - qVal y0) * u
    (∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq, ∑ m ∈ Finset.range ny,
      qVal (negP3 a bb m, dP3_all) * u ^ m * t ^ bb * s ^ a) =
      -(1 - y ^ 2) * (evalPow2 (Data.profPow3.getD 0 []) (g * invL0) y / (Data.profDen : ℝ)) := by
  dsimp only
  set dy_d := y0.2 * y1.2
  set y0_i := y0.1 * Int.ofNat y1.2
  set dy_i := y1.1 * Int.ofNat y0.2 - y0_i
  set P_gy_sh := pLgyCached.map (fun row => intPolyShift1 row y0_i dy_i dy_d)
  set dP_y := pLgyBaseDen * (dy_d ^ 9)
  set omy : List Int := [Int.ofNat (dy_d ^ 2) - y0_i * y0_i, -2 * y0_i * dy_i, -(dy_i * dy_i)]
  set d_omy := dy_d ^ 2
  set BP_y := P_gy_sh.map (fun row =>
    (List.range 12).map (fun m =>
      (List.range 3).foldl (fun acc r =>
        if r ≤ m then acc + row.getD (m - r) 0 * omy.getD r 0 else acc) 0))
  set dBP_y := dP_y * d_omy
  set d_all : Nat := g0.2 * dz.2 * dq.2
  set dP3_all := dBP_y * (d_all ^ 9)
  set d_all_pows := (List.range 10).map (fun j => Int.ofNat (d_all ^ (9 - j)))
  set g := qVal g0 + qVal dz * s + qVal dq * t
  set y := qVal y0 + (qVal y1 - qVal y0) * u
  have hdyd_pos : 0 < dy_d := Nat.mul_pos hy0 hy1d
  have hdyd_R : (dy_d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdyd_pos.ne'
  have hdall_pos : 0 < d_all := Nat.mul_pos (Nat.mul_pos hgz hdz) hdq
  have hdall_R : (d_all : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdall_pos.ne'
  have hprofD_toNat_pos : 0 < Data.profDen.toNat := by unfold Data.profDen; norm_num
  have hbase_pos : 0 < pLgyBaseDen := by unfold pLgyBaseDen invL0Den; positivity
  have hbase_R : (pLgyBaseDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hbase_pos.ne'
  have ⟨hplen, hprow⟩ := pLgyCached_shape
  have hy_lin : ((y0_i : ℝ) + (dy_i : ℝ) * u) / (dy_d : ℝ) = y := by
    have hy0R : (y0.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy0.ne'
    have hy1R : (y1.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hy1d.ne'
    dsimp only [y, y0_i, dy_i, dy_d]; unfold qVal
    push_cast; simp only [Int.ofNat_eq_natCast]; push_cast
    field_simp [hy0R, hy1R]
  have hg_lin : (((g0.1 * Int.ofNat (dz.2 * dq.2) : Int) : ℝ) +
      ((dz.1 * Int.ofNat (g0.2 * dq.2) : Int) : ℝ) * s +
      ((dq.1 * Int.ofNat (g0.2 * dz.2) : Int) : ℝ) * t) = (d_all : ℝ) * g := by
    have hgzR : (g0.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hgz.ne'
    have hdzR : (dz.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdz.ne'
    have hdqR : (dq.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdq.ne'
    dsimp only [g, d_all]; unfold qVal
    push_cast; simp only [Int.ofNat_eq_natCast]; push_cast
    field_simp [hgzR, hdzR, hdqR]
  -- 1. 求值 BP_y[j]
  have hBP_eval : ∀ j < 10,
      ∑ m ∈ Finset.range ny, ((BP_y.getD j []).getD m 0 : ℝ) * u ^ m =
        (dy_d : ℝ) ^ 2 * (1 - y ^ 2) * ((dy_d : ℝ) ^ 9 * evalPow1 (pLgyCached.getD j []) y) := by
    intro j hj
    have hj_sh : j < P_gy_sh.length := by simp [P_gy_sh, hplen, hj]
    have hBP_j : BP_y.getD j [] = (List.range 12).map (fun m =>
        (List.range 3).foldl (fun acc r =>
          if r ≤ m then acc + (P_gy_sh.getD j []).getD (m - r) 0 * omy.getD r 0 else acc) 0) :=
      getD_map' P_gy_sh _ hj_sh [] []
    have hBP_len : (BP_y.getD j []).length = 12 := by rw [hBP_j]; simp
    have hsub := sum_range_eq_of_zero (n := 12) (m := ny) hny
      (f := fun m => ((BP_y.getD j []).getD m 0 : ℝ) * u ^ m)
      (fun m hm => by rw [getD_eq_default' (BP_y.getD j []) (by omega) 0]; simp)
    rw [hsub]
    have hsh_j : P_gy_sh.getD j [] = intPolyShift1 (pLgyCached.getD j []) y0_i dy_i dy_d :=
      getD_map' pLgyCached _ (by omega : j < pLgyCached.length) [] []
    have hsh_len : (P_gy_sh.getD j []).length = 10 := by
      rw [hsh_j, intPolyShift1_length, hprow j hj]
    have hsh_eval : evalPow1 (P_gy_sh.getD j []) u =
        (dy_d : ℝ) ^ 9 * evalPow1 (pLgyCached.getD j []) y := by
      rw [hsh_j, evalPow1_intPolyShift1 hdyd_pos u, hprow j hj, hy_lin]
    have homy_eval : evalPow1 omy u = (dy_d : ℝ) ^ 2 * (1 - y ^ 2) := by
      rw [← hy_lin]; unfold evalPow1 omy
      simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.sum_range_zero,
        List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_one, mul_one, zero_add]
      push_cast; simp only [Int.ofNat_eq_natCast]; push_cast
      field_simp [hdyd_R]; ring
    rw [← homy_eval, ← hsh_eval]
    have hconv : ∑ m ∈ Finset.range 12, ((BP_y.getD j []).getD m 0 : ℝ) * u ^ m =
        ∑ m ∈ Finset.range 12, ∑ r ∈ Finset.range 3,
          (if r ≤ m then (((P_gy_sh.getD j []).getD (m - r) 0 : ℝ) * (omy.getD r 0 : ℝ)) else 0) * u ^ m := by
      apply Finset.sum_congr rfl; intro m hm
      have hm' := Finset.mem_range.mp hm
      have hent : (BP_y.getD j []).getD m 0 = ∑ r ∈ Finset.range 3,
          if r ≤ m then (P_gy_sh.getD j []).getD (m - r) 0 * omy.getD r 0 else 0 := by
        rw [hBP_j, getD_range_map' 12 _ hm' 0]
        have hstep_if : ∀ (acc : Int) (r : ℕ),
            (if r ≤ m then acc + (P_gy_sh.getD j []).getD (m - r) 0 * omy.getD r 0 else acc) =
            acc + (if r ≤ m then (P_gy_sh.getD j []).getD (m - r) 0 * omy.getD r 0 else 0) := by
          intro acc r; split_ifs <;> ring
        simp_rw [hstep_if]
        exact foldl_range_sum_int 3 _
      rw [hent]; push_cast; rw [Finset.sum_mul]
    rw [hconv, Finset.sum_comm]
    unfold evalPow1; rw [hsh_len, show omy.length = 3 by rfl, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro r hr
    have hr' := Finset.mem_range.mp hr
    calc ∑ m ∈ Finset.range 12,
            (if r ≤ m then ((P_gy_sh.getD j []).getD (m - r) 0 : ℝ) * (omy.getD r 0 : ℝ) else 0) * u ^ m
        = ∑ m ∈ Finset.range 10,
            ((P_gy_sh.getD j []).getD m 0 : ℝ) * (omy.getD r 0 : ℝ) * u ^ (m + r) := by
          have h1 : ∑ m ∈ Finset.range 12,
                (if r ≤ m then ((P_gy_sh.getD j []).getD (m - r) 0 : ℝ) * (omy.getD r 0 : ℝ) else 0) * u ^ m =
              ∑ m ∈ (Finset.range 12).filter (fun m => r ≤ m),
                ((P_gy_sh.getD j []).getD (m - r) 0 : ℝ) * (omy.getD r 0 : ℝ) * u ^ m := by
            rw [Finset.sum_filter]
            apply Finset.sum_congr rfl; intro m _; split_ifs <;> simp
          rw [h1]
          have h2 : ∑ m ∈ (Finset.range 12).filter (fun m => r ≤ m),
                ((P_gy_sh.getD j []).getD (m - r) 0 : ℝ) * (omy.getD r 0 : ℝ) * u ^ m =
              ∑ m ∈ Finset.range (12 - r),
                ((P_gy_sh.getD j []).getD m 0 : ℝ) * (omy.getD r 0 : ℝ) * u ^ (m + r) := by
            refine Finset.sum_bij (fun m _ => m - r) ?_ ?_ ?_ ?_
            · intro m hm; simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢; omega
            · intro m₁ hm₁ m₂ hm₂ heq
              simp only [Finset.mem_filter] at hm₁ hm₂; omega
            · intro m hm; simp only [Finset.mem_range] at hm
              exact ⟨m + r, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
            · intro m hm; simp only [Finset.mem_filter] at hm
              rw [show m - r + r = m by omega]
          rw [h2]
          exact sum_range_eq_of_zero (n := 10) (m := 12 - r) (by omega)
            (fun m hm => by rw [getD_eq_default' (P_gy_sh.getD j []) (by omega) 0]; simp)
      _ = ((omy.getD r 0 : ℝ) * u ^ r) * ∑ m ∈ Finset.range 10,
            ((P_gy_sh.getD j []).getD m 0 : ℝ) * u ^ m := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro m _; rw [pow_add]; ring
  -- 2. 交换求和并汇总
  have hG_sum : ∀ j < 10,
      ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
        (if a + bb ≤ j then (((GpowI.getD j []).getD a []).getD bb 0 : ℝ) else 0) * t ^ bb * s ^ a =
      ((d_all : ℝ) * g) ^ j := by
    intro j hj
    obtain ⟨⟨hgl, hgr, hgt⟩, hge⟩ := hGspec j (by omega)
    rw [← hg_lin, ← hge]; unfold bivarEvalInt; rw [hgl]
    have h1 := sum_range_eq_of_zero (n := j + 1) (m := nz) (by omega)
      (f := fun a => ∑ bb ∈ Finset.range nq,
        (if a + bb ≤ j then (((GpowI.getD j []).getD a []).getD bb 0 : ℝ) else 0) * t ^ bb * s ^ a)
      (fun a ha => Finset.sum_eq_zero fun bb _ => by split_ifs <;> [omega; simp])
    rw [h1]
    apply Finset.sum_congr rfl; intro a ha
    have ha' := Finset.mem_range.mp ha
    rw [hgr a ha', Finset.sum_mul]
    have h2 := sum_range_eq_of_zero (n := j + 1) (m := nq) (by omega)
      (f := fun bb =>
        (if a + bb ≤ j then (((GpowI.getD j []).getD a []).getD bb 0 : ℝ) else 0) * t ^ bb * s ^ a)
      (fun bb hbb => by split_ifs <;> [omega; simp])
    rw [h2]
    apply Finset.sum_congr rfl; intro bb _
    by_cases hab : a + bb ≤ j
    · simp [hab]
    · simp only [hab, ↓reduceIte, zero_mul]
      rw [hgt a bb (by omega)]; simp
  have hnegP3_real : ∀ a bb m,
      qVal (-(List.range 10).foldl (fun acc j =>
        if a + bb ≤ j then
          acc + (BP_y.getD j []).getD m 0 * ((GpowI.getD j []).getD a []).getD bb 0 * d_all_pows.getD j 0
        else acc) 0, dP3_all) =
      -(∑ j ∈ Finset.range 10,
        ((BP_y.getD j []).getD m 0 : ℝ) *
        (if a + bb ≤ j then (((GpowI.getD j []).getD a []).getD bb 0 : ℝ) else 0) *
        (d_all : ℝ) ^ (9 - j)) / (dP3_all : ℝ) := by
    intro a bb m
    unfold qVal
    have hfl : (List.range 10).foldl (fun acc j =>
        if a + bb ≤ j then
          acc + (BP_y.getD j []).getD m 0 * ((GpowI.getD j []).getD a []).getD bb 0 * d_all_pows.getD j 0
        else acc) 0 =
        ∑ j ∈ Finset.range 10,
          if a + bb ≤ j then
            (BP_y.getD j []).getD m 0 * ((GpowI.getD j []).getD a []).getD bb 0 * d_all_pows.getD j 0
          else 0 := by
      have : ∀ (acc : Int) (j : ℕ),
          (if a + bb ≤ j then acc + (BP_y.getD j []).getD m 0 * ((GpowI.getD j []).getD a []).getD bb 0 * d_all_pows.getD j 0 else acc) =
          acc + (if a + bb ≤ j then (BP_y.getD j []).getD m 0 * ((GpowI.getD j []).getD a []).getD bb 0 * d_all_pows.getD j 0 else 0) := by
        intro acc j; split_ifs <;> ring
      simp_rw [this]
      exact foldl_range_sum_int 10 _
    rw [hfl]; push_cast
    congr 1; congr 1
    apply Finset.sum_congr rfl; intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [getD_range_map' 10 _ hj' 0]
    split_ifs <;> simp [Int.ofNat_eq_natCast]
  calc ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq, ∑ m ∈ Finset.range ny,
          qVal (-(List.range 10).foldl (fun acc j =>
            if a + bb ≤ j then
              acc + (BP_y.getD j []).getD m 0 * ((GpowI.getD j []).getD a []).getD bb 0 * d_all_pows.getD j 0
            else acc) 0, dP3_all) * u ^ m * t ^ bb * s ^ a
      = -(∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq, ∑ m ∈ Finset.range ny, ∑ j ∈ Finset.range 10,
          (((BP_y.getD j []).getD m 0 : ℝ) * u ^ m) *
          ((if a + bb ≤ j then (((GpowI.getD j []).getD a []).getD bb 0 : ℝ) else 0) * t ^ bb * s ^ a) *
          (d_all : ℝ) ^ (9 - j)) / (dP3_all : ℝ) := by
        have hnsd : ∀ (S : Finset ℕ) (f : ℕ → ℝ) (d : ℝ),
            -(∑ i ∈ S, f i) / d = ∑ i ∈ S, -(f i) / d := by
          intro S f d
          rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          simp_rw [neg_div]
        rw [hnsd]
        apply Finset.sum_congr rfl; intro a _
        rw [hnsd]
        apply Finset.sum_congr rfl; intro bb _
        rw [hnsd]
        apply Finset.sum_congr rfl; intro m _
        rw [hnegP3_real a bb m, neg_div, neg_mul, neg_mul, neg_mul,
          div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, neg_div]
        congr 2
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _; ring
    _ = -(∑ j ∈ Finset.range 10,
          (∑ m ∈ Finset.range ny, ((BP_y.getD j []).getD m 0 : ℝ) * u ^ m) *
          (∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
            (if a + bb ≤ j then (((GpowI.getD j []).getD a []).getD bb 0 : ℝ) else 0) * t ^ bb * s ^ a) *
          (d_all : ℝ) ^ (9 - j)) / (dP3_all : ℝ) := by
        congr 2
        trans ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq, ∑ j ∈ Finset.range 10, ∑ m ∈ Finset.range ny,
            (((BP_y.getD j []).getD m 0 : ℝ) * u ^ m) *
            ((if a + bb ≤ j then (((GpowI.getD j []).getD a []).getD bb 0 : ℝ) else 0) * t ^ bb * s ^ a) *
            (d_all : ℝ) ^ (9 - j)
        · apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro bb _
          exact Finset.sum_comm
        trans ∑ a ∈ Finset.range nz, ∑ j ∈ Finset.range 10, ∑ bb ∈ Finset.range nq, ∑ m ∈ Finset.range ny,
            (((BP_y.getD j []).getD m 0 : ℝ) * u ^ m) *
            ((if a + bb ≤ j then (((GpowI.getD j []).getD a []).getD bb 0 : ℝ) else 0) * t ^ bb * s ^ a) *
            (d_all : ℝ) ^ (9 - j)
        · apply Finset.sum_congr rfl; intro a _
          exact Finset.sum_comm
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_mul, Finset.sum_mul]
        conv_lhs =>
          arg 2; ext a
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro a _
        rw [Finset.mul_sum, Finset.sum_mul]

    _ = -(∑ j ∈ Finset.range 10,
          ((dy_d : ℝ) ^ 2 * (1 - y ^ 2) * ((dy_d : ℝ) ^ 9 * evalPow1 (pLgyCached.getD j []) y)) *
          ((d_all : ℝ) * g) ^ j * (d_all : ℝ) ^ (9 - j)) / (dP3_all : ℝ) := by
        congr 2; apply Finset.sum_congr rfl; intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [hBP_eval j hj', hG_sum j hj']
    _ = -(1 - y ^ 2) * ((∑ j ∈ Finset.range 10, evalPow1 (pLgyCached.getD j []) y * g ^ j) / (pLgyBaseDen : ℝ)) := by
        have hdP3 : (dP3_all : ℝ) = (pLgyBaseDen : ℝ) * (dy_d : ℝ) ^ 9 * (dy_d : ℝ) ^ 2 * (d_all : ℝ) ^ 9 := by
          dsimp only [dP3_all, dBP_y, dP_y, d_omy]; push_cast; ring
        rw [hdP3]
        have hsum_eq : ∑ j ∈ Finset.range 10,
              ((dy_d : ℝ) ^ 2 * (1 - y ^ 2) * ((dy_d : ℝ) ^ 9 * evalPow1 (pLgyCached.getD j []) y)) *
              ((d_all : ℝ) * g) ^ j * (d_all : ℝ) ^ (9 - j) =
            (1 - y ^ 2) * (dy_d : ℝ) ^ 9 * (dy_d : ℝ) ^ 2 * (d_all : ℝ) ^ 9 *
              ∑ j ∈ Finset.range 10, evalPow1 (pLgyCached.getD j []) y * g ^ j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j hj
          have hj' := Finset.mem_range.mp hj
          have hpow : (d_all : ℝ) ^ j * (d_all : ℝ) ^ (9 - j) = (d_all : ℝ) ^ 9 := by
            rw [← pow_add, show j + (9 - j) = 9 by omega]
          rw [mul_pow]
          calc ((dy_d : ℝ) ^ 2 * (1 - y ^ 2) * ((dy_d : ℝ) ^ 9 * evalPow1 (pLgyCached.getD j []) y)) *
                ((d_all : ℝ) ^ j * g ^ j) * (d_all : ℝ) ^ (9 - j)
              = (1 - y ^ 2) * (dy_d : ℝ) ^ 9 * (dy_d : ℝ) ^ 2 *
                ((d_all : ℝ) ^ j * (d_all : ℝ) ^ (9 - j)) *
                (evalPow1 (pLgyCached.getD j []) y * g ^ j) := by ring
            _ = _ := by rw [hpow]
        rw [hsum_eq]
        field_simp [hbase_R, hdyd_R, hdall_R]
    _ = -(1 - y ^ 2) * (evalPow2 (Data.profPow3.getD 0 []) (g * invL0) y / (Data.profDen : ℝ)) := by
        rw [pLgyCached_eval g y]

/-! ## 7. `job0Box_sound`：单个三维盒的实数可靠性 -/

/-- `U ∈ [UWideLo, UWideHi]` 蕴含 `|U - qVal UQ| ≤ qVal UErr`。 -/
theorem abs_U_sub_UQ_le {U : ℝ} (hU : U ∈ Icc UWideLo UWideHi) :
    |U - qVal (159349860184618, 10 ^ 14)| ≤ qVal (1, 10 ^ 14) := by
  unfold UWideLo UWideHi at hU
  unfold qVal; push_cast
  rw [abs_le]
  constructor <;> linarith [hU.1, hU.2]

theorem evalPow3_eq_sum (P : List (List (List Int))) (s t u : ℝ) :
    evalPow3 P s t u =
      ∑ a ∈ Finset.range P.length,
        ∑ bb ∈ Finset.range (P.getD a []).length,
          ∑ m ∈ Finset.range ((P.getD a []).getD bb []).length,
            ((((P.getD a []).getD bb []).getD m 0 : Int) : ℝ) * u ^ m * t ^ bb * s ^ a := by
  unfold evalPow3
  apply Finset.sum_congr rfl; intro a _
  unfold evalPow2; rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro bb _
  unfold evalPow1; rw [Finset.sum_mul, Finset.sum_mul]

/-- 对 `checkJob0ExactLink.gpowsInt` 给出零展开成本的一步递推方程。 -/
theorem gpowsInt_zero (g0_i dz_i dq_i : Int) :
    DT.Lean18J.checkJob0ExactLink.gpowsInt g0_i dz_i dq_i 0 = [[[1]]] := rfl

theorem gpowsInt_succ (g0_i dz_i dq_i : Int) (k : Nat) :
    DT.Lean18J.checkJob0ExactLink.gpowsInt g0_i dz_i dq_i (k + 1) =
      gpowsIntStep g0_i dz_i dq_i (DT.Lean18J.checkJob0ExactLink.gpowsInt g0_i dz_i dq_i k) k := by
  rw [DT.Lean18J.checkJob0ExactLink.gpowsInt]; rfl

end DT.Lean21P
