import Lean18J
import Join19

/-!
# Lean20G：上界接缝 `checkJob12ExactLink`（`job1` / `job2`）的实数可靠性与 `Edges.one` / `Edges.two` 对接

本模块在命名空间 `DT.Lean20G` 下，直接复用 `Lean17J`、`Lean17JData`、`Lean18J` 与 `Join19`
（不修改上游文件、不依赖第 20 轮其他组）：
1. 证明 `DT.Lean18J` 中精确有理数辅助运算 `spQAdd`、`spQSub`、`spQMul`、`spQLe` 的实数可靠性；
2. 证明 `spEvalKlbSub` 与 `klb_q(s) = klb(1 - s)` 及 `By(t) = (1 - y(t)^2) P_y(y(t))` 的多项式求值恒等式；
3. 证明 `P_prof 0 g y` 对 `P_y(y)` 的精确 `L¹` Lipschitz 误差界（利用 `absDPdtgNum` 与 `abs_inv_pi_div_two_sub_invL0`）；
4. 证明通用主定理 `job12ExactLink_sound`：只要 `checkJob12ExactLink g_val b = true` 且 `b.poly` 在 `[0, 1]^2` 上严格正，
   在显式的 ODE 下界（`odeSeg.klbNums / odeSeg.klbDen`）、`U ∈ [UWideLo, UWideHi]` 与 trig 多项式外包前提下，
   在整个物理盒 `[q0, q1] × [y0, y1]` 上严格成立 `B_prof U 0 g y < D_q U K0 q g y`；
5. 对真实证书 `Data.job1Certs`（3 盒，`g = gLo`）与 `Data.job2Certs`（3 盒，`g = gHi`）完成：
   - 核内结构与参数合法性检查（`by decide`）；
   - `QDom × YDom` 全覆盖引理 `cover_job1Certs`、`cover_job2Certs`；
   - 分盒实数结论 `job1Box_sound`、`job2Box_sound`；
   - 直接导出 `DT.Path19.Edges.one`、`DT.Path19.Edges.two` 所需类型，以及 `edges_of_certs_and_three`。

说明（诚实边界）：
- ODE 段下界（`hode`）与 trig 外包（`hcos_g`, `hsin_g`, `hsin_q`, `hcos_q`）作为显式前提保留，不以目标不等式为假设；
- `DT.Path19.Edges.three`（`y = yLo` 边，对应 `job3`）不在 G 组范围，作为 `edges_of_certs_and_three` 的显式参数保留。
-/

namespace DT.Lean20G

open Set Real
open DelaunayLean.ExactUpper
open DT.Lean17J
open DT.Lean17J.Data
open DT.Lean18J

noncomputable section

/-! ## 1. 精确有理数辅助运算 `spQ*` 的实数可靠性 -/

/-- 将 `Int × Nat` 解释为实数 `n / d`。 -/
def qToR (q : Int × Nat) : ℝ := (q.1 : ℝ) / (q.2 : ℝ)

theorem qDen_ne_zero {q : Int × Nat} (hq : 0 < q.2) : (q.2 : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr hq.ne'

theorem redQ_den_pos {n : Int} {d : Nat} (hd : 0 < d) :
    let g := Nat.gcd d n.natAbs
    0 < (if g ≤ 1 then (n, d) else (n / Int.ofNat g, d / g)).2 := by
  dsimp only
  split_ifs with hg
  · exact hd
  · exact Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d n.natAbs)) (by omega)

theorem qToR_redQ {n : Int} {d : Nat} (hd : 0 < d) :
    let g := Nat.gcd d n.natAbs
    qToR (if g ≤ 1 then (n, d) else (n / Int.ofNat g, d / g)) = (n : ℝ) / (d : ℝ) := by
  dsimp only
  set g := Nat.gcd d n.natAbs
  by_cases hg : g ≤ 1
  · simp [hg, qToR]
  · simp only [hg, ↓reduceIte, qToR]
    have hg_pos : 0 < g := by omega
    have hdv_d : g ∣ d := Nat.gcd_dvd_left d n.natAbs
    have hdv_n : (Int.ofNat g) ∣ n := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right d n.natAbs)
    have hmul_d : ((d / g : Nat) : ℝ) * (g : ℝ) = (d : ℝ) := by
      exact_mod_cast Nat.div_mul_cancel hdv_d
    have hmul_n : ((n / Int.ofNat g : Int) : ℝ) * (g : ℝ) = (n : ℝ) := by
      have := congrArg (fun x : Int => (x : ℝ)) (Int.ediv_mul_cancel hdv_n)
      simpa [Int.ofNat_eq_natCast] using this
    have hdg_ne : ((d / g : Nat) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd hd hdv_d) hg_pos).ne'
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    rw [div_eq_div_iff hdg_ne hd_ne]
    calc ((n / Int.ofNat g : Int) : ℝ) * (d : ℝ)
        = ((n / Int.ofNat g : Int) : ℝ) * (((d / g : Nat) : ℝ) * (g : ℝ)) := by rw [hmul_d]
      _ = (((n / Int.ofNat g : Int) : ℝ) * (g : ℝ)) * ((d / g : Nat) : ℝ) := by ring
      _ = (n : ℝ) * ((d / g : Nat) : ℝ) := by rw [hmul_n]

theorem spQAdd_den_pos {a b : Int × Nat} (ha : 0 < a.2) (hb : 0 < b.2) :
    0 < (spQAdd a b).2 := by
  rcases a with ⟨n1, d1⟩; rcases b with ⟨n2, d2⟩; dsimp only at ha hb
  unfold spQAdd; dsimp only
  by_cases heq : d1 = d2
  · subst heq
    simp only [beq_self_eq_true, ↓reduceIte]
    exact redQ_den_pos (n := n1 + n2) ha
  · have hne : (d1 == d2) = false := by simp [heq]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hg : 0 < Nat.gcd d1 d2 := Nat.gcd_pos_of_pos_left d2 ha
    have hq : 0 < d2 / Nat.gcd d1 d2 := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right d1 d2)) hg
    exact redQ_den_pos (n := n1 * Int.ofNat (d2 / Nat.gcd d1 d2) + n2 * Int.ofNat (d1 / Nat.gcd d1 d2)) (Nat.mul_pos ha hq)

theorem qToR_spQAdd {a b : Int × Nat} (ha : 0 < a.2) (hb : 0 < b.2) :
    qToR (spQAdd a b) = qToR a + qToR b := by
  rcases a with ⟨n1, d1⟩; rcases b with ⟨n2, d2⟩; dsimp only at ha hb
  unfold spQAdd; dsimp only
  by_cases heq : d1 = d2
  · subst heq
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [qToR_redQ (n := n1 + n2) ha]
    unfold qToR; push_cast; ring
  · have hne : (d1 == d2) = false := by simp [heq]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    set g := Nat.gcd d1 d2
    set l1 := d2 / g; set l2 := d1 / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left d2 ha
    have hl1_pos : 0 < l1 := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right d1 d2)) hg
    have hl2_pos : 0 < l2 := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left d1 d2)) hg
    have hd_pos : 0 < d1 * l1 := Nat.mul_pos ha hl1_pos
    rw [qToR_redQ hd_pos]
    unfold qToR
    have hEqD : d1 * l1 = d2 * l2 := by
      have h1 : l1 * g = d2 := Nat.div_mul_cancel (Nat.gcd_dvd_right d1 d2)
      have h2 : l2 * g = d1 := Nat.div_mul_cancel (Nat.gcd_dvd_left d1 d2)
      exact Nat.eq_of_mul_eq_mul_right hg (by
        calc (d1 * l1) * g = d1 * (l1 * g) := by ring
          _ = d1 * d2 := by rw [h1]
          _ = d2 * d1 := by ring
          _ = d2 * (l2 * g) := by rw [h2]
          _ = (d2 * l2) * g := by ring)
    have hEqDR : (d1 : ℝ) * (l1 : ℝ) = (d2 : ℝ) * (l2 : ℝ) := by exact_mod_cast hEqD
    have hl1R : (l1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl1_pos.ne'
    have hl2R : (l2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl2_pos.ne'
    push_cast; simp only [Int.ofNat_eq_natCast]; push_cast
    calc ((n1 : ℝ) * (l1 : ℝ) + (n2 : ℝ) * (l2 : ℝ)) / ((d1 : ℝ) * (l1 : ℝ))
        = (n1 : ℝ) * (l1 : ℝ) / ((d1 : ℝ) * (l1 : ℝ)) +
          (n2 : ℝ) * (l2 : ℝ) / ((d2 : ℝ) * (l2 : ℝ)) := by rw [add_div, hEqDR]
      _ = (n1 : ℝ) / (d1 : ℝ) + (n2 : ℝ) / (d2 : ℝ) := by
          rw [mul_div_mul_right _ _ hl1R, mul_div_mul_right _ _ hl2R]

theorem spQSub_den_pos {a b : Int × Nat} (ha : 0 < a.2) (hb : 0 < b.2) :
    0 < (spQSub a b).2 := spQAdd_den_pos ha hb

theorem qToR_spQSub {a b : Int × Nat} (ha : 0 < a.2) (hb : 0 < b.2) :
    qToR (spQSub a b) = qToR a - qToR b := by
  unfold spQSub
  rw [qToR_spQAdd (a := a) (b := (-b.1, b.2)) ha hb]
  unfold qToR; push_cast; ring

theorem spQMul_den_pos {a b : Int × Nat} (ha : 0 < a.2) (hb : 0 < b.2) :
    0 < (spQMul a b).2 := by
  rcases a with ⟨n1, d1⟩; rcases b with ⟨n2, d2⟩; dsimp only at ha hb
  unfold spQMul; dsimp only
  exact redQ_den_pos (Nat.mul_pos ha hb)

theorem qToR_spQMul {a b : Int × Nat} (ha : 0 < a.2) (hb : 0 < b.2) :
    qToR (spQMul a b) = qToR a * qToR b := by
  rcases a with ⟨n1, d1⟩; rcases b with ⟨n2, d2⟩; dsimp only at ha hb
  unfold spQMul; dsimp only
  rw [qToR_redQ (Nat.mul_pos ha hb)]
  unfold qToR; push_cast; ring

theorem qToR_le_of_spQLe {a b : Int × Nat} (ha : 0 < a.2) (hb : 0 < b.2)
    (h : spQLe a b = true) : qToR a ≤ qToR b := by
  unfold spQLe at h
  have h' : a.1 * Int.ofNat b.2 ≤ b.1 * Int.ofNat a.2 := by simpa using h
  have hR : (a.1 : ℝ) * (b.2 : ℝ) ≤ (b.1 : ℝ) * (a.2 : ℝ) := by
    have := (Int.cast_le (R := ℝ)).mpr h'
    simpa [Int.ofNat_eq_natCast] using this
  unfold qToR
  exact (div_le_div_iff₀ (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)).mpr hR

/-! ## 2. `SP1` 多项式复合（`foldl`）与 `spEvalKlbSub` 实数可靠性 -/

theorem foldl_range_sum_nat (n : ℕ) (f : ℕ → ℕ) :
    (List.range n).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Finset.sum_range_succ, ih]

theorem abs_pow_sub_pow_le {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (j : ℕ) :
    |x ^ j - y ^ j| ≤ (j : ℝ) * |x - y| := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hsplit : x ^ (j + 1) - y ^ (j + 1) = x * (x ^ j - y ^ j) + (x - y) * y ^ j := by ring
    calc |x ^ (j + 1) - y ^ (j + 1)|
        = |x * (x ^ j - y ^ j) + (x - y) * y ^ j| := by rw [hsplit]
      _ ≤ |x * (x ^ j - y ^ j)| + |(x - y) * y ^ j| := abs_add_le _ _
      _ = |x| * |x ^ j - y ^ j| + |x - y| * |y| ^ j := by rw [abs_mul, abs_mul, abs_pow]
      _ ≤ 1 * ((j : ℝ) * |x - y|) + |x - y| * 1 ^ j := by gcongr
      _ = ((j + 1 : ℕ) : ℝ) * |x - y| := by push_cast; ring

theorem spEval_foldl_int_aux (cs : List Int) (cd : Nat) (lin : SP1)
    (acc cur : SP1) (hcd : 0 < cd) (hlin : 0 < lin.2) (hacc : 0 < acc.2) (hcur : 0 < cur.2)
    (s : ℝ) :
    let res := cs.foldl (fun (a, u) c => (spAdd a (spScale c cd u), spMul u lin)) (acc, cur)
    0 < res.1.2 ∧ 0 < res.2.2 ∧
    spEval res.1 s = spEval acc s + spEval cur s * (evalPow1 cs (spEval lin s) / (cd : ℝ)) := by
  induction cs generalizing acc cur with
  | nil =>
    simp [spEval, evalPow1, hacc, hcur]
  | cons c rest ih =>
    dsimp only [List.foldl_cons]
    have hsc_d : 0 < (spScale c cd cur).2 := spScale_den_pos hcd hcur
    have hacc' : 0 < (spAdd acc (spScale c cd cur)).2 := spAdd_den_pos hacc hsc_d
    have hcur' : 0 < (spMul cur lin).2 := spMul_den_pos hcur hlin
    obtain ⟨hr1, hr2, he⟩ := ih (spAdd acc (spScale c cd cur)) (spMul cur lin) hacc' hcur'
    refine ⟨hr1, hr2, ?_⟩
    rw [he, spEval_spAdd hacc hsc_d, spEval_spScale hcd hcur, spEval_spMul hcur hlin]
    have hcons : evalPow1 (c :: rest) (spEval lin s) =
        (c : ℝ) + spEval lin s * evalPow1 rest (spEval lin s) := by
      unfold evalPow1
      rw [List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
      simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
      rw [add_comm]; congr 1
      apply Finset.sum_congr rfl; intro i _
      rw [pow_succ']; ring
    rw [hcons]; ring

theorem spEval_foldl_int (cs : List Int) (cd : Nat) (lin : SP1)
    (hcd : 0 < cd) (hlin : 0 < lin.2) (s : ℝ) :
    let res := (cs.foldl (fun (a, u) c => (spAdd a (spScale c cd u), spMul u lin))
      (spConst 0 1, spConst 1 1)).1
    0 < res.2 ∧ spEval res s = evalPow1 cs (spEval lin s) / (cd : ℝ) := by
  have h := spEval_foldl_int_aux cs cd lin (spConst 0 1) (spConst 1 1)
    hcd hlin (by norm_num [spConst]) (by norm_num [spConst]) s
  refine ⟨h.1, ?_⟩
  rw [h.2.2, spEval_spConst, spEval_spConst]
  ring

theorem spEval_foldl_q_aux (cs : List (Int × Nat)) (lin : SP1)
    (acc cur : SP1) (hcs : ∀ c ∈ cs, 0 < c.2) (hlin : 0 < lin.2)
    (hacc : 0 < acc.2) (hcur : 0 < cur.2) (s : ℝ) :
    let res := cs.foldl (fun (a, u) c => (spAdd a (spScale c.1 c.2 u), spMul u lin)) (acc, cur)
    0 < res.1.2 ∧ 0 < res.2.2 ∧
    spEval res.1 s = spEval acc s +
      spEval cur s * ∑ k ∈ Finset.range cs.length, qToR (cs.getD k (0, 1)) * (spEval lin s) ^ k := by
  induction cs generalizing acc cur with
  | nil =>
    simp [hacc, hcur]
  | cons c rest ih =>
    dsimp only [List.foldl_cons]
    have hc : 0 < c.2 := hcs c (List.mem_cons_self ..)
    have hrest : ∀ c' ∈ rest, 0 < c'.2 := fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')
    have hsc_d : 0 < (spScale c.1 c.2 cur).2 := spScale_den_pos hc hcur
    have hacc' : 0 < (spAdd acc (spScale c.1 c.2 cur)).2 := spAdd_den_pos hacc hsc_d
    have hcur' : 0 < (spMul cur lin).2 := spMul_den_pos hcur hlin
    obtain ⟨hr1, hr2, he⟩ := ih (spAdd acc (spScale c.1 c.2 cur)) (spMul cur lin) hrest hacc' hcur'
    refine ⟨hr1, hr2, ?_⟩
    rw [he, spEval_spAdd hacc hsc_d, spEval_spScale hc hcur, spEval_spMul hcur hlin]
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, pow_zero, mul_one]
    have hmul : spEval lin s * ∑ i ∈ Finset.range rest.length,
        qToR (rest.getD i (0, 1)) * spEval lin s ^ i =
        ∑ i ∈ Finset.range rest.length,
          qToR (rest.getD i (0, 1)) * spEval lin s ^ (i + 1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [pow_succ']; ring
    rw [← hmul]
    unfold qToR; ring

theorem spEval_foldl_q (cs : List (Int × Nat)) (lin : SP1)
    (hcs : ∀ c ∈ cs, 0 < c.2) (hlin : 0 < lin.2) (s : ℝ) :
    let res := (cs.foldl (fun (a, u) c => (spAdd a (spScale c.1 c.2 u), spMul u lin))
      (spConst 0 1, spConst 1 1)).1
    0 < res.2 ∧ spEval res s =
      ∑ k ∈ Finset.range cs.length, qToR (cs.getD k (0, 1)) * (spEval lin s) ^ k := by
  have h := spEval_foldl_q_aux cs lin (spConst 0 1) (spConst 1 1)
    hcs hlin (by norm_num [spConst]) (by norm_num [spConst]) s
  refine ⟨h.1, ?_⟩
  rw [h.2.2, spEval_spConst, spEval_spConst]
  ring

theorem spEval_lin (a b : Int × Nat) (ha : 0 < a.2) (hb : 0 < b.2) (s : ℝ) :
    let lin : SP1 := spNorm ([a.1 * Int.ofNat b.2, b.1 * Int.ofNat a.2], a.2 * b.2)
    0 < lin.2 ∧ spEval lin s = qToR a + qToR b * s := by
  have hd : 0 < a.2 * b.2 := Nat.mul_pos ha hb
  refine ⟨spNorm_den_pos hd, ?_⟩
  rw [spEval_spNorm hd]
  unfold spEval evalPow1 qToR
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_one, mul_one]
  push_cast; simp only [Int.ofNat_eq_natCast]; push_cast
  have haR := qDen_ne_zero ha
  have hbR := qDen_ne_zero hb
  field_simp [haR, hbR]

/-- `spEvalKlbSub` 的精确求值定理。 -/
theorem spEvalKlbSub_sound {seg : Data.OdeSegCert} {z0 z1 : Int × Nat}
    (hklbD : 0 < seg.klbDen) (hg0 : 0 < seg.g0.2) (hg1 : 0 < seg.g1.2)
    (hz0 : 0 < z0.2) (hz1 : 0 < z1.2) (hds_pos : qToR seg.g0 < qToR seg.g1) (u : ℝ) :
    0 < (spEvalKlbSub seg z0 z1).2 ∧
    spEval (spEvalKlbSub seg z0 z1) u =
      spEval (spNorm (seg.klbNums, seg.klbDen))
        ((qToR z0 + (qToR z1 - qToR z0) * u - qToR seg.g0) / (qToR seg.g1 - qToR seg.g0)) := by
  unfold spEvalKlbSub
  set ds := spQSub seg.g1 seg.g0
  have hdsD : 0 < ds.2 := spQSub_den_pos hg1 hg0
  have hdsR : qToR ds = qToR seg.g1 - qToR seg.g0 := qToR_spQSub hg1 hg0
  have hds_gt : 0 < ds.1 := by
    have hpos : 0 < qToR ds := by linarith
    unfold qToR at hpos
    have : (0 : ℝ) < (ds.1 : ℝ) := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hdsD)).mp hpos
    exact_mod_cast this
  have hinvD : 0 < ds.1.natAbs := Int.natAbs_pos.mpr (ne_of_gt hds_gt)
  have hinvR : qToR (Int.ofNat ds.2, ds.1.natAbs) = 1 / (qToR seg.g1 - qToR seg.g0) := by
    rw [← hdsR]
    unfold qToR
    have hnat : ((ds.1.natAbs : Nat) : ℝ) = (ds.1 : ℝ) := by
      have : Int.ofNat ds.1.natAbs = ds.1 := Int.natAbs_of_nonneg (le_of_lt hds_gt)
      have := congrArg (fun x : Int => (x : ℝ)) this
      simpa [Int.ofNat_eq_natCast] using this
    rw [hnat, Int.ofNat_eq_natCast]; push_cast
    have hd1 : (ds.1 : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hds_gt
    have hd2 : (ds.2 : ℝ) ≠ 0 := qDen_ne_zero hdsD
    field_simp [hd1, hd2]
  set t0 := spQMul (spQSub z0 seg.g0) (Int.ofNat ds.2, ds.1.natAbs)
  set dt := spQMul (spQSub z1 z0) (Int.ofNat ds.2, ds.1.natAbs)
  have ht0D : 0 < t0.2 := spQMul_den_pos (spQSub_den_pos hz0 hg0) hinvD
  have hdtD : 0 < dt.2 := spQMul_den_pos (spQSub_den_pos hz1 hz0) hinvD
  have ht0R : qToR t0 = (qToR z0 - qToR seg.g0) / (qToR seg.g1 - qToR seg.g0) := by
    rw [qToR_spQMul (spQSub_den_pos hz0 hg0) hinvD, qToR_spQSub hz0 hg0, hinvR]; ring
  have hdtR : qToR dt = (qToR z1 - qToR z0) / (qToR seg.g1 - qToR seg.g0) := by
    rw [qToR_spQMul (spQSub_den_pos hz1 hz0) hinvD, qToR_spQSub hz1 hz0, hinvR]; ring
  obtain ⟨hlinD, hlinR⟩ := spEval_lin t0 dt ht0D hdtD u
  have hlin_eq : spEval (spNorm ([t0.1 * Int.ofNat dt.2, dt.1 * Int.ofNat t0.2], t0.2 * dt.2)) u =
      (qToR z0 + (qToR z1 - qToR z0) * u - qToR seg.g0) / (qToR seg.g1 - qToR seg.g0) := by
    rw [hlinR, ht0R, hdtR]; ring
  obtain ⟨hresD, hresE⟩ := spEval_foldl_int seg.klbNums seg.klbDen
    (spNorm ([t0.1 * Int.ofNat dt.2, dt.1 * Int.ofNat t0.2], t0.2 * dt.2)) hklbD hlinD u
  refine ⟨hresD, ?_⟩
  rw [hresE, hlin_eq, spEval_spNorm hklbD]
  rfl

/-- `klb_q0(s) = klb(1 - s)` 的精确求值定理。 -/
theorem spEval_rev_sound (klb : SP1) (hklb : 0 < klb.2) (s : ℝ) :
    let res := (klb.1.foldl (fun (acc, cur) c =>
      (spAdd acc (spScale c klb.2 cur), spMul cur ([1, -1], 1))) (spConst 0 1, spConst 1 1)).1
    0 < res.2 ∧ spEval res s = spEval klb (1 - s) := by
  have hlin : spEval ([1, -1], 1) s = 1 - s := by
    unfold spEval evalPow1
    simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_one, mul_one]
    norm_num; ring
  have h := spEval_foldl_int klb.1 klb.2 ([1, -1], 1) hklb (by norm_num) s
  refine ⟨h.1, ?_⟩
  rw [h.2, hlin]
  rfl

/-! ## 3. `P_prof 0 g y` 到 `P_y(y)` 的精确回连与 Lipschitz 界 -/

/-- `Data.profPow3` 在第 1 轴（`t_g`）的 `L¹` 导数界等于 `absDPdtgNum`。 -/
theorem profPow3_lipschitz_tg {tg tg0 y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (htg : |tg| ≤ 1) (htg0 : |tg0| ≤ 1) :
    |evalPow3 Data.profPow3 1 tg y - evalPow3 Data.profPow3 1 tg0 y| ≤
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
    congr 1
    set z : Int := ((Data.profPow3.getD i []).getD j []).getD k 0
    cases z with
    | ofNat n => simp
    | negSucc n =>
      simp only [Int.natAbs_negSucc, Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      have hneg : -((n : ℝ) + 1) < 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [abs_of_neg hneg]; push_cast; ring
  unfold evalPow3; rw [hl0, ← Finset.sum_sub_distrib, habs_eq, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hi' := Finset.mem_range.mp hi
  simp only [one_pow, mul_one]
  calc |evalPow2 (Data.profPow3.getD i []) tg y - evalPow2 (Data.profPow3.getD i []) tg0 y|
      = |∑ j ∈ Finset.range 10, evalPow1 ((Data.profPow3.getD i []).getD j []) y * (tg ^ j - tg0 ^ j)| := by
        congr 1; unfold evalPow2; rw [(hl12 i hi').1, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ ∑ j ∈ Finset.range 10,
          |evalPow1 ((Data.profPow3.getD i []).getD j []) y| * |tg ^ j - tg0 ^ j| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by rw [abs_mul])
    _ ≤ ∑ j ∈ Finset.range 10,
          (∑ k ∈ Finset.range 10, |(((Data.profPow3.getD i []).getD j []).getD k 0 : ℝ)|) *
          ((j : ℝ) * |tg - tg0|) := by
        apply Finset.sum_le_sum; intro j hj
        have hj' := Finset.mem_range.mp hj
        have hpow := abs_pow_sub_pow_le htg htg0 j
        have heval : |evalPow1 ((Data.profPow3.getD i []).getD j []) y| ≤
            ∑ k ∈ Finset.range 10, |(((Data.profPow3.getD i []).getD j []).getD k 0 : ℝ)| := by
          unfold evalPow1; rw [(hl12 i hi').2 j hj']
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
          rw [abs_mul, abs_of_nonneg (pow_nonneg hy.1 k)]
          exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hy.1 hy.2)
        gcongr
    _ = (∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
          (j : ℝ) * |(((Data.profPow3.getD i []).getD j []).getD k 0 : ℝ)|) * |tg - tg0| := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _; ring

theorem profDen_toNat_pos : 0 < Data.profDen.toNat := by norm_num [Data.profDen]
theorem profDen_toNat_cast : ((Data.profDen.toNat : Nat) : ℝ) = (Data.profDen : ℝ) := by
  norm_num [Data.profDen]

def job12PyInner (i k : ℕ) (tg : Int × Nat) : Int × Nat :=
  ((List.range 10).foldl (fun (acc, tp) j =>
    let c := ((Data.profPow3.getD i []).getD j []).getD k 0
    (spQAdd acc (spQMul (c, Data.profDen.toNat) tp), spQMul tp tg)) ((0, 1), (1, 1))).1

def job12Py (tg : Int × Nat) : List (Int × Nat) :=
  (List.range 10).map (fun k =>
    (List.range 10).foldl (fun s i => spQAdd s (job12PyInner i k tg)) (0, 1))

theorem job12Py_foldl_inner (i k : ℕ) (tg : Int × Nat) (htg : 0 < tg.2) :
    ∀ (js : List ℕ) (acc tp : Int × Nat), 0 < acc.2 → 0 < tp.2 →
    let r := js.foldl (fun (a, t) j =>
      let c := ((Data.profPow3.getD i []).getD j []).getD k 0
      (spQAdd a (spQMul (c, Data.profDen.toNat) t), spQMul t tg)) (acc, tp)
    0 < r.1.2 ∧ 0 < r.2.2 ∧
    qToR r.1 = qToR acc + qToR tp *
      (js.map (fun j => (((Data.profPow3.getD i []).getD j []).getD k 0 : ℝ) / (Data.profDen : ℝ))).zipIdx.foldl
        (fun s p => s + p.1 * (qToR tg) ^ p.2) 0 := by
  intro js
  induction js with
  | nil => intro acc tp ha ht; simp [ha, ht]
  | cons j rest ih =>
    intro acc tp ha ht
    dsimp only [List.foldl_cons]
    set cf := ((Data.profPow3.getD i []).getD j []).getD k 0
    have hpd : 0 < Data.profDen.toNat := profDen_toNat_pos
    have hpdR : ((Data.profDen.toNat : Nat) : ℝ) = (Data.profDen : ℝ) := profDen_toNat_cast
    have h1 : 0 < (spQMul (cf, Data.profDen.toNat) tp).2 :=
      spQMul_den_pos (a := (cf, Data.profDen.toNat)) (b := tp) hpd ht
    have ha' := spQAdd_den_pos ha h1
    have ht' := spQMul_den_pos ht htg
    obtain ⟨hr1, hr2, he⟩ := ih _ _ ha' ht'
    refine ⟨hr1, hr2, ?_⟩
    rw [he, qToR_spQAdd ha h1, qToR_spQMul (a := (cf, Data.profDen.toNat)) (b := tp) hpd ht, qToR_spQMul ht htg]
    have hshift : ∀ (l : List ℝ) (init : ℝ) (n : ℕ),
        (l.zipIdx n).foldl (fun s p => s + p.1 * (qToR tg) ^ p.2) init =
        init + (l.zipIdx n).foldl (fun s p => s + p.1 * (qToR tg) ^ p.2) 0 := by
      intro l
      induction l with
      | nil => intro init n; simp
      | cons x xs ih3 =>
        intro init n
        simp only [List.zipIdx_cons, List.foldl_cons, zero_add]
        rw [ih3 (init + x * qToR tg ^ n) (n + 1), ih3 (x * qToR tg ^ n) (n + 1)]
        ring
    have hzip : ∀ (l : List ℝ) (n : ℕ),
        (l.zipIdx (n + 1)).foldl (fun s p => s + p.1 * (qToR tg) ^ p.2) 0 =
        qToR tg * (l.zipIdx n).foldl (fun s p => s + p.1 * (qToR tg) ^ p.2) 0 := by
      intro l
      induction l with
      | nil => intro n; simp
      | cons x xs ih2 =>
        intro n
        simp only [List.zipIdx_cons, List.foldl_cons, zero_add]
        rw [hshift xs (x * qToR tg ^ (n + 1)) (n + 1 + 1), hshift xs (x * qToR tg ^ n) (n + 1), ih2 (n + 1)]
        rw [pow_succ']; ring
    have hstep := hzip (rest.map (fun j => (((Data.profPow3.getD i []).getD j []).getD k 0 : ℝ) / (Data.profDen : ℝ))) 0
    simp only [List.map_cons, List.zipIdx_cons, List.foldl_cons, zero_add, pow_zero, mul_one]
    rw [hshift _ ((cf : ℝ) / (Data.profDen : ℝ)) 1, hstep]
    unfold qToR; rw [hpdR]; ring

theorem job12PyInner_sound (i k : ℕ) (tg : Int × Nat) (htg : 0 < tg.2) :
    0 < (job12PyInner i k tg).2 ∧
    qToR (job12PyInner i k tg) = ∑ j ∈ Finset.range 10,
      (((Data.profPow3.getD i []).getD j []).getD k 0 : ℝ) / (Data.profDen : ℝ) * (qToR tg) ^ j := by
  have h := job12Py_foldl_inner i k tg htg (List.range 10) (0, 1) (1, 1) (by norm_num) (by norm_num)
  refine ⟨h.1, ?_⟩
  unfold job12PyInner
  rw [h.2.2]
  have hq0 : qToR (0, 1) = 0 := by simp [qToR]
  have hq1 : qToR (1, 1) = 1 := by simp [qToR]
  rw [hq0, hq1, zero_add, one_mul]
  have hzip_sum : ∀ (n : ℕ) (f : ℕ → ℝ) (init : ℝ),
      (((List.range n).map f).zipIdx 0).foldl (fun s p => s + p.1 * (qToR tg) ^ p.2) init =
      init + ∑ j ∈ Finset.range n, f j * (qToR tg) ^ j := by
    intro n f init
    have hgen : ∀ (l : List ℝ) (s0 : ℝ) (k0 : ℕ),
        (l.zipIdx k0).foldl (fun s p => s + p.1 * (qToR tg) ^ p.2) s0 =
        s0 + ∑ m ∈ Finset.range l.length, l.getD m 0 * (qToR tg) ^ (k0 + m) := by
      intro l
      induction l with
      | nil => intro s0 k0; simp
      | cons x xs ih =>
        intro s0 k0
        simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons, Finset.sum_range_succ']
        rw [ih (s0 + x * qToR tg ^ k0) (k0 + 1)]
        simp only [List.getD_cons_zero, List.getD_cons_succ, add_zero]
        have heq : ∑ m ∈ Finset.range xs.length, xs.getD m 0 * qToR tg ^ (k0 + 1 + m) =
            ∑ m ∈ Finset.range xs.length, xs.getD m 0 * qToR tg ^ (k0 + (m + 1)) := by
          apply Finset.sum_congr rfl; intro m _; congr 2; omega
        rw [heq]; ring
    rw [hgen, List.length_map, List.length_range]
    congr 1; apply Finset.sum_congr rfl; intro j hj
    have hj' := Finset.mem_range.mp hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj']
  rw [hzip_sum, zero_add]

theorem job12Py_mem_den_pos {tg : Int × Nat} (htg : 0 < tg.2) :
    ∀ c ∈ job12Py tg, 0 < c.2 := by
  intro c hc
  unfold job12Py at hc
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
  have hgen : ∀ (is : List ℕ) (acc : Int × Nat), 0 < acc.2 →
      0 < (is.foldl (fun s i => spQAdd s (job12PyInner i k tg)) acc).2 := by
    intro is
    induction is with
    | nil => intro acc ha; exact ha
    | cons i rest ih =>
      intro acc ha
      dsimp only [List.foldl_cons]
      exact ih _ (spQAdd_den_pos ha (job12PyInner_sound i k tg htg).1)
  exact hgen (List.range 10) (0, 1) (by norm_num)

theorem job12Py_eval (tg : Int × Nat) (htg : 0 < tg.2) (y : ℝ) :
    ∑ k ∈ Finset.range (job12Py tg).length, qToR ((job12Py tg).getD k (0, 1)) * y ^ k =
      evalPow3 Data.profPow3 1 (qToR tg) y / (Data.profDen : ℝ) := by
  have hlen : (job12Py tg).length = 10 := by unfold job12Py; simp
  rw [hlen]
  have houter : ∀ (k : ℕ) (is : List ℕ) (acc : Int × Nat), 0 < acc.2 →
      qToR (is.foldl (fun s i => spQAdd s (job12PyInner i k tg)) acc) =
      qToR acc + (is.map (fun i =>
        ∑ j ∈ Finset.range 10,
          (((Data.profPow3.getD i []).getD j []).getD k 0 : ℝ) / (Data.profDen : ℝ) * (qToR tg) ^ j)).sum := by
    intro k is
    induction is with
    | nil => intro acc _; simp
    | cons i rest ih =>
      intro acc ha
      rw [List.foldl_cons, List.map_cons, List.sum_cons]
      have hin := job12PyInner_sound i k tg htg
      rw [ih _ (spQAdd_den_pos ha hin.1), qToR_spQAdd ha hin.1, hin.2]
      ring
  have hk_eq : ∀ k < 10, qToR ((job12Py tg).getD k (0, 1)) =
      ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10,
        (((Data.profPow3.getD i []).getD j []).getD k 0 : ℝ) / (Data.profDen : ℝ) * (qToR tg) ^ j := by
    intro k hk
    have hget : (job12Py tg).getD k (0, 1) =
        (List.range 10).foldl (fun s i => spQAdd s (job12PyInner i k tg)) (0, 1) := by
      unfold job12Py
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
    rw [hget, houter k (List.range 10) (0, 1) (by norm_num)]
    have hq0 : qToR (0, 1) = 0 := by simp [qToR]
    rw [hq0, zero_add]
    have hsum_eq : ∀ (n : ℕ) (f : ℕ → ℝ),
        ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
      intro n f; induction n with
      | zero => simp
      | succ n ih => simp [List.range_succ, ih, Finset.sum_range_succ]
    rw [hsum_eq]
  have ⟨hl0, hl12⟩ := profPow3_shape
  calc ∑ k ∈ Finset.range 10, qToR ((job12Py tg).getD k (0, 1)) * y ^ k
      = ∑ k ∈ Finset.range 10, ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10,
          (((Data.profPow3.getD i []).getD j []).getD k 0 : ℝ) / (Data.profDen : ℝ) *
          (qToR tg) ^ j * y ^ k := by
        apply Finset.sum_congr rfl; intro k hk
        rw [hk_eq k (Finset.mem_range.mp hk), Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_mul]
    _ = ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
          (((Data.profPow3.getD i []).getD j []).getD k 0 : ℝ) / (Data.profDen : ℝ) *
          (qToR tg) ^ j * y ^ k := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_comm]
    _ = evalPow3 Data.profPow3 1 (qToR tg) y / (Data.profDen : ℝ) := by
        unfold evalPow3; rw [hl0, Finset.sum_div]
        apply Finset.sum_congr rfl; intro i hi
        have hi' := Finset.mem_range.mp hi
        simp only [one_pow, mul_one]
        unfold evalPow2; rw [(hl12 i hi').1, Finset.sum_div]
        apply Finset.sum_congr rfl; intro j hj
        have hj' := Finset.mem_range.mp hj
        rw [mul_div_right_comm]
        unfold evalPow1; rw [(hl12 i hi').2 j hj', Finset.sum_div, Finset.sum_mul]
        apply Finset.sum_congr rfl; intro k _; ring

/-! ## 4. `checkJob12ExactLink` 的通用实数可靠性定理 -/

/-- `Job12Cert` 盒的纯有理结构与分母合法性（可对 `job1Certs`/`job2Certs` 用 `by decide` 一次核验）。 -/
def checkJob12Meta (g_val : Int × Nat) (b : Data.Job12Cert) : Bool :=
  let seg := Data.odeSegCerts.getD b.segIdx Data.odeSeg0
  let (cLo, cHi) := spCosBounds g_val g_val
  let (sLo, sHi) := spSinBounds g_val g_val
  let cl : Int × Nat := (cLo.1.getD 0 0, cLo.2)
  let ch : Int × Nat := (cHi.1.getD 0 0, cHi.2)
  let cg := spQMul (spQAdd cl ch) (1, 2)
  let z0 := spQSub g_val b.q1
  let z1 := spQSub g_val b.q0
  (g_val.2 > 0) && (g_val.1.natAbs ≤ g_val.2) &&
  (b.segIdx < Data.odeSegCerts.length) &&
  (seg.klbDen > 0) && (seg.g0.2 > 0) && (seg.g1.2 > 0) &&
  (seg.g0.1 * Int.ofNat seg.g1.2 < seg.g1.1 * Int.ofNat seg.g0.2) &&
  (b.q0.2 > 0) && (b.q1.2 > 0) && (b.y0.2 > 0) && (b.y1.2 > 0) &&
  (b.q0.1 * Int.ofNat b.q1.2 < b.q1.1 * Int.ofNat b.q0.2) &&
  (b.y0.1 * Int.ofNat b.y1.2 < b.y1.1 * Int.ofNat b.y0.2) &&
  (0 ≤ b.y0.1) && (b.y1.1 ≤ Int.ofNat b.y1.2) &&
  (spQLe seg.g0 z0) && (spQLe z1 seg.g1) &&
  (cLo.2 > 0) && (cHi.2 > 0) && (sLo.2 > 0) && (sHi.2 > 0) &&
  (spQLe cl ch) && (spQLe (sLo.1.getD 0 0, sLo.2) (sHi.1.getD 0 0, sHi.2)) &&
  (cg.1.natAbs ≤ cg.2) &&
  (2 ≤ (b.poly.getD 0 []).length) &&
  (b.poly.all (fun row => row.length ≤ (b.poly.getD 0 []).length))

/-- `Job12Cert` 所需的外部 ODE 下界与 trig 外包前提（不含目标不等式）。 -/
structure Job12Env (U : ℝ) (K0 : ℝ → ℝ) (g_val : Int × Nat) (b : Data.Job12Cert) : Prop where
  hU : U ∈ Icc UWideLo UWideHi
  hcos_g : let (cLo, cHi) := spCosBounds g_val g_val
           (cLo.1.getD 0 0 : ℝ) / (cLo.2 : ℝ) ≤ cos (qToR g_val) ∧
           cos (qToR g_val) ≤ (cHi.1.getD 0 0 : ℝ) / (cHi.2 : ℝ)
  hsin_g : let (sLo, sHi) := spSinBounds g_val g_val
           (sLo.1.getD 0 0 : ℝ) / (sLo.2 : ℝ) ≤ sin (qToR g_val) ∧
           sin (qToR g_val) ≤ (sHi.1.getD 0 0 : ℝ) / (sHi.2 : ℝ)
  hsin_q : ∀ q ∈ Icc (qToR b.q0) (qToR b.q1),
           let (sin_q, err_sq) := spSinQBound b.q0 b.q1
           |sin q - spEval sin_q ((q - qToR b.q0) / (qToR b.q1 - qToR b.q0))| ≤ qToR err_sq
  hcos_q : ∀ q ∈ Icc (qToR b.q0) (qToR b.q1),
           let (cos_q, err_cq) := spCosQBound b.q0 b.q1
           |cos q - spEval cos_q ((q - qToR b.q0) / (qToR b.q1 - qToR b.q0))| ≤ qToR err_cq
  hode : ∀ q ∈ Icc (qToR b.q0) (qToR b.q1),
           let seg := Data.odeSegCerts.getD b.segIdx Data.odeSeg0
           let z := qToR g_val - q
           spEval (spNorm (seg.klbNums, seg.klbDen))
             ((z - qToR seg.g0) / (qToR seg.g1 - qToR seg.g0)) ≤ K0 z

theorem lt_of_cross {a b : Int × Nat} (ha : 0 < a.2) (hb : 0 < b.2)
    (h : a.1 * Int.ofNat b.2 < b.1 * Int.ofNat a.2) : qToR a < qToR b := by
  unfold qToR
  rw [div_lt_div_iff₀ (Nat.cast_pos.mpr ha) (Nat.cast_pos.mpr hb)]
  have := (Int.cast_lt (R := ℝ)).mpr h
  simpa [Int.ofNat_eq_natCast] using this

theorem spSinQBound_den_pos {q0 q1 : Int × Nat} (hq0 : 0 < q0.2) (hq1 : 0 < q1.2) :
    0 < (spSinQBound q0 q1).1.2 ∧ 0 < (spSinQBound q0 q1).2.2 := by
  unfold spSinQBound
  have hdq := spQSub_den_pos hq1 hq0
  have hqsl : 0 < (spNorm ([q0.1 * Int.ofNat (spQSub q1 q0).2, (spQSub q1 q0).1 * Int.ofNat q0.2], q0.2 * (spQSub q1 q0).2)).2 :=
    spNorm_den_pos (a := ([q0.1 * Int.ofNat (spQSub q1 q0).2, (spQSub q1 q0).1 * Int.ofNat q0.2], q0.2 * (spQSub q1 q0).2))
      (Nat.mul_pos hq0 hdq)
  have hq3 := spMul_den_pos (spMul_den_pos hqsl hqsl) hqsl
  have hm : 0 < (if q0.1.natAbs * q1.2 ≥ q1.1.natAbs * q0.2
      then (Int.ofNat q0.1.natAbs, q0.2) else (Int.ofNat q1.1.natAbs, q1.2)).2 := by
    split_ifs <;> assumption
  exact ⟨spSub_den_pos hqsl (spScale_den_pos (by norm_num) hq3),
    spQMul_den_pos (pow_pos hm 5) (by norm_num)⟩

theorem spCosQBound_den_pos {q0 q1 : Int × Nat} (hq0 : 0 < q0.2) (hq1 : 0 < q1.2) :
    0 < (spCosQBound q0 q1).1.2 ∧ 0 < (spCosQBound q0 q1).2.2 := by
  unfold spCosQBound
  have hdq := spQSub_den_pos hq1 hq0
  have hqsl : 0 < (spNorm ([q0.1 * Int.ofNat (spQSub q1 q0).2, (spQSub q1 q0).1 * Int.ofNat q0.2], q0.2 * (spQSub q1 q0).2)).2 :=
    spNorm_den_pos (a := ([q0.1 * Int.ofNat (spQSub q1 q0).2, (spQSub q1 q0).1 * Int.ofNat q0.2], q0.2 * (spQSub q1 q0).2))
      (Nat.mul_pos hq0 hdq)
  have hq2 := spMul_den_pos hqsl hqsl
  have hq4 := spMul_den_pos hq2 hq2
  have hm : 0 < (if q0.1.natAbs * q1.2 ≥ q1.1.natAbs * q0.2
      then (Int.ofNat q0.1.natAbs, q0.2) else (Int.ofNat q1.1.natAbs, q1.2)).2 := by
    split_ifs <;> assumption
  exact ⟨spAdd_den_pos (spSub_den_pos (a := spConst 1 1) (by norm_num [spConst])
        (spScale_den_pos (c := 1) (cd := 2) (by norm_num) hq2))
      (spScale_den_pos (c := 1) (cd := 24) (by norm_num) hq4),
    spQMul_den_pos (pow_pos hm 6) (by norm_num)⟩

def checkJob12Spec (g_val : Int × Nat) (b : Data.Job12Cert) : Bool :=
  let seg := Data.odeSegCerts.getD b.segIdx Data.odeSeg0
  let tg := spQMul g_val (invL0Num, invL0Den)
  let P_y := job12Py tg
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
  let y_lin : SP1 := spNorm ([y0.1 * Int.ofNat dy.2, dy.1 * Int.ofNat y0.2], y0.2 * dy.2)
  let (By0, _) := P_y.foldl (fun (acc, cur) c =>
    (spAdd acc (spScale c.1 c.2 cur), spMul cur y_lin)) (spConst 0 1, spConst 1 1)
  let By := spMul By0 (spSub (spConst 1 1) (spMul y_lin y_lin))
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

theorem checkJob12ExactLink_eq_spec (g_val : Int × Nat) (b : Data.Job12Cert) :
    checkJob12ExactLink g_val b = checkJob12Spec g_val b := rfl

structure Job12Meta (g_val : Int × Nat) (b : Data.Job12Cert) : Prop where
  hgD : 0 < g_val.2
  hgAbs : g_val.1.natAbs ≤ g_val.2
  hklbD : 0 < (Data.odeSegCerts.getD b.segIdx Data.odeSeg0).klbDen
  hsg0D : 0 < (Data.odeSegCerts.getD b.segIdx Data.odeSeg0).g0.2
  hsg1D : 0 < (Data.odeSegCerts.getD b.segIdx Data.odeSeg0).g1.2
  hsgLt : (Data.odeSegCerts.getD b.segIdx Data.odeSeg0).g0.1 *
      Int.ofNat (Data.odeSegCerts.getD b.segIdx Data.odeSeg0).g1.2 <
      (Data.odeSegCerts.getD b.segIdx Data.odeSeg0).g1.1 *
      Int.ofNat (Data.odeSegCerts.getD b.segIdx Data.odeSeg0).g0.2
  hq0D : 0 < b.q0.2
  hq1D : 0 < b.q1.2
  hy0D : 0 < b.y0.2
  hy1D : 0 < b.y1.2
  hqLt : b.q0.1 * Int.ofNat b.q1.2 < b.q1.1 * Int.ofNat b.q0.2
  hyLt : b.y0.1 * Int.ofNat b.y1.2 < b.y1.1 * Int.ofNat b.y0.2
  hy0NN : 0 ≤ b.y0.1
  hy1LE : b.y1.1 ≤ Int.ofNat b.y1.2
  hcLoD : 0 < (spCosBounds g_val g_val).1.2
  hcHiD : 0 < (spCosBounds g_val g_val).2.2
  hsLoD : 0 < (spSinBounds g_val g_val).1.2
  hsHiD : 0 < (spSinBounds g_val g_val).2.2
  hcgAbs : (spQMul (spQAdd ((spCosBounds g_val g_val).1.1.getD 0 0, (spCosBounds g_val g_val).1.2)
      ((spCosBounds g_val g_val).2.1.getD 0 0, (spCosBounds g_val g_val).2.2)) (1, 2)).1.natAbs ≤
      (spQMul (spQAdd ((spCosBounds g_val g_val).1.1.getD 0 0, (spCosBounds g_val g_val).1.2)
      ((spCosBounds g_val g_val).2.1.getD 0 0, (spCosBounds g_val g_val).2.2)) (1, 2)).2
  hny2 : 2 ≤ (b.poly.getD 0 []).length
  hrowLen : ∀ row ∈ b.poly, row.length ≤ (b.poly.getD 0 []).length

theorem job12Meta_of_check {g_val : Int × Nat} {b : Data.Job12Cert}
    (h : checkJob12Meta g_val b = true) : Job12Meta g_val b := by
  unfold checkJob12Meta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
         h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.1.2,
         h.1.1.1.1.1.1.2,
         h.1.1.1.1.1.2,
         h.1.1.2,
         h.1.2,
         h.2⟩

theorem job12_error_bound_real
    {U UQ UErr cg sg sinq err_g0 err_sq err_P err_cq err_tot Pprof Py cosq klbq g q y : ℝ}
    {K0gq : ℝ → ℝ}
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hUQ_nn : 0 ≤ UQ) (hcg_abs : |cg| ≤ 1)
    (hP_err : |Pprof - Py| ≤ err_P)
    (hcos_g_err : |cos g - cg| ≤ err_g0)
    (hsin_g_err : |sin g - sg| ≤ err_g0)
    (hU_err : |U - UQ| ≤ UErr)
    (hsin_q_err : |sin q - sinq| ≤ err_sq)
    (hcos_q_err : |cos q - cosq| ≤ err_cq)
    (hklb : klbq ≤ Kbar K0gq (g - q))
    (herr_tot_eq : err_tot = err_P + err_cq + UQ * (2 * err_g0 + err_sq) + 2 * UErr) :
    -((1 - y ^ 2) * Py) + klbq + (1 - err_tot) - cosq - y * (1 + UQ * sg) + UQ * cg * y * sinq ≤
      (Kbar K0gq (g - q) + U * cos g * y * sin q + (1 - cos q)) -
      (y * (1 + U * sin g) + (1 - y ^ 2) * Pprof) := by
  have h1y2_nn : 0 ≤ 1 - y ^ 2 := by nlinarith only [hy0, hy1]
  have h1y2_le : 1 - y ^ 2 ≤ 1 := by nlinarith only [hy0, hy1]
  have heP : (1 - y ^ 2) * (Pprof - Py) ≤ err_P := by
    have hpos_err : 0 ≤ err_P := (abs_nonneg _).trans hP_err
    have hle_err : Pprof - Py ≤ err_P := (abs_le.mp hP_err).2
    nlinarith only [hle_err, hpos_err, h1y2_nn, h1y2_le]
  have heC : cos q - cosq ≤ err_cq := (abs_le.mp hcos_q_err).2
  have hUErr_nn : 0 ≤ UErr := (abs_nonneg _).trans hU_err
  have herrg0_nn : 0 ≤ err_g0 := (abs_nonneg _).trans hcos_g_err
  have herrsq_nn : 0 ≤ err_sq := (abs_nonneg _).trans hsin_q_err
  have he_sg : y * (U * sin g - UQ * sg) ≤ UQ * err_g0 + UErr := by
    have h1 : |U * sin g - UQ * sg| ≤ UQ * err_g0 + UErr := by
      have hsp : U * sin g - UQ * sg = UQ * (sin g - sg) + (U - UQ) * sin g := by ring
      rw [hsp]
      calc |UQ * (sin g - sg) + (U - UQ) * sin g|
          ≤ |UQ * (sin g - sg)| + |(U - UQ) * sin g| := abs_add_le _ _
        _ = UQ * |sin g - sg| + |U - UQ| * |sin g| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hUQ_nn]
        _ ≤ UQ * err_g0 + UErr * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hsin_g_err hUQ_nn)
              (mul_le_mul hU_err (abs_sin_le_one g) (abs_nonneg _) hUErr_nn)
        _ = UQ * err_g0 + UErr := by ring
    have h2 := (abs_le.mp h1).2
    have hnn : 0 ≤ UQ * err_g0 + UErr := (abs_nonneg _).trans h1
    nlinarith only [hy0, hy1, h2, hnn]
  have he_sq : y * (U * cos g * sin q - UQ * cg * sinq) ≥ -(UQ * (err_g0 + err_sq) + UErr) := by
    have h1 : |U * cos g * sin q - UQ * cg * sinq| ≤ UQ * (err_g0 + err_sq) + UErr := by
      have hsp : U * cos g * sin q - UQ * cg * sinq =
          (U - UQ) * (cos g * sin q) + UQ * ((cos g - cg) * sin q) +
          UQ * (cg * (sin q - sinq)) := by ring
      rw [hsp]
      have hcgsq : |cos g * sin q| ≤ 1 := by
        rw [abs_mul]; nlinarith only [abs_cos_le_one g, abs_sin_le_one q, abs_nonneg (cos g), abs_nonneg (sin q)]
      have ht1 : |U - UQ| * |cos g * sin q| ≤ UErr * 1 :=
        mul_le_mul hU_err hcgsq (abs_nonneg _) hUErr_nn
      have ht2 : UQ * (|cos g - cg| * |sin q|) ≤ UQ * (err_g0 * 1) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hcos_g_err (abs_sin_le_one q) (abs_nonneg _) herrg0_nn) hUQ_nn
      have ht3 : UQ * (|cg| * |sin q - sinq|) ≤ UQ * (1 * err_sq) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hcg_abs hsin_q_err (abs_nonneg _) zero_le_one) hUQ_nn
      calc |(U - UQ) * (cos g * sin q) + UQ * ((cos g - cg) * sin q) + UQ * (cg * (sin q - sinq))|
          ≤ |(U - UQ) * (cos g * sin q)| + |UQ * ((cos g - cg) * sin q)| + |UQ * (cg * (sin q - sinq))| :=
              (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = |U - UQ| * |cos g * sin q| + UQ * (|cos g - cg| * |sin q|) + UQ * (|cg| * |sin q - sinq|) := by
              simp only [abs_mul, abs_of_nonneg hUQ_nn]
        _ ≤ UErr * 1 + UQ * (err_g0 * 1) + UQ * (1 * err_sq) := add_le_add (add_le_add ht1 ht2) ht3
        _ = UQ * (err_g0 + err_sq) + UErr := by ring
    have h2 := (abs_le.mp h1).1
    have hnn : 0 ≤ UQ * (err_g0 + err_sq) + UErr := (abs_nonneg _).trans h1
    nlinarith only [hy0, hy1, h2, hnn]
  have hre : (Kbar K0gq (g - q) + U * cos g * y * sin q + (1 - cos q)) -
      (y * (1 + U * sin g) + (1 - y ^ 2) * Pprof) -
      (-((1 - y ^ 2) * Py) + klbq + (1 - err_tot) - cosq - y * (1 + UQ * sg) + UQ * cg * y * sinq) =
      (Kbar K0gq (g - q) - klbq) +
      (err_P - (1 - y ^ 2) * (Pprof - Py)) +
      (err_cq - (cos q - cosq)) +
      ((UQ * err_g0 + UErr) - y * (U * sin g - UQ * sg)) +
      ((UQ * (err_g0 + err_sq) + UErr) + y * (U * cos g * sin q - UQ * cg * sinq)) := by
    rw [herr_tot_eq]; ring
  linarith only [hre, hklb, heP, heC, he_sg, he_sq]

theorem job12_poly_sum_le
    {poly : List (List Int)} {scale : Nat} {By klb_q cos_q sin_q : SP1}
    {y0 dy UQ cg sg err_tot : Int × Nat} {s t y : ℝ}
    (hscale : 0 < scale) (hByD : 0 < By.2) (hklbD : 0 < klb_q.2)
    (hcosD : 0 < cos_q.2) (hsinD : 0 < sin_q.2)
    (hy0D : 0 < y0.2) (hdyD : 0 < dy.2)
    (hUQD : 0 < UQ.2) (hcgD : 0 < cg.2) (hsgD : 0 < sg.2) (herrD : 0 < err_tot.2)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hy_eq : y = qToR y0 + qToR dy * t)
    (hny2 : 2 ≤ (poly.getD 0 []).length)
    (hrowLen : ∀ row ∈ poly, row.length ≤ (poly.getD 0 []).length)
    (hpoly_ne : 0 < poly.length)
    (hcoeff : ∀ a < max poly.length (max klb_q.1.length (max cos_q.1.length sin_q.1.length)),
      ∀ k < max ((poly.getD 0 []).length) By.1.length,
        spQLe ((poly.getD a []).getD k 0, scale)
          (spQAdd (spQAdd (spQAdd (spQAdd (spQAdd
            (if a == 0 then (-By.1.getD k 0, By.2) else (0, 1))
            (if k == 0 then (klb_q.1.getD a 0, klb_q.2) else (0, 1)))
            (if a == 0 && k == 0 then spQSub (1, 1) err_tot else (0, 1)))
            (if k == 0 then (-cos_q.1.getD a 0, cos_q.2) else (0, 1)))
            (if a == 0 then spQMul (-(if k == 0 then y0 else if k == 1 then dy else (0, 1)).1,
              (if k == 0 then y0 else if k == 1 then dy else (0, 1)).2)
              (spQAdd (1, 1) (spQMul UQ sg)) else (0, 1)))
            (spQMul (spQMul UQ cg)
              (spQMul (if k == 0 then y0 else if k == 1 then dy else (0, 1))
                (sin_q.1.getD a 0, sin_q.2)))) = true) :
    evalPow2 poly s t / (scale : ℝ) ≤
      -spEval By t + spEval klb_q s + (1 - qToR err_tot) - spEval cos_q s -
      y * (1 + qToR UQ * qToR sg) + qToR UQ * qToR cg * y * spEval sin_q s := by
  set nq := max poly.length (max klb_q.1.length (max cos_q.1.length sin_q.1.length))
  set ny := max ((poly.getD 0 []).length) By.1.length
  have hnq_pos : 0 < nq := lt_of_lt_of_le hpoly_ne (le_max_left _ _)
  have hny_ge2 : 2 ≤ ny := hny2.trans (le_max_left _ _)
  have hpoly_eq : evalPow2 poly s t / (scale : ℝ) =
      ∑ a ∈ Finset.range nq, ∑ k ∈ Finset.range ny,
        qToR (((poly.getD a []).getD k 0), scale) * t ^ k * s ^ a := by
    unfold evalPow2
    rw [Finset.sum_div]
    have houter_sub : ∑ a ∈ Finset.range poly.length, evalPow1 (poly.getD a []) t * s ^ a / (scale : ℝ) =
        ∑ a ∈ Finset.range nq, evalPow1 (poly.getD a []) t * s ^ a / (scale : ℝ) := by
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) ?_
      intro a _ ha
      have hge : poly.length ≤ a := by simpa [Finset.mem_range] using ha
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, evalPow1]
    rw [houter_sub]
    apply Finset.sum_congr rfl; intro a _
    have hlen_a : (poly.getD a []).length ≤ ny := by
      by_cases ha : a < poly.length
      · have hmem : poly[a] ∈ poly := List.getElem_mem ha
        have h1 := hrowLen poly[a] hmem
        have h2 : poly.getD a [] = poly[a] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha]
        rw [h2]; exact h1.trans (le_max_left _ _)
      · have hge : poly.length ≤ a := Nat.le_of_not_lt ha
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    rw [evalPow1_eq_sum_of_le (poly.getD a []) hlen_a t, Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl; intro k _
    unfold qToR; ring
  have hcoeff_R : ∀ a ∈ Finset.range nq, ∀ k ∈ Finset.range ny,
      qToR (((poly.getD a []).getD k 0), scale) ≤
        (if a = 0 then -((By.1.getD k 0 : ℝ) / (By.2 : ℝ)) else 0) +
        (if k = 0 then (klb_q.1.getD a 0 : ℝ) / (klb_q.2 : ℝ) else 0) +
        (if a = 0 ∧ k = 0 then 1 - qToR err_tot else 0) +
        (if k = 0 then -((cos_q.1.getD a 0 : ℝ) / (cos_q.2 : ℝ)) else 0) +
        (if a = 0 then -(if k = 0 then qToR y0 else if k = 1 then qToR dy else 0) * (1 + qToR UQ * qToR sg) else 0) +
        qToR UQ * qToR cg * (if k = 0 then qToR y0 else if k = 1 then qToR dy else 0) * ((sin_q.1.getD a 0 : ℝ) / (sin_q.2 : ℝ)) := by
    intro a ha k hk
    have hck := hcoeff a (Finset.mem_range.mp ha) k (Finset.mem_range.mp hk)
    set y_k : Int × Nat := if k == 0 then y0 else if k == 1 then dy else (0, 1)
    have hykD : 0 < y_k.2 := by dsimp [y_k]; split_ifs <;> first | assumption | norm_num
    have ht_ByD : 0 < (if a == 0 then (-By.1.getD k 0, By.2) else (0, 1)).2 := by
      split_ifs <;> first | assumption | norm_num
    have ht_klbD : 0 < (if k == 0 then (klb_q.1.getD a 0, klb_q.2) else (0, 1)).2 := by
      split_ifs <;> first | assumption | norm_num
    have ht_cD : 0 < (if a == 0 && k == 0 then spQSub (1, 1) err_tot else (0, 1)).2 := by
      split_ifs
      · exact spQSub_den_pos (by norm_num) herrD
      · norm_num
    have ht_cosD : 0 < (if k == 0 then (-cos_q.1.getD a 0, cos_q.2) else (0, 1)).2 := by
      split_ifs <;> first | assumption | norm_num
    have ht_ygD : 0 < (if a == 0 then spQMul (-y_k.1, y_k.2) (spQAdd (1, 1) (spQMul UQ sg)) else (0, 1)).2 := by
      split_ifs
      · exact spQMul_den_pos hykD (spQAdd_den_pos (by norm_num) (spQMul_den_pos hUQD hsgD))
      · norm_num
    have ht_sinD : 0 < (spQMul (spQMul UQ cg) (spQMul y_k (sin_q.1.getD a 0, sin_q.2))).2 :=
      spQMul_den_pos (spQMul_den_pos hUQD hcgD) (spQMul_den_pos hykD hsinD)
    have hs1_d := spQAdd_den_pos ht_ByD ht_klbD
    have hs2_d := spQAdd_den_pos hs1_d ht_cD
    have hs3_d := spQAdd_den_pos hs2_d ht_cosD
    have hs4_d := spQAdd_den_pos hs3_d ht_ygD
    have hfij_d := spQAdd_den_pos hs4_d ht_sinD
    have hle := qToR_le_of_spQLe hscale hfij_d hck
    rw [qToR_spQAdd hs4_d ht_sinD, qToR_spQAdd hs3_d ht_ygD, qToR_spQAdd hs2_d ht_cosD,
        qToR_spQAdd hs1_d ht_cD, qToR_spQAdd ht_ByD ht_klbD] at hle
    have eBy : qToR (if a == 0 then (-By.1.getD k 0, By.2) else (0, 1)) =
        if a = 0 then -((By.1.getD k 0 : ℝ) / (By.2 : ℝ)) else 0 := by
      by_cases h : a = 0
      · simp [h, qToR, neg_div]
      · simp [h, qToR]
    have eklb : qToR (if k == 0 then (klb_q.1.getD a 0, klb_q.2) else (0, 1)) =
        if k = 0 then (klb_q.1.getD a 0 : ℝ) / (klb_q.2 : ℝ) else 0 := by
      by_cases h : k = 0 <;> simp [h, qToR]
    have ec : qToR (if a == 0 && k == 0 then spQSub (1, 1) err_tot else (0, 1)) =
        if a = 0 ∧ k = 0 then 1 - qToR err_tot else 0 := by
      by_cases h : a = 0 ∧ k = 0
      · simp only [h.1, h.2, beq_self_eq_true, Bool.and_self, ↓reduceIte, and_self]
        rw [qToR_spQSub (by norm_num) herrD]; simp [qToR]
      · have hf : (a == 0 && k == 0) = false := by
          by_cases ha0 : a = 0 <;> by_cases hk0 : k = 0 <;> simp_all
        simp [h, hf, qToR]
    have ecos : qToR (if k == 0 then (-cos_q.1.getD a 0, cos_q.2) else (0, 1)) =
        if k = 0 then -((cos_q.1.getD a 0 : ℝ) / (cos_q.2 : ℝ)) else 0 := by
      by_cases h : k = 0
      · simp [h, qToR, neg_div]
      · simp [h, qToR]
    have eyk : qToR y_k = if k = 0 then qToR y0 else if k = 1 then qToR dy else 0 := by
      dsimp [y_k]
      by_cases h0 : k = 0
      · simp [h0]
      · by_cases h1 : k = 1 <;> simp [h0, h1, qToR]
    have eyg : qToR (if a == 0 then spQMul (-y_k.1, y_k.2) (spQAdd (1, 1) (spQMul UQ sg)) else (0, 1)) =
        if a = 0 then -qToR y_k * (1 + qToR UQ * qToR sg) else 0 := by
      by_cases h : a = 0
      · simp only [h, beq_self_eq_true, ↓reduceIte]
        rw [qToR_spQMul (a := (-y_k.1, y_k.2)) (b := spQAdd (1, 1) (spQMul UQ sg))
              hykD (spQAdd_den_pos (by norm_num) (spQMul_den_pos hUQD hsgD)),
            qToR_spQAdd (a := (1, 1)) (b := spQMul UQ sg)
              (by norm_num) (spQMul_den_pos hUQD hsgD),
            qToR_spQMul (a := UQ) (b := sg) hUQD hsgD]
        unfold qToR; push_cast; ring
      · simp [h, qToR]
    have esin : qToR (spQMul (spQMul UQ cg) (spQMul y_k (sin_q.1.getD a 0, sin_q.2))) =
        qToR UQ * qToR cg * qToR y_k * ((sin_q.1.getD a 0 : ℝ) / (sin_q.2 : ℝ)) := by
      rw [qToR_spQMul (spQMul_den_pos hUQD hcgD) (spQMul_den_pos hykD hsinD),
          qToR_spQMul hUQD hcgD, qToR_spQMul hykD hsinD]
      unfold qToR; ring
    rw [eBy, eklb, ec, ecos, eyg, esin, eyk] at hle
    exact hle
  have hsum_le := Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hcoeff_R a ha k hk) (pow_nonneg ht0 k))
      (pow_nonneg hs0 a)
  rw [hpoly_eq]
  refine hsum_le.trans ?_
  have hny0 : 0 < ny := by omega
  have hterm_By : ∑ a ∈ Finset.range nq, ∑ k ∈ Finset.range ny,
      (if a = 0 then -((By.1.getD k 0 : ℝ) / (By.2 : ℝ)) else 0) * t ^ k * s ^ a = -spEval By t := by
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte, pow_zero, mul_one]
      unfold spEval
      rw [evalPow1_eq_sum_of_le By.1 (le_max_right _ _) t, Finset.sum_div, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro k _; ring
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_range.mpr hnq_pos) h
  have hterm_klb : ∑ a ∈ Finset.range nq, ∑ k ∈ Finset.range ny,
      (if k = 0 then (klb_q.1.getD a 0 : ℝ) / (klb_q.2 : ℝ) else 0) * t ^ k * s ^ a = spEval klb_q s := by
    have hinner : ∀ a, ∑ k ∈ Finset.range ny,
        (if k = 0 then (klb_q.1.getD a 0 : ℝ) / (klb_q.2 : ℝ) else 0) * t ^ k * s ^ a =
        (klb_q.1.getD a 0 : ℝ) / (klb_q.2 : ℝ) * s ^ a := by
      intro a; rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_range.mpr hny0) h
    simp_rw [hinner]
    unfold spEval
    have hlen : klb_q.1.length ≤ nq := (le_max_left _ _).trans (le_max_right _ _)
    rw [evalPow1_eq_sum_of_le klb_q.1 hlen s, Finset.sum_div]
    apply Finset.sum_congr rfl; intro a _; ring
  have hterm_c : ∑ a ∈ Finset.range nq, ∑ k ∈ Finset.range ny,
      (if a = 0 ∧ k = 0 then 1 - qToR err_tot else 0) * t ^ k * s ^ a = 1 - qToR err_tot := by
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_range.mpr hny0) h
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_range.mpr hnq_pos) h
  have hterm_cos : ∑ a ∈ Finset.range nq, ∑ k ∈ Finset.range ny,
      (if k = 0 then -((cos_q.1.getD a 0 : ℝ) / (cos_q.2 : ℝ)) else 0) * t ^ k * s ^ a = -spEval cos_q s := by
    have hinner : ∀ a, ∑ k ∈ Finset.range ny,
        (if k = 0 then -((cos_q.1.getD a 0 : ℝ) / (cos_q.2 : ℝ)) else 0) * t ^ k * s ^ a =
        -((cos_q.1.getD a 0 : ℝ) / (cos_q.2 : ℝ) * s ^ a) := by
      intro a; rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_range.mpr hny0) h
    simp_rw [hinner, Finset.sum_neg_distrib]
    unfold spEval
    have hlen : cos_q.1.length ≤ nq := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [evalPow1_eq_sum_of_le cos_q.1 hlen s, Finset.sum_div]
    congr 1; apply Finset.sum_congr rfl; intro a _; ring
  have hsum_yk : ∑ k ∈ Finset.range ny,
      (if k = 0 then qToR y0 else if k = 1 then qToR dy else 0) * t ^ k = y := by
    have h0 : 0 ∈ Finset.range ny := Finset.mem_range.mpr (by omega)
    have h1 : 1 ∈ Finset.range ny := Finset.mem_range.mpr (by omega)
    have hsplit : ∑ k ∈ Finset.range ny,
        (if k = 0 then qToR y0 else if k = 1 then qToR dy else 0) * t ^ k =
        qToR y0 * t ^ 0 + qToR dy * t ^ 1 := by
      rw [← Finset.add_sum_erase _ _ h0]
      have h1' : 1 ∈ (Finset.range ny).erase 0 := Finset.mem_erase.mpr ⟨by norm_num, h1⟩
      rw [← Finset.add_sum_erase _ _ h1']
      have hrest : ∑ k ∈ ((Finset.range ny).erase 0).erase 1,
          (if k = 0 then qToR y0 else if k = 1 then qToR dy else 0) * t ^ k = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        have hk1 : k ≠ 1 := (Finset.mem_erase.mp hk).1
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [hk0, hk1]
      rw [hrest]; simp
    rw [hsplit, pow_zero, pow_one, mul_one, ← hy_eq]
  have hterm_yg : ∑ a ∈ Finset.range nq, ∑ k ∈ Finset.range ny,
      (if a = 0 then -(if k = 0 then qToR y0 else if k = 1 then qToR dy else 0) * (1 + qToR UQ * qToR sg) else 0) * t ^ k * s ^ a =
      -(y * (1 + qToR UQ * qToR sg)) := by
    rw [Finset.sum_eq_single 0]
    · simp only [↓reduceIte, pow_zero, mul_one]
      calc ∑ k ∈ Finset.range ny,
            -(if k = 0 then qToR y0 else if k = 1 then qToR dy else 0) * (1 + qToR UQ * qToR sg) * t ^ k
          = -((∑ k ∈ Finset.range ny,
              (if k = 0 then qToR y0 else if k = 1 then qToR dy else 0) * t ^ k) * (1 + qToR UQ * qToR sg)) := by
            rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro k _; ring
        _ = -(y * (1 + qToR UQ * qToR sg)) := by rw [hsum_yk]
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_range.mpr hnq_pos) h
  have hterm_sin : ∑ a ∈ Finset.range nq, ∑ k ∈ Finset.range ny,
      (qToR UQ * qToR cg * (if k = 0 then qToR y0 else if k = 1 then qToR dy else 0) *
        ((sin_q.1.getD a 0 : ℝ) / (sin_q.2 : ℝ))) * t ^ k * s ^ a =
      qToR UQ * qToR cg * y * spEval sin_q s := by
    have hinner : ∀ a, ∑ k ∈ Finset.range ny,
        (qToR UQ * qToR cg * (if k = 0 then qToR y0 else if k = 1 then qToR dy else 0) *
          ((sin_q.1.getD a 0 : ℝ) / (sin_q.2 : ℝ))) * t ^ k * s ^ a =
        qToR UQ * qToR cg * y * (((sin_q.1.getD a 0 : ℝ) / (sin_q.2 : ℝ)) * s ^ a) := by
      intro a
      calc ∑ k ∈ Finset.range ny,
            (qToR UQ * qToR cg * (if k = 0 then qToR y0 else if k = 1 then qToR dy else 0) *
              ((sin_q.1.getD a 0 : ℝ) / (sin_q.2 : ℝ))) * t ^ k * s ^ a
          = (qToR UQ * qToR cg * (∑ k ∈ Finset.range ny,
              (if k = 0 then qToR y0 else if k = 1 then qToR dy else 0) * t ^ k)) *
            (((sin_q.1.getD a 0 : ℝ) / (sin_q.2 : ℝ)) * s ^ a) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            apply Finset.sum_congr rfl; intro k _; ring
        _ = qToR UQ * qToR cg * y * (((sin_q.1.getD a 0 : ℝ) / (sin_q.2 : ℝ)) * s ^ a) := by
            rw [hsum_yk]
    simp_rw [hinner, ← Finset.mul_sum]
    unfold spEval
    have hlen : sin_q.1.length ≤ nq := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    rw [evalPow1_eq_sum_of_le sin_q.1 hlen s, Finset.sum_div]
    congr 1; apply Finset.sum_congr rfl; intro a _; ring
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hterm_By, hterm_klb, hterm_c, hterm_cos, hterm_yg, hterm_sin]
  linarith

end
end DT.Lean20G
