import Lean18J

/-!
# Lean20F：上界接缝三角多项式（`spCosBounds`/`spSinBounds`/`spSinQBound`/`spCosQBound`）实数可靠性

在独立命名空间 `DT.Lean20F` 下，基于 `Lean18J` 与 `Lean17J`/`Lean17JData`（全部只读），
证明上界接缝证书中用到的全部三角多项式包围函数的实数可靠性，直接供 ODE 验证（E 组）
与 Bernstein 接缝逻辑（G 组）复用。零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。

主要结果：
1. **有理数对（`Int × Nat`）运算可靠性**：
   `spQAdd_den_pos`、`qVal_spQAdd`、`spQSub_den_pos`、`qVal_spQSub`、
   `spQMul_den_pos`、`qVal_spQMul`、`spQLe_iff`。
2. **`g` 方向 7/9/8/10 阶三角包围（优先项）**：
   - `spEval_zero`（对齐 `checkJob12ExactLink`/`checkJob3ExactLink`/`checkJob0ExactLink` 中取首项 `(p.1.getD 0 0, p.2)` 的做法）
   - `spCosBounds_sound`（去除 `Lean18J.spCosBounds_sound` 中冗余严格不等式 `_hlt`，覆盖退化点 `g0 = g1`）
   - `spSinBounds_sound`（完整覆盖全部三个分支：`g1 ≤ 0`、`g0 ≥ 0` 以及跨零区间 `g0 < 0 < g1`）
   - `spTrigMidpoint_sound`（对齐 `cg`/`sg`/`ec`/`es`/`err_g0` 中点与半径误差界）
3. **`q` 方向 3/4 阶三角包围**：
   - `spSinQBound_sound`、`spCosQBound_sound`
   - 推论：双侧多项式夹逼 `spEval p s - qVal err ≤ sin q ≤ spEval p s + qVal err`（`cos` 同理）。
4. **围绕 `gm` 的 4 阶泰勒展开与 `err_gt` 可靠性**：
   - `abs_sin_sub_sinT4_le`、`abs_cos_sub_cosT4_le`
   - `abs_sin_sub_sinT4Approx_le`、`abs_cos_sub_cosT4Approx_le`、`errGt_sound`（匹配 `checkJob3ExactLink` 与 `checkJob0ExactLink` 中的 `err_gt`）
   - `buildBivarPows_sound`、`eval_sinG_eq`、`eval_cosG_eq`（将 `Upow` 系数表精确回连至 `sinT4Approx`/`cosT4Approx`）
5. **`Lean17JData` 真实输入范围实例化**：
   - `odeSegCerts_trig_sound`（全部 10 段，含跨零的 `odeSeg6`）
   - `job1_g_trig_sound`、`job2_g_trig_sound`、`job1Certs_q_trig_sound`、`job2Certs_q_trig_sound`、`job3Certs_trig_sound`、`job0Certs_trig_sound`
   - 涵盖 `g_val = -837/1000`、`g_val = 55/100`、全部 `gm`、`rad_g`、`q ∈ [q0, q1] ⊆ [-0.042, 0.042]` 与 `g ∈ [g0, g1]`。
-/

namespace DT.Lean20F

open Set Real
open DT.Lean17J
open DT.Lean17J.Data
open DT.Lean18J

noncomputable section

/-! ## 1. 有理数对 `Int × Nat` 与 `SP1` 求值辅助引理 -/

/-- `Int × Nat` 表示的实数值。 -/
def qVal (x : Int × Nat) : ℝ := (x.1 : ℝ) / (x.2 : ℝ)

@[simp] theorem evalPow1_zero (ps : List Int) : evalPow1 ps 0 = (ps.getD 0 0 : ℝ) := by
  unfold evalPow1
  cases ps with
  | nil => simp
  | cons c rest =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp

@[simp] theorem spEval_zero (a : SP1) : spEval a 0 = qVal (a.1.getD 0 0, a.2) := by
  simp [spEval, qVal]

private theorem gcd_div_pos {a b : Nat} (ha : 0 < a) : 0 < a / Nat.gcd a b :=
  Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) (Nat.gcd_pos_of_pos_left b ha)

private theorem int_ediv_mul_cancel_of_nat_gcd (n : Int) (d : Nat) :
    let g := Nat.gcd d n.natAbs
    (n / Int.ofNat g) * Int.ofNat g = n := by
  intro g
  have hdvd : (Int.ofNat g) ∣ n := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right d n.natAbs)
  exact Int.ediv_mul_cancel hdvd

private theorem div_cancel_gcd_eq {n : Int} {d : Nat} (hd : 0 < d) :
    let g := Nat.gcd d n.natAbs
    qVal (if g ≤ 1 then (n, d) else (n / Int.ofNat g, d / g)) = (n : ℝ) / (d : ℝ) := by
  intro g
  by_cases hg : g ≤ 1
  · simp [hg, qVal]
  · simp only [hg, ↓reduceIte]
    have hg_pos : 0 < g := by omega
    have hdg_pos : 0 < d / g :=
      Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left d n.natAbs)) hg_pos
    unfold qVal
    have hdgR : ((d / g : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdg_pos.ne'
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hdm : d / g * g = d := Nat.div_mul_cancel (Nat.gcd_dvd_left d n.natAbs)
    have hdmR : ((d / g : Nat) : ℝ) * (g : ℝ) = (d : ℝ) := by exact_mod_cast hdm
    have hnm : (n / Int.ofNat g) * Int.ofNat g = n := int_ediv_mul_cancel_of_nat_gcd n d
    have hnmR : ((n / Int.ofNat g : Int) : ℝ) * (g : ℝ) = (n : ℝ) := by
      have := congrArg (fun x : Int => (x : ℝ)) hnm
      simpa [Int.ofNat_eq_natCast] using this
    rw [div_eq_div_iff hdgR hdR]
    calc ((n / Int.ofNat g : Int) : ℝ) * (d : ℝ)
        = ((n / Int.ofNat g : Int) : ℝ) * (((d / g : Nat) : ℝ) * (g : ℝ)) := by rw [hdmR]
      _ = (((n / Int.ofNat g : Int) : ℝ) * (g : ℝ)) * ((d / g : Nat) : ℝ) := by ring
      _ = (n : ℝ) * ((d / g : Nat) : ℝ) := by rw [hnmR]

theorem spQAdd_den_pos {a b : Int × Nat} (ha : 0 < a.2) (hb : 0 < b.2) :
    0 < (spQAdd a b).2 := by
  rcases a with ⟨n1, d1⟩; rcases b with ⟨n2, d2⟩; dsimp only at ha hb
  unfold spQAdd; dsimp only
  split_ifs with heq hg1 hg2
  · exact ha
  · exact Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left d1 (n1 + n2).natAbs)) (by omega)
  · have hg : 0 < Nat.gcd d1 d2 := Nat.gcd_pos_of_pos_left d2 ha
    exact Nat.mul_pos ha (Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right d1 d2)) hg)
  · have hg : 0 < Nat.gcd d1 d2 := Nat.gcd_pos_of_pos_left d2 ha
    have hd : 0 < d1 * (d2 / Nat.gcd d1 d2) :=
      Nat.mul_pos ha (Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right d1 d2)) hg)
    exact Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) (by omega)

theorem qVal_spQAdd {a b : Int × Nat} (ha : 0 < a.2) (hb : 0 < b.2) :
    qVal (spQAdd a b) = qVal a + qVal b := by
  rcases a with ⟨n1, d1⟩; rcases b with ⟨n2, d2⟩; dsimp only at ha hb
  unfold spQAdd
  by_cases heq : d1 = d2
  · subst heq
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [div_cancel_gcd_eq (n := n1 + n2) ha]
    unfold qVal; push_cast; ring
  · have hne : (d1 == d2) = false := by simp [heq]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    set g := Nat.gcd d1 d2
    set l1 := d2 / g; set l2 := d1 / g
    have hg : 0 < g := Nat.gcd_pos_of_pos_left d2 ha
    have hl1_pos : 0 < l1 := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right d1 d2)) hg
    have hl2_pos : 0 < l2 := Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left d1 d2)) hg
    have hd_pos : 0 < d1 * l1 := Nat.mul_pos ha hl1_pos
    set n := n1 * Int.ofNat l1 + n2 * Int.ofNat l2
    rw [div_cancel_gcd_eq (n := n) hd_pos]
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
    rw [Nat.cast_mul]
    have hnR : (n : ℝ) = (n1 : ℝ) * (l1 : ℝ) + (n2 : ℝ) * (l2 : ℝ) := by
      simp only [n]; push_cast; simp [Int.ofNat_eq_natCast]
    rw [hnR, add_div, hEqDR, ← hEqDR, mul_div_mul_right _ _ hl1R, hEqDR, mul_div_mul_right _ _ hl2R]
    rfl

theorem spQSub_den_pos {a b : Int × Nat} (ha : 0 < a.2) (hb : 0 < b.2) :
    0 < (spQSub a b).2 := spQAdd_den_pos ha hb

theorem qVal_spQSub {a b : Int × Nat} (ha : 0 < a.2) (hb : 0 < b.2) :
    qVal (spQSub a b) = qVal a - qVal b := by
  unfold spQSub
  rw [qVal_spQAdd ha (show 0 < (-b.1, b.2).2 from hb)]
  unfold qVal; push_cast; ring

theorem spQMul_den_pos {a b : Int × Nat} (ha : 0 < a.2) (hb : 0 < b.2) :
    0 < (spQMul a b).2 := by
  rcases a with ⟨n1, d1⟩; rcases b with ⟨n2, d2⟩; dsimp only at ha hb
  unfold spQMul; dsimp only
  have hd : 0 < d1 * d2 := Nat.mul_pos ha hb
  split_ifs with hg
  · exact hd
  · exact Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) (by omega)

theorem qVal_spQMul {a b : Int × Nat} (ha : 0 < a.2) (hb : 0 < b.2) :
    qVal (spQMul a b) = qVal a * qVal b := by
  rcases a with ⟨n1, d1⟩; rcases b with ⟨n2, d2⟩; dsimp only at ha hb
  unfold spQMul; dsimp only
  have hd : 0 < d1 * d2 := Nat.mul_pos ha hb
  rw [div_cancel_gcd_eq (n := n1 * n2) hd]
  unfold qVal; push_cast; rw [div_mul_div_comm]

theorem spQLe_iff {a b : Int × Nat} (ha : 0 < a.2) (hb : 0 < b.2) :
    spQLe a b = true ↔ qVal a ≤ qVal b := by
  unfold spQLe qVal
  have haR : (0 : ℝ) < (a.2 : ℝ) := Nat.cast_pos.mpr ha
  have hbR : (0 : ℝ) < (b.2 : ℝ) := Nat.cast_pos.mpr hb
  rw [div_le_div_iff₀ haR hbR, decide_eq_true_eq]
  constructor
  · intro h
    have hR : (a.1 * Int.ofNat b.2 : Int) ≤ b.1 * Int.ofNat a.2 := h
    have := (Int.cast_le (R := ℝ)).mpr hR
    simpa [Int.ofNat_eq_natCast] using this
  · intro h
    have hR : ((a.1 * Int.ofNat b.2 : Int) : ℝ) ≤ ((b.1 * Int.ofNat a.2 : Int) : ℝ) := by
      simpa [Int.ofNat_eq_natCast] using h
    exact (Int.cast_le (R := ℝ)).mp hR

/-- `|x|` 的 `Int × Nat` 上界构造（与 `spSinQBound`/`spCosQBound` 内部 `m` 完全一致）。 -/
private theorem q_abs_le_max {q0 q1 : Int × Nat} {s : ℝ}
    (hq0d : 0 < q0.2) (hq1d : 0 < q1.2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let q := qVal q0 + (qVal q1 - qVal q0) * s
    let m := if q0.1.natAbs * q1.2 ≥ q1.1.natAbs * q0.2
      then (Int.ofNat q0.1.natAbs, q0.2) else (Int.ofNat q1.1.natAbs, q1.2)
    0 < m.2 ∧ 0 ≤ qVal m ∧ |q| ≤ qVal m := by
  dsimp only
  set q := qVal q0 + (qVal q1 - qVal q0) * s
  have hq0_abs : |qVal q0| = (q0.1.natAbs : ℝ) / (q0.2 : ℝ) := by
    unfold qVal
    rw [abs_div, abs_of_pos (show (0 : ℝ) < (q0.2 : ℝ) from Nat.cast_pos.mpr hq0d)]
    congr 1
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hq1_abs : |qVal q1| = (q1.1.natAbs : ℝ) / (q1.2 : ℝ) := by
    unfold qVal
    rw [abs_div, abs_of_pos (show (0 : ℝ) < (q1.2 : ℝ) from Nat.cast_pos.mpr hq1d)]
    congr 1
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hcvx : |q| ≤ max |qVal q0| |qVal q1| := by
    have h1 : q = (1 - s) * qVal q0 + s * qVal q1 := by ring
    rw [h1]
    calc |(1 - s) * qVal q0 + s * qVal q1|
        ≤ |(1 - s) * qVal q0| + |s * qVal q1| := abs_add_le _ _
      _ = (1 - s) * |qVal q0| + s * |qVal q1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hs0]
      _ ≤ (1 - s) * max |qVal q0| |qVal q1| + s * max |qVal q0| |qVal q1| := by
            nlinarith [le_max_left |qVal q0| |qVal q1|, le_max_right |qVal q0| |qVal q1|]
      _ = max |qVal q0| |qVal q1| := by ring
  have hq0R : (0 : ℝ) < (q0.2 : ℝ) := Nat.cast_pos.mpr hq0d
  have hq1R : (0 : ℝ) < (q1.2 : ℝ) := Nat.cast_pos.mpr hq1d
  split_ifs with hge
  · refine ⟨hq0d, ?_, ?_⟩
    · simp only [qVal, Int.ofNat_eq_natCast, Int.cast_natCast]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hcmp : |qVal q1| ≤ |qVal q0| := by
        rw [hq0_abs, hq1_abs, div_le_div_iff₀ hq1R hq0R]
        exact_mod_cast hge
      have hmax : max |qVal q0| |qVal q1| = |qVal q0| := max_eq_left hcmp
      calc |q| ≤ max |qVal q0| |qVal q1| := hcvx
        _ = |qVal q0| := hmax
        _ = (q0.1.natAbs : ℝ) / (q0.2 : ℝ) := hq0_abs
        _ = qVal (Int.ofNat q0.1.natAbs, q0.2) := by simp [qVal, Int.ofNat_eq_natCast]
  · refine ⟨hq1d, ?_, ?_⟩
    · simp only [qVal, Int.ofNat_eq_natCast, Int.cast_natCast]
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · have hle : q0.1.natAbs * q1.2 ≤ q1.1.natAbs * q0.2 := by omega
      have hcmp : |qVal q0| ≤ |qVal q1| := by
        rw [hq0_abs, hq1_abs, div_le_div_iff₀ hq0R hq1R]
        exact_mod_cast hle
      have hmax : max |qVal q0| |qVal q1| = |qVal q1| := max_eq_right hcmp
      calc |q| ≤ max |qVal q0| |qVal q1| := hcvx
        _ = |qVal q1| := hmax
        _ = (q1.1.natAbs : ℝ) / (q1.2 : ℝ) := hq1_abs
        _ = qVal (Int.ofNat q1.1.natAbs, q1.2) := by simp [qVal, Int.ofNat_eq_natCast]

/-- 线性参数化多项式 `gs = g0 + (g1 - g0) * s` 的分母正性与求值引理。 -/
private theorem spLin_spSub_sound {g0 g1 : Int × Nat} (hg0d : 0 < g0.2) (hg1d : 0 < g1.2) (s : ℝ) :
    let dg := spSub (spConst g1.1 g1.2) (spConst g0.1 g0.2)
    let gs : SP1 := spNorm ([g0.1 * Int.ofNat dg.2, dg.1.getD 0 0 * Int.ofNat g0.2], g0.2 * dg.2)
    0 < gs.2 ∧ spEval gs s = qVal g0 + (qVal g1 - qVal g0) * s := by
  dsimp only
  set dg := spSub (spConst g1.1 g1.2) (spConst g0.1 g0.2)
  have hdg_pos : 0 < dg.2 := spSub_den_pos hg1d hg0d
  have hdg_eval : (dg.1.getD 0 0 : ℝ) / (dg.2 : ℝ) = qVal g1 - qVal g0 := by
    have h := spEval_spSub (a := spConst g1.1 g1.2) (b := spConst g0.1 g0.2) hg1d hg0d 0
    rw [spEval_spConst, spEval_spConst, spEval_zero] at h
    simpa [qVal] using h
  refine ⟨spNorm_den_pos (Nat.mul_pos hg0d hdg_pos), ?_⟩
  rw [spEval_spNorm (Nat.mul_pos hg0d hdg_pos)]
  unfold spEval evalPow1
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_one, mul_one]
  have hg0R : (g0.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg0d.ne'
  have hdgR : (dg.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdg_pos.ne'
  push_cast; simp only [Int.ofNat_eq_natCast]; push_cast
  rw [show ((g0.1 : ℝ) * (dg.2 : ℝ) + (dg.1.getD 0 0 : ℝ) * (g0.2 : ℝ) * s) /
      ((g0.2 : ℝ) * (dg.2 : ℝ)) =
      (g0.1 : ℝ) / (g0.2 : ℝ) + ((dg.1.getD 0 0 : ℝ) / (dg.2 : ℝ)) * s by field_simp [hg0R, hdgR]]
  rw [hdg_eval]; rfl

/-- 线性参数化多项式 `qs = q0 + (q1 - q0) * s`（使用 `spQSub`）的分母正性与求值引理。 -/
private theorem spLin_spQSub_sound {q0 q1 : Int × Nat} (hq0d : 0 < q0.2) (hq1d : 0 < q1.2) (s : ℝ) :
    let dq := spQSub q1 q0
    let qs : SP1 := spNorm ([q0.1 * Int.ofNat dq.2, dq.1 * Int.ofNat q0.2], q0.2 * dq.2)
    0 < qs.2 ∧ spEval qs s = qVal q0 + (qVal q1 - qVal q0) * s := by
  dsimp only
  set dq := spQSub q1 q0
  have hdq_pos : 0 < dq.2 := spQSub_den_pos hq1d hq0d
  have hdq_eval : qVal dq = qVal q1 - qVal q0 := qVal_spQSub hq1d hq0d
  refine ⟨spNorm_den_pos (Nat.mul_pos hq0d hdq_pos), ?_⟩
  rw [spEval_spNorm (Nat.mul_pos hq0d hdq_pos)]
  unfold spEval evalPow1
  simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ, pow_zero, pow_one, mul_one]
  have hq0R : (q0.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0d.ne'
  have hdqR : (dq.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdq_pos.ne'
  push_cast; simp only [Int.ofNat_eq_natCast]; push_cast
  rw [show ((q0.1 : ℝ) * (dq.2 : ℝ) + (dq.1 : ℝ) * (q0.2 : ℝ) * s) /
      ((q0.2 : ℝ) * (dq.2 : ℝ)) =
      (q0.1 : ℝ) / (q0.2 : ℝ) + ((dq.1 : ℝ) / (dq.2 : ℝ)) * s by field_simp [hq0R, hdqR]]
  change qVal q0 + qVal dq * s = qVal q0 + (qVal q1 - qVal q0) * s
  rw [hdq_eval]

/-! ## 2. `g` 方向三角多项式包围可靠性（`spCosBounds` 与 `spSinBounds`） -/

/-- `spCosBounds` 的通用实数可靠性（允许退化点 `g0 = g1` 与任意 `s : ℝ`）。 -/
theorem spCosBounds_sound {g0 g1 : Int × Nat} (s : ℝ)
    (hg0d : 0 < g0.2) (hg1d : 0 < g1.2) :
    let g := qVal g0 + (qVal g1 - qVal g0) * s
    let (cLo, cHi) := spCosBounds g0 g1
    0 < cLo.2 ∧ 0 < cHi.2 ∧
      spEval cLo s = cosLo10 g ∧ spEval cHi s = cosHi8 g ∧
      spEval cLo s ≤ cos g ∧ cos g ≤ spEval cHi s := by
  dsimp only [spCosBounds]
  obtain ⟨hgs_d, hgs_e⟩ := spLin_spSub_sound hg0d hg1d s
  set dg := spSub (spConst g1.1 g1.2) (spConst g0.1 g0.2)
  set gs : SP1 := spNorm ([g0.1 * Int.ofNat dg.2, dg.1.getD 0 0 * Int.ofNat g0.2], g0.2 * dg.2)
  set g : ℝ := qVal g0 + (qVal g1 - qVal g0) * s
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
  have hg2e : spEval g2 s = g ^ 2 := by
    show spEval (spMul gs gs) s = g ^ 2; rw [spEval_spMul hgs_d hgs_d, hgs_e]; ring
  have hg4e : spEval g4 s = g ^ 4 := by
    show spEval (spMul g2 g2) s = g ^ 4; rw [spEval_spMul hg2d hg2d, hg2e]; ring
  have hg6e : spEval g6 s = g ^ 6 := by
    show spEval (spMul g4 g2) s = g ^ 6; rw [spEval_spMul hg4d hg2d, hg4e, hg2e]; ring
  have hg8e : spEval g8 s = g ^ 8 := by
    show spEval (spMul g4 g4) s = g ^ 8; rw [spEval_spMul hg4d hg4d, hg4e]; ring
  have hg10e : spEval g10 s = g ^ 10 := by
    show spEval (spMul g8 g2) s = g ^ 10; rw [spEval_spMul hg8d hg2d, hg8e, hg2e]; ring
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
        spEval_spScale (by norm_num) hg6d, spEval_spScale (by norm_num) hg8d,
        hg2e, hg4e, hg6e, hg8e]
    unfold cosHi8 cosLo6; norm_num; ring
  have hc10_eq : spEval c10 s = cosLo10 g := by
    show spEval (spSub c8 (spScale 1 3628800 g10)) s = cosLo10 g
    rw [spEval_spSub hc8d (spScale_den_pos (by norm_num) hg10d), hc8_eq,
        spEval_spScale (by norm_num) hg10d, hg10e]
    unfold cosLo10 cosHi8 cosLo6; norm_num; ring
  refine ⟨hc10d, hc8d, hc10_eq, hc8_eq, ?_, ?_⟩
  · rw [hc10_eq]; exact cosLo10_le_cos g
  · rw [hc8_eq]; exact cos_le_cosHi8 g

/-- `spSinBounds` 的通用实数可靠性：完整覆盖 `g1 ≤ 0`、`g0 ≥ 0` 及跨零区间 `g0 < 0 < g1` 三分支，
    并允许退化区间 `g0 = g1`。 -/
theorem spSinBounds_sound {g0 g1 : Int × Nat} {s : ℝ}
    (hg0d : 0 < g0.2) (hg1d : 0 < g1.2)
    (hle : qVal g0 ≤ qVal g1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let g := qVal g0 + (qVal g1 - qVal g0) * s
    let (sLo, sHi) := spSinBounds g0 g1
    0 < sLo.2 ∧ 0 < sHi.2 ∧ spEval sLo s ≤ sin g ∧ sin g ≤ spEval sHi s := by
  dsimp only [spSinBounds]
  obtain ⟨hgs_d, hgs_e⟩ := spLin_spSub_sound hg0d hg1d s
  set dg := spSub (spConst g1.1 g1.2) (spConst g0.1 g0.2)
  set gs : SP1 := spNorm ([g0.1 * Int.ofNat dg.2, dg.1.getD 0 0 * Int.ofNat g0.2], g0.2 * dg.2)
  set g : ℝ := qVal g0 + (qVal g1 - qVal g0) * s
  set g2 := spMul gs gs
  set g3 := spMul g2 gs
  set g5 := spMul g3 g2
  set g7 := spMul g5 g2
  set g9 := spMul g7 g2
  have hg2d : 0 < g2.2 := spMul_den_pos hgs_d hgs_d
  have hg3d : 0 < g3.2 := spMul_den_pos hg2d hgs_d
  have hg5d : 0 < g5.2 := spMul_den_pos hg3d hg2d
  have hg7d : 0 < g7.2 := spMul_den_pos hg5d hg2d
  have hg9d : 0 < g9.2 := spMul_den_pos hg7d hg2d
  set t1 := spSub gs (spScale 1 6 g3)
  set t2 := spAdd t1 (spScale 1 120 g5)
  set s7 := spSub t2 (spScale 1 5040 g7)
  set s9 := spAdd s7 (spScale 1 362880 g9)
  have ht1d : 0 < t1.2 := spSub_den_pos hgs_d (spScale_den_pos (by norm_num) hg3d)
  have ht2d : 0 < t2.2 := spAdd_den_pos ht1d (spScale_den_pos (by norm_num) hg5d)
  have hs7d : 0 < s7.2 := spSub_den_pos ht2d (spScale_den_pos (by norm_num) hg7d)
  have hs9d : 0 < s9.2 := spAdd_den_pos hs7d (spScale_den_pos (by norm_num) hg9d)
  have hg2e : spEval g2 s = g ^ 2 := by
    show spEval (spMul gs gs) s = g ^ 2; rw [spEval_spMul hgs_d hgs_d, hgs_e]; ring
  have hg3e : spEval g3 s = g ^ 3 := by
    show spEval (spMul g2 gs) s = g ^ 3; rw [spEval_spMul hg2d hgs_d, hg2e, hgs_e]; ring
  have hg5e : spEval g5 s = g ^ 5 := by
    show spEval (spMul g3 g2) s = g ^ 5; rw [spEval_spMul hg3d hg2d, hg3e, hg2e]; ring
  have hg7e : spEval g7 s = g ^ 7 := by
    show spEval (spMul g5 g2) s = g ^ 7; rw [spEval_spMul hg5d hg2d, hg5e, hg2e]; ring
  have hg9e : spEval g9 s = g ^ 9 := by
    show spEval (spMul g7 g2) s = g ^ 9; rw [spEval_spMul hg7d hg2d, hg7e, hg2e]; ring
  have hs7_eq : spEval s7 s = sinHi7 g := by
    show spEval (spSub t2 (spScale 1 5040 g7)) s = sinHi7 g
    rw [spEval_spSub ht2d (spScale_den_pos (by norm_num) hg7d)]
    change spEval (spAdd t1 (spScale 1 120 g5)) s - _ = _
    rw [spEval_spAdd ht1d (spScale_den_pos (by norm_num) hg5d)]
    change (spEval (spSub gs (spScale 1 6 g3)) s + _) - _ = _
    rw [spEval_spSub hgs_d (spScale_den_pos (by norm_num) hg3d),
        spEval_spScale (by norm_num) hg3d, spEval_spScale (by norm_num) hg5d,
        spEval_spScale (by norm_num) hg7d, hgs_e, hg3e, hg5e, hg7e]
    unfold sinHi7; norm_num; ring
  have hs9_eq : spEval s9 s = sinLo9 g := by
    show spEval (spAdd s7 (spScale 1 362880 g9)) s = sinLo9 g
    rw [spEval_spAdd hs7d (spScale_den_pos (by norm_num) hg9d), hs7_eq,
        spEval_spScale (by norm_num) hg9d, hg9e]
    unfold sinLo9 sinHi7; norm_num; ring
  have hg_lo : qVal g0 ≤ g := by
    have hmul : 0 ≤ (qVal g1 - qVal g0) * s := mul_nonneg (sub_nonneg.mpr hle) hs0
    dsimp only [g]; linarith only [hmul]
  have hg_hi : g ≤ qVal g1 := by
    have hmul : 0 ≤ (qVal g1 - qVal g0) * (1 - s) := mul_nonneg (sub_nonneg.mpr hle) (by linarith only [hs1])
    dsimp only [g]; linarith only [hmul]
  by_cases h1 : g1.1 ≤ 0
  · simp only [h1, ↓reduceIte]
    have hg_np : g ≤ 0 := by
      have hg1_np : qVal g1 ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h1) (Nat.cast_nonneg _)
      linarith
    exact ⟨hs9d, hs7d, by rw [hs9_eq]; exact sinLo9_le_sin_of_nonpos hg_np,
      by rw [hs7_eq]; exact sin_le_sinHi7_of_nonpos hg_np⟩
  · simp only [h1, ↓reduceIte]
    by_cases h0 : g0.1 ≥ 0
    · simp only [h0, ↓reduceIte]
      have hg_nn : 0 ≤ g := by
        have hg0_nn : 0 ≤ qVal g0 := div_nonneg (by exact_mod_cast h0) (Nat.cast_nonneg _)
        linarith
      exact ⟨hs7d, hs9d, by rw [hs7_eq]; exact sinHi7_le_sin_of_nonneg hg_nn,
        by rw [hs9_eq]; exact sin_le_sinLo9_of_nonneg hg_nn⟩
    · simp only [h0, ↓reduceIte]
      set m0 := g0.1.natAbs * g1.2
      set m1 := g1.1.natAbs * g0.2
      set m := max m0 m1
      set md := g0.2 * g1.2
      have hmd_pos : 0 < md := Nat.mul_pos hg0d hg1d
      have hden_pos : 0 < 362880 * (md ^ 9) := Nat.mul_pos (by norm_num) (pow_pos hmd_pos 9)
      set err : SP1 := spNorm ([Int.ofNat (m ^ 9)], 362880 * (md ^ 9))
      have herr_d : 0 < err.2 := spNorm_den_pos hden_pos
      have herr_e : spEval err s = ((m : ℝ) / (md : ℝ)) ^ 9 / 362880 := by
        rw [spEval_spNorm hden_pos]
        unfold spEval evalPow1
        simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
          Finset.sum_empty, zero_add, List.getD_cons_zero, pow_zero, mul_one]
        push_cast; simp only [Int.ofNat_eq_natCast]; push_cast
        rw [div_pow]; ring
      have habs_g : |g| ≤ (m : ℝ) / (md : ℝ) := by
        have hq0_abs : |qVal g0| = (m0 : ℝ) / (md : ℝ) := by
          unfold qVal
          rw [abs_div, abs_of_pos (show (0 : ℝ) < (g0.2 : ℝ) from Nat.cast_pos.mpr hg0d)]
          have hg1R : (g1.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg1d.ne'
          have hna : |(g0.1 : ℝ)| = (g0.1.natAbs : ℝ) := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [hna]; simp only [m0, md]; push_cast; field_simp [hg1R]
        have hq1_abs : |qVal g1| = (m1 : ℝ) / (md : ℝ) := by
          unfold qVal
          rw [abs_div, abs_of_pos (show (0 : ℝ) < (g1.2 : ℝ) from Nat.cast_pos.mpr hg1d)]
          have hg0R : (g0.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg0d.ne'
          have hna : |(g1.1 : ℝ)| = (g1.1.natAbs : ℝ) := by
            rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
          rw [hna]; simp only [m1, md]; push_cast; field_simp [hg0R]
        have hcvx : |g| ≤ max |qVal g0| |qVal g1| := abs_le.mpr
          ⟨by linarith [neg_abs_le (qVal g0), le_max_left |qVal g0| |qVal g1|],
           by linarith [le_abs_self (qVal g1), le_max_right |qVal g0| |qVal g1|]⟩
        rw [hq0_abs, hq1_abs] at hcvx
        have hmax_le : max ((m0 : ℝ) / (md : ℝ)) ((m1 : ℝ) / (md : ℝ)) ≤ (m : ℝ) / (md : ℝ) :=
          max_le
            (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left m0 m1) (Nat.cast_nonneg _))
            (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right m0 m1) (Nat.cast_nonneg _))
        linarith
      have hrem : |sin g - sinHi7 g| ≤ spEval err s := by
        rw [herr_e]
        calc |sin g - sinHi7 g|
            ≤ |g| ^ 9 / 362880 := sin_taylor7_err_bound g
          _ ≤ ((m : ℝ) / (md : ℝ)) ^ 9 / 362880 :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg g) habs_g 9) (by norm_num)
      have ⟨hlo_r, hhi_r⟩ := abs_le.mp hrem
      refine ⟨spSub_den_pos hs7d herr_d, spAdd_den_pos hs7d herr_d, ?_, ?_⟩
      · rw [spEval_spSub hs7d herr_d, hs7_eq]; linarith
      · rw [spEval_spAdd hs7d herr_d, hs7_eq]; linarith

private theorem midpoint_of_bounds {cl ch sl sh : Int × Nat} {x : ℝ}
    (hcl_d : 0 < cl.2) (hch_d : 0 < ch.2) (hsl_d : 0 < sl.2) (hsh_d : 0 < sh.2)
    (hcl_le : qVal cl ≤ cos x) (hch_ge : cos x ≤ qVal ch)
    (hsl_le : qVal sl ≤ sin x) (hsh_ge : sin x ≤ qVal sh) :
    let cg := spQMul (spQAdd cl ch) (1, 2)
    let sg := spQMul (spQAdd sl sh) (1, 2)
    let ec := spQMul (spQSub ch cl) (1, 2)
    let es := spQMul (spQSub sh sl) (1, 2)
    let err_g0 := if spQLe ec es then es else ec
    0 < cl.2 ∧ 0 < ch.2 ∧ 0 < sl.2 ∧ 0 < sh.2 ∧
      0 < cg.2 ∧ 0 < sg.2 ∧ 0 < ec.2 ∧ 0 < es.2 ∧ 0 < err_g0.2 ∧
      0 ≤ qVal err_g0 ∧
      |cos x - qVal cg| ≤ qVal err_g0 ∧
      |sin x - qVal sg| ≤ qVal err_g0 := by
  dsimp only
  have h2d : 0 < (2 : Nat) := by norm_num
  set cg := spQMul (spQAdd cl ch) (1, 2)
  set sg := spQMul (spQAdd sl sh) (1, 2)
  set ec := spQMul (spQSub ch cl) (1, 2)
  set es := spQMul (spQSub sh sl) (1, 2)
  have hcg_d : 0 < cg.2 := spQMul_den_pos (spQAdd_den_pos hcl_d hch_d) h2d
  have hsg_d : 0 < sg.2 := spQMul_den_pos (spQAdd_den_pos hsl_d hsh_d) h2d
  have hec_d : 0 < ec.2 := spQMul_den_pos (spQSub_den_pos hch_d hcl_d) h2d
  have hes_d : 0 < es.2 := spQMul_den_pos (spQSub_den_pos hsh_d hsl_d) h2d
  have hcg_e : qVal cg = (qVal cl + qVal ch) / 2 := by
    show qVal (spQMul (spQAdd cl ch) (1, 2)) = _
    rw [qVal_spQMul (spQAdd_den_pos hcl_d hch_d) h2d, qVal_spQAdd hcl_d hch_d]; unfold qVal; norm_num; ring
  have hsg_e : qVal sg = (qVal sl + qVal sh) / 2 := by
    show qVal (spQMul (spQAdd sl sh) (1, 2)) = _
    rw [qVal_spQMul (spQAdd_den_pos hsl_d hsh_d) h2d, qVal_spQAdd hsl_d hsh_d]; unfold qVal; norm_num; ring
  have hec_e : qVal ec = (qVal ch - qVal cl) / 2 := by
    show qVal (spQMul (spQSub ch cl) (1, 2)) = _
    rw [qVal_spQMul (spQSub_den_pos hch_d hcl_d) h2d, qVal_spQSub hch_d hcl_d]; unfold qVal; norm_num; ring
  have hes_e : qVal es = (qVal sh - qVal sl) / 2 := by
    show qVal (spQMul (spQSub sh sl) (1, 2)) = _
    rw [qVal_spQMul (spQSub_den_pos hsh_d hsl_d) h2d, qVal_spQSub hsh_d hsl_d]; unfold qVal; norm_num; ring
  have hc_err : |cos x - qVal cg| ≤ qVal ec := abs_le.mpr ⟨by linarith only [hcl_le, hch_ge, hcg_e, hec_e],
    by linarith only [hcl_le, hch_ge, hcg_e, hec_e]⟩
  have hs_err : |sin x - qVal sg| ≤ qVal es := abs_le.mpr ⟨by linarith only [hsl_le, hsh_ge, hsg_e, hes_e],
    by linarith only [hsl_le, hsh_ge, hsg_e, hes_e]⟩
  have hec_nn : 0 ≤ qVal ec := (abs_nonneg _).trans hc_err
  have hes_nn : 0 ≤ qVal es := (abs_nonneg _).trans hs_err
  by_cases hcmp : spQLe ec es = true
  · simp only [hcmp, ↓reduceIte]
    have hle : qVal ec ≤ qVal es := (spQLe_iff hec_d hes_d).mp hcmp
    exact ⟨hcl_d, hch_d, hsl_d, hsh_d, hcg_d, hsg_d, hec_d, hes_d, hes_d, hes_nn,
      hc_err.trans hle, hs_err⟩
  · simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
    have hgt : qVal es < qVal ec := lt_of_not_ge (fun h => hcmp ((spQLe_iff hec_d hes_d).mpr h))
    exact ⟨hcl_d, hch_d, hsl_d, hsh_d, hcg_d, hsg_d, hec_d, hes_d, hec_d, hec_nn,
      hc_err, hs_err.trans hgt.le⟩

/-- 对单点 `gv` 调用 `spCosBounds gv gv`、`spSinBounds gv gv` 并取常数项及中点/半径，
    与 `checkJob12ExactLink`、`checkJob3ExactLink`、`checkJob0ExactLink` 完全一致。 -/
theorem spTrigMidpoint_sound {gv : Int × Nat} (hgvd : 0 < gv.2) :
    let (cLo, cHi) := spCosBounds gv gv
    let (sLo, sHi) := spSinBounds gv gv
    let cl : Int × Nat := (cLo.1.getD 0 0, cLo.2)
    let ch : Int × Nat := (cHi.1.getD 0 0, cHi.2)
    let sl : Int × Nat := (sLo.1.getD 0 0, sLo.2)
    let sh : Int × Nat := (sHi.1.getD 0 0, sHi.2)
    let cg := spQMul (spQAdd cl ch) (1, 2)
    let sg := spQMul (spQAdd sl sh) (1, 2)
    let ec := spQMul (spQSub ch cl) (1, 2)
    let es := spQMul (spQSub sh sl) (1, 2)
    let err_g0 := if spQLe ec es then es else ec
    0 < cl.2 ∧ 0 < ch.2 ∧ 0 < sl.2 ∧ 0 < sh.2 ∧
      0 < cg.2 ∧ 0 < sg.2 ∧ 0 < ec.2 ∧ 0 < es.2 ∧ 0 < err_g0.2 ∧
      0 ≤ qVal err_g0 ∧
      |cos (qVal gv) - qVal cg| ≤ qVal err_g0 ∧
      |sin (qVal gv) - qVal sg| ≤ qVal err_g0 := by
  have hc := spCosBounds_sound (g0 := gv) (g1 := gv) 0 hgvd hgvd
  have hs := spSinBounds_sound (g0 := gv) (g1 := gv) (s := 0) hgvd hgvd le_rfl le_rfl (by norm_num)
  dsimp only
  generalize spCosBounds gv gv = cp at hc ⊢
  generalize spSinBounds gv gv = sp at hs ⊢
  rcases cp with ⟨cLo, cHi⟩
  rcases sp with ⟨sLo, sHi⟩
  dsimp only at hc hs ⊢
  simp only [sub_self, zero_mul, add_zero] at hc hs
  have hcl_le : qVal (cLo.1.getD 0 0, cLo.2) ≤ cos (qVal gv) := by
    rw [← spEval_zero]; exact hc.2.2.2.2.1
  have hch_ge : cos (qVal gv) ≤ qVal (cHi.1.getD 0 0, cHi.2) := by
    rw [← spEval_zero]; exact hc.2.2.2.2.2
  have hsl_le : qVal (sLo.1.getD 0 0, sLo.2) ≤ sin (qVal gv) := by
    rw [← spEval_zero]; exact hs.2.2.1
  have hsh_ge : sin (qVal gv) ≤ qVal (sHi.1.getD 0 0, sHi.2) := by
    rw [← spEval_zero]; exact hs.2.2.2
  exact midpoint_of_bounds hc.1 hc.2.1 hs.1 hs.2.1 hcl_le hch_ge hsl_le hsh_ge

/-! ## 3. `q` 方向三角多项式包围可靠性（`spSinQBound` 与 `spCosQBound`） -/

/-- `spSinQBound` 的通用实数可靠性：在 `q = q0 + (q1 - q0) * s`（`s ∈ [0, 1]`）上，
    `spEval p s = q - q^3 / 6`，且 `|sin q - spEval p s| ≤ qVal err`。 -/
theorem spSinQBound_sound {q0 q1 : Int × Nat} {s : ℝ}
    (hq0d : 0 < q0.2) (hq1d : 0 < q1.2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let q := qVal q0 + (qVal q1 - qVal q0) * s
    let (p, err) := spSinQBound q0 q1
    0 < p.2 ∧ 0 < err.2 ∧ 0 ≤ qVal err ∧
      spEval p s = q - q ^ 3 / 6 ∧
      |sin q - spEval p s| ≤ qVal err ∧
      spEval p s - qVal err ≤ sin q ∧ sin q ≤ spEval p s + qVal err := by
  dsimp only [spSinQBound]
  obtain ⟨hqs_d, hqs_e⟩ := spLin_spQSub_sound hq0d hq1d s
  obtain ⟨hm_d, _, hq_abs⟩ := q_abs_le_max hq0d hq1d hs0 hs1
  set dq := spQSub q1 q0
  set qs : SP1 := spNorm ([q0.1 * Int.ofNat dq.2, dq.1 * Int.ofNat q0.2], q0.2 * dq.2)
  set q : ℝ := qVal q0 + (qVal q1 - qVal q0) * s
  set q2 := spMul qs qs
  set q3 := spMul q2 qs
  have hq2d : 0 < q2.2 := spMul_den_pos hqs_d hqs_d
  have hq3d : 0 < q3.2 := spMul_den_pos hq2d hqs_d
  set p := spSub qs (spScale 1 6 q3)
  have hp_d : 0 < p.2 := spSub_den_pos hqs_d (spScale_den_pos (by norm_num) hq3d)
  have hp_e : spEval p s = q - q ^ 3 / 6 := by
    show spEval (spSub qs (spScale 1 6 q3)) s = q - q ^ 3 / 6
    rw [spEval_spSub hqs_d (spScale_den_pos (by norm_num) hq3d),
        spEval_spScale (by norm_num) hq3d, hqs_e]
    have hq3e : spEval q3 s = q ^ 3 := by
      show spEval (spMul q2 qs) s = q ^ 3
      rw [spEval_spMul hq2d hqs_d, show spEval q2 s = q ^ 2 by
        show spEval (spMul qs qs) s = q ^ 2; rw [spEval_spMul hqs_d hqs_d, hqs_e]; ring, hqs_e]
      ring
    rw [hq3e]; norm_num; ring
  set m := if q0.1.natAbs * q1.2 ≥ q1.1.natAbs * q0.2
    then (Int.ofNat q0.1.natAbs, q0.2) else (Int.ofNat q1.1.natAbs, q1.2)
  have hm5_d : 0 < m.2 ^ 5 := pow_pos hm_d 5
  set err := spQMul (m.1 ^ 5, m.2 ^ 5) (1, 120)
  have herr_d : 0 < err.2 := spQMul_den_pos hm5_d (by norm_num)
  have herr_e : qVal err = (qVal m) ^ 5 / 120 := by
    show qVal (spQMul (m.1 ^ 5, m.2 ^ 5) (1, 120)) = _
    rw [qVal_spQMul hm5_d (by norm_num)]
    unfold qVal; push_cast; rw [div_pow]; ring
  have hrem : |sin q - spEval p s| ≤ qVal err := by
    rw [hp_e, herr_e]
    exact (sin_taylor3_err_bound q).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg q) hq_abs 5) (by norm_num))
  have herr_nn : 0 ≤ qVal err := (abs_nonneg _).trans hrem
  have ⟨hlo, hhi⟩ := abs_le.mp hrem
  exact ⟨hp_d, herr_d, herr_nn, hp_e, hrem, by linarith, by linarith⟩

/-- `spCosQBound` 的通用实数可靠性：在 `q = q0 + (q1 - q0) * s`（`s ∈ [0, 1]`）上，
    `spEval p s = 1 - q^2 / 2 + q^4 / 24`，且 `|cos q - spEval p s| ≤ qVal err`。 -/
theorem spCosQBound_sound {q0 q1 : Int × Nat} {s : ℝ}
    (hq0d : 0 < q0.2) (hq1d : 0 < q1.2) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let q := qVal q0 + (qVal q1 - qVal q0) * s
    let (p, err) := spCosQBound q0 q1
    0 < p.2 ∧ 0 < err.2 ∧ 0 ≤ qVal err ∧
      spEval p s = 1 - q ^ 2 / 2 + q ^ 4 / 24 ∧
      |cos q - spEval p s| ≤ qVal err ∧
      spEval p s - qVal err ≤ cos q ∧ cos q ≤ spEval p s + qVal err := by
  dsimp only [spCosQBound]
  obtain ⟨hqs_d, hqs_e⟩ := spLin_spQSub_sound hq0d hq1d s
  obtain ⟨hm_d, _, hq_abs⟩ := q_abs_le_max hq0d hq1d hs0 hs1
  set dq := spQSub q1 q0
  set qs : SP1 := spNorm ([q0.1 * Int.ofNat dq.2, dq.1 * Int.ofNat q0.2], q0.2 * dq.2)
  set q : ℝ := qVal q0 + (qVal q1 - qVal q0) * s
  set q2 := spMul qs qs
  set q4 := spMul q2 q2
  have h1d : 0 < (spConst 1 1).2 := by decide
  have hq2d : 0 < q2.2 := spMul_den_pos hqs_d hqs_d
  have hq4d : 0 < q4.2 := spMul_den_pos hq2d hq2d
  set t1 := spSub (spConst 1 1) (spScale 1 2 q2)
  set p := spAdd t1 (spScale 1 24 q4)
  have ht1d : 0 < t1.2 := spSub_den_pos h1d (spScale_den_pos (by norm_num) hq2d)
  have hp_d : 0 < p.2 := spAdd_den_pos ht1d (spScale_den_pos (by norm_num) hq4d)
  have hq2e : spEval q2 s = q ^ 2 := by
    show spEval (spMul qs qs) s = q ^ 2; rw [spEval_spMul hqs_d hqs_d, hqs_e]; ring
  have hq4e : spEval q4 s = q ^ 4 := by
    show spEval (spMul q2 q2) s = q ^ 4; rw [spEval_spMul hq2d hq2d, hq2e]; ring
  have hp_e : spEval p s = 1 - q ^ 2 / 2 + q ^ 4 / 24 := by
    show spEval (spAdd t1 (spScale 1 24 q4)) s = _
    rw [spEval_spAdd ht1d (spScale_den_pos (by norm_num) hq4d)]
    change spEval (spSub (spConst 1 1) (spScale 1 2 q2)) s + _ = _
    rw [spEval_spSub h1d (spScale_den_pos (by norm_num) hq2d), spEval_spConst,
        spEval_spScale (by norm_num) hq2d, spEval_spScale (by norm_num) hq4d,
        hq2e, hq4e]
    norm_num; ring
  set m := if q0.1.natAbs * q1.2 ≥ q1.1.natAbs * q0.2
    then (Int.ofNat q0.1.natAbs, q0.2) else (Int.ofNat q1.1.natAbs, q1.2)
  have hm6_d : 0 < m.2 ^ 6 := pow_pos hm_d 6
  set err := spQMul (m.1 ^ 6, m.2 ^ 6) (1, 720)
  have herr_d : 0 < err.2 := spQMul_den_pos hm6_d (by norm_num)
  have herr_e : qVal err = (qVal m) ^ 6 / 720 := by
    show qVal (spQMul (m.1 ^ 6, m.2 ^ 6) (1, 720)) = _
    rw [qVal_spQMul hm6_d (by norm_num)]
    unfold qVal; push_cast; rw [div_pow]; ring
  have hrem : |cos q - spEval p s| ≤ qVal err := by
    rw [hp_e, herr_e]
    exact (cos_taylor4_err_bound q).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg q) hq_abs 6) (by norm_num))
  have herr_nn : 0 ≤ qVal err := (abs_nonneg _).trans hrem
  have ⟨hlo, hhi⟩ := abs_le.mp hrem
  exact ⟨hp_d, herr_d, herr_nn, hp_e, hrem, by linarith, by linarith⟩

/-! ## 4. 围绕中点 `gm` 的 4 阶泰勒展开与 `err_gt` 可靠性（`job3` 与 `job0`） -/

/-- 以 `(sgm, cgm)` 为近似三角值的 4 阶泰勒展开（匹配 `Lean18J` 中 `sin_g`/`cos_g`）。 -/
def sinT4Approx (sgm cgm u : ℝ) : ℝ :=
  sgm + cgm * u - sgm * u ^ 2 / 2 - cgm * u ^ 3 / 6 + sgm * u ^ 4 / 24

def cosT4Approx (sgm cgm u : ℝ) : ℝ :=
  cgm - sgm * u - cgm * u ^ 2 / 2 + sgm * u ^ 3 / 6 + cgm * u ^ 4 / 24

private theorem nonneg_of_deriv_nn {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ t : ℝ, HasDerivAt f (f' t) t) (h' : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t) :
    ∀ x : ℝ, 0 ≤ x → 0 ≤ f x := by
  intro x hx
  have hmono : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(hd t).deriv]; exact h' t (interior_subset ht))
  exact h0.trans (hmono (show (0 : ℝ) ∈ Ici 0 from Set.mem_Ici.mpr le_rfl) hx hx)

private theorem hasDerivAt_shifted_sin (gm t : ℝ) :
    HasDerivAt (fun x => sin (gm + x)) (cos (gm + t)) t := by
  have h := (hasDerivAt_sin (gm + t)).comp t ((hasDerivAt_id t).const_add gm)
  simpa only [Function.comp_def, mul_one] using h

private theorem hasDerivAt_shifted_cos (gm t : ℝ) :
    HasDerivAt (fun x => cos (gm + x)) (-sin (gm + t)) t := by
  have h := (hasDerivAt_cos (gm + t)).comp t ((hasDerivAt_id t).const_add gm)
  simpa only [Function.comp_def, mul_one] using h

private theorem hasDerivAt_pt (c : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun x : ℝ => x ^ n / c) ((n : ℝ) * t ^ (n - 1) / c) t :=
  (hasDerivAt_pow n t).div_const c

/-- 任意 `gm : ℝ` 和 `u ≥ 0` 上，正弦与余弦 4 阶泰勒余项的统一单边上界。 -/
private theorem taylor4_rem_nonneg (gm : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    |sin (gm + u) - sinT4Approx (sin gm) (cos gm) u| ≤ u ^ 5 / 120 ∧
    |cos (gm + u) - cosT4Approx (sin gm) (cos gm) u| ≤ u ^ 5 / 120 := by
  -- 1 阶：|sin(gm+t) - sin(gm)| ≤ t 与 |cos(gm+t) - cos(gm)| ≤ t
  have h1s_u : ∀ t, 0 ≤ t → sin (gm + t) - sin gm ≤ t := fun t ht => by
    have h := nonneg_of_deriv_nn (f := fun x => x - (sin (gm + x) - sin gm))
      (f' := fun x => 1 - cos (gm + x)) (by simp)
      (fun x => by
        have hd := (hasDerivAt_id x).sub ((hasDerivAt_shifted_sin gm x).sub (hasDerivAt_const x (sin gm)))
        exact (show 1 - (cos (gm + x) - 0) = 1 - cos (gm + x) by ring) ▸ hd)
      (fun x _ => by linarith [cos_le_one (gm + x)]) t ht
    linarith
  have h1s_l : ∀ t, 0 ≤ t → -t ≤ sin (gm + t) - sin gm := fun t ht => by
    have h := nonneg_of_deriv_nn (f := fun x => x + (sin (gm + x) - sin gm))
      (f' := fun x => 1 + cos (gm + x)) (by simp)
      (fun x => by
        have hd := (hasDerivAt_id x).add ((hasDerivAt_shifted_sin gm x).sub (hasDerivAt_const x (sin gm)))
        exact (show 1 + (cos (gm + x) - 0) = 1 + cos (gm + x) by ring) ▸ hd)
      (fun x _ => by linarith [neg_one_le_cos (gm + x)]) t ht
    linarith
  have h1c_u : ∀ t, 0 ≤ t → cos (gm + t) - cos gm ≤ t := fun t ht => by
    have h := nonneg_of_deriv_nn (f := fun x => x - (cos (gm + x) - cos gm))
      (f' := fun x => 1 + sin (gm + x)) (by simp)
      (fun x => by
        have hd := (hasDerivAt_id x).sub ((hasDerivAt_shifted_cos gm x).sub (hasDerivAt_const x (cos gm)))
        exact (show 1 - (-sin (gm + x) - 0) = 1 + sin (gm + x) by ring) ▸ hd)
      (fun x _ => by linarith [neg_one_le_sin (gm + x)]) t ht
    linarith
  have h1c_l : ∀ t, 0 ≤ t → -t ≤ cos (gm + t) - cos gm := fun t ht => by
    have h := nonneg_of_deriv_nn (f := fun x => x + (cos (gm + x) - cos gm))
      (f' := fun x => 1 - sin (gm + x)) (by simp)
      (fun x => by
        have hd := (hasDerivAt_id x).add ((hasDerivAt_shifted_cos gm x).sub (hasDerivAt_const x (cos gm)))
        exact (show 1 + (-sin (gm + x) - 0) = 1 - sin (gm + x) by ring) ▸ hd)
      (fun x _ => by linarith [sin_le_one (gm + x)]) t ht
    linarith
  -- 2 阶
  let s1 := fun x => sin (gm + x) - (sin gm + cos gm * x)
  let c1 := fun x => cos (gm + x) - (cos gm - sin gm * x)
  have hds1 : ∀ x, HasDerivAt s1 (cos (gm + x) - cos gm) x := fun x => by
    have hd := (hasDerivAt_shifted_sin gm x).sub ((hasDerivAt_const x (sin gm)).add ((hasDerivAt_id x).const_mul (cos gm)))
    exact (show cos (gm + x) - (0 + cos gm * 1) = cos (gm + x) - cos gm by ring) ▸ hd
  have hdc1 : ∀ x, HasDerivAt c1 (-(sin (gm + x) - sin gm)) x := fun x => by
    have hd := (hasDerivAt_shifted_cos gm x).sub ((hasDerivAt_const x (cos gm)).sub ((hasDerivAt_id x).const_mul (sin gm)))
    exact (show -sin (gm + x) - (0 - sin gm * 1) = -(sin (gm + x) - sin gm) by ring) ▸ hd
  have h2s_u : ∀ t, 0 ≤ t → s1 t ≤ t ^ 2 / 2 := fun t ht => by
    have h := nonneg_of_deriv_nn (f := fun x => x ^ 2 / 2 - s1 x)
      (f' := fun x => x - (cos (gm + x) - cos gm)) (by simp [s1])
      (fun x => by
        have hd := (hasDerivAt_pt 2 2 x).sub (hds1 x)
        exact (show ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 - (cos (gm + x) - cos gm) =
          x - (cos (gm + x) - cos gm) by norm_num) ▸ hd)
      (fun x hx => by linarith [h1c_u x hx]) t ht; linarith
  have h2s_l : ∀ t, 0 ≤ t → -(t ^ 2 / 2) ≤ s1 t := fun t ht => by
    have h := nonneg_of_deriv_nn (f := fun x => x ^ 2 / 2 + s1 x)
      (f' := fun x => x + (cos (gm + x) - cos gm)) (by simp [s1])
      (fun x => by
        have hd := (hasDerivAt_pt 2 2 x).add (hds1 x)
        exact (show ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 + (cos (gm + x) - cos gm) =
          x + (cos (gm + x) - cos gm) by norm_num) ▸ hd)
      (fun x hx => by linarith [h1c_l x hx]) t ht; linarith
  have h2c_u : ∀ t, 0 ≤ t → c1 t ≤ t ^ 2 / 2 := fun t ht => by
    have h := nonneg_of_deriv_nn (f := fun x => x ^ 2 / 2 - c1 x)
      (f' := fun x => x + (sin (gm + x) - sin gm)) (by simp [c1])
      (fun x => by
        have hd := (hasDerivAt_pt 2 2 x).sub (hdc1 x)
        exact (show ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 - -(sin (gm + x) - sin gm) =
          x + (sin (gm + x) - sin gm) by norm_num; ring) ▸ hd)
      (fun x hx => by linarith [h1s_l x hx]) t ht; linarith
  have h2c_l : ∀ t, 0 ≤ t → -(t ^ 2 / 2) ≤ c1 t := fun t ht => by
    have h := nonneg_of_deriv_nn (f := fun x => x ^ 2 / 2 + c1 x)
      (f' := fun x => x - (sin (gm + x) - sin gm)) (by simp [c1])
      (fun x => by
        have hd := (hasDerivAt_pt 2 2 x).add (hdc1 x)
        exact (show ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2 + -(sin (gm + x) - sin gm) =
          x - (sin (gm + x) - sin gm) by norm_num; ring) ▸ hd)
      (fun x hx => by linarith [h1s_u x hx]) t ht; linarith
  -- 3 阶
  let s2 := fun x => sin (gm + x) - (sin gm + cos gm * x - sin gm * x ^ 2 / 2)
  let c2 := fun x => cos (gm + x) - (cos gm - sin gm * x - cos gm * x ^ 2 / 2)
  have hds2 : ∀ x, HasDerivAt s2 (c1 x) x := fun x => by
    have hd := (hasDerivAt_shifted_sin gm x).sub
      (((hasDerivAt_const x (sin gm)).add ((hasDerivAt_id x).const_mul (cos gm))).sub
        ((hasDerivAt_pt 2 2 x).const_mul (sin gm)))
    have hfeq : ((fun x => sin (gm + x)) -
        (((fun _ => sin gm) + fun y => cos gm * id y) - fun y => sin gm * (y ^ 2 / 2))) = s2 := by
      funext y; simp only [Pi.sub_apply, Pi.add_apply, id_eq, s2]; ring
    rw [hfeq] at hd
    exact (show cos (gm + x) - (0 + cos gm * 1 - sin gm * (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2)) =
      c1 x by simp only [c1]; norm_num) ▸ hd
  have hdc2 : ∀ x, HasDerivAt c2 (-s1 x) x := fun x => by
    have hd := (hasDerivAt_shifted_cos gm x).sub
      (((hasDerivAt_const x (cos gm)).sub ((hasDerivAt_id x).const_mul (sin gm))).sub
        ((hasDerivAt_pt 2 2 x).const_mul (cos gm)))
    have hfeq : ((fun x => cos (gm + x)) -
        (((fun _ => cos gm) - fun y => sin gm * id y) - fun y => cos gm * (y ^ 2 / 2))) = c2 := by
      funext y; simp only [Pi.sub_apply, id_eq, c2]; ring
    rw [hfeq] at hd
    exact (show -sin (gm + x) - (0 - sin gm * 1 - cos gm * (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2)) =
      -s1 x by simp only [s1]; norm_num; ring) ▸ hd
  have h3s_u : ∀ t, 0 ≤ t → s2 t ≤ t ^ 3 / 6 := fun t ht => by
    have h := nonneg_of_deriv_nn (f := fun x => x ^ 3 / 6 - s2 x)
      (f' := fun x => x ^ 2 / 2 - c1 x) (by simp [s2])
      (fun x => by
        have hd := (hasDerivAt_pt 6 3 x).sub (hds2 x)
        exact (show ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6 - c1 x = x ^ 2 / 2 - c1 x by norm_num; ring) ▸ hd)
      (fun x hx => by linarith [h2c_u x hx]) t ht; linarith
  have h3s_l : ∀ t, 0 ≤ t → -(t ^ 3 / 6) ≤ s2 t := fun t ht => by
    have h := nonneg_of_deriv_nn (f := fun x => x ^ 3 / 6 + s2 x)
      (f' := fun x => x ^ 2 / 2 + c1 x) (by simp [s2])
      (fun x => by
        have hd := (hasDerivAt_pt 6 3 x).add (hds2 x)
        exact (show ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6 + c1 x = x ^ 2 / 2 + c1 x by norm_num; ring) ▸ hd)
      (fun x hx => by linarith [h2c_l x hx]) t ht; linarith
  have h3c_u : ∀ t, 0 ≤ t → c2 t ≤ t ^ 3 / 6 := fun t ht => by
    have h := nonneg_of_deriv_nn (f := fun x => x ^ 3 / 6 - c2 x)
      (f' := fun x => x ^ 2 / 2 + s1 x) (by simp [c2])
      (fun x => by
        have hd := (hasDerivAt_pt 6 3 x).sub (hdc2 x)
        exact (show ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6 - -s1 x = x ^ 2 / 2 + s1 x by norm_num; ring) ▸ hd)
      (fun x hx => by linarith [h2s_l x hx]) t ht; linarith
  have h3c_l : ∀ t, 0 ≤ t → -(t ^ 3 / 6) ≤ c2 t := fun t ht => by
    have h := nonneg_of_deriv_nn (f := fun x => x ^ 3 / 6 + c2 x)
      (f' := fun x => x ^ 2 / 2 - s1 x) (by simp [c2])
      (fun x => by
        have hd := (hasDerivAt_pt 6 3 x).add (hdc2 x)
        exact (show ((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6 + -s1 x = x ^ 2 / 2 - s1 x by norm_num; ring) ▸ hd)
      (fun x hx => by linarith [h2s_u x hx]) t ht; linarith
  -- 4 阶
  let s3 := fun x => sin (gm + x) - (sin gm + cos gm * x - sin gm * x ^ 2 / 2 - cos gm * x ^ 3 / 6)
  let c3 := fun x => cos (gm + x) - (cos gm - sin gm * x - cos gm * x ^ 2 / 2 + sin gm * x ^ 3 / 6)
  have hds3 : ∀ x, HasDerivAt s3 (c2 x) x := fun x => by
    have hd := (hasDerivAt_shifted_sin gm x).sub
      ((((hasDerivAt_const x (sin gm)).add ((hasDerivAt_id x).const_mul (cos gm))).sub
        ((hasDerivAt_pt 2 2 x).const_mul (sin gm))).sub
        ((hasDerivAt_pt 6 3 x).const_mul (cos gm)))
    have hfeq : ((fun x => sin (gm + x)) -
        ((((fun _ => sin gm) + fun y => cos gm * id y) - fun y => sin gm * (y ^ 2 / 2)) -
          fun y => cos gm * (y ^ 3 / 6))) = s3 := by
      funext y; simp only [Pi.sub_apply, Pi.add_apply, id_eq, s3]; ring
    rw [hfeq] at hd
    exact (show cos (gm + x) - (0 + cos gm * 1 - sin gm * (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) -
      cos gm * (((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6)) = c2 x by simp only [c2]; norm_num; ring) ▸ hd
  have hdc3 : ∀ x, HasDerivAt c3 (-s2 x) x := fun x => by
    have hd := (hasDerivAt_shifted_cos gm x).sub
      ((((hasDerivAt_const x (cos gm)).sub ((hasDerivAt_id x).const_mul (sin gm))).sub
        ((hasDerivAt_pt 2 2 x).const_mul (cos gm))).add
        ((hasDerivAt_pt 6 3 x).const_mul (sin gm)))
    have hfeq : ((fun x => cos (gm + x)) -
        ((((fun _ => cos gm) - fun y => sin gm * id y) - fun y => cos gm * (y ^ 2 / 2)) +
          fun y => sin gm * (y ^ 3 / 6))) = c3 := by
      funext y; simp only [Pi.sub_apply, Pi.add_apply, id_eq, c3]; ring
    rw [hfeq] at hd
    exact (show -sin (gm + x) - (0 - sin gm * 1 - cos gm * (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) +
      sin gm * (((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6)) = -s2 x by simp only [s2]; norm_num; ring) ▸ hd
  have h4s_u : ∀ t, 0 ≤ t → s3 t ≤ t ^ 4 / 24 := fun t ht => by
    have h := nonneg_of_deriv_nn (f := fun x => x ^ 4 / 24 - s3 x)
      (f' := fun x => x ^ 3 / 6 - c2 x) (by simp [s3])
      (fun x => by
        have hd := (hasDerivAt_pt 24 4 x).sub (hds3 x)
        exact (show ((4 : ℕ) : ℝ) * x ^ (4 - 1) / 24 - c2 x = x ^ 3 / 6 - c2 x by norm_num; ring) ▸ hd)
      (fun x hx => by linarith [h3c_u x hx]) t ht; linarith
  have h4s_l : ∀ t, 0 ≤ t → -(t ^ 4 / 24) ≤ s3 t := fun t ht => by
    have h := nonneg_of_deriv_nn (f := fun x => x ^ 4 / 24 + s3 x)
      (f' := fun x => x ^ 3 / 6 + c2 x) (by simp [s3])
      (fun x => by
        have hd := (hasDerivAt_pt 24 4 x).add (hds3 x)
        exact (show ((4 : ℕ) : ℝ) * x ^ (4 - 1) / 24 + c2 x = x ^ 3 / 6 + c2 x by norm_num; ring) ▸ hd)
      (fun x hx => by linarith [h3c_l x hx]) t ht; linarith
  have h4c_u : ∀ t, 0 ≤ t → c3 t ≤ t ^ 4 / 24 := fun t ht => by
    have h := nonneg_of_deriv_nn (f := fun x => x ^ 4 / 24 - c3 x)
      (f' := fun x => x ^ 3 / 6 + s2 x) (by simp [c3])
      (fun x => by
        have hd := (hasDerivAt_pt 24 4 x).sub (hdc3 x)
        exact (show ((4 : ℕ) : ℝ) * x ^ (4 - 1) / 24 - -s2 x = x ^ 3 / 6 + s2 x by norm_num; ring) ▸ hd)
      (fun x hx => by linarith [h3s_l x hx]) t ht; linarith
  have h4c_l : ∀ t, 0 ≤ t → -(t ^ 4 / 24) ≤ c3 t := fun t ht => by
    have h := nonneg_of_deriv_nn (f := fun x => x ^ 4 / 24 + c3 x)
      (f' := fun x => x ^ 3 / 6 - s2 x) (by simp [c3])
      (fun x => by
        have hd := (hasDerivAt_pt 24 4 x).add (hdc3 x)
        exact (show ((4 : ℕ) : ℝ) * x ^ (4 - 1) / 24 + -s2 x = x ^ 3 / 6 - s2 x by norm_num; ring) ▸ hd)
      (fun x hx => by linarith [h3s_u x hx]) t ht; linarith
  -- 5 阶
  let s4 := fun x => sin (gm + x) - sinT4Approx (sin gm) (cos gm) x
  let c4 := fun x => cos (gm + x) - cosT4Approx (sin gm) (cos gm) x
  have hds4 : ∀ x, HasDerivAt s4 (c3 x) x := fun x => by
    have hd := (hasDerivAt_shifted_sin gm x).sub
      (((((hasDerivAt_const x (sin gm)).add ((hasDerivAt_id x).const_mul (cos gm))).sub
        ((hasDerivAt_pt 2 2 x).const_mul (sin gm))).sub
        ((hasDerivAt_pt 6 3 x).const_mul (cos gm))).add
        ((hasDerivAt_pt 24 4 x).const_mul (sin gm)))
    have hfeq : ((fun x => sin (gm + x)) -
        (((((fun _ => sin gm) + fun y => cos gm * id y) - fun y => sin gm * (y ^ 2 / 2)) -
          fun y => cos gm * (y ^ 3 / 6)) + fun y => sin gm * (y ^ 4 / 24))) = s4 := by
      funext y; simp only [Pi.sub_apply, Pi.add_apply, id_eq, s4, sinT4Approx]; ring
    rw [hfeq] at hd
    exact (show cos (gm + x) - (0 + cos gm * 1 - sin gm * (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) -
      cos gm * (((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6) +
      sin gm * (((4 : ℕ) : ℝ) * x ^ (4 - 1) / 24)) = c3 x by simp only [c3]; norm_num; ring) ▸ hd
  have hdc4 : ∀ x, HasDerivAt c4 (-s3 x) x := fun x => by
    have hd := (hasDerivAt_shifted_cos gm x).sub
      (((((hasDerivAt_const x (cos gm)).sub ((hasDerivAt_id x).const_mul (sin gm))).sub
        ((hasDerivAt_pt 2 2 x).const_mul (cos gm))).add
        ((hasDerivAt_pt 6 3 x).const_mul (sin gm))).add
        ((hasDerivAt_pt 24 4 x).const_mul (cos gm)))
    have hfeq : ((fun x => cos (gm + x)) -
        (((((fun _ => cos gm) - fun y => sin gm * id y) - fun y => cos gm * (y ^ 2 / 2)) +
          fun y => sin gm * (y ^ 3 / 6)) + fun y => cos gm * (y ^ 4 / 24))) = c4 := by
      funext y; simp only [Pi.sub_apply, Pi.add_apply, id_eq, c4, cosT4Approx]; ring
    rw [hfeq] at hd
    exact (show -sin (gm + x) - (0 - sin gm * 1 - cos gm * (((2 : ℕ) : ℝ) * x ^ (2 - 1) / 2) +
      sin gm * (((3 : ℕ) : ℝ) * x ^ (3 - 1) / 6) +
      cos gm * (((4 : ℕ) : ℝ) * x ^ (4 - 1) / 24)) = -s3 x by simp only [s3]; norm_num; ring) ▸ hd
  have h5s_u : s4 u ≤ u ^ 5 / 120 := by
    have h := nonneg_of_deriv_nn (f := fun x => x ^ 5 / 120 - s4 x)
      (f' := fun x => x ^ 4 / 24 - c3 x) (by simp [s4, sinT4Approx])
      (fun x => by
        have hd := (hasDerivAt_pt 120 5 x).sub (hds4 x)
        exact (show ((5 : ℕ) : ℝ) * x ^ (5 - 1) / 120 - c3 x = x ^ 4 / 24 - c3 x by norm_num; ring) ▸ hd)
      (fun x hx => by linarith [h4c_u x hx]) u hu; linarith
  have h5s_l : -(u ^ 5 / 120) ≤ s4 u := by
    have h := nonneg_of_deriv_nn (f := fun x => x ^ 5 / 120 + s4 x)
      (f' := fun x => x ^ 4 / 24 + c3 x) (by simp [s4, sinT4Approx])
      (fun x => by
        have hd := (hasDerivAt_pt 120 5 x).add (hds4 x)
        exact (show ((5 : ℕ) : ℝ) * x ^ (5 - 1) / 120 + c3 x = x ^ 4 / 24 + c3 x by norm_num; ring) ▸ hd)
      (fun x hx => by linarith [h4c_l x hx]) u hu; linarith
  have h5c_u : c4 u ≤ u ^ 5 / 120 := by
    have h := nonneg_of_deriv_nn (f := fun x => x ^ 5 / 120 - c4 x)
      (f' := fun x => x ^ 4 / 24 + s3 x) (by simp [c4, cosT4Approx])
      (fun x => by
        have hd := (hasDerivAt_pt 120 5 x).sub (hdc4 x)
        exact (show ((5 : ℕ) : ℝ) * x ^ (5 - 1) / 120 - -s3 x = x ^ 4 / 24 + s3 x by norm_num; ring) ▸ hd)
      (fun x hx => by linarith [h4s_l x hx]) u hu; linarith
  have h5c_l : -(u ^ 5 / 120) ≤ c4 u := by
    have h := nonneg_of_deriv_nn (f := fun x => x ^ 5 / 120 + c4 x)
      (f' := fun x => x ^ 4 / 24 - s3 x) (by simp [c4, cosT4Approx])
      (fun x => by
        have hd := (hasDerivAt_pt 120 5 x).add (hdc4 x)
        exact (show ((5 : ℕ) : ℝ) * x ^ (5 - 1) / 120 + -s3 x = x ^ 4 / 24 - s3 x by norm_num; ring) ▸ hd)
      (fun x hx => by linarith [h4s_u x hx]) u hu; linarith
  exact ⟨abs_le.mpr ⟨h5s_l, h5s_u⟩, abs_le.mpr ⟨h5c_l, h5c_u⟩⟩

/-- 全实数上的正弦 4 阶泰勒余项界 `|sin(gm + u) - sinT4Approx (sin gm) (cos gm) u| ≤ |u|^5 / 120`。 -/
theorem abs_sin_sub_sinT4_le (gm u : ℝ) :
    |sin (gm + u) - sinT4Approx (sin gm) (cos gm) u| ≤ |u| ^ 5 / 120 := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]; exact (taylor4_rem_nonneg gm hu).1
  · have h := (taylor4_rem_nonneg (-gm) (show 0 ≤ -u by linarith)).1
    have h1 : sin (-gm + -u) = -sin (gm + u) := by
      rw [show -gm + -u = -(gm + u) by ring, sin_neg]
    have h2 : sinT4Approx (sin (-gm)) (cos (-gm)) (-u) = -sinT4Approx (sin gm) (cos gm) u := by
      rw [sin_neg, cos_neg]; unfold sinT4Approx; ring
    rw [h1, h2, show -sin (gm + u) - -sinT4Approx (sin gm) (cos gm) u =
      -(sin (gm + u) - sinT4Approx (sin gm) (cos gm) u) by ring, abs_neg] at h
    rw [abs_of_nonpos hu]; exact h

/-- 全实数上的余弦 4 阶泰勒余项界 `|cos(gm + u) - cosT4Approx (sin gm) (cos gm) u| ≤ |u|^5 / 120`。 -/
theorem abs_cos_sub_cosT4_le (gm u : ℝ) :
    |cos (gm + u) - cosT4Approx (sin gm) (cos gm) u| ≤ |u| ^ 5 / 120 := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]; exact (taylor4_rem_nonneg gm hu).2
  · have h := (taylor4_rem_nonneg (-gm) (show 0 ≤ -u by linarith)).2
    have h1 : cos (-gm + -u) = cos (gm + u) := by
      rw [show -gm + -u = -(gm + u) by ring, cos_neg]
    have h2 : cosT4Approx (sin (-gm)) (cos (-gm)) (-u) = cosT4Approx (sin gm) (cos gm) u := by
      rw [sin_neg, cos_neg]; unfold cosT4Approx; ring
    rw [h1, h2] at h
    rw [abs_of_nonpos hu]; exact h

/-- `err_gt` 误差界（正弦）：完全对齐 `checkJob3ExactLink` 与 `checkJob0ExactLink`。 -/
theorem abs_sin_sub_sinT4Approx_le {gm u rad err_g0 sgm cgm : ℝ}
    (hu : |u| ≤ rad)
    (hs_err : |sin gm - sgm| ≤ err_g0)
    (hc_err : |cos gm - cgm| ≤ err_g0) :
    let rad_sum := 1 + rad + rad ^ 2 / 2 + rad ^ 3 / 6 + rad ^ 4 / 24
    |sin (gm + u) - sinT4Approx sgm cgm u| ≤ err_g0 * rad_sum + rad ^ 5 / 120 := by
  dsimp only
  have herr_nn : 0 ≤ err_g0 := (abs_nonneg _).trans hs_err
  have hrad_nn : 0 ≤ rad := (abs_nonneg u).trans hu
  have hdiff : sinT4Approx (sin gm) (cos gm) u - sinT4Approx sgm cgm u =
      (sin gm - sgm) * (1 - u ^ 2 / 2 + u ^ 4 / 24) + (cos gm - cgm) * (u - u ^ 3 / 6) := by
    unfold sinT4Approx; ring
  have hcoef : |sinT4Approx (sin gm) (cos gm) u - sinT4Approx sgm cgm u| ≤
      err_g0 * (1 + rad + rad ^ 2 / 2 + rad ^ 3 / 6 + rad ^ 4 / 24) := by
    rw [hdiff]
    have ha1 : |1 - u ^ 2 / 2 + u ^ 4 / 24| ≤ 1 + |u| ^ 2 / 2 + |u| ^ 4 / 24 := by
      have h1 : |(1 : ℝ) - u ^ 2 / 2| ≤ 1 + |u ^ 2 / 2| := abs_sub _ _
      have h2 : |1 - u ^ 2 / 2 + u ^ 4 / 24| ≤ |1 - u ^ 2 / 2| + |u ^ 4 / 24| := abs_add_le _ _
      have h3 : |u ^ 2 / 2| = |u| ^ 2 / 2 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h4 : |u ^ 4 / 24| = |u| ^ 4 / 24 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      linarith
    have ha2 : |u - u ^ 3 / 6| ≤ |u| + |u| ^ 3 / 6 := by
      have h1 : |u - u ^ 3 / 6| ≤ |u| + |u ^ 3 / 6| := abs_sub _ _
      have h2 : |u ^ 3 / 6| = |u| ^ 3 / 6 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      linarith
    have hsum_le : 1 + |u| + |u| ^ 2 / 2 + |u| ^ 3 / 6 + |u| ^ 4 / 24 ≤
        1 + rad + rad ^ 2 / 2 + rad ^ 3 / 6 + rad ^ 4 / 24 := by
      have hp2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
      have hp3 := pow_le_pow_left₀ (abs_nonneg u) hu 3
      have hp4 := pow_le_pow_left₀ (abs_nonneg u) hu 4
      linarith
    calc |(sin gm - sgm) * (1 - u ^ 2 / 2 + u ^ 4 / 24) + (cos gm - cgm) * (u - u ^ 3 / 6)|
        ≤ |(sin gm - sgm) * (1 - u ^ 2 / 2 + u ^ 4 / 24)| +
          |(cos gm - cgm) * (u - u ^ 3 / 6)| := abs_add_le _ _
      _ = |sin gm - sgm| * |1 - u ^ 2 / 2 + u ^ 4 / 24| +
          |cos gm - cgm| * |u - u ^ 3 / 6| := by rw [abs_mul, abs_mul]
      _ ≤ err_g0 * (1 + |u| ^ 2 / 2 + |u| ^ 4 / 24) +
          err_g0 * (|u| + |u| ^ 3 / 6) := by nlinarith [abs_nonneg (1 - u ^ 2 / 2 + u ^ 4 / 24), abs_nonneg (u - u ^ 3 / 6)]
      _ = err_g0 * (1 + |u| + |u| ^ 2 / 2 + |u| ^ 3 / 6 + |u| ^ 4 / 24) := by ring
      _ ≤ err_g0 * (1 + rad + rad ^ 2 / 2 + rad ^ 3 / 6 + rad ^ 4 / 24) :=
          mul_le_mul_of_nonneg_left hsum_le herr_nn
  have htri : |sin (gm + u) - sinT4Approx sgm cgm u| ≤
      |sin (gm + u) - sinT4Approx (sin gm) (cos gm) u| +
      |sinT4Approx (sin gm) (cos gm) u - sinT4Approx sgm cgm u| := by
    have := abs_add_le (sin (gm + u) - sinT4Approx (sin gm) (cos gm) u)
      (sinT4Approx (sin gm) (cos gm) u - sinT4Approx sgm cgm u)
    simpa [sub_add_sub_cancel] using this
  have hpow5 : |u| ^ 5 / 120 ≤ rad ^ 5 / 120 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg u) hu 5) (by norm_num)
  linarith [abs_sin_sub_sinT4_le gm u]

/-- `err_gt` 误差界（余弦）：完全对齐 `checkJob3ExactLink` 与 `checkJob0ExactLink`。 -/
theorem abs_cos_sub_cosT4Approx_le {gm u rad err_g0 sgm cgm : ℝ}
    (hu : |u| ≤ rad)
    (hs_err : |sin gm - sgm| ≤ err_g0)
    (hc_err : |cos gm - cgm| ≤ err_g0) :
    let rad_sum := 1 + rad + rad ^ 2 / 2 + rad ^ 3 / 6 + rad ^ 4 / 24
    |cos (gm + u) - cosT4Approx sgm cgm u| ≤ err_g0 * rad_sum + rad ^ 5 / 120 := by
  dsimp only
  have herr_nn : 0 ≤ err_g0 := (abs_nonneg _).trans hs_err
  have hdiff : cosT4Approx (sin gm) (cos gm) u - cosT4Approx sgm cgm u =
      (cos gm - cgm) * (1 - u ^ 2 / 2 + u ^ 4 / 24) - (sin gm - sgm) * (u - u ^ 3 / 6) := by
    unfold cosT4Approx; ring
  have hcoef : |cosT4Approx (sin gm) (cos gm) u - cosT4Approx sgm cgm u| ≤
      err_g0 * (1 + rad + rad ^ 2 / 2 + rad ^ 3 / 6 + rad ^ 4 / 24) := by
    rw [hdiff]
    have ha1 : |1 - u ^ 2 / 2 + u ^ 4 / 24| ≤ 1 + |u| ^ 2 / 2 + |u| ^ 4 / 24 := by
      have h1 : |(1 : ℝ) - u ^ 2 / 2| ≤ 1 + |u ^ 2 / 2| := abs_sub _ _
      have h2 : |1 - u ^ 2 / 2 + u ^ 4 / 24| ≤ |1 - u ^ 2 / 2| + |u ^ 4 / 24| := abs_add_le _ _
      have h3 : |u ^ 2 / 2| = |u| ^ 2 / 2 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h4 : |u ^ 4 / 24| = |u| ^ 4 / 24 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 24)]
      linarith
    have ha2 : |u - u ^ 3 / 6| ≤ |u| + |u| ^ 3 / 6 := by
      have h1 : |u - u ^ 3 / 6| ≤ |u| + |u ^ 3 / 6| := abs_sub _ _
      have h2 : |u ^ 3 / 6| = |u| ^ 3 / 6 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      linarith
    have hsum_le : 1 + |u| + |u| ^ 2 / 2 + |u| ^ 3 / 6 + |u| ^ 4 / 24 ≤
        1 + rad + rad ^ 2 / 2 + rad ^ 3 / 6 + rad ^ 4 / 24 := by
      have hp2 := pow_le_pow_left₀ (abs_nonneg u) hu 2
      have hp3 := pow_le_pow_left₀ (abs_nonneg u) hu 3
      have hp4 := pow_le_pow_left₀ (abs_nonneg u) hu 4
      linarith
    calc |(cos gm - cgm) * (1 - u ^ 2 / 2 + u ^ 4 / 24) - (sin gm - sgm) * (u - u ^ 3 / 6)|
        ≤ |(cos gm - cgm) * (1 - u ^ 2 / 2 + u ^ 4 / 24)| +
          |(sin gm - sgm) * (u - u ^ 3 / 6)| := abs_sub _ _
      _ = |cos gm - cgm| * |1 - u ^ 2 / 2 + u ^ 4 / 24| +
          |sin gm - sgm| * |u - u ^ 3 / 6| := by rw [abs_mul, abs_mul]
      _ ≤ err_g0 * (1 + |u| ^ 2 / 2 + |u| ^ 4 / 24) +
          err_g0 * (|u| + |u| ^ 3 / 6) := by nlinarith [abs_nonneg (1 - u ^ 2 / 2 + u ^ 4 / 24), abs_nonneg (u - u ^ 3 / 6)]
      _ = err_g0 * (1 + |u| + |u| ^ 2 / 2 + |u| ^ 3 / 6 + |u| ^ 4 / 24) := by ring
      _ ≤ err_g0 * (1 + rad + rad ^ 2 / 2 + rad ^ 3 / 6 + rad ^ 4 / 24) :=
          mul_le_mul_of_nonneg_left hsum_le herr_nn
  have htri : |cos (gm + u) - cosT4Approx sgm cgm u| ≤
      |cos (gm + u) - cosT4Approx (sin gm) (cos gm) u| +
      |cosT4Approx (sin gm) (cos gm) u - cosT4Approx sgm cgm u| := by
    have := abs_add_le (cos (gm + u) - cosT4Approx (sin gm) (cos gm) u)
      (cosT4Approx (sin gm) (cos gm) u - cosT4Approx sgm cgm u)
    simpa [sub_add_sub_cancel] using this
  have hpow5 : |u| ^ 5 / 120 ≤ rad ^ 5 / 120 :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg u) hu 5) (by norm_num)
  linarith [abs_cos_sub_cosT4_le gm u]

/-- `job3`/`job0` 中使用的 `rad_sum` 与 `err_gt` 表达式的实数等式与组合可靠性。 -/
theorem errGt_sound {z0 z1 q0 q1 : Int × Nat} {s t : ℝ}
    (hz0d : 0 < z0.2) (hz1d : 0 < z1.2) (hq0d : 0 < q0.2) (hq1d : 0 < q1.2)
    (hzle : qVal z0 ≤ qVal z1) (hqle : qVal q0 ≤ qVal q1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let g0 := spQAdd z0 q0
    let g1 := spQAdd z1 q1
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
    let facs : List Nat := [1, 1, 2, 6, 24]
    let rad_sum := (List.range 5).foldl (fun (acc, rp) m =>
      (spQAdd acc (spQMul rp (1, facs.getD m 1)), spQMul rp rad_g)) ((0, 1), (1, 1)) |>.1
    let err_gt := spQAdd (spQMul err_g0 rad_sum) (spQMul (rad_g.1 ^ 5, rad_g.2 ^ 5) (1, 120))
    let z := qVal z0 + (qVal z1 - qVal z0) * s
    let q := qVal q0 + (qVal q1 - qVal q0) * t
    let u := (z + q) - qVal gm
    0 < gm.2 ∧ 0 < rad_g.2 ∧ 0 < rad_sum.2 ∧ 0 < err_gt.2 ∧ 0 ≤ qVal err_gt ∧
      |sin (z + q) - sinT4Approx (qVal sgm) (qVal cgm) u| ≤ qVal err_gt ∧
      |cos (z + q) - cosT4Approx (qVal sgm) (qVal cgm) u| ≤ qVal err_gt := by
  dsimp only
  set g0 := spQAdd z0 q0
  set g1 := spQAdd z1 q1
  have hg0d : 0 < g0.2 := spQAdd_den_pos hz0d hq0d
  have hg1d : 0 < g1.2 := spQAdd_den_pos hz1d hq1d
  have hg0e : qVal g0 = qVal z0 + qVal q0 := qVal_spQAdd hz0d hq0d
  have hg1e : qVal g1 = qVal z1 + qVal q1 := qVal_spQAdd hz1d hq1d
  set gm := spQMul (spQAdd g0 g1) (1, 2)
  set rad_g := spQMul (spQSub g1 g0) (1, 2)
  have h2d : 0 < (2 : Nat) := by norm_num
  have hgm_d : 0 < gm.2 := spQMul_den_pos (spQAdd_den_pos hg0d hg1d) h2d
  have hrad_d : 0 < rad_g.2 := spQMul_den_pos (spQSub_den_pos hg1d hg0d) h2d
  have hgm_e : qVal gm = (qVal g0 + qVal g1) / 2 := by
    show qVal (spQMul (spQAdd g0 g1) (1, 2)) = _
    rw [qVal_spQMul (spQAdd_den_pos hg0d hg1d) h2d, qVal_spQAdd hg0d hg1d]; unfold qVal; norm_num; ring
  have hrad_e : qVal rad_g = (qVal g1 - qVal g0) / 2 := by
    show qVal (spQMul (spQSub g1 g0) (1, 2)) = _
    rw [qVal_spQMul (spQSub_den_pos hg1d hg0d) h2d, qVal_spQSub hg1d hg0d]; unfold qVal; norm_num; ring
  have hmid := spTrigMidpoint_sound hgm_d
  dsimp only at hmid
  obtain ⟨_, _, _, _, _, _, _, _, herr_g0_d, herr_g0_nn, hc_err, hs_err⟩ := hmid
  -- 展开 rad_sum（5 步 foldl）
  set facs : List Nat := [1, 1, 2, 6, 24]
  set r0 : Int × Nat := (0, 1)
  set p0 : Int × Nat := (1, 1)
  set p1 := spQMul p0 rad_g
  set r1 := spQAdd r0 (spQMul p0 (1, 1))
  set p2 := spQMul p1 rad_g
  set r2 := spQAdd r1 (spQMul p1 (1, 1))
  set p3 := spQMul p2 rad_g
  set r3 := spQAdd r2 (spQMul p2 (1, 2))
  set p4 := spQMul p3 rad_g
  set r4 := spQAdd r3 (spQMul p3 (1, 6))
  set r5 := spQAdd r4 (spQMul p4 (1, 24))
  have hp0d : 0 < p0.2 := by norm_num [p0]
  have hp1d : 0 < p1.2 := spQMul_den_pos hp0d hrad_d
  have hp2d : 0 < p2.2 := spQMul_den_pos hp1d hrad_d
  have hp3d : 0 < p3.2 := spQMul_den_pos hp2d hrad_d
  have hp4d : 0 < p4.2 := spQMul_den_pos hp3d hrad_d
  have hr0d : 0 < r0.2 := by norm_num [r0]
  have hr1d : 0 < r1.2 := spQAdd_den_pos hr0d (spQMul_den_pos hp0d (by norm_num))
  have hr2d : 0 < r2.2 := spQAdd_den_pos hr1d (spQMul_den_pos hp1d (by norm_num))
  have hr3d : 0 < r3.2 := spQAdd_den_pos hr2d (spQMul_den_pos hp2d (by norm_num))
  have hr4d : 0 < r4.2 := spQAdd_den_pos hr3d (spQMul_den_pos hp3d (by norm_num))
  have hr5d : 0 < r5.2 := spQAdd_den_pos hr4d (spQMul_den_pos hp4d (by norm_num))
  have hr5_eq : ((List.range 5).foldl (fun (acc, rp) m =>
      (spQAdd acc (spQMul rp (1, facs.getD m 1)), spQMul rp rad_g)) ((0, 1), (1, 1))).1 = r5 := by
    simp [List.range_succ, List.foldl_cons, List.foldl_nil, facs, r0, p0, r1, p1, r2, p2, r3, p3, r4, p4, r5]
  have hp1e : qVal p1 = qVal rad_g := by
    show qVal (spQMul p0 rad_g) = _; rw [qVal_spQMul hp0d hrad_d]; unfold qVal p0; norm_num
  have hp2e : qVal p2 = (qVal rad_g) ^ 2 := by
    show qVal (spQMul p1 rad_g) = _; rw [qVal_spQMul hp1d hrad_d, hp1e]; ring
  have hp3e : qVal p3 = (qVal rad_g) ^ 3 := by
    show qVal (spQMul p2 rad_g) = _; rw [qVal_spQMul hp2d hrad_d, hp2e]; ring
  have hp4e : qVal p4 = (qVal rad_g) ^ 4 := by
    show qVal (spQMul p3 rad_g) = _; rw [qVal_spQMul hp3d hrad_d, hp3e]; ring
  have hr5_val : qVal r5 = 1 + qVal rad_g + (qVal rad_g) ^ 2 / 2 + (qVal rad_g) ^ 3 / 6 +
      (qVal rad_g) ^ 4 / 24 := by
    show qVal (spQAdd r4 (spQMul p4 (1, 24))) = _
    rw [qVal_spQAdd hr4d (spQMul_den_pos hp4d (by norm_num)),
        qVal_spQMul hp4d (by norm_num), hp4e]
    change qVal (spQAdd r3 (spQMul p3 (1, 6))) + _ = _
    rw [qVal_spQAdd hr3d (spQMul_den_pos hp3d (by norm_num)),
        qVal_spQMul hp3d (by norm_num), hp3e]
    change qVal (spQAdd r2 (spQMul p2 (1, 2))) + _ + _ = _
    rw [qVal_spQAdd hr2d (spQMul_den_pos hp2d (by norm_num)),
        qVal_spQMul hp2d (by norm_num), hp2e]
    change qVal (spQAdd r1 (spQMul p1 (1, 1))) + _ + _ + _ = _
    rw [qVal_spQAdd hr1d (spQMul_den_pos hp1d (by norm_num)),
        qVal_spQMul hp1d (by norm_num), hp1e]
    change qVal (spQAdd r0 (spQMul p0 (1, 1))) + _ + _ + _ + _ = _
    rw [qVal_spQAdd hr0d (spQMul_den_pos hp0d (by norm_num)),
        qVal_spQMul hp0d (by norm_num)]
    unfold qVal r0 p0; norm_num; ring
  have hrad5_d : 0 < (rad_g.1 ^ 5, rad_g.2 ^ 5).2 := pow_pos hrad_d 5
  have hterm2_d : 0 < (spQMul (rad_g.1 ^ 5, rad_g.2 ^ 5) (1, 120)).2 :=
    spQMul_den_pos hrad5_d (by norm_num)
  have hterm2_val : qVal (spQMul (rad_g.1 ^ 5, rad_g.2 ^ 5) (1, 120)) = (qVal rad_g) ^ 5 / 120 := by
    rw [qVal_spQMul hrad5_d (by norm_num)]
    unfold qVal; push_cast; rw [div_pow]; ring
  set err_g0 := if spQLe (spQMul (spQSub ((spCosBounds gm gm).2.1.getD 0 0, (spCosBounds gm gm).2.2)
      ((spCosBounds gm gm).1.1.getD 0 0, (spCosBounds gm gm).1.2)) (1, 2))
      (spQMul (spQSub ((spSinBounds gm gm).2.1.getD 0 0, (spSinBounds gm gm).2.2)
      ((spSinBounds gm gm).1.1.getD 0 0, (spSinBounds gm gm).1.2)) (1, 2))
    then spQMul (spQSub ((spSinBounds gm gm).2.1.getD 0 0, (spSinBounds gm gm).2.2)
      ((spSinBounds gm gm).1.1.getD 0 0, (spSinBounds gm gm).1.2)) (1, 2)
    else spQMul (spQSub ((spCosBounds gm gm).2.1.getD 0 0, (spCosBounds gm gm).2.2)
      ((spCosBounds gm gm).1.1.getD 0 0, (spCosBounds gm gm).1.2)) (1, 2)
  have herr_gt_d : 0 < (spQAdd (spQMul err_g0 r5) (spQMul (rad_g.1 ^ 5, rad_g.2 ^ 5) (1, 120))).2 :=
    spQAdd_den_pos (spQMul_den_pos herr_g0_d hr5d) hterm2_d
  have herr_gt_val : qVal (spQAdd (spQMul err_g0 r5) (spQMul (rad_g.1 ^ 5, rad_g.2 ^ 5) (1, 120))) =
      qVal err_g0 * (1 + qVal rad_g + (qVal rad_g) ^ 2 / 2 + (qVal rad_g) ^ 3 / 6 +
        (qVal rad_g) ^ 4 / 24) + (qVal rad_g) ^ 5 / 120 := by
    rw [qVal_spQAdd (spQMul_den_pos herr_g0_d hr5d) hterm2_d,
        qVal_spQMul herr_g0_d hr5d, hr5_val, hterm2_val]
  set z := qVal z0 + (qVal z1 - qVal z0) * s
  set q := qVal q0 + (qVal q1 - qVal q0) * t
  set u := (z + q) - qVal gm
  have hu_le : |u| ≤ qVal rad_g := by
    have hlo_z : 0 ≤ (qVal z1 - qVal z0) * s := mul_nonneg (sub_nonneg.mpr hzle) hs0
    have hhi_z : 0 ≤ (qVal z1 - qVal z0) * (1 - s) := mul_nonneg (sub_nonneg.mpr hzle) (by linarith only [hs1])
    have hlo_q : 0 ≤ (qVal q1 - qVal q0) * t := mul_nonneg (sub_nonneg.mpr hqle) ht0
    have hhi_q : 0 ≤ (qVal q1 - qVal q0) * (1 - t) := mul_nonneg (sub_nonneg.mpr hqle) (by linarith only [ht1])
    refine abs_le.mpr ⟨?_, ?_⟩
    · dsimp only [u, z, q]; linarith only [hlo_z, hlo_q, hg0e, hg1e, hgm_e, hrad_e]
    · dsimp only [u, z, q]; linarith only [hhi_z, hhi_q, hg0e, hg1e, hgm_e, hrad_e]
  have hrad_nn : 0 ≤ qVal rad_g := (abs_nonneg u).trans hu_le
  have hsin_bd := abs_sin_sub_sinT4Approx_le hu_le hs_err hc_err
  have hcos_bd := abs_cos_sub_cosT4Approx_le hu_le hs_err hc_err
  rw [show qVal gm + u = z + q by simp [u]] at hsin_bd hcos_bd
  rw [hr5_eq]
  refine ⟨hgm_d, hrad_d, hr5d, herr_gt_d, ?_, ?_, ?_⟩
  · rw [herr_gt_val]; positivity
  · rw [herr_gt_val]; exact hsin_bd
  · rw [herr_gt_val]; exact hcos_bd

/-! ## 5. `Lean17JData` 真实输入范围核内检查与实例化 -/

/-- 检查单个有理区间 `[a, b]` 是否分母为正且 `a ≤ b`。 -/
def checkQInterval (a b : Int × Nat) : Bool :=
  a.2 > 0 && b.2 > 0 && spQLe a b

/-- 全部 10 个 `odeSeg` 证书段的区间合法性（纯内核 `by decide`）。 -/
theorem odeSegCerts_intervals_ok :
    Data.odeSegCerts.all (fun s => checkQInterval s.g0 s.g1) = true := by decide

/-- 全部 `job1`、`job2`、`job3`、`job0` 证书盒的 `q`、`z` 区间合法性（纯内核 `by decide`）。 -/
theorem job1Certs_intervals_ok :
    Data.job1Certs.all (fun b => checkQInterval b.q0 b.q1) = true := by decide

theorem job2Certs_intervals_ok :
    Data.job2Certs.all (fun b => checkQInterval b.q0 b.q1) = true := by decide

theorem job3Certs_intervals_ok :
    Data.job3Certs.all (fun b => checkQInterval b.z0 b.z1 && checkQInterval b.q0 b.q1) = true := by
  decide

theorem job0Certs_intervals_ok :
    Data.job0Certs.all (fun b => checkQInterval b.z0 b.z1 && checkQInterval b.q0 b.q1) = true := by
  decide

/-- 真实 `job1`/`job2`/`job3`/`job0` 中全部 `q` 区间均落在 `[-42/1000, 42/1000]` 内。 -/
theorem jobCerts_q_in_QDom :
    Data.job1Certs.all (fun b => spQLe (-42, 1000) b.q0 && spQLe b.q1 (42, 1000)) = true ∧
    Data.job2Certs.all (fun b => spQLe (-42, 1000) b.q0 && spQLe b.q1 (42, 1000)) = true ∧
    Data.job3Certs.all (fun b => spQLe (-42, 1000) b.q0 && spQLe b.q1 (42, 1000)) = true ∧
    Data.job0Certs.all (fun b => spQLe (-42, 1000) b.q0 && spQLe b.q1 (42, 1000)) = true := by
  refine ⟨by decide, by decide, by decide, by decide⟩

private theorem unpack_checkQInterval {a b : Int × Nat} (h : checkQInterval a b = true) :
    0 < a.2 ∧ 0 < b.2 ∧ qVal a ≤ qVal b := by
  unfold checkQInterval at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, (spQLe_iff h.1.1 h.1.2).mp h.2⟩

/-- **真实证书实例化 1**：全部 10 个 `odeSeg`（含跨零的 `odeSeg6 = [-1/5, 1/20]`）上的
    `spCosBounds` 与 `spSinBounds` 实数可靠性。 -/
theorem odeSegCerts_trig_sound {seg : Data.OdeSegCert} (hseg : seg ∈ Data.odeSegCerts)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let g := qVal seg.g0 + (qVal seg.g1 - qVal seg.g0) * s
    let (cLo, cHi) := spCosBounds seg.g0 seg.g1
    let (sLo, sHi) := spSinBounds seg.g0 seg.g1
    0 < cLo.2 ∧ 0 < cHi.2 ∧ 0 < sLo.2 ∧ 0 < sHi.2 ∧
      spEval cLo s ≤ cos g ∧ cos g ≤ spEval cHi s ∧
      spEval sLo s ≤ sin g ∧ sin g ≤ spEval sHi s := by
  obtain ⟨h0d, h1d, hle⟩ := unpack_checkQInterval (List.all_eq_true.mp odeSegCerts_intervals_ok seg hseg)
  have hc := spCosBounds_sound s h0d h1d
  have hs := spSinBounds_sound h0d h1d hle hs0 hs1
  dsimp only at hc hs ⊢
  exact ⟨hc.1, hc.2.1, hs.1, hs.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2, hs.2.2.1, hs.2.2.2⟩

/-- **真实证书实例化 2**：`job1`（`g = -837/1000`）与 `job2`（`g = 55/100`）上的
    `spCosBounds`/`spSinBounds` 中点误差与 `spSinQBound`/`spCosQBound` 实数可靠性。 -/
theorem job1_g_trig_sound :
    let gv : Int × Nat := (-837, 1000)
    let (cLo, cHi) := spCosBounds gv gv
    let (sLo, sHi) := spSinBounds gv gv
    let cl : Int × Nat := (cLo.1.getD 0 0, cLo.2)
    let ch : Int × Nat := (cHi.1.getD 0 0, cHi.2)
    let sl : Int × Nat := (sLo.1.getD 0 0, sLo.2)
    let sh : Int × Nat := (sHi.1.getD 0 0, sHi.2)
    let cg := spQMul (spQAdd cl ch) (1, 2)
    let sg := spQMul (spQAdd sl sh) (1, 2)
    let ec := spQMul (spQSub ch cl) (1, 2)
    let es := spQMul (spQSub sh sl) (1, 2)
    let err_g0 := if spQLe ec es then es else ec
    0 < err_g0.2 ∧ 0 ≤ qVal err_g0 ∧
      |cos (qVal gv) - qVal cg| ≤ qVal err_g0 ∧
      |sin (qVal gv) - qVal sg| ≤ qVal err_g0 := by
  have h := spTrigMidpoint_sound (gv := (-837, 1000)) (by norm_num)
  dsimp only at h ⊢
  exact ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

theorem job2_g_trig_sound :
    let gv : Int × Nat := (55, 100)
    let (cLo, cHi) := spCosBounds gv gv
    let (sLo, sHi) := spSinBounds gv gv
    let cl : Int × Nat := (cLo.1.getD 0 0, cLo.2)
    let ch : Int × Nat := (cHi.1.getD 0 0, cHi.2)
    let sl : Int × Nat := (sLo.1.getD 0 0, sLo.2)
    let sh : Int × Nat := (sHi.1.getD 0 0, sHi.2)
    let cg := spQMul (spQAdd cl ch) (1, 2)
    let sg := spQMul (spQAdd sl sh) (1, 2)
    let ec := spQMul (spQSub ch cl) (1, 2)
    let es := spQMul (spQSub sh sl) (1, 2)
    let err_g0 := if spQLe ec es then es else ec
    0 < err_g0.2 ∧ 0 ≤ qVal err_g0 ∧
      |cos (qVal gv) - qVal cg| ≤ qVal err_g0 ∧
      |sin (qVal gv) - qVal sg| ≤ qVal err_g0 := by
  have h := spTrigMidpoint_sound (gv := (55, 100)) (by norm_num)
  dsimp only at h ⊢
  exact ⟨h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2⟩

theorem job1Certs_q_trig_sound {b : Data.Job12Cert} (hb : b ∈ Data.job1Certs)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let q := qVal b.q0 + (qVal b.q1 - qVal b.q0) * s
    let (ps, errs) := spSinQBound b.q0 b.q1
    let (pc, errc) := spCosQBound b.q0 b.q1
    0 < ps.2 ∧ 0 < errs.2 ∧ 0 < pc.2 ∧ 0 < errc.2 ∧
      |sin q - spEval ps s| ≤ qVal errs ∧
      |cos q - spEval pc s| ≤ qVal errc := by
  obtain ⟨h0d, h1d, _⟩ := unpack_checkQInterval (List.all_eq_true.mp job1Certs_intervals_ok b hb)
  have hsin := spSinQBound_sound h0d h1d hs0 hs1
  have hcos := spCosQBound_sound h0d h1d hs0 hs1
  dsimp only at hsin hcos ⊢
  exact ⟨hsin.1, hsin.2.1, hcos.1, hcos.2.1, hsin.2.2.2.2.1, hcos.2.2.2.2.1⟩

theorem job2Certs_q_trig_sound {b : Data.Job12Cert} (hb : b ∈ Data.job2Certs)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let q := qVal b.q0 + (qVal b.q1 - qVal b.q0) * s
    let (ps, errs) := spSinQBound b.q0 b.q1
    let (pc, errc) := spCosQBound b.q0 b.q1
    0 < ps.2 ∧ 0 < errs.2 ∧ 0 < pc.2 ∧ 0 < errc.2 ∧
      |sin q - spEval ps s| ≤ qVal errs ∧
      |cos q - spEval pc s| ≤ qVal errc := by
  obtain ⟨h0d, h1d, _⟩ := unpack_checkQInterval (List.all_eq_true.mp job2Certs_intervals_ok b hb)
  have hsin := spSinQBound_sound h0d h1d hs0 hs1
  have hcos := spCosQBound_sound h0d h1d hs0 hs1
  dsimp only at hsin hcos ⊢
  exact ⟨hsin.1, hsin.2.1, hcos.1, hcos.2.1, hsin.2.2.2.2.1, hcos.2.2.2.2.1⟩

/-- **真实证书实例化 3**：全部 12 个 `job3Certs` 盒上的 `err_gt`、`spSinQBound`、`spCosQBound` 实数可靠性。 -/
theorem job3Certs_trig_sound {b : Data.Job3Cert} (hb : b ∈ Data.job3Certs)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let g0 := spQAdd b.z0 b.q0
    let g1 := spQAdd b.z1 b.q1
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
    let facs : List Nat := [1, 1, 2, 6, 24]
    let rad_sum := (List.range 5).foldl (fun (acc, rp) m =>
      (spQAdd acc (spQMul rp (1, facs.getD m 1)), spQMul rp rad_g)) ((0, 1), (1, 1)) |>.1
    let err_gt := spQAdd (spQMul err_g0 rad_sum) (spQMul (rad_g.1 ^ 5, rad_g.2 ^ 5) (1, 120))
    let (ps, errs) := spSinQBound b.q0 b.q1
    let (pc, errc) := spCosQBound b.q0 b.q1
    let z := qVal b.z0 + (qVal b.z1 - qVal b.z0) * s
    let q := qVal b.q0 + (qVal b.q1 - qVal b.q0) * t
    let u := (z + q) - qVal gm
    0 < err_gt.2 ∧ 0 < ps.2 ∧ 0 < errs.2 ∧ 0 < pc.2 ∧ 0 < errc.2 ∧
      |sin (z + q) - sinT4Approx (qVal sgm) (qVal cgm) u| ≤ qVal err_gt ∧
      |cos (z + q) - cosT4Approx (qVal sgm) (qVal cgm) u| ≤ qVal err_gt ∧
      |sin q - spEval ps t| ≤ qVal errs ∧
      |cos q - spEval pc t| ≤ qVal errc := by
  have hall := List.all_eq_true.mp job3Certs_intervals_ok b hb
  simp only [Bool.and_eq_true] at hall
  obtain ⟨hz0d, hz1d, hzle⟩ := unpack_checkQInterval hall.1
  obtain ⟨hq0d, hq1d, hqle⟩ := unpack_checkQInterval hall.2
  have hg := errGt_sound hz0d hz1d hq0d hq1d hzle hqle hs0 hs1 ht0 ht1
  have hsq := spSinQBound_sound hq0d hq1d ht0 ht1
  have hcq := spCosQBound_sound hq0d hq1d ht0 ht1
  dsimp only at hg hsq hcq ⊢
  exact ⟨hg.2.2.2.1, hsq.1, hsq.2.1, hcq.1, hcq.2.1,
    hg.2.2.2.2.2.1, hg.2.2.2.2.2.2, hsq.2.2.2.2.1, hcq.2.2.2.2.1⟩

/-- **真实证书实例化 4**：全部 42 个 `job0Certs` 盒上的 `err_gt`、`spSinQBound`、`spCosQBound` 实数可靠性。 -/
theorem job0Certs_trig_sound {b : Data.Job0Cert} (hb : b ∈ Data.job0Certs)
    {s t : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let g0 := spQAdd b.z0 b.q0
    let g1 := spQAdd b.z1 b.q1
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
    let facs : List Nat := [1, 1, 2, 6, 24]
    let rad_sum := (List.range 5).foldl (fun (acc, rp) m =>
      (spQAdd acc (spQMul rp (1, facs.getD m 1)), spQMul rp rad_g)) ((0, 1), (1, 1)) |>.1
    let err_gt := spQAdd (spQMul err_g0 rad_sum) (spQMul (rad_g.1 ^ 5, rad_g.2 ^ 5) (1, 120))
    let (ps, errs) := spSinQBound b.q0 b.q1
    let (pc, errc) := spCosQBound b.q0 b.q1
    let z := qVal b.z0 + (qVal b.z1 - qVal b.z0) * s
    let q := qVal b.q0 + (qVal b.q1 - qVal b.q0) * t
    let u := (z + q) - qVal gm
    0 < err_gt.2 ∧ 0 < ps.2 ∧ 0 < errs.2 ∧ 0 < pc.2 ∧ 0 < errc.2 ∧
      |sin (z + q) - sinT4Approx (qVal sgm) (qVal cgm) u| ≤ qVal err_gt ∧
      |cos (z + q) - cosT4Approx (qVal sgm) (qVal cgm) u| ≤ qVal err_gt ∧
      |sin q - spEval ps t| ≤ qVal errs ∧
      |cos q - spEval pc t| ≤ qVal errc := by
  have hall := List.all_eq_true.mp job0Certs_intervals_ok b hb
  simp only [Bool.and_eq_true] at hall
  obtain ⟨hz0d, hz1d, hzle⟩ := unpack_checkQInterval hall.1
  obtain ⟨hq0d, hq1d, hqle⟩ := unpack_checkQInterval hall.2
  have hg := errGt_sound hz0d hz1d hq0d hq1d hzle hqle hs0 hs1 ht0 ht1
  have hsq := spSinQBound_sound hq0d hq1d ht0 ht1
  have hcq := spCosQBound_sound hq0d hq1d ht0 ht1
  dsimp only at hg hsq hcq ⊢
  exact ⟨hg.2.2.2.1, hsq.1, hsq.2.1, hcq.1, hcq.2.1,
    hg.2.2.2.2.2.1, hg.2.2.2.2.2.2, hsq.2.2.2.2.1, hcq.2.2.2.2.1⟩

end

/-! ## 5b. `buildBivarPows` 与 `sin_g` / `cos_g` 系数表精确回连（供 `job3`/`job0` 复用） -/

/-- `Int × Nat` 二元多项式系数矩阵在 `(s, t)` 处的求值。 -/
noncomputable def bivarEval (M : List (List (Int × Nat))) (s t : ℝ) : ℝ :=
  ∑ a ∈ Finset.range M.length,
    (∑ b ∈ Finset.range (M.getD a []).length,
      qVal ((M.getD a []).getD b (0, 1)) * t ^ b) * s ^ a

/-- 矩阵单点累加更新（与 `Lean18J.buildBivarPows` 内 `upd` 定义逐字一致）。 -/
private def matUpd (m : List (List (Int × Nat))) (ai bi : Nat) (dv : Int × Nat) :
    List (List (Int × Nat)) :=
  m.set ai ((m.getD ai []).set bi (spQAdd ((m.getD ai []).getD bi (0, 1)) dv))

private def matOk (m : List (List (Int × Nat))) (sz : Nat) : Prop :=
  m.length = sz ∧ (∀ a < sz, (m.getD a []).length = sz ∧
    ∀ b < sz, 0 < ((m.getD a []).getD b (0, 1)).2) ∧
  (∀ a b, sz ≤ a + b → (m.getD a []).getD b (0, 1) = (0, 1))

private theorem getD_set_eq {α : Type*} (xs : List α) (i : Nat) (v d : α) (hi : i < xs.length) :
    (xs.set i v).getD i d = v := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_self hi]

private theorem getD_set_ne {α : Type*} (xs : List α) (i j : Nat) (v d : α) (hne : i ≠ j) :
    (xs.set i v).getD j d = xs.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne]

private theorem matUpd_ok {m : List (List (Int × Nat))} {sz ai bi : Nat} {dv : Int × Nat}
    (hm : matOk m sz) (hai : ai < sz) (hbi : bi < sz) (hsum : ai + bi < sz) (hdv : 0 < dv.2) :
    matOk (matUpd m ai bi dv) sz := by
  obtain ⟨hlen, hrow, htri⟩ := hm
  have hrow_len : (m.getD ai []).length = sz := (hrow ai hai).1
  refine ⟨by simp [matUpd, hlen], fun a ha => ?_, fun a b hab => ?_⟩
  · by_cases heq : a = ai
    · subst heq
      have hget : (matUpd m a bi dv).getD a [] = (m.getD a []).set bi (spQAdd ((m.getD a []).getD bi (0, 1)) dv) := by
        unfold matUpd; exact getD_set_eq m a _ [] (hlen ▸ hai)
      rw [hget]
      refine ⟨by rw [List.length_set, hrow_len], fun b hb => ?_⟩
      by_cases hbe : b = bi
      · subst hbe
        rw [getD_set_eq _ b _ (0, 1) (hrow_len ▸ hbi)]
        exact spQAdd_den_pos ((hrow a hai).2 b hbi) hdv
      · rw [getD_set_ne _ bi b _ (0, 1) (Ne.symm hbe)]
        exact (hrow a hai).2 b hb
    · have hget : (matUpd m ai bi dv).getD a [] = m.getD a [] := by
        unfold matUpd; exact getD_set_ne m ai a _ [] (Ne.symm heq)
      rw [hget]; exact hrow a ha
  · have hne : a ≠ ai ∨ b ≠ bi := by omega
    unfold matUpd
    rcases hne with ha | hb
    · rw [getD_set_ne m ai a _ [] (Ne.symm ha)]; exact htri a b hab
    · by_cases ha : a = ai
      · subst ha
        rw [getD_set_eq m a _ [] (hlen ▸ hai), getD_set_ne _ bi b _ (0, 1) (Ne.symm hb)]
        exact htri a b hab
      · rw [getD_set_ne m ai a _ [] (Ne.symm ha)]; exact htri a b hab

private theorem matUpd_getD_eq {m : List (List (Int × Nat))} {sz ai bi : Nat} {dv : Int × Nat}
    (hm : matOk m sz) (hai : ai < sz) (hbi : bi < sz) :
    ((matUpd m ai bi dv).getD ai []).getD bi (0, 1) =
      spQAdd ((m.getD ai []).getD bi (0, 1)) dv := by
  unfold matUpd
  rw [getD_set_eq m ai _ [] (hm.1 ▸ hai)]
  exact getD_set_eq _ bi _ (0, 1) ((hm.2.1 ai hai).1 ▸ hbi)

private theorem matUpd_getD_ne {m : List (List (Int × Nat))} {sz ai bi a b : Nat} {dv : Int × Nat}
    (hm : matOk m sz) (hai : ai < sz) (_hbi : bi < sz) (hne : a ≠ ai ∨ b ≠ bi) :
    ((matUpd m ai bi dv).getD a []).getD b (0, 1) = (m.getD a []).getD b (0, 1) := by
  unfold matUpd
  rcases hne with ha | hb
  · rw [getD_set_ne m ai a _ [] (Ne.symm ha)]
  · by_cases ha : a = ai
    · subst ha
      rw [getD_set_eq m a _ [] (hm.1 ▸ hai)]
      exact getD_set_ne _ bi b _ (0, 1) (Ne.symm hb)
    · rw [getD_set_ne m ai a _ [] (Ne.symm ha)]

private theorem bivarEval_matUpd {m : List (List (Int × Nat))} {sz ai bi : Nat} {dv : Int × Nat}
    (hm : matOk m sz) (hai : ai < sz) (hbi : bi < sz) (hsum : ai + bi < sz) (hdv : 0 < dv.2) (s t : ℝ) :
    bivarEval (matUpd m ai bi dv) s t = bivarEval m s t + qVal dv * s ^ ai * t ^ bi := by
  have hm' := matUpd_ok hm hai hbi hsum hdv
  unfold bivarEval
  rw [hm'.1, hm.1]
  have hdiff : ∑ a ∈ Finset.range sz,
      (∑ b ∈ Finset.range ((matUpd m ai bi dv).getD a []).length,
        qVal (((matUpd m ai bi dv).getD a []).getD b (0, 1)) * t ^ b) * s ^ a -
      ∑ a ∈ Finset.range sz,
      (∑ b ∈ Finset.range (m.getD a []).length,
        qVal ((m.getD a []).getD b (0, 1)) * t ^ b) * s ^ a =
      qVal dv * s ^ ai * t ^ bi := by
    rw [← Finset.sum_sub_distrib]
    trans ∑ a ∈ Finset.range sz, if a = ai then qVal dv * s ^ ai * t ^ bi else 0
    · apply Finset.sum_congr rfl; intro a ha
      have ha' := Finset.mem_range.mp ha
      rw [(hm'.2.1 a ha').1, (hm.2.1 a ha').1, ← sub_mul, ← Finset.sum_sub_distrib]
      by_cases hae : a = ai
      · subst hae
        simp only [↓reduceIte]
        trans (∑ b ∈ Finset.range sz, if b = bi then qVal dv * t ^ bi else 0) * s ^ a
        · congr 1; apply Finset.sum_congr rfl; intro b hb
          have hb' := Finset.mem_range.mp hb
          by_cases hbe : b = bi
          · subst hbe
            simp only [↓reduceIte]
            rw [matUpd_getD_eq hm hai hbi, qVal_spQAdd ((hm.2.1 a ha').2 b hb') hdv]
            ring
          · simp only [hbe, ↓reduceIte]
            rw [matUpd_getD_ne hm hai hbi (Or.inr hbe)]; ring
        · simp only [Finset.sum_ite_eq', Finset.mem_range, hbi, ↓reduceIte]; ring
      · simp only [hae, ↓reduceIte]
        have hzero : ∑ b ∈ Finset.range sz,
            (qVal (((matUpd m ai bi dv).getD a []).getD b (0, 1)) * t ^ b -
              qVal ((m.getD a []).getD b (0, 1)) * t ^ b) = 0 := by
          apply Finset.sum_eq_zero; intro b _
          rw [matUpd_getD_ne hm hai hbi (Or.inl hae)]; ring
        rw [hzero, zero_mul]
    · simp only [Finset.sum_ite_eq', Finset.mem_range, hai, ↓reduceIte]
  linarith

private theorem matOk_zero (sz : Nat) :
    matOk ((List.range sz).map (fun _ => (List.range sz).map (fun _ => ((0 : Int), (1 : Nat))))) sz := by
  refine ⟨by simp, fun a ha => ?_, fun a b _ => ?_⟩
  · have hrow : (((List.range sz).map (fun _ => (List.range sz).map (fun _ => ((0 : Int), (1 : Nat))))).getD a []) =
        List.replicate sz ((0 : Int), (1 : Nat)) := by
      simp [List.getD_eq_getElem?_getD, ha]
    rw [hrow]
    refine ⟨by simp, fun b hb => ?_⟩
    simp [List.getD_eq_getElem?_getD, hb]
  · by_cases ha : a < sz
    · have hrow : (((List.range sz).map (fun _ => (List.range sz).map (fun _ => ((0 : Int), (1 : Nat))))).getD a []) =
          List.replicate sz ((0 : Int), (1 : Nat)) := by
        simp [List.getD_eq_getElem?_getD, ha]
      rw [hrow]
      by_cases hb : b < sz
      · simp [List.getD_eq_getElem?_getD, hb]
      · simp [List.getD_eq_getElem?_getD, hb]
    · simp [List.getD_eq_getElem?_getD, ha]

private theorem bivarEval_zero (sz : Nat) (s t : ℝ) :
    bivarEval ((List.range sz).map (fun _ => (List.range sz).map (fun _ => ((0 : Int), (1 : Nat))))) s t = 0 := by
  unfold bivarEval
  apply Finset.sum_eq_zero; intro a ha
  have ha' := Finset.mem_range.mp (by simpa using ha)
  have hrow : (((List.range sz).map (fun _ => (List.range sz).map (fun _ => ((0 : Int), (1 : Nat))))).getD a []) =
      List.replicate sz ((0 : Int), (1 : Nat)) := by
    simp [List.getD_eq_getElem?_getD, ha']
  rw [hrow]
  have hinner : ∑ b ∈ Finset.range (List.replicate sz ((0 : Int), (1 : Nat))).length,
      qVal ((List.replicate sz ((0 : Int), (1 : Nat))).getD b (0, 1)) * t ^ b = 0 := by
    apply Finset.sum_eq_zero; intro b hb
    have hb' := Finset.mem_range.mp (by simpa using hb)
    simp [List.getD_eq_getElem?_getD, hb', qVal]
  rw [hinner, zero_mul]

/-- 辅助：`foldl` 在 `List.range n` 上维持 `matOk` 与线性累加。 -/
private theorem foldl_range_mat_ok_eval {n sz : Nat}
    {f : List (List (Int × Nat)) → Nat → List (List (Int × Nat))}
    {g : Nat → ℝ} {s t : ℝ}
    (hstep : ∀ mat i, i < n → matOk mat sz →
      matOk (f mat i) sz ∧ bivarEval (f mat i) s t = bivarEval mat s t + g i) :
    ∀ (xs : List Nat) (init : List (List (Int × Nat))),
      (∀ i ∈ xs, i < n) → matOk init sz →
      matOk (xs.foldl f init) sz ∧
        bivarEval (xs.foldl f init) s t = bivarEval init s t + (xs.map g).sum := by
  intro xs
  induction xs with
  | nil => intro init _ hi; exact ⟨hi, by simp⟩
  | cons x rest ih =>
    intro init hmem hi
    have hx := hmem x (by simp)
    have hrest : ∀ i ∈ rest, i < n := fun i h => hmem i (by simp [h])
    obtain ⟨hm1, he1⟩ := hstep init x hx hi
    obtain ⟨hm2, he2⟩ := ih (f init x) hrest hm1
    refine ⟨hm2, ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    linarith

private theorem sum_range_map_eq_finset {n : Nat} (g : Nat → ℝ) :
    ((List.range n).map g).sum = ∑ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih]

/-- `Lean18J.buildBivarPows u0 dz dq deg` 的完整可靠性：
    列表长度为 `deg + 1`，且对所有 `m ≤ deg`，第 `m` 个系数矩阵的条目分母均为正、
    维度为 `(m+1)×(m+1)`，其二元求值精确等于 `(qVal u0 + qVal dz * s + qVal dq * t)^m`。 -/
theorem buildBivarPows_sound {u0 dz dq : Int × Nat}
    (hu0 : 0 < u0.2) (hdz : 0 < dz.2) (hdq : 0 < dq.2) (deg : Nat) (s t : ℝ) :
    let P := buildBivarPows u0 dz dq deg
    P.length = deg + 1 ∧
      ∀ m ≤ deg, matOk (P.getD m []) (m + 1) ∧
        bivarEval (P.getD m []) s t = (qVal u0 + qVal dz * s + qVal dq * t) ^ m := by
  induction deg with
  | zero =>
    unfold buildBivarPows buildBivarPows.go
    refine ⟨by simp, fun m hm => ?_⟩
    have hm0 : m = 0 := by omega
    subst hm0
    refine ⟨⟨by simp, fun a ha => by
      have ha0 : a = 0 := by omega
      subst ha0; exact ⟨by simp, fun b hb => by
        have hb0 : b = 0 := by omega
        subst hb0; norm_num⟩,
      fun a b hab => by
        by_cases ha : a = 0
        · subst ha
          have hb : 1 ≤ b := by omega
          cases b with
          | zero => omega
          | succ b' => simp [List.getD_eq_getElem?_getD]
        · cases a with
          | zero => omega
          | succ a' => simp [List.getD_eq_getElem?_getD]⟩, ?_⟩
    simp [bivarEval, qVal]
  | succ k ih =>
    dsimp only at ih ⊢
    unfold buildBivarPows
    rw [buildBivarPows.go.eq_def]
    dsimp only
    change let prevs := buildBivarPows u0 dz dq k; _
    obtain ⟨hlen, hall⟩ := ih
    set prevs := buildBivarPows u0 dz dq k
    have hne : prevs ≠ [] := by intro h; simp [h] at hlen
    have hlast : prevs.getLast! = prevs.getD k [] := by
      rw [List.getLast!_eq_getElem! (l := prevs), List.getElem!_eq_getElem?_getD,
          hlen, Nat.add_sub_cancel, List.getD_eq_getElem?_getD]; rfl
    set prev := prevs.getLast!
    have hprev : matOk prev (k + 1) ∧
        bivarEval prev s t = (qVal u0 + qVal dz * s + qVal dq * t) ^ k := by
      rw [hlast]; exact hall k le_rfl
    set sz := k + 2
    set cur0 : List (List (Int × Nat)) := (List.range sz).map (fun _ => (List.range sz).map (fun _ => (0, 1)))
    let innerStep (a : Nat) (mat : List (List (Int × Nat))) (b : Nat) : List (List (Int × Nat)) :=
      let v := (prev.getD a []).getD b (0, 1)
      if v.1 == 0 then mat
      else matUpd (matUpd (matUpd mat a b (spQMul u0 v)) (a + 1) b (spQMul dz v)) a (b + 1) (spQMul dq v)
    let outerStep (mat : List (List (Int × Nat))) (a : Nat) : List (List (Int × Nat)) :=
      (List.range (k + 1 - a)).foldl (innerStep a) mat
    let L := qVal u0 + qVal dz * s + qVal dq * t
    have houter : ∀ mat a, a < k + 1 → matOk mat sz →
        matOk (outerStep mat a) sz ∧
          bivarEval (outerStep mat a) s t = bivarEval mat s t +
            (∑ b ∈ Finset.range (k + 1 - a), qVal ((prev.getD a []).getD b (0, 1)) * t ^ b) * s ^ a * L := by
      intro mat a ha hm
      have hinner := foldl_range_mat_ok_eval (n := k + 1 - a) (sz := sz) (f := innerStep a)
        (g := fun b => qVal ((prev.getD a []).getD b (0, 1)) * t ^ b * s ^ a * L) (s := s) (t := t)
        (fun m b hb hmm => by
          dsimp only [innerStep]
          set v := (prev.getD a []).getD b (0, 1)
          have hvd : 0 < v.2 := (hprev.1.2.1 a ha).2 b (by omega)
          by_cases hv0 : v.1 = 0
          · simp only [hv0, beq_self_eq_true, ↓reduceIte]
            refine ⟨hmm, ?_⟩
            simp [qVal, hv0]
          · have hne0 : (v.1 == 0) = false := by simp [hv0]
            simp only [hne0, Bool.false_eq_true, ↓reduceIte]
            have h1d := spQMul_den_pos hu0 hvd
            have h2d := spQMul_den_pos hdz hvd
            have h3d := spQMul_den_pos hdq hvd
            have hm1 := matUpd_ok hmm (by omega : a < sz) (by omega : b < sz) (by omega : a + b < sz) h1d
            have hm2 := matUpd_ok hm1 (by omega : a + 1 < sz) (by omega : b < sz) (by omega : (a + 1) + b < sz) h2d
            have hm3 := matUpd_ok hm2 (by omega : a < sz) (by omega : b + 1 < sz) (by omega : a + (b + 1) < sz) h3d
            refine ⟨hm3, ?_⟩
            rw [bivarEval_matUpd hm2 (by omega) (by omega) (by omega) h3d,
                bivarEval_matUpd hm1 (by omega) (by omega) (by omega) h2d,
                bivarEval_matUpd hmm (by omega) (by omega) (by omega) h1d,
                qVal_spQMul hu0 hvd, qVal_spQMul hdz hvd, qVal_spQMul hdq hvd]
            dsimp only [L]; ring)
        (List.range (k + 1 - a)) mat (fun i hi => List.mem_range.mp hi) hm
      refine ⟨hinner.1, ?_⟩
      rw [hinner.2, sum_range_map_eq_finset, Finset.sum_mul, Finset.sum_mul]
    have hcur := foldl_range_mat_ok_eval (n := k + 1) (sz := sz) (f := outerStep)
      (g := fun a => (∑ b ∈ Finset.range (k + 1 - a), qVal ((prev.getD a []).getD b (0, 1)) * t ^ b) * s ^ a * L)
      (s := s) (t := t) houter (List.range (k + 1)) cur0 (fun i hi => List.mem_range.mp hi) (matOk_zero sz)
    set cur := (List.range (k + 1)).foldl outerStep cur0
    have hcur_eq : cur = (List.range (k + 1)).foldl (fun mat a =>
        (List.range (k + 1 - a)).foldl (fun mat b =>
          let v := (prev.getD a []).getD b (0, 1)
          if v.1 == 0 then mat
          else
            let upd (m : List (List (Int × Nat))) (ai bi : Nat) (dv : Int × Nat) :=
              m.set ai ((m.getD ai []).set bi (spQAdd ((m.getD ai []).getD bi (0, 1)) dv))
            let m1 := upd mat a b (spQMul u0 v)
            let m2 := upd m1 (a + 1) b (spQMul dz v)
            upd m2 a (b + 1) (spQMul dq v)) mat) cur0 := rfl
    have hprev_sum : ∑ a ∈ Finset.range (k + 1),
        (∑ b ∈ Finset.range (k + 1 - a), qVal ((prev.getD a []).getD b (0, 1)) * t ^ b) * s ^ a =
        bivarEval prev s t := by
      unfold bivarEval
      rw [hprev.1.1]
      apply Finset.sum_congr rfl; intro a ha
      have ha' := Finset.mem_range.mp ha
      rw [(hprev.1.2.1 a ha').1]
      congr 1
      apply Finset.sum_subset (Finset.range_mono (by omega : k + 1 - a ≤ k + 1))
      intro b hb hnot
      have hge : k + 1 - a ≤ b := by simpa [Finset.mem_range] using hnot
      rw [hprev.1.2.2 a b (by omega)]
      simp [qVal]
    refine ⟨by change (prevs ++ [cur]).length = k + 2; simp [hlen], fun m hm => ?_⟩
    by_cases hmk : m ≤ k
    · have hget : (prevs ++ [cur]).getD m [] = prevs.getD m [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : m < prevs.length)]
      refine ⟨?_, ?_⟩
      · change matOk ((prevs ++ [cur]).getD m []) (m + 1); rw [hget]; exact (hall m hmk).1
      · change bivarEval ((prevs ++ [cur]).getD m []) s t = _; rw [hget]; exact (hall m hmk).2
    · have hm_eq : m = k + 1 := by omega
      subst hm_eq
      have hget : (prevs ++ [cur]).getD (k + 1) [] = cur := by
        simp [List.getD_eq_getElem?_getD, hlen]
      refine ⟨?_, ?_⟩
      · change matOk ((prevs ++ [cur]).getD (k + 1) []) (k + 1 + 1); rw [hget]; exact hcur.1
      · change bivarEval ((prevs ++ [cur]).getD (k + 1) []) s t = _
        rw [hget, hcur.2, bivarEval_zero, zero_add, sum_range_map_eq_finset, ← Finset.sum_mul,
            hprev_sum, hprev.2, pow_succ]

/-- `job3`/`job0` 中 `sin_g` 与 `cos_g` 的二元系数表在 `(s, t)` 上精确等于
    `sinT4Approx` / `cosT4Approx` 作用在 `u = u0 + dz * s + dq * t` 上。 -/
theorem eval_sinG_eq {u0 dz dq sgm cgm : Int × Nat}
    (hu0 : 0 < u0.2) (hdz : 0 < dz.2) (hdq : 0 < dq.2)
    (hsgm : 0 < sgm.2) (hcgm : 0 < cgm.2) (s t : ℝ) :
    let Upow := buildBivarPows u0 dz dq 4
    let ds_seq : List (Int × Nat) := [sgm, cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2)]
    let facs : List Nat := [1, 1, 2, 6, 24]
    let sin_g (a bb : Nat) : Int × Nat :=
      (List.range 5).foldl (fun acc m =>
        let fs := spQMul (ds_seq.getD (m % 4) (0, 1)) (1, facs.getD m 1)
        let uv := ((Upow.getD m []).getD a []).getD bb (0, 1)
        spQAdd acc (spQMul fs uv)) (0, 1)
    let u := qVal u0 + qVal dz * s + qVal dq * t
    (∑ a ∈ Finset.range 5, ∑ bb ∈ Finset.range 5,
      qVal (sin_g a bb) * t ^ bb * s ^ a) = sinT4Approx (qVal sgm) (qVal cgm) u := by
  dsimp only
  obtain ⟨_, hall⟩ := buildBivarPows_sound hu0 hdz hdq 4 s t
  set Upow := buildBivarPows u0 dz dq 4
  set u := qVal u0 + qVal dz * s + qVal dq * t
  have hval : ∀ a bb, a < 5 → bb < 5 →
      qVal ((List.range 5).foldl (fun acc m =>
        let fs := spQMul ([sgm, cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2)].getD (m % 4) (0, 1))
          (1, [1, 1, 2, 6, 24].getD m 1)
        let uv := ((Upow.getD m []).getD a []).getD bb (0, 1)
        spQAdd acc (spQMul fs uv)) (0, 1)) =
      qVal sgm * qVal (((Upow.getD 0 []).getD a []).getD bb (0, 1)) +
      qVal cgm * qVal (((Upow.getD 1 []).getD a []).getD bb (0, 1)) -
      qVal sgm / 2 * qVal (((Upow.getD 2 []).getD a []).getD bb (0, 1)) -
      qVal cgm / 6 * qVal (((Upow.getD 3 []).getD a []).getD bb (0, 1)) +
      qVal sgm / 24 * qVal (((Upow.getD 4 []).getD a []).getD bb (0, 1)) := by
    intro a bb _ _
    have hden_u : ∀ m ≤ 4, 0 < (((Upow.getD m []).getD a []).getD bb (0, 1)).2 := by
      intro m hm
      obtain ⟨⟨hlen, hrow, htri⟩, _⟩ := hall m hm
      by_cases hab : m + 1 ≤ a + bb
      · rw [htri a bb hab]; norm_num
      · exact (hrow a (by omega)).2 bb (by omega)
    have h0d := hden_u 0 (by omega)
    have h1d := hden_u 1 (by omega)
    have h2d := hden_u 2 (by omega)
    have h3d := hden_u 3 (by omega)
    have h4d := hden_u 4 (by omega)
    have hfs0 := spQMul_den_pos hsgm (show 0 < ((1 : Int), (1 : Nat)).2 by norm_num)
    have hfs1 := spQMul_den_pos hcgm (show 0 < ((1 : Int), (1 : Nat)).2 by norm_num)
    have hfs2 := spQMul_den_pos (show 0 < (-sgm.1, sgm.2).2 from hsgm) (show 0 < ((1 : Int), (2 : Nat)).2 by norm_num)
    have hfs3 := spQMul_den_pos (show 0 < (-cgm.1, cgm.2).2 from hcgm) (show 0 < ((1 : Int), (6 : Nat)).2 by norm_num)
    have hfs4 := spQMul_den_pos hsgm (show 0 < ((1 : Int), (24 : Nat)).2 by norm_num)
    simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.getD_cons_zero, List.getD_cons_succ, Nat.zero_mod, Nat.mod_self]
    have ha0 := spQAdd_den_pos (show 0 < ((0 : Int), (1 : Nat)).2 by norm_num) (spQMul_den_pos hfs0 h0d)
    have ha1 := spQAdd_den_pos ha0 (spQMul_den_pos hfs1 h1d)
    have ha2 := spQAdd_den_pos ha1 (spQMul_den_pos hfs2 h2d)
    have ha3 := spQAdd_den_pos ha2 (spQMul_den_pos hfs3 h3d)
    rw [qVal_spQAdd ha3 (spQMul_den_pos hfs4 h4d),
        qVal_spQAdd ha2 (spQMul_den_pos hfs3 h3d),
        qVal_spQAdd ha1 (spQMul_den_pos hfs2 h2d),
        qVal_spQAdd ha0 (spQMul_den_pos hfs1 h1d),
        qVal_spQAdd (show 0 < ((0 : Int), (1 : Nat)).2 by norm_num) (spQMul_den_pos hfs0 h0d),
        qVal_spQMul hfs0 h0d, qVal_spQMul hfs1 h1d, qVal_spQMul hfs2 h2d,
        qVal_spQMul hfs3 h3d, qVal_spQMul hfs4 h4d,
        qVal_spQMul hsgm (by norm_num), qVal_spQMul hcgm (by norm_num),
        qVal_spQMul (show 0 < (-sgm.1, sgm.2).2 from hsgm) (by norm_num),
        qVal_spQMul (show 0 < (-cgm.1, cgm.2).2 from hcgm) (by norm_num),
        qVal_spQMul hsgm (by norm_num)]
    simp only [qVal]; push_cast; ring
  have hsum_m : ∀ m ≤ 4,
      ∑ a ∈ Finset.range 5, ∑ bb ∈ Finset.range 5,
        qVal (((Upow.getD m []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a = u ^ m := by
    intro m hm
    obtain ⟨⟨hlen, hrow, htri⟩, hev⟩ := hall m hm
    rw [← hev]; unfold bivarEval; rw [hlen]
    have h1 : ∑ a ∈ Finset.range 5, ∑ bb ∈ Finset.range 5,
        qVal (((Upow.getD m []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a =
      ∑ a ∈ Finset.range (m + 1), ∑ bb ∈ Finset.range 5,
        qVal (((Upow.getD m []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a := by
      symm; apply Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ 5))
      intro a _ hnot
      have hge : m + 1 ≤ a := by simpa [Finset.mem_range] using hnot
      apply Finset.sum_eq_zero; intro bb _
      rw [htri a bb (by omega)]; simp [qVal]
    rw [h1]
    apply Finset.sum_congr rfl; intro a ha
    have ha' := Finset.mem_range.mp ha
    rw [(hrow a ha').1, Finset.sum_mul]
    symm; apply Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ 5))
    intro bb _ hnot
    have hge : m + 1 ≤ bb := by simpa [Finset.mem_range] using hnot
    rw [htri a bb (by omega)]; simp [qVal]
  calc ∑ a ∈ Finset.range 5, ∑ bb ∈ Finset.range 5,
        qVal ((List.range 5).foldl (fun acc m =>
          let fs := spQMul ([sgm, cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2)].getD (m % 4) (0, 1))
            (1, [1, 1, 2, 6, 24].getD m 1)
          let uv := ((Upow.getD m []).getD a []).getD bb (0, 1)
          spQAdd acc (spQMul fs uv)) (0, 1)) * t ^ bb * s ^ a
      = ∑ a ∈ Finset.range 5, ∑ bb ∈ Finset.range 5,
        (qVal sgm * (qVal (((Upow.getD 0 []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a) +
         qVal cgm * (qVal (((Upow.getD 1 []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a) -
         qVal sgm / 2 * (qVal (((Upow.getD 2 []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a) -
         qVal cgm / 6 * (qVal (((Upow.getD 3 []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a) +
         qVal sgm / 24 * (qVal (((Upow.getD 4 []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a)) := by
          apply Finset.sum_congr rfl; intro a ha
          apply Finset.sum_congr rfl; intro bb hb
          rw [hval a bb (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)]; ring
    _ = qVal sgm * u ^ 0 + qVal cgm * u ^ 1 - qVal sgm / 2 * u ^ 2 -
        qVal cgm / 6 * u ^ 3 + qVal sgm / 24 * u ^ 4 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hsum_m 0 (by omega), hsum_m 1 (by omega), hsum_m 2 (by omega),
              hsum_m 3 (by omega), hsum_m 4 (by omega)]
    _ = sinT4Approx (qVal sgm) (qVal cgm) u := by unfold sinT4Approx; ring

theorem eval_cosG_eq {u0 dz dq sgm cgm : Int × Nat}
    (hu0 : 0 < u0.2) (hdz : 0 < dz.2) (hdq : 0 < dq.2)
    (hsgm : 0 < sgm.2) (hcgm : 0 < cgm.2) (s t : ℝ) :
    let Upow := buildBivarPows u0 dz dq 4
    let dc_seq : List (Int × Nat) := [cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2), sgm]
    let facs : List Nat := [1, 1, 2, 6, 24]
    let cos_g (a bb : Nat) : Int × Nat :=
      (List.range 5).foldl (fun acc m =>
        let fc := spQMul (dc_seq.getD (m % 4) (0, 1)) (1, facs.getD m 1)
        let uv := ((Upow.getD m []).getD a []).getD bb (0, 1)
        spQAdd acc (spQMul fc uv)) (0, 1)
    let u := qVal u0 + qVal dz * s + qVal dq * t
    (∑ a ∈ Finset.range 5, ∑ bb ∈ Finset.range 5,
      qVal (cos_g a bb) * t ^ bb * s ^ a) = cosT4Approx (qVal sgm) (qVal cgm) u := by
  dsimp only
  obtain ⟨_, hall⟩ := buildBivarPows_sound hu0 hdz hdq 4 s t
  set Upow := buildBivarPows u0 dz dq 4
  set u := qVal u0 + qVal dz * s + qVal dq * t
  have hval : ∀ a bb, a < 5 → bb < 5 →
      qVal ((List.range 5).foldl (fun acc m =>
        let fc := spQMul ([cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2), sgm].getD (m % 4) (0, 1))
          (1, [1, 1, 2, 6, 24].getD m 1)
        let uv := ((Upow.getD m []).getD a []).getD bb (0, 1)
        spQAdd acc (spQMul fc uv)) (0, 1)) =
      qVal cgm * qVal (((Upow.getD 0 []).getD a []).getD bb (0, 1)) -
      qVal sgm * qVal (((Upow.getD 1 []).getD a []).getD bb (0, 1)) -
      qVal cgm / 2 * qVal (((Upow.getD 2 []).getD a []).getD bb (0, 1)) +
      qVal sgm / 6 * qVal (((Upow.getD 3 []).getD a []).getD bb (0, 1)) +
      qVal cgm / 24 * qVal (((Upow.getD 4 []).getD a []).getD bb (0, 1)) := by
    intro a bb _ _
    have hden_u : ∀ m ≤ 4, 0 < (((Upow.getD m []).getD a []).getD bb (0, 1)).2 := by
      intro m hm
      obtain ⟨⟨hlen, hrow, htri⟩, _⟩ := hall m hm
      by_cases hab : m + 1 ≤ a + bb
      · rw [htri a bb hab]; norm_num
      · exact (hrow a (by omega)).2 bb (by omega)
    have h0d := hden_u 0 (by omega)
    have h1d := hden_u 1 (by omega)
    have h2d := hden_u 2 (by omega)
    have h3d := hden_u 3 (by omega)
    have h4d := hden_u 4 (by omega)
    have hfc0 := spQMul_den_pos hcgm (show 0 < ((1 : Int), (1 : Nat)).2 by norm_num)
    have hfc1 := spQMul_den_pos (show 0 < (-sgm.1, sgm.2).2 from hsgm) (show 0 < ((1 : Int), (1 : Nat)).2 by norm_num)
    have hfc2 := spQMul_den_pos (show 0 < (-cgm.1, cgm.2).2 from hcgm) (show 0 < ((1 : Int), (2 : Nat)).2 by norm_num)
    have hfc3 := spQMul_den_pos hsgm (show 0 < ((1 : Int), (6 : Nat)).2 by norm_num)
    have hfc4 := spQMul_den_pos hcgm (show 0 < ((1 : Int), (24 : Nat)).2 by norm_num)
    simp only [List.range_succ, List.range_zero, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.getD_cons_zero, List.getD_cons_succ, Nat.zero_mod, Nat.mod_self]
    have ha0 := spQAdd_den_pos (show 0 < ((0 : Int), (1 : Nat)).2 by norm_num) (spQMul_den_pos hfc0 h0d)
    have ha1 := spQAdd_den_pos ha0 (spQMul_den_pos hfc1 h1d)
    have ha2 := spQAdd_den_pos ha1 (spQMul_den_pos hfc2 h2d)
    have ha3 := spQAdd_den_pos ha2 (spQMul_den_pos hfc3 h3d)
    rw [qVal_spQAdd ha3 (spQMul_den_pos hfc4 h4d),
        qVal_spQAdd ha2 (spQMul_den_pos hfc3 h3d),
        qVal_spQAdd ha1 (spQMul_den_pos hfc2 h2d),
        qVal_spQAdd ha0 (spQMul_den_pos hfc1 h1d),
        qVal_spQAdd (show 0 < ((0 : Int), (1 : Nat)).2 by norm_num) (spQMul_den_pos hfc0 h0d),
        qVal_spQMul hfc0 h0d, qVal_spQMul hfc1 h1d, qVal_spQMul hfc2 h2d,
        qVal_spQMul hfc3 h3d, qVal_spQMul hfc4 h4d,
        qVal_spQMul hcgm (by norm_num),
        qVal_spQMul (show 0 < (-sgm.1, sgm.2).2 from hsgm) (by norm_num),
        qVal_spQMul (show 0 < (-cgm.1, cgm.2).2 from hcgm) (by norm_num),
        qVal_spQMul hsgm (by norm_num),
        qVal_spQMul hcgm (by norm_num)]
    simp only [qVal]; push_cast; ring
  have hsum_m : ∀ m ≤ 4,
      ∑ a ∈ Finset.range 5, ∑ bb ∈ Finset.range 5,
        qVal (((Upow.getD m []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a = u ^ m := by
    intro m hm
    obtain ⟨⟨hlen, hrow, htri⟩, hev⟩ := hall m hm
    rw [← hev]; unfold bivarEval; rw [hlen]
    have h1 : ∑ a ∈ Finset.range 5, ∑ bb ∈ Finset.range 5,
        qVal (((Upow.getD m []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a =
      ∑ a ∈ Finset.range (m + 1), ∑ bb ∈ Finset.range 5,
        qVal (((Upow.getD m []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a := by
      symm; apply Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ 5))
      intro a _ hnot
      have hge : m + 1 ≤ a := by simpa [Finset.mem_range] using hnot
      apply Finset.sum_eq_zero; intro bb _
      rw [htri a bb (by omega)]; simp [qVal]
    rw [h1]
    apply Finset.sum_congr rfl; intro a ha
    have ha' := Finset.mem_range.mp ha
    rw [(hrow a ha').1, Finset.sum_mul]
    symm; apply Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ 5))
    intro bb _ hnot
    have hge : m + 1 ≤ bb := by simpa [Finset.mem_range] using hnot
    rw [htri a bb (by omega)]; simp [qVal]
  calc ∑ a ∈ Finset.range 5, ∑ bb ∈ Finset.range 5,
        qVal ((List.range 5).foldl (fun acc m =>
          let fc := spQMul ([cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2), sgm].getD (m % 4) (0, 1))
            (1, [1, 1, 2, 6, 24].getD m 1)
          let uv := ((Upow.getD m []).getD a []).getD bb (0, 1)
          spQAdd acc (spQMul fc uv)) (0, 1)) * t ^ bb * s ^ a
      = ∑ a ∈ Finset.range 5, ∑ bb ∈ Finset.range 5,
        (qVal cgm * (qVal (((Upow.getD 0 []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a) -
         qVal sgm * (qVal (((Upow.getD 1 []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a) -
         qVal cgm / 2 * (qVal (((Upow.getD 2 []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a) +
         qVal sgm / 6 * (qVal (((Upow.getD 3 []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a) +
         qVal cgm / 24 * (qVal (((Upow.getD 4 []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a)) := by
          apply Finset.sum_congr rfl; intro a ha
          apply Finset.sum_congr rfl; intro bb hb
          rw [hval a bb (Finset.mem_range.mp ha) (Finset.mem_range.mp hb)]; ring
    _ = qVal cgm * u ^ 0 - qVal sgm * u ^ 1 - qVal cgm / 2 * u ^ 2 +
        qVal sgm / 6 * u ^ 3 + qVal cgm / 24 * u ^ 4 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          rw [hsum_m 0 (by omega), hsum_m 1 (by omega), hsum_m 2 (by omega),
              hsum_m 3 (by omega), hsum_m 4 (by omega)]
    _ = cosT4Approx (qVal sgm) (qVal cgm) u := by unfold cosT4Approx; ring

/-! ## 6. 公理审计 -/

#print axioms qVal_spQAdd
#print axioms qVal_spQSub
#print axioms qVal_spQMul
#print axioms spQLe_iff
#print axioms spCosBounds_sound
#print axioms spSinBounds_sound
#print axioms spTrigMidpoint_sound
#print axioms spSinQBound_sound
#print axioms spCosQBound_sound
#print axioms abs_sin_sub_sinT4_le
#print axioms abs_cos_sub_cosT4_le
#print axioms abs_sin_sub_sinT4Approx_le
#print axioms abs_cos_sub_cosT4Approx_le
#print axioms errGt_sound
#print axioms odeSegCerts_intervals_ok
#print axioms job1Certs_intervals_ok
#print axioms job2Certs_intervals_ok
#print axioms job3Certs_intervals_ok
#print axioms job0Certs_intervals_ok
#print axioms jobCerts_q_in_QDom
#print axioms odeSegCerts_trig_sound
#print axioms job1_g_trig_sound
#print axioms job2_g_trig_sound
#print axioms job1Certs_q_trig_sound
#print axioms job2Certs_q_trig_sound
#print axioms job3Certs_trig_sound
#print axioms job0Certs_trig_sound
#print axioms buildBivarPows_sound
#print axioms eval_sinG_eq
#print axioms eval_cosG_eq

end DT.Lean20F
