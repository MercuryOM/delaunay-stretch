import Lean18J

/-!
# Lean20E：上界 ODE 外延 — `odeSeg0..9` 实数可靠性、双向严格管内存在唯一性与 `ZDom` 全局解

独立命名空间：`DT.Lean20E`
只读上游依赖：`Lean18J`（及其传递依赖 `Lean17J`、`Lean17JData`、`StripODE`）。
零 `sorry`、零 `admit`、零 `native_decide`、零新公理；不重复已核验整数表。

主要内容：
1. **三线性角点引理与 `spSinBounds_sound`**：
   将 `Lean18J.spSinBounds` 接到实数 `Real.sin` 上下包围，并证明 8 角点严格正性推出整盒严格正性。
2. **通用 ODE 证书实数可靠性 `odeSegCert_sound`**：
   对任意通过 `Data.checkOdeSegPos` 与 `Lean18J.checkOdeSegExactLink` 的 `Data.OdeSegCert`，
   无条件导出实数域 `[g0, g1]` 上的：
   - 多项式严格在 `(0, 1)` 内；
   - `DT.odeDen U z (p z) < 0`（且由凸性与 `odeDen U z 1 < 0`，整个管 `[p z, 1]` 上分母严格负）；
   - 前向 `p'(z) < DT.odeR U z (p z)` / 后向 `DT.odeR U z (p z) < p'(z)`；
   - `klb(z) ≤ DT.odeK0 U z (p z)`。
   直接实例化到全部 10 段已核验整数证书 `odeSeg0_sound .. odeSeg9_sound`（不重复整数表）。
3. **通用严格管内 ODE 存在、唯一性与不出管定理（前向 + 时间反转后向）**：
   利用 `x ≡ 1` 为精确平衡解（`odeNum U z 1 = 0`, `odeDen U z 1 < 0`）与 Grönwall 唯一性，
   无需任何额外上障碍多项式，仅凭下解 `lo` 与两端 `odeDen < 0` 即可证出：
   - `odeR_existsUnique_forward_of_subsolution`
   - `odeR_existsUnique_backward_of_subsolution`
   - `tubeSolOn_unique`、`tubeSolOn_gt_lo`、`IsTubeSolOn.glue`
   并给出精确拼接引理（内点自动升级为双侧 `HasDerivAt`）。
4. **收紧初值下界 `ode_init_lower_bound_tight`**：
   仅用 `Lean17J` 的初等 Maclaurin 界证出 `0.7390851 < X < 0.7390852` 与 `0.876836 ≤ x₀`，
   从而严格给出 `p3(-X) < x₀` 与 `p4(-X) < x₀`。
5. **首段真实证书闭合与 `ZDom = [-0.879, 0.592]` 全段双向外延定理**：
   - 首段（后向）`odeSeg0_existsUnique`；
   - 首段（前向）`odeSeg4_existsUnique`；
   - 后向 4 段（`odeSeg3 → odeSeg2 → odeSeg1 → odeSeg0`）`odeSegs_backward_existsUnique`；
   - 前向 6 段（`odeSeg4 → odeSeg5 → odeSeg6 → odeSeg7 → odeSeg8 → odeSeg9`）`odeSegs_forward_existsUnique`；
   - 全段总定理 **`existsUnique_ode_on_ZDom`**：对任意 `U ∈ [UWideLo, UWideHi]`、Dottie `X` 及初值 `x₀`，
     在 `ZDom = [-0.879, 0.592]` 上存在唯一真实 ODE 解 `x`，全程留在 `[segPoly z, 1)` 内、
     `odeDen U z (x z) < 0`，且处处满足 `segKlb z ≤ odeK0 U z (x z)`。
   - **未覆盖的精确剩余区间**：`Main19.lean` 的 `DT.Path19.boxI = [-0.891, 0.592]`
     相较 `ZDom` 左侧多出极短段 `[-0.891, -0.879]`（宽 `0.012`），以及 `Main19.Trajectory`
     所需的 `intercept : 1 + U * sin z ≤ odeK0 U z (x z)` 均未在本模块内伪称闭合，已明确列出。
-/

namespace DT.Lean20E

open Set Real Filter Topology Metric
open scoped NNReal
open DT.Lean17J DT.Lean18J
open DT.Lean17J.Data

noncomputable section

/-! ## 1. 有理数记号、三线性角点引理与 `spSinBounds_sound` -/

/-- `(n, d) : Int × Nat` 对应的实数 `n / d`。 -/
def qToR (q : Int × Nat) : ℝ := (q.1 : ℝ) / (q.2 : ℝ)

@[simp] lemma qToR_def (q : Int × Nat) : qToR q = (q.1 : ℝ) / (q.2 : ℝ) := rfl

lemma affine_pos_of_endpoints {a b x : ℝ} (hax : a ≤ x) (hxb : x ≤ b)
    {c₀ c₁ : ℝ} (h0 : 0 < c₀ + c₁ * a) (h1 : 0 < c₀ + c₁ * b) :
    0 < c₀ + c₁ * x := by
  by_cases hne : a = b
  · subst hne
    have : x = a := le_antisymm hxb hax
    rwa [this]
  · have hab : a < b := lt_of_le_of_ne (hax.trans hxb) hne
    set t := (x - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hab.le)
    have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hxb a)
    have hx_eq : x = (1 - t) * a + t * b := by
      simp only [t]; field_simp [(sub_pos.mpr hab).ne']; ring
    have heq : c₀ + c₁ * x = (1 - t) * (c₀ + c₁ * a) + t * (c₀ + c₁ * b) := by
      rw [hx_eq]; ring
    rw [heq]
    by_cases ht_z : t = 0
    · rw [ht_z]; linarith
    · have ht_p : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_z)
      nlinarith

/-- 若 `F(u, c, s)` 对三个变元分别仿射，且在闭长方体 `[u0,u1]×[c0,c1]×[s0,s1]` 的 8 个角点上严格正，
    则在整个长方体上严格正。 -/
theorem trilinear_pos_of_corners
    (F : ℝ → ℝ → ℝ → ℝ)
    {u0 u1 c0 c1 s0 s1 u c s : ℝ}
    (hu0 : u0 ≤ u) (hu1 : u ≤ u1)
    (hc0 : c0 ≤ c) (hc1 : c ≤ c1)
    (hs0 : s0 ≤ s) (hs1 : s ≤ s1)
    (haff_u : ∀ cv sv, ∃ a b, ∀ uv, F uv cv sv = a + b * uv)
    (haff_c : ∀ uv sv, ∃ a b, ∀ cv, F uv cv sv = a + b * cv)
    (haff_s : ∀ uv cv, ∃ a b, ∀ sv, F uv cv sv = a + b * sv)
    (h000 : 0 < F u0 c0 s0) (h001 : 0 < F u0 c0 s1)
    (h010 : 0 < F u0 c1 s0) (h011 : 0 < F u0 c1 s1)
    (h100 : 0 < F u1 c0 s0) (h101 : 0 < F u1 c0 s1)
    (h110 : 0 < F u1 c1 s0) (h111 : 0 < F u1 c1 s1) :
    0 < F u c s := by
  have step_s : ∀ uv cv, 0 < F uv cv s0 → 0 < F uv cv s1 → 0 < F uv cv s := by
    intro uv cv h0 h1
    obtain ⟨a, b, hab⟩ := haff_s uv cv
    rw [hab] at h0 h1 ⊢
    exact affine_pos_of_endpoints hs0 hs1 h0 h1
  have step_c : ∀ uv, 0 < F uv c0 s → 0 < F uv c1 s → 0 < F uv c s := by
    intro uv h0 h1
    obtain ⟨a, b, hab⟩ := haff_c uv s
    rw [hab] at h0 h1 ⊢
    exact affine_pos_of_endpoints hc0 hc1 h0 h1
  obtain ⟨a, b, hab⟩ := haff_u c s
  rw [hab]
  refine affine_pos_of_endpoints hu0 hu1 ?_ ?_
  · rw [← hab]
    exact step_c u0 (step_s u0 c0 h000 h001) (step_s u0 c1 h010 h011)
  · rw [← hab]
    exact step_c u1 (step_s u1 c0 h100 h101) (step_s u1 c1 h110 h111)

private lemma abs_intCast_eq_natAbs (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  rcases le_total 0 n with hn | hn
  · rw [abs_of_nonneg (by exact_mod_cast hn)]
    have h : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn
    simpa only [Int.cast_natCast] using congrArg (fun x : ℤ => (x : ℝ)) h.symm
  · rw [abs_of_nonpos (by exact_mod_cast hn)]
    have h : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hn
    simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun x : ℤ => (x : ℝ)) h.symm

/-- `Lean18J.spSinBounds` 在 `[g0, g1]` 上的实数可靠性（与 `spCosBounds_sound` 对偶）。 -/
theorem spSinBounds_sound {g0 g1 : Int × Nat} {s : ℝ}
    (hg0d : 0 < g0.2) (hg1d : 0 < g1.2)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (_hlt : qToR g0 < qToR g1) :
    let g := qToR g0 + (qToR g1 - qToR g0) * s
    let (sLo, sHi) := spSinBounds g0 g1
    0 < sLo.2 ∧ 0 < sHi.2 ∧ spEval sLo s ≤ sin g ∧ sin g ≤ spEval sHi s := by
  dsimp only [spSinBounds, qToR]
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
    show spEval (spMul gs gs) s = _; rw [spEval_spMul hgs_d hgs_d, hgs_e]; ring
  have hg3e : spEval g3 s = g ^ 3 := by
    show spEval (spMul g2 gs) s = _; rw [spEval_spMul hg2d hgs_d, hg2e, hgs_e]; ring
  have hg5e : spEval g5 s = g ^ 5 := by
    show spEval (spMul g3 g2) s = _; rw [spEval_spMul hg3d hg2d, hg3e, hg2e]; ring
  have hg7e : spEval g7 s = g ^ 7 := by
    show spEval (spMul g5 g2) s = _; rw [spEval_spMul hg5d hg2d, hg5e, hg2e]; ring
  have hg9e : spEval g9 s = g ^ 9 := by
    show spEval (spMul g7 g2) s = _; rw [spEval_spMul hg7d hg2d, hg7e, hg2e]; ring
  have hs7_eq : spEval s7 s = sinHi7 g := by
    show spEval (spSub t2 (spScale 1 5040 g7)) s = _
    rw [spEval_spSub ht2d (spScale_den_pos (by norm_num) hg7d)]
    change (spEval (spAdd t1 (spScale 1 120 g5)) s - _) = _
    rw [spEval_spAdd ht1d (spScale_den_pos (by norm_num) hg5d)]
    change (spEval (spSub gs (spScale 1 6 g3)) s + _) - _ = _
    rw [spEval_spSub hgs_d (spScale_den_pos (by norm_num) hg3d),
        spEval_spScale (by norm_num) hg3d,
        spEval_spScale (by norm_num) hg5d,
        spEval_spScale (by norm_num) hg7d,
        hgs_e, hg3e, hg5e, hg7e]
    unfold sinHi7; norm_num; ring
  have hs9_eq : spEval s9 s = sinLo9 g := by
    show spEval (spAdd s7 (spScale 1 362880 g9)) s = _
    rw [spEval_spAdd hs7d (spScale_den_pos (by norm_num) hg9d),
        spEval_spScale (by norm_num) hg9d, hs7_eq, hg9e]
    unfold sinLo9; norm_num; ring
  have hg_lo : (g0.1 : ℝ) / (g0.2 : ℝ) ≤ g := by
    have : (g0.1 : ℝ) / (g0.2 : ℝ) < (g1.1 : ℝ) / (g1.2 : ℝ) := _hlt
    nlinarith only [this, hs0, show g = (g0.1 : ℝ) / (g0.2 : ℝ) + ((g1.1 : ℝ) / (g1.2 : ℝ) - (g0.1 : ℝ) / (g0.2 : ℝ)) * s from rfl]
  have hg_hi : g ≤ (g1.1 : ℝ) / (g1.2 : ℝ) := by
    have : (g0.1 : ℝ) / (g0.2 : ℝ) < (g1.1 : ℝ) / (g1.2 : ℝ) := _hlt
    nlinarith only [this, hs1, show g = (g0.1 : ℝ) / (g0.2 : ℝ) + ((g1.1 : ℝ) / (g1.2 : ℝ) - (g0.1 : ℝ) / (g0.2 : ℝ)) * s from rfl]
  by_cases hneg : g1.1 ≤ 0
  · simp only [hneg, ↓reduceIte]
    have hg1_np : (g1.1 : ℝ) / (g1.2 : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hneg) (by positivity)
    refine ⟨hs9d, hs7d, ?_, ?_⟩
    · rw [hs9_eq]; exact sinLo9_le_sin_of_nonpos (hg_hi.trans hg1_np)
    · rw [hs7_eq]; exact sin_le_sinHi7_of_nonpos (hg_hi.trans hg1_np)
  · simp only [hneg, ↓reduceIte]
    by_cases hpos : g0.1 ≥ 0
    · simp only [hpos, ↓reduceIte]
      have hg0_nn : 0 ≤ (g0.1 : ℝ) / (g0.2 : ℝ) :=
        div_nonneg (by exact_mod_cast hpos) (by positivity)
      refine ⟨hs7d, hs9d, ?_, ?_⟩
      · rw [hs7_eq]; exact sinHi7_le_sin_of_nonneg (hg0_nn.trans hg_lo)
      · rw [hs9_eq]; exact sin_le_sinLo9_of_nonneg (hg0_nn.trans hg_lo)
    · simp only [hpos, ↓reduceIte]
      set m0 := g0.1.natAbs * g1.2
      set m1 := g1.1.natAbs * g0.2
      set m := max m0 m1
      set md := g0.2 * g1.2
      set err : SP1 := spNorm ([Int.ofNat (m ^ 9)], 362880 * (md ^ 9))
      have hmd_pos : 0 < md := Nat.mul_pos hg0d hg1d
      have herr_d : 0 < err.2 := spNorm_den_pos (by positivity)
      refine ⟨spSub_den_pos hs7d herr_d, spAdd_den_pos hs7d herr_d, ?_, ?_⟩
      · have herr_e : spEval err s = ((m : ℝ) / (md : ℝ)) ^ 9 / 362880 := by
          rw [spEval_spNorm (by positivity)]
          unfold spEval evalPow1
          simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
            Finset.sum_empty, zero_add, List.getD_cons_zero, pow_zero, mul_one,
            Int.ofNat_eq_natCast]
          push_cast
          rw [div_pow]; ring
        have habs_g : |g| ≤ (m : ℝ) / (md : ℝ) := by
          have hg0dR : (0 : ℝ) < (g0.2 : ℝ) := by exact_mod_cast hg0d
          have hg1dR : (0 : ℝ) < (g1.2 : ℝ) := by exact_mod_cast hg1d
          have h0_le : |(g0.1 : ℝ) / (g0.2 : ℝ)| ≤ (m : ℝ) / (md : ℝ) := by
            rw [abs_div, abs_of_pos hg0dR]
            have h1 : (|(g0.1 : ℝ)|) = (g0.1.natAbs : ℝ) := abs_intCast_eq_natAbs g0.1
            rw [h1, div_le_div_iff₀ hg0dR (by positivity : (0 : ℝ) < (md : ℝ))]
            have hnat : g0.1.natAbs * md ≤ m * g0.2 := by
              have : g0.1.natAbs * g1.2 ≤ m := le_max_left _ _
              calc g0.1.natAbs * (g0.2 * g1.2) = (g0.1.natAbs * g1.2) * g0.2 := by ring
                _ ≤ m * g0.2 := Nat.mul_le_mul_right _ this
            exact_mod_cast hnat
          have h1_le : |(g1.1 : ℝ) / (g1.2 : ℝ)| ≤ (m : ℝ) / (md : ℝ) := by
            rw [abs_div, abs_of_pos hg1dR]
            have h1 : (|(g1.1 : ℝ)|) = (g1.1.natAbs : ℝ) := abs_intCast_eq_natAbs g1.1
            rw [h1, div_le_div_iff₀ hg1dR (by positivity : (0 : ℝ) < (md : ℝ))]
            have hnat : g1.1.natAbs * md ≤ m * g1.2 := by
              have : g1.1.natAbs * g0.2 ≤ m := le_max_right _ _
              calc g1.1.natAbs * (g0.2 * g1.2) = (g1.1.natAbs * g0.2) * g1.2 := by ring
                _ ≤ m * g1.2 := Nat.mul_le_mul_right _ this
            exact_mod_cast hnat
          rw [abs_le] at h0_le h1_le ⊢
          exact ⟨h0_le.1.trans hg_lo, hg_hi.trans h1_le.2⟩
        have herr_bd : |sin g - sinHi7 g| ≤ ((m : ℝ) / (md : ℝ)) ^ 9 / 362880 := by
          have h1 := sin_taylor7_err_bound g
          have h2 : |g| ^ 9 ≤ ((m : ℝ) / (md : ℝ)) ^ 9 := pow_le_pow_left₀ (abs_nonneg g) habs_g 9
          linarith
        rw [spEval_spSub hs7d herr_d, hs7_eq, herr_e]
        linarith [(abs_le.mp herr_bd).1]
      · have herr_e : spEval err s = ((m : ℝ) / (md : ℝ)) ^ 9 / 362880 := by
          rw [spEval_spNorm (by positivity)]
          unfold spEval evalPow1
          simp only [List.length_cons, List.length_nil, Finset.sum_range_succ, Finset.range_zero,
            Finset.sum_empty, zero_add, List.getD_cons_zero, pow_zero, mul_one,
            Int.ofNat_eq_natCast]
          push_cast
          rw [div_pow]; ring
        have habs_g : |g| ≤ (m : ℝ) / (md : ℝ) := by
          have hg0dR : (0 : ℝ) < (g0.2 : ℝ) := by exact_mod_cast hg0d
          have hg1dR : (0 : ℝ) < (g1.2 : ℝ) := by exact_mod_cast hg1d
          have h0_le : |(g0.1 : ℝ) / (g0.2 : ℝ)| ≤ (m : ℝ) / (md : ℝ) := by
            rw [abs_div, abs_of_pos hg0dR]
            have h1 : (|(g0.1 : ℝ)|) = (g0.1.natAbs : ℝ) := abs_intCast_eq_natAbs g0.1
            rw [h1, div_le_div_iff₀ hg0dR (by positivity : (0 : ℝ) < (md : ℝ))]
            have hnat : g0.1.natAbs * md ≤ m * g0.2 := by
              have : g0.1.natAbs * g1.2 ≤ m := le_max_left _ _
              calc g0.1.natAbs * (g0.2 * g1.2) = (g0.1.natAbs * g1.2) * g0.2 := by ring
                _ ≤ m * g0.2 := Nat.mul_le_mul_right _ this
            exact_mod_cast hnat
          have h1_le : |(g1.1 : ℝ) / (g1.2 : ℝ)| ≤ (m : ℝ) / (md : ℝ) := by
            rw [abs_div, abs_of_pos hg1dR]
            have h1 : (|(g1.1 : ℝ)|) = (g1.1.natAbs : ℝ) := abs_intCast_eq_natAbs g1.1
            rw [h1, div_le_div_iff₀ hg1dR (by positivity : (0 : ℝ) < (md : ℝ))]
            have hnat : g1.1.natAbs * md ≤ m * g1.2 := by
              have : g1.1.natAbs * g0.2 ≤ m := le_max_right _ _
              calc g1.1.natAbs * (g0.2 * g1.2) = (g1.1.natAbs * g0.2) * g1.2 := by ring
                _ ≤ m * g1.2 := Nat.mul_le_mul_right _ this
            exact_mod_cast hnat
          rw [abs_le] at h0_le h1_le ⊢
          exact ⟨h0_le.1.trans hg_lo, hg_hi.trans h1_le.2⟩
        have herr_bd : |sin g - sinHi7 g| ≤ ((m : ℝ) / (md : ℝ)) ^ 9 / 362880 := by
          have h1 := sin_taylor7_err_bound g
          have h2 : |g| ^ 9 ≤ ((m : ℝ) / (md : ℝ)) ^ 9 := pow_le_pow_left₀ (abs_nonneg g) habs_g 9
          linarith
        rw [spEval_spAdd hs7d herr_d, hs7_eq, herr_e]
        linarith [(abs_le.mp herr_bd).2]

/-! ## 2. 通用 `Data.OdeSegCert` 实数可靠性与 `odeSeg0..9_sound` -/

/-- 段多项式在物理坐标 `z` 处的值。 -/
def segPoly (seg : Data.OdeSegCert) (z : ℝ) : ℝ :=
  spEval (spNorm (seg.pNums, seg.pDen)) ((z - qToR seg.g0) / (qToR seg.g1 - qToR seg.g0))

/-- 段多项式在物理坐标 `z` 处的导数。 -/
def segPoly' (seg : Data.OdeSegCert) (z : ℝ) : ℝ :=
  spEval (spDeriv (spNorm (seg.pNums, seg.pDen))) ((z - qToR seg.g0) / (qToR seg.g1 - qToR seg.g0)) /
    (qToR seg.g1 - qToR seg.g0)

/-- 段 `K_0` 下界多项式在物理坐标 `z` 处的值。 -/
def segKlb (seg : Data.OdeSegCert) (z : ℝ) : ℝ :=
  spEval (spNorm (seg.klbNums, seg.klbDen)) ((z - qToR seg.g0) / (qToR seg.g1 - qToR seg.g0))

lemma segPoly_at_g0 {seg : Data.OdeSegCert} (hpd : 0 < seg.pDen) :
    segPoly seg (qToR seg.g0) = (seg.pNums.getD 0 0 : ℝ) / (seg.pDen : ℝ) := by
  unfold segPoly
  simp only [sub_self, zero_div]
  rw [spEval_spNorm hpd]
  unfold spEval evalPow1
  cases h : seg.pNums with
  | nil => simp
  | cons c cs =>
    simp only [List.length_cons, Finset.sum_range_succ', pow_zero, mul_one,
      List.getD_cons_zero]
    have : ∑ k ∈ Finset.range cs.length, ((c :: cs).getD (k + 1) 0 : ℝ) * (0 : ℝ) ^ (k + 1) = 0 := by
      apply Finset.sum_eq_zero; intro k _; simp [zero_pow (Nat.succ_ne_zero k)]
    rw [this, zero_add]

lemma segPoly_at_g1 {seg : Data.OdeSegCert} (hpd : 0 < seg.pDen) (hlt : qToR seg.g0 < qToR seg.g1) :
    segPoly seg (qToR seg.g1) = (seg.pNums.sum : ℝ) / (seg.pDen : ℝ) := by
  unfold segPoly
  rw [div_self (sub_ne_zero.mpr hlt.ne')]
  rw [spEval_spNorm hpd]
  unfold spEval evalPow1
  congr 1
  simp only [one_pow, mul_one]
  induction seg.pNums with
  | nil => simp
  | cons c cs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.sum_cons, Int.cast_add]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [ih]; ring

lemma hasDerivAt_segPoly {seg : Data.OdeSegCert} (hpd : 0 < seg.pDen)
    (hlt : qToR seg.g0 < qToR seg.g1) (z : ℝ) :
    HasDerivAt (segPoly seg) (segPoly' seg z) z := by
  set w := qToR seg.g1 - qToR seg.g0
  have hw : w ≠ 0 := (sub_pos.mpr hlt).ne'
  have hp_d : 0 < (spNorm (seg.pNums, seg.pDen)).2 := spNorm_den_pos hpd
  have hlin : HasDerivAt (fun t : ℝ => (t - qToR seg.g0) / w) (1 / w) z := by
    simpa [one_div] using ((hasDerivAt_id z).sub_const (qToR seg.g0)).div_const w
  have hc := (hasDerivAt_spEval hp_d ((z - qToR seg.g0) / w)).comp z hlin
  have heq : spEval (spDeriv (spNorm (seg.pNums, seg.pDen))) ((z - qToR seg.g0) / w) * (1 / w) =
      segPoly' seg z := by
    unfold segPoly'; ring
  exact heq ▸ hc

lemma segPoly_continuous (seg : Data.OdeSegCert) (hpd : 0 < seg.pDen)
    (hlt : qToR seg.g0 < qToR seg.g1) :
    Continuous (segPoly seg) :=
  continuous_iff_continuousAt.mpr fun z => (hasDerivAt_segPoly hpd hlt z).continuousAt

/-- 某 `Data.OdeSegCert` 已验证实数可靠性的统一命题缩写。 -/
abbrev SegSound (seg : Data.OdeSegCert) : Prop :=
  0 < seg.pDen ∧ qToR seg.g0 < qToR seg.g1 ∧
  ∀ {U : ℝ}, U ∈ Icc UWideLo UWideHi →
  ∀ {z : ℝ}, z ∈ Icc (qToR seg.g0) (qToR seg.g1) →
    HasDerivAt (segPoly seg) (segPoly' seg z) z ∧
    0 < segPoly seg z ∧ segPoly seg z < 1 ∧
    DT.odeDen U z (segPoly seg z) < 0 ∧
    (if seg.dir < 0 then DT.odeR U z (segPoly seg z) < segPoly' seg z
     else segPoly' seg z < DT.odeR U z (segPoly seg z)) ∧
    segKlb seg z ≤ DT.odeK0 U z (segPoly seg z)

set_option maxHeartbeats 1200000 in
/-- 通用 `OdeSegCert` 实数可靠性定理：从 `checkOdeSegPos` 与 `checkOdeSegExactLink`
    （及 `klbChecks` 分支标志一致）导出区间 `[g0, g1]` 上的全部实数解析结论。 -/
theorem odeSegCert_sound {seg : Data.OdeSegCert}
    (hpos : Data.checkOdeSegPos seg = true)
    (hlink : checkOdeSegExactLink seg = true)
    (hflag : (List.range 8).all (fun idx => (seg.klbChecks.getD idx (false, (1, []), (1, []))).1) = true ∨
      ((List.range 8).all (fun idx => !(seg.klbChecks.getD idx (false, (1, []), (1, []))).1) = true ∧
       seg.klbNums.length ≤ 1 ∧ seg.klbNums.getD 0 0 ≤ 0)) :
    SegSound seg := by
  -- 展开 checkOdeSegPos 与 checkOdeSegExactLink
  unfold Data.checkOdeSegPos at hpos
  simp only [Bool.and_eq_true, List.all_eq_true] at hpos
  obtain ⟨⟨⟨⟨hpPos_b, hpLt1_b⟩, hnegD_b⟩, hbar_b⟩, hklb_b⟩ := hpos
  unfold checkOdeSegExactLink at hlink
  set g0 := seg.g0; set g1 := seg.g1
  set dg := spSub (spConst g1.1 g1.2) (spConst g0.1 g0.2)
  set dgn := dg.1.getD 0 0; set dgd := dg.2
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hlink
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpDen_p, hklbDen_p⟩, hg0d⟩, hg1d⟩, hdgn_p⟩, hlenD⟩, hlenB⟩, hlenK⟩, hpPos_l⟩, hpLt1_l⟩, hcorn⟩ := hlink
  -- 计算区间宽度 dg = g1 - g0 > 0
  have hdg_d : 0 < dg.2 := spSub_den_pos hg1d hg0d
  have hdg_eval : (dgn : ℝ) / (dgd : ℝ) = qToR g1 - qToR g0 := by
    have h := spEval_spSub (a := spConst g1.1 g1.2) (b := spConst g0.1 g0.2) hg1d hg0d 0
    rw [spEval_spConst, spEval_spConst] at h
    change (dgn : ℝ) / (dgd : ℝ) = (g1.1 : ℝ) / (g1.2 : ℝ) - (g0.1 : ℝ) / (g0.2 : ℝ)
    rw [← h]; unfold spEval evalPow1
    have hl1 : dg.1.length ≤ 1 := by
      dsimp only [dg]; unfold spSub spAdd spNeg spConst; dsimp only
      split_ifs <;> simp only [spNorm] <;> split_ifs <;> simp
    have hzero : evalPow1 dg.1 0 = (dgn : ℝ) := by
      dsimp only [dgn]
      cases hL : dg.1 with
      | nil => simp [evalPow1]
      | cons a l =>
        have hln : l = [] := by rw [hL, List.length_cons] at hl1; cases l <;> simp_all
        subst hln; simp [evalPow1]
    exact congrArg (· / (dgd : ℝ)) hzero.symm
  have hw_pos : 0 < qToR g1 - qToR g0 := by
    rw [show qToR g1 - qToR g0 = (dgn : ℝ) / (dgd : ℝ) from hdg_eval.symm]
    exact div_pos (by exact_mod_cast hdgn_p) (by exact_mod_cast hdg_d)
  have hlt : qToR g0 < qToR g1 := sub_pos.mp hw_pos
  refine ⟨hpDen_p, hlt, ?_⟩
  intro U hU z hz
  set w := qToR g1 - qToR g0
  set s := (z - qToR g0) / w
  have hs0 : 0 ≤ s := div_nonneg (sub_nonneg.mpr hz.1) hw_pos.le
  have hs1 : s ≤ 1 := (div_le_one hw_pos).mpr (sub_le_sub_right hz.2 _)
  have hz_eq : qToR g0 + (qToR g1 - qToR g0) * s = z := by
    dsimp only [s, w]; field_simp [hw_pos.ne']; ring
  -- SP1 分母正性
  set p_s := spNorm (seg.pNums, seg.pDen)
  set klb_s := spNorm (seg.klbNums, seg.klbDen)
  set dp_s := spScale (Int.ofNat dgd) dgn.natAbs (spDeriv p_s)
  have hp_d : 0 < p_s.2 := spNorm_den_pos hpDen_p
  have hklb_d : 0 < klb_s.2 := spNorm_den_pos hklbDen_p
  have hdg_ne : dgn ≠ 0 := Int.ne_of_gt hdgn_p
  have hdp_d : 0 < dp_s.2 := spScale_den_pos (Int.natAbs_pos.mpr hdg_ne) (spDeriv_den_pos hp_d)
  have hp_e : spEval p_s s = segPoly seg z := rfl
  have hklb_e : spEval klb_s s = segKlb seg z := rfl
  have hdp_e : spEval dp_s s = segPoly' seg z := by
    rw [spEval_spScale (Int.natAbs_pos.mpr hdg_ne) (spDeriv_den_pos hp_d)]
    have hnatAbs : (dgn.natAbs : ℝ) = (dgn : ℝ) := by
      have h : (dgn.natAbs : ℤ) = dgn := Int.natAbs_of_nonneg hdgn_p.le
      have h' : ((dgn.natAbs : ℤ) : ℝ) = (dgn : ℝ) := by exact_mod_cast h
      simpa using h'
    have hsc : ((Int.ofNat dgd : ℝ) / (dgn.natAbs : ℝ)) = 1 / w := by
      rw [Int.ofNat_eq_natCast, hnatAbs]
      have hdg_eval' : (dgn : ℝ) / (dgd : ℝ) = w := hdg_eval
      rw [← hdg_eval']
      have hdgnR : (dgn : ℝ) ≠ 0 := by exact_mod_cast hdg_ne
      have hdgdR : (dgd : ℝ) ≠ 0 := by exact_mod_cast hdg_d.ne'
      simp only [Int.cast_natCast]; field_simp [hdgnR, hdgdR]
    rw [hsc]; unfold segPoly'; ring
  -- 1. 0 < p < 1
  have hp_pos : 0 < segPoly seg z := by
    have h1 := evalPow1_pos_of_checkBernPos1 hpPos_b hs0 hs1
    have h2 := sp1_le_of_checkSP1Le hpPos_l hs0 hs1
    have hsc : (0 : ℝ) < (seg.pPos.1 : ℝ) := by
      unfold checkSP1Le at hpPos_l
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpPos_l
      exact_mod_cast hpPos_l.1.1
    have : 0 < evalPow1 seg.pPos.2 s / (seg.pPos.1 : ℝ) := div_pos h1 hsc
    linarith [hp_e]
  have hp_lt1 : segPoly seg z < 1 := by
    have h1 := evalPow1_pos_of_checkBernPos1 hpLt1_b hs0 hs1
    have h2 := sp1_le_of_checkSP1Le hpLt1_l hs0 hs1
    have hsc : (0 : ℝ) < (seg.pLt1.1 : ℝ) := by
      unfold checkSP1Le at hpLt1_l
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpLt1_l
      exact_mod_cast hpLt1_l.1.1
    rw [spEval_spSub (by decide : 0 < (spConst 1 1).2) hp_d, spEval_spConst, hp_e] at h2
    have : 0 < evalPow1 seg.pLt1.2 s / (seg.pLt1.1 : ℝ) := div_pos h1 hsc
    norm_num at h2; linarith
  -- 2. 三角上下包围
  have hcos_b := spCosBounds_sound (s := s) hg0d hg1d hlt
  have hsin_b := spSinBounds_sound (s := s) hg0d hg1d hs0 hs1 hlt
  generalize hc_pair : spCosBounds g0 g1 = cpair
  generalize hs_pair : spSinBounds g0 g1 = spair
  rcases cpair with ⟨cLo, cHi⟩
  rcases spair with ⟨sLo, sHi⟩
  rw [hc_pair] at hcos_b
  rw [hs_pair] at hsin_b
  dsimp only at hcos_b hsin_b
  have hcLo_d : 0 < cLo.2 := hcos_b.1
  have hcHi_d : 0 < cHi.2 := hcos_b.2.1
  have hsLo_d : 0 < sLo.2 := hsin_b.1
  have hsHi_d : 0 < sHi.2 := hsin_b.2.1
  have hc_lo : spEval cLo s ≤ cos z := by
    have h := hcos_b.2.2.1; change spEval cLo s ≤ cos (qToR g0 + (qToR g1 - qToR g0) * s) at h; rwa [hz_eq] at h
  have hc_hi : cos z ≤ spEval cHi s := by
    have h := hcos_b.2.2.2; change cos (qToR g0 + (qToR g1 - qToR g0) * s) ≤ spEval cHi s at h; rwa [hz_eq] at h
  have hs_lo : spEval sLo s ≤ sin z := by
    have h := hsin_b.2.2.1; change spEval sLo s ≤ sin (qToR g0 + (qToR g1 - qToR g0) * s) at h; rwa [hz_eq] at h
  have hs_hi : sin z ≤ spEval sHi s := by
    have h := hsin_b.2.2.2; change sin (qToR g0 + (qToR g1 - qToR g0) * s) ≤ spEval sHi s at h; rwa [hz_eq] at h
  -- 常用中间多项式
  set p2 := spMul p_s p_s
  set p3 := spMul p2 p_s
  set one_m_p2 := spSub (spConst 1 1) p2
  set den_sq := spMul (spMul one_m_p2 one_m_p2) one_m_p2
  have hp2_d : 0 < p2.2 := spMul_den_pos hp_d hp_d
  have hp3_d : 0 < p3.2 := spMul_den_pos hp2_d hp_d
  have h1p2_d : 0 < one_m_p2.2 := spSub_den_pos (by decide) hp2_d
  have hdsq_d : 0 < den_sq.2 := spMul_den_pos (spMul_den_pos h1p2_d h1p2_d) h1p2_d
  set pv := segPoly seg z
  set dpv := segPoly' seg z
  set klbv := segKlb seg z
  have hp2_e : spEval p2 s = pv ^ 2 := by
    show spEval (spMul p_s p_s) s = _; rw [spEval_spMul hp_d hp_d, hp_e]; ring
  have hp3_e : spEval p3 s = pv ^ 3 := by
    show spEval (spMul p2 p_s) s = _; rw [spEval_spMul hp2_d hp_d, hp2_e, hp_e]; ring
  have h1p2_e : spEval one_m_p2 s = 1 - pv ^ 2 := by
    show spEval (spSub (spConst 1 1) p2) s = _
    rw [spEval_spSub (by decide) hp2_d, spEval_spConst, hp2_e]; norm_num
  have hdsq_e : spEval den_sq s = (1 - pv ^ 2) ^ 3 := by
    show spEval (spMul (spMul one_m_p2 one_m_p2) one_m_p2) s = _
    rw [spEval_spMul (spMul_den_pos h1p2_d h1p2_d) h1p2_d,
        spEval_spMul h1p2_d h1p2_d, h1p2_e]; ring
  -- 辅助函数：取出 8 个角点的值与正性
  let uVal : Nat → ℝ := fun i => if i = 0 then UWideLo else UWideHi
  let cVal : Nat → SP1 := fun j => if j = 0 then cLo else cHi
  let sVal : Nat → SP1 := fun k => if k = 0 then sLo else sHi
  have hU_match : ∀ i, i < 2 →
      let uq := ([(159349860184617, 10 ^ 14), (159349860184619, 10 ^ 14)] : List (Int × Nat)).getD i (0, 1)
      0 < uq.2 ∧ (uq.1 : ℝ) / (uq.2 : ℝ) = uVal i := by
    intro i hi; interval_cases i <;>
      exact ⟨by norm_num, by unfold uVal UWideLo UWideHi; norm_num⟩
  have hc_d : ∀ j, 0 < (cVal j).2 := fun j => by dsimp only [cVal]; split_ifs <;> assumption
  have hs_d : ∀ k, 0 < (sVal k).2 := fun k => by dsimp only [sVal]; split_ifs <;> assumption
  -- 通用角点取值：i,j,k ∈ {0,1}
  have hcorner : ∀ i j k, i < 2 → j < 2 → k < 2 →
      let idx := i * 4 + j * 2 + k
      let Dv := 1 + 2 * pv ^ 2 - uVal i * (3 * pv * spEval (cVal j) s + (1 - pv ^ 2) * spEval (sVal k) s)
      let Nv := (1 - pv ^ 2) * (1 - uVal i * (pv * spEval (cVal j) s + spEval (sVal k) s))
      let barv := if seg.dir < 0 then -(dpv * Dv - Nv) else dpv * Dv - Nv
      let numKv := 1 - 2 * pv ^ 2 + uVal i * (pv ^ 3 * spEval (cVal j) s + (1 - pv ^ 2) * spEval (sVal k) s)
      0 < -Dv ∧ 0 < barv ∧
      ((let kc := seg.klbChecks.getD idx (false, (1, []), (1, []))
        if kc.1 then 0 < numKv ∧ 0 < numKv ^ 2 - klbv ^ 2 * (1 - pv ^ 2) ^ 3
        else (14 / 100 : ℝ) ^ 2 < 1 - pv ^ 2 ∧
             ((seg.klbNums.getD 0 0 : ℝ) / (seg.klbDen : ℝ)) * (14 / 100 : ℝ) ^ 3 < numKv)) := by
    intro i j k hi hj hk
    set idx := i * 4 + j * 2 + k
    have hidx : idx < 8 := by omega
    have hdiv4 : idx / 4 = i := by omega
    have hdiv2 : (idx / 2) % 2 = j := by omega
    have hmod2 : idx % 2 = k := by omega
    have ⟨huq_d, huq_e⟩ := hU_match i hi
    have hcv_g : ([cLo, cHi] : List SP1).getD j ([], 1) = cVal j := by
      interval_cases j <;> rfl
    have hsv_g : ([sLo, sHi] : List SP1).getD k ([], 1) = sVal k := by
      interval_cases k <;> rfl
    have h1 := hcorn idx hidx
    rw [hc_pair, hs_pair] at h1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx,
      Option.map_some, Option.getD_some, hdiv4, hdiv2, hmod2] at h1
    have hcv_g' : ([cLo, cHi] : List SP1)[j]?.getD ([], 1) = cVal j := by
      simpa [List.getD_eq_getElem?_getD] using hcv_g
    have hsv_g' : ([sLo, sHi] : List SP1)[k]?.getD ([], 1) = sVal k := by
      simpa [List.getD_eq_getElem?_getD] using hsv_g
    simp only [hcv_g', hsv_g', Bool.and_eq_true] at h1
    obtain ⟨⟨hnegD_l, hbar_l⟩, hklb_l⟩ := h1
    simp only [← List.getD_eq_getElem?_getD] at hnegD_l hbar_l hklb_l
    have hnegD_mem : seg.negD.getD idx (1, []) ∈ seg.negD := by
      have hlt' : idx < seg.negD.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
      exact List.getElem_mem hlt'
    have hbar_mem : seg.bar.getD idx (1, []) ∈ seg.bar := by
      have hlt' : idx < seg.bar.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
      exact List.getElem_mem hlt'
    have hklb_mem : seg.klbChecks.getD idx (false, (1, []), (1, [])) ∈ seg.klbChecks := by
      have hlt' : idx < seg.klbChecks.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt', Option.getD_some]
      exact List.getElem_mem hlt'
    -- 计算 spEval 的 Dv, Nv, bar, numK
    set uq := ([(159349860184617, 10 ^ 14), (159349860184619, 10 ^ 14)] : List (Int × Nat)).getD i (0, 1)
    set cv := cVal j
    set sv := sVal k
    have hDv_d : 0 < (spSub (spAdd (spConst 1 1) (spScale 2 1 p2))
        (spScale uq.1 uq.2 (spAdd (spScale 3 1 (spMul p_s cv)) (spMul one_m_p2 sv)))).2 :=
      spSub_den_pos (spAdd_den_pos (by decide) (spScale_den_pos (by norm_num) hp2_d))
        (spScale_den_pos huq_d (spAdd_den_pos (spScale_den_pos (by norm_num) (spMul_den_pos hp_d (hc_d j)))
          (spMul_den_pos h1p2_d (hs_d k))))
    have hNv_d : 0 < (spMul one_m_p2 (spSub (spConst 1 1)
        (spScale uq.1 uq.2 (spAdd (spMul p_s cv) sv)))).2 :=
      spMul_den_pos h1p2_d (spSub_den_pos (by decide)
        (spScale_den_pos huq_d (spAdd_den_pos (spMul_den_pos hp_d (hc_d j)) (hs_d k))))
    have hDv_e : spEval (spSub (spAdd (spConst 1 1) (spScale 2 1 p2))
        (spScale uq.1 uq.2 (spAdd (spScale 3 1 (spMul p_s cv)) (spMul one_m_p2 sv)))) s =
        1 + 2 * pv ^ 2 - uVal i * (3 * pv * spEval cv s + (1 - pv ^ 2) * spEval sv s) := by
      rw [spEval_spSub (spAdd_den_pos (by decide) (spScale_den_pos (by norm_num) hp2_d))
            (spScale_den_pos huq_d (spAdd_den_pos (spScale_den_pos (by norm_num) (spMul_den_pos hp_d (hc_d j)))
              (spMul_den_pos h1p2_d (hs_d k)))),
          spEval_spAdd (by decide) (spScale_den_pos (by norm_num) hp2_d),
          spEval_spConst, spEval_spScale (by norm_num) hp2_d,
          spEval_spScale huq_d (spAdd_den_pos (spScale_den_pos (by norm_num) (spMul_den_pos hp_d (hc_d j)))
            (spMul_den_pos h1p2_d (hs_d k))),
          spEval_spAdd (spScale_den_pos (by norm_num) (spMul_den_pos hp_d (hc_d j)))
            (spMul_den_pos h1p2_d (hs_d k)),
          spEval_spScale (by norm_num) (spMul_den_pos hp_d (hc_d j)),
          spEval_spMul hp_d (hc_d j), spEval_spMul h1p2_d (hs_d k),
          hp_e, hp2_e, h1p2_e, huq_e]
      dsimp only [cv, sv]; simp only [Int.cast_one, Int.cast_ofNat, Nat.cast_one, div_one]; ring
    have hNv_e : spEval (spMul one_m_p2 (spSub (spConst 1 1)
        (spScale uq.1 uq.2 (spAdd (spMul p_s cv) sv)))) s =
        (1 - pv ^ 2) * (1 - uVal i * (pv * spEval cv s + spEval sv s)) := by
      rw [spEval_spMul h1p2_d (spSub_den_pos (by decide)
            (spScale_den_pos huq_d (spAdd_den_pos (spMul_den_pos hp_d (hc_d j)) (hs_d k)))),
          spEval_spSub (by decide) (spScale_den_pos huq_d (spAdd_den_pos (spMul_den_pos hp_d (hc_d j)) (hs_d k))),
          spEval_spConst,
          spEval_spScale huq_d (spAdd_den_pos (spMul_den_pos hp_d (hc_d j)) (hs_d k)),
          spEval_spAdd (spMul_den_pos hp_d (hc_d j)) (hs_d k),
          spEval_spMul hp_d (hc_d j), hp_e, h1p2_e, huq_e]
      dsimp only [cv, sv]; simp only [Int.cast_one, Int.cast_ofNat, Nat.cast_one, div_one]
    have hnumK_e : spEval (spAdd (spSub (spConst 1 1) (spScale 2 1 p2))
        (spScale uq.1 uq.2 (spAdd (spMul p3 cv) (spMul one_m_p2 sv)))) s =
        1 - 2 * pv ^ 2 + uVal i * (pv ^ 3 * spEval cv s + (1 - pv ^ 2) * spEval sv s) := by
      rw [spEval_spAdd (spSub_den_pos (by decide) (spScale_den_pos (by norm_num) hp2_d))
            (spScale_den_pos huq_d (spAdd_den_pos (spMul_den_pos hp3_d (hc_d j)) (spMul_den_pos h1p2_d (hs_d k)))),
          spEval_spSub (by decide) (spScale_den_pos (by norm_num) hp2_d),
          spEval_spConst, spEval_spScale (by norm_num) hp2_d,
          spEval_spScale huq_d (spAdd_den_pos (spMul_den_pos hp3_d (hc_d j)) (spMul_den_pos h1p2_d (hs_d k))),
          spEval_spAdd (spMul_den_pos hp3_d (hc_d j)) (spMul_den_pos h1p2_d (hs_d k)),
          spEval_spMul hp3_d (hc_d j), spEval_spMul h1p2_d (hs_d k),
          hp2_e, hp3_e, h1p2_e, huq_e]
      dsimp only [cv, sv]; simp only [Int.cast_one, Int.cast_ofNat, Nat.cast_one, div_one]
    have hpos_negD : 0 < -(1 + 2 * pv ^ 2 - uVal i * (3 * pv * spEval cv s + (1 - pv ^ 2) * spEval sv s)) := by
      have h1 := evalPow1_pos_of_checkBernPos1 (hnegD_b _ hnegD_mem) hs0 hs1
      have h2 := sp1_le_of_checkSP1Le hnegD_l hs0 hs1
      have hsc : (0 : ℝ) < ((seg.negD.getD idx (1, [])).1 : ℝ) := by
        unfold checkSP1Le at hnegD_l; simp only [Bool.and_eq_true, decide_eq_true_eq] at hnegD_l
        exact_mod_cast hnegD_l.1.1
      rw [spEval_spNeg, hDv_e] at h2
      have hdv_p := div_pos h1 hsc
      linarith only [h2, hdv_p]
    have hpos_bar : 0 < (if seg.dir < 0 then
        -(dpv * (1 + 2 * pv ^ 2 - uVal i * (3 * pv * spEval cv s + (1 - pv ^ 2) * spEval sv s)) -
          (1 - pv ^ 2) * (1 - uVal i * (pv * spEval cv s + spEval sv s)))
      else
        dpv * (1 + 2 * pv ^ 2 - uVal i * (3 * pv * spEval cv s + (1 - pv ^ 2) * spEval sv s)) -
          (1 - pv ^ 2) * (1 - uVal i * (pv * spEval cv s + spEval sv s))) := by
      have h1 := evalPow1_pos_of_checkBernPos1 (hbar_b _ hbar_mem) hs0 hs1
      have h2 := sp1_le_of_checkSP1Le hbar_l hs0 hs1
      have hsc : (0 : ℝ) < ((seg.bar.getD idx (1, [])).1 : ℝ) := by
        unfold checkSP1Le at hbar_l; simp only [Bool.and_eq_true, decide_eq_true_eq] at hbar_l
        exact_mod_cast hbar_l.1.1
      have hdpv_p := div_pos h1 hsc
      by_cases hdir : seg.dir < 0
      · simp only [hdir, ↓reduceIte] at h2 ⊢
        rw [spEval_spNeg, spEval_spSub (spMul_den_pos hdp_d hDv_d) hNv_d,
            spEval_spMul hdp_d hDv_d, hdp_e, hDv_e, hNv_e] at h2
        linarith only [h2, hdpv_p]
      · simp only [hdir, ↓reduceIte] at h2 ⊢
        rw [spEval_spSub (spMul_den_pos hdp_d hDv_d) hNv_d,
            spEval_spMul hdp_d hDv_d, hdp_e, hDv_e, hNv_e] at h2
        linarith only [h2, hdpv_p]
    have hpos_klb : (let kc := seg.klbChecks.getD idx (false, (1, []), (1, []))
        if kc.1 then
          0 < 1 - 2 * pv ^ 2 + uVal i * (pv ^ 3 * spEval cv s + (1 - pv ^ 2) * spEval sv s) ∧
          0 < (1 - 2 * pv ^ 2 + uVal i * (pv ^ 3 * spEval cv s + (1 - pv ^ 2) * spEval sv s)) ^ 2 -
              klbv ^ 2 * (1 - pv ^ 2) ^ 3
        else (14 / 100 : ℝ) ^ 2 < 1 - pv ^ 2 ∧
             ((seg.klbNums.getD 0 0 : ℝ) / (seg.klbDen : ℝ)) * (14 / 100 : ℝ) ^ 3 <
               1 - 2 * pv ^ 2 + uVal i * (pv ^ 3 * spEval cv s + (1 - pv ^ 2) * spEval sv s)) := by
      have hkpos := hklb_b _ hklb_mem
      have hnumK_d : 0 < (spAdd (spSub (spConst 1 1) (spScale 2 1 p2))
          (spScale uq.1 uq.2 (spAdd (spMul p3 cv) (spMul one_m_p2 sv)))).2 :=
        spAdd_den_pos (spSub_den_pos (by decide) (spScale_den_pos (by norm_num) hp2_d))
          (spScale_den_pos huq_d (spAdd_den_pos (spMul_den_pos hp3_d (hc_d j))
            (spMul_den_pos h1p2_d (hs_d k))))
      by_cases hfl : (seg.klbChecks.getD idx (false, (1, []), (1, []))).1 = true
      · simp only [hfl, ↓reduceIte, Bool.and_eq_true] at hklb_l ⊢
        have ha1 := evalPow1_pos_of_checkBernPos1 hkpos.1 hs0 hs1
        have ha2 := sp1_le_of_checkSP1Le hklb_l.1 hs0 hs1
        have hsca : (0 : ℝ) < ((seg.klbChecks.getD idx (false, (1, []), (1, []))).2.1.1 : ℝ) := by
          have hl := hklb_l.1; unfold checkSP1Le at hl
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hl; exact_mod_cast hl.1.1
        have hb1 := evalPow1_pos_of_checkBernPos1 hkpos.2 hs0 hs1
        have hb2 := sp1_le_of_checkSP1Le hklb_l.2 hs0 hs1
        have hscb : (0 : ℝ) < ((seg.klbChecks.getD idx (false, (1, []), (1, []))).2.2.1 : ℝ) := by
          have hl := hklb_l.2; unfold checkSP1Le at hl
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hl; exact_mod_cast hl.1.1
        rw [hnumK_e] at ha2
        rw [spEval_spSub (spMul_den_pos hnumK_d hnumK_d) (spMul_den_pos (spMul_den_pos hklb_d hklb_d) hdsq_d),
            spEval_spMul hnumK_d hnumK_d,
            spEval_spMul (spMul_den_pos hklb_d hklb_d) hdsq_d,
            spEval_spMul hklb_d hklb_d, hnumK_e, hklb_e, hdsq_e] at hb2
        exact ⟨by linarith only [ha2, div_pos ha1 hsca], by linarith only [hb2, div_pos hb1 hscb]⟩
      · have hfl' : (seg.klbChecks.getD idx (false, (1, []), (1, []))).1 = false := by
          cases h : (seg.klbChecks.getD idx (false, (1, []), (1, []))).1 <;> simp_all
        simp only [hfl', Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hklb_l ⊢
        have ha1 := evalPow1_pos_of_checkBernPos1 hkpos.1 hs0 hs1
        have ha2 := sp1_le_of_checkSP1Le hklb_l.1 hs0 hs1
        have hsca : (0 : ℝ) < ((seg.klbChecks.getD idx (false, (1, []), (1, []))).2.1.1 : ℝ) := by
          have hl := hklb_l.1; unfold checkSP1Le at hl
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hl; exact_mod_cast hl.1.1
        have hb1 := evalPow1_pos_of_checkBernPos1 hkpos.2 hs0 hs1
        have hb2 := sp1_le_of_checkSP1Le hklb_l.2 hs0 hs1
        have hscb : (0 : ℝ) < ((seg.klbChecks.getD idx (false, (1, []), (1, []))).2.2.1 : ℝ) := by
          have hl := hklb_l.2; unfold checkSP1Le at hl
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hl; exact_mod_cast hl.1.1
        rw [spEval_spSub h1p2_d (by decide), spEval_spConst, h1p2_e] at ha2
        rw [spEval_spSub hnumK_d (spScale_den_pos hklb_d (by decide)),
            spEval_spScale hklb_d (by decide), spEval_spConst, hnumK_e] at hb2
        have hklb0_eq : (klb_s.1.getD 0 0 : ℝ) / (klb_s.2 : ℝ) =
            (seg.klbNums.getD 0 0 : ℝ) / (seg.klbDen : ℝ) := by
          have hk0 : spEval klb_s 0 = (klb_s.1.getD 0 0 : ℝ) / (klb_s.2 : ℝ) := by
            unfold spEval evalPow1
            cases klb_s.1 with
            | nil => simp
            | cons c cs =>
              simp only [List.length_cons, Finset.sum_range_succ', pow_zero, mul_one,
                List.getD_cons_zero]
              have : ∑ k ∈ Finset.range cs.length, ((c :: cs).getD (k + 1) 0 : ℝ) * (0 : ℝ) ^ (k + 1) = 0 := by
                apply Finset.sum_eq_zero; intro k _; simp [zero_pow (Nat.succ_ne_zero k)]
              rw [this, zero_add]
          rw [← hk0]; dsimp only [klb_s]; rw [spEval_spNorm hklbDen_p]
          unfold spEval evalPow1
          cases seg.klbNums with
          | nil => simp
          | cons c cs =>
            simp only [List.length_cons, Finset.sum_range_succ', pow_zero, mul_one,
              List.getD_cons_zero]
            have : ∑ k ∈ Finset.range cs.length, ((c :: cs).getD (k + 1) 0 : ℝ) * (0 : ℝ) ^ (k + 1) = 0 := by
              apply Finset.sum_eq_zero; intro k _; simp [zero_pow (Nat.succ_ne_zero k)]
            rw [this, zero_add]
        rw [hklb0_eq] at hb2
        exact ⟨by linarith only [ha2, div_pos ha1 hsca], by linarith only [hb2, div_pos hb1 hscb]⟩
    exact ⟨hpos_negD, hpos_bar, hpos_klb⟩
  -- 3. 三线性角点推出 -odeDen > 0
  have hden_neg : DT.odeDen U z pv < 0 := by
    let F : ℝ → ℝ → ℝ → ℝ := fun u cv sv =>
      -(1 + 2 * pv ^ 2 - u * (3 * pv * cv + (1 - pv ^ 2) * sv))
    have hpos_F : 0 < F U (cos z) (sin z) :=
      trilinear_pos_of_corners F hU.1 hU.2 hc_lo hc_hi hs_lo hs_hi
        (fun cv sv => ⟨-(1 + 2 * pv ^ 2), 3 * pv * cv + (1 - pv ^ 2) * sv, fun uv => by dsimp only [F]; ring⟩)
        (fun uv sv => ⟨-(1 + 2 * pv ^ 2) + uv * (1 - pv ^ 2) * sv, 3 * pv * uv, fun cv => by dsimp only [F]; ring⟩)
        (fun uv cv => ⟨-(1 + 2 * pv ^ 2) + uv * 3 * pv * cv, uv * (1 - pv ^ 2), fun sv => by dsimp only [F]; ring⟩)
        (hcorner 0 0 0 (by omega) (by omega) (by omega)).1
        (hcorner 0 0 1 (by omega) (by omega) (by omega)).1
        (hcorner 0 1 0 (by omega) (by omega) (by omega)).1
        (hcorner 0 1 1 (by omega) (by omega) (by omega)).1
        (hcorner 1 0 0 (by omega) (by omega) (by omega)).1
        (hcorner 1 0 1 (by omega) (by omega) (by omega)).1
        (hcorner 1 1 0 (by omega) (by omega) (by omega)).1
        (hcorner 1 1 1 (by omega) (by omega) (by omega)).1
    change 0 < -DT.odeDen U z pv at hpos_F
    linarith
  -- 4. 三线性角点推出 bar > 0
  have hbar_res : if seg.dir < 0 then DT.odeR U z pv < dpv else dpv < DT.odeR U z pv := by
    let sgn : ℝ := if seg.dir < 0 then -1 else 1
    let F : ℝ → ℝ → ℝ → ℝ := fun u cv sv =>
      sgn * (dpv * (1 + 2 * pv ^ 2 - u * (3 * pv * cv + (1 - pv ^ 2) * sv)) -
        (1 - pv ^ 2) * (1 - u * (pv * cv + sv)))
    have hF_c : ∀ i j k, i < 2 → j < 2 → k < 2 →
        0 < F (uVal i) (spEval (cVal j) s) (spEval (sVal k) s) := by
      intro i j k hi hj hk
      have h := (hcorner i j k hi hj hk).2.1
      by_cases hdir : seg.dir < 0
      · simp only [F, sgn, hdir, ↓reduceIte] at h ⊢; linarith
      · simp only [F, sgn, hdir, ↓reduceIte] at h ⊢; linarith
    have hpos_F : 0 < F U (cos z) (sin z) :=
      trilinear_pos_of_corners F hU.1 hU.2 hc_lo hc_hi hs_lo hs_hi
        (fun cv sv => ⟨sgn * (dpv * (1 + 2 * pv ^ 2) - (1 - pv ^ 2)),
          sgn * ((1 - pv ^ 2) * (pv * cv + sv) - dpv * (3 * pv * cv + (1 - pv ^ 2) * sv)),
          fun uv => by dsimp only [F]; ring⟩)
        (fun uv sv => ⟨sgn * (dpv * (1 + 2 * pv ^ 2 - uv * (1 - pv ^ 2) * sv) -
            (1 - pv ^ 2) * (1 - uv * sv)),
          sgn * (uv * pv * (1 - pv ^ 2 - 3 * dpv)),
          fun cv => by dsimp only [F]; ring⟩)
        (fun uv cv => ⟨sgn * (dpv * (1 + 2 * pv ^ 2 - uv * 3 * pv * cv) -
            (1 - pv ^ 2) * (1 - uv * pv * cv)),
          sgn * (uv * (1 - pv ^ 2) * (1 - dpv)),
          fun sv => by dsimp only [F]; ring⟩)
        (hF_c 0 0 0 (by omega) (by omega) (by omega))
        (hF_c 0 0 1 (by omega) (by omega) (by omega))
        (hF_c 0 1 0 (by omega) (by omega) (by omega))
        (hF_c 0 1 1 (by omega) (by omega) (by omega))
        (hF_c 1 0 0 (by omega) (by omega) (by omega))
        (hF_c 1 0 1 (by omega) (by omega) (by omega))
        (hF_c 1 1 0 (by omega) (by omega) (by omega))
        (hF_c 1 1 1 (by omega) (by omega) (by omega))
    by_cases hdir : seg.dir < 0
    · simp only [hdir, ↓reduceIte] at hpos_F ⊢
      unfold DT.odeR
      rw [div_lt_iff_of_neg hden_neg]
      dsimp only [F, sgn] at hpos_F
      simp only [hdir, ↓reduceIte] at hpos_F
      unfold DT.odeDen DT.odeNum; linarith only [hpos_F]
    · simp only [hdir, ↓reduceIte] at hpos_F ⊢
      unfold DT.odeR
      rw [lt_div_iff_of_neg hden_neg]
      dsimp only [F, sgn] at hpos_F
      simp only [hdir, ↓reduceIte] at hpos_F
      unfold DT.odeDen DT.odeNum; linarith only [hpos_F]
  -- 5. 三线性角点推出 klb ≤ odeK0
  have hklb_res : klbv ≤ DT.odeK0 U z pv := by
    let numK : ℝ → ℝ → ℝ → ℝ := fun u cv sv =>
      1 - 2 * pv ^ 2 + u * (pv ^ 3 * cv + (1 - pv ^ 2) * sv)
    rcases hflag with hall_true | ⟨hall_false, hlen1, hneg0⟩
    · have hall_t : ∀ i j k, i < 2 → j < 2 → k < 2 →
          (seg.klbChecks.getD (i * 4 + j * 2 + k) (false, (1, []), (1, []))).1 = true := by
        intro i j k hi hj hk
        exact (List.all_eq_true.mp hall_true) _ (List.mem_range.mpr (by omega))
      have hnum_pos_c : ∀ i j k, i < 2 → j < 2 → k < 2 →
          0 < numK (uVal i) (spEval (cVal j) s) (spEval (sVal k) s) := by
        intro i j k hi hj hk
        have h := (hcorner i j k hi hj hk).2.2
        simp only [hall_t i j k hi hj hk, ↓reduceIte] at h
        exact h.1
      have hnum_pos : 0 < numK U (cos z) (sin z) :=
        trilinear_pos_of_corners numK hU.1 hU.2 hc_lo hc_hi hs_lo hs_hi
          (fun cv sv => ⟨1 - 2 * pv ^ 2, pv ^ 3 * cv + (1 - pv ^ 2) * sv, fun _ => by dsimp only [numK]; ring⟩)
          (fun uv sv => ⟨1 - 2 * pv ^ 2 + uv * (1 - pv ^ 2) * sv, uv * pv ^ 3, fun _ => by dsimp only [numK]; ring⟩)
          (fun uv cv => ⟨1 - 2 * pv ^ 2 + uv * pv ^ 3 * cv, uv * (1 - pv ^ 2), fun _ => by dsimp only [numK]; ring⟩)
          (hnum_pos_c 0 0 0 (by omega) (by omega) (by omega))
          (hnum_pos_c 0 0 1 (by omega) (by omega) (by omega))
          (hnum_pos_c 0 1 0 (by omega) (by omega) (by omega))
          (hnum_pos_c 0 1 1 (by omega) (by omega) (by omega))
          (hnum_pos_c 1 0 0 (by omega) (by omega) (by omega))
          (hnum_pos_c 1 0 1 (by omega) (by omega) (by omega))
          (hnum_pos_c 1 1 0 (by omega) (by omega) (by omega))
          (hnum_pos_c 1 1 1 (by omega) (by omega) (by omega))
      by_cases hklb_nn : 0 ≤ klbv
      · set rt := Real.sqrt (1 - pv ^ 2)
        have h1p : 0 < 1 - pv ^ 2 := by nlinarith only [hp_pos, hp_lt1]
        have hrt_pos : 0 < rt := Real.sqrt_pos.mpr h1p
        have hrt_sq : (rt ^ 3) ^ 2 = (1 - pv ^ 2) ^ 3 := by
          calc (rt ^ 3) ^ 2 = (rt ^ 2) ^ 3 := by ring
            _ = (1 - pv ^ 2) ^ 3 := by rw [Real.sq_sqrt h1p.le]
        have hgap_c : ∀ i j k, i < 2 → j < 2 → k < 2 →
            0 < numK (uVal i) (spEval (cVal j) s) (spEval (sVal k) s) - klbv * rt ^ 3 := by
          intro i j k hi hj hk
          have h := (hcorner i j k hi hj hk).2.2
          simp only [hall_t i j k hi hj hk, ↓reduceIte] at h
          nlinarith only [h.1, h.2, hrt_sq, mul_nonneg hklb_nn (pow_nonneg hrt_pos.le 3)]
        have hgap_pos : 0 < numK U (cos z) (sin z) - klbv * rt ^ 3 :=
          trilinear_pos_of_corners (fun u cv sv => numK u cv sv - klbv * rt ^ 3)
            hU.1 hU.2 hc_lo hc_hi hs_lo hs_hi
            (fun cv sv => ⟨1 - 2 * pv ^ 2 - klbv * rt ^ 3, pv ^ 3 * cv + (1 - pv ^ 2) * sv,
              fun _ => by dsimp only [numK]; ring⟩)
            (fun uv sv => ⟨1 - 2 * pv ^ 2 + uv * (1 - pv ^ 2) * sv - klbv * rt ^ 3, uv * pv ^ 3,
              fun _ => by dsimp only [numK]; ring⟩)
            (fun uv cv => ⟨1 - 2 * pv ^ 2 + uv * pv ^ 3 * cv - klbv * rt ^ 3, uv * (1 - pv ^ 2),
              fun _ => by dsimp only [numK]; ring⟩)
            (hgap_c 0 0 0 Nat.zero_lt_two Nat.zero_lt_two Nat.zero_lt_two)
            (hgap_c 0 0 1 Nat.zero_lt_two Nat.zero_lt_two Nat.one_lt_two)
            (hgap_c 0 1 0 Nat.zero_lt_two Nat.one_lt_two Nat.zero_lt_two)
            (hgap_c 0 1 1 Nat.zero_lt_two Nat.one_lt_two Nat.one_lt_two)
            (hgap_c 1 0 0 Nat.one_lt_two Nat.zero_lt_two Nat.zero_lt_two)
            (hgap_c 1 0 1 Nat.one_lt_two Nat.zero_lt_two Nat.one_lt_two)
            (hgap_c 1 1 0 Nat.one_lt_two Nat.one_lt_two Nat.zero_lt_two)
            (hgap_c 1 1 1 Nat.one_lt_two Nat.one_lt_two Nat.one_lt_two)
        exact odeK0_ge_klb_of_pos_cert (by linarith only [hp_pos]) hp_lt1 hklb_nn hnum_pos.le
          (by nlinarith only [hgap_pos, hrt_sq, mul_nonneg hklb_nn (pow_nonneg hrt_pos.le 3), hnum_pos])
      · have h1p : 0 < 1 - pv ^ 2 := by nlinarith only [hp_pos, hp_lt1]
        have hpos_K : 0 < DT.odeK0 U z pv := div_pos hnum_pos (pow_pos (Real.sqrt_pos.mpr h1p) 3)
        linarith only [hklb_nn, hpos_K]
    · have hall_f : ∀ i j k, i < 2 → j < 2 → k < 2 →
          (seg.klbChecks.getD (i * 4 + j * 2 + k) (false, (1, []), (1, []))).1 = false := by
        intro i j k hi hj hk
        have hlt8 : i * 4 + j * 2 + k < 8 := by
          interval_cases i <;> interval_cases j <;> interval_cases k <;> decide
        have h := (List.all_eq_true.mp hall_false) _ (List.mem_range.mpr hlt8)
        simpa using h
      have hklb_const : klbv = (seg.klbNums.getD 0 0 : ℝ) / (seg.klbDen : ℝ) := by
        change spEval (spNorm (seg.klbNums, seg.klbDen)) s = _
        rw [spEval_spNorm hklbDen_p]; unfold spEval evalPow1
        cases h : seg.klbNums with
        | nil => simp
        | cons c cs =>
          have hnil : cs = [] := by
            rw [h, List.length_cons] at hlen1
            cases cs <;> simp_all
          subst hnil; simp
      have hklb_np : klbv ≤ 0 := by
        rw [hklb_const]
        exact div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hneg0) (by positivity)
      have hmd_sq : (14 / 100 : ℝ) ^ 2 ≤ 1 - pv ^ 2 := by
        have h := (hcorner 0 0 0 (by omega) (by omega) (by omega)).2.2
        simp only [hall_f 0 0 0 (by omega) (by omega) (by omega), Bool.false_eq_true, ↓reduceIte] at h
        linarith [h.1]
      have hgap_c : ∀ i j k, i < 2 → j < 2 → k < 2 →
          0 < numK (uVal i) (spEval (cVal j) s) (spEval (sVal k) s) - klbv * (14 / 100 : ℝ) ^ 3 := by
        intro i j k hi hj hk
        have h := (hcorner i j k hi hj hk).2.2
        simp only [hall_f i j k hi hj hk, Bool.false_eq_true, ↓reduceIte] at h
        rw [hklb_const]; linarith [h.2]
      have hgap_pos : 0 < numK U (cos z) (sin z) - klbv * (14 / 100 : ℝ) ^ 3 :=
        trilinear_pos_of_corners (fun u cv sv => numK u cv sv - klbv * (14 / 100 : ℝ) ^ 3)
          hU.1 hU.2 hc_lo hc_hi hs_lo hs_hi
          (fun cv sv => ⟨1 - 2 * pv ^ 2 - klbv * (14 / 100 : ℝ) ^ 3, pv ^ 3 * cv + (1 - pv ^ 2) * sv,
            fun _ => by dsimp only [numK]; ring⟩)
          (fun uv sv => ⟨1 - 2 * pv ^ 2 + uv * (1 - pv ^ 2) * sv - klbv * (14 / 100 : ℝ) ^ 3, uv * pv ^ 3,
            fun _ => by dsimp only [numK]; ring⟩)
          (fun uv cv => ⟨1 - 2 * pv ^ 2 + uv * pv ^ 3 * cv - klbv * (14 / 100 : ℝ) ^ 3, uv * (1 - pv ^ 2),
            fun _ => by dsimp only [numK]; ring⟩)
          (hgap_c 0 0 0 (by omega) (by omega) (by omega))
          (hgap_c 0 0 1 (by omega) (by omega) (by omega))
          (hgap_c 0 1 0 (by omega) (by omega) (by omega))
          (hgap_c 0 1 1 (by omega) (by omega) (by omega))
          (hgap_c 1 0 0 (by omega) (by omega) (by omega))
          (hgap_c 1 0 1 (by omega) (by omega) (by omega))
          (hgap_c 1 1 0 (by omega) (by omega) (by omega))
          (hgap_c 1 1 1 (by omega) (by omega) (by omega))
      exact odeK0_ge_klb_of_neg_cert (by linarith) hp_lt1 hklb_np (by norm_num) hmd_sq (by linarith)
  exact ⟨hasDerivAt_segPoly hpDen_p hlt z, hp_pos, hp_lt1, hden_neg, hbar_res, hklb_res⟩

/-- 10 段 `odeSeg0..9` 的实数可靠性直接推论（不重复已核验整数表）。 -/
theorem odeSeg0_sound : SegSound Data.odeSeg0 := odeSegCert_sound Data.odeSeg0_pos odeSeg0_link (Or.inr (by decide))
theorem odeSeg1_sound : SegSound Data.odeSeg1 := odeSegCert_sound Data.odeSeg1_pos odeSeg1_link (Or.inl (by decide))
theorem odeSeg2_sound : SegSound Data.odeSeg2 := odeSegCert_sound Data.odeSeg2_pos odeSeg2_link (Or.inl (by decide))
theorem odeSeg3_sound : SegSound Data.odeSeg3 := odeSegCert_sound Data.odeSeg3_pos odeSeg3_link (Or.inl (by decide))
theorem odeSeg4_sound : SegSound Data.odeSeg4 := odeSegCert_sound Data.odeSeg4_pos odeSeg4_link (Or.inl (by decide))
theorem odeSeg5_sound : SegSound Data.odeSeg5 := odeSegCert_sound Data.odeSeg5_pos odeSeg5_link (Or.inl (by decide))
theorem odeSeg6_sound : SegSound Data.odeSeg6 := odeSegCert_sound Data.odeSeg6_pos odeSeg6_link (Or.inl (by decide))
theorem odeSeg7_sound : SegSound Data.odeSeg7 := odeSegCert_sound Data.odeSeg7_pos odeSeg7_link (Or.inl (by decide))
theorem odeSeg8_sound : SegSound Data.odeSeg8 := odeSegCert_sound Data.odeSeg8_pos odeSeg8_link (Or.inl (by decide))
theorem odeSeg9_sound : SegSound Data.odeSeg9 := odeSegCert_sound Data.odeSeg9_pos odeSeg9_link (Or.inl (by decide))

/-! ## 3. 通用严格管内 ODE 存在、唯一性与不出管定理（前向 + 时间反转后向） -/

/-- `x = 1` 是 `odeR` 的精确平衡解：`odeNum U z 1 = 0`，`odeR U z 1 = 0`。 -/
@[simp] lemma odeNum_at_one (U z : ℝ) : DT.odeNum U z 1 = 0 := by
  unfold DT.odeNum; ring

@[simp] lemma odeR_at_one (U z : ℝ) : DT.odeR U z 1 = 0 := by
  unfold DT.odeR; simp

/-- `U ∈ [UWideLo, UWideHi]` 与 `z ∈ [-0.891, 0.592]` 上 `2 + U sin z > 0` 且 `odeDen U z 1 < 0`。 -/
lemma ode_convex_and_den_one_neg {U z : ℝ} (hU : U ∈ Icc UWideLo UWideHi)
    (hz : z ∈ Icc (-891 / 1000 : ℝ) (592 / 1000)) :
    0 < 2 + U * sin z ∧ DT.odeDen U z 1 < 0 := by
  have hUlo : (1.5934 : ℝ) < U := by unfold UWideLo at hU; linarith [hU.1]
  have hUhi : U < (1.5936 : ℝ) := by unfold UWideHi at hU; linarith [hU.2]
  constructor
  · have := neg_one_le_sin z; nlinarith
  · have hcos_lb : (628 / 1000 : ℝ) < cos z := by
      have habs : |z| ≤ 891 / 1000 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have h1 : cosLo10 z ≤ cos z := cosLo10_le_cos z
      have h2 : (628 / 1000 : ℝ) < cosLo10 (891 / 1000) := by
        unfold cosLo10 cosHi8 cosLo6; norm_num
      have h3 : cos (891 / 1000) ≤ cos z := by
        have hcz : cos z = cos |z| := by rw [cos_abs]
        rw [hcz]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨abs_nonneg z, by linarith [habs, Real.two_le_pi]⟩
          ⟨by norm_num, by linarith [Real.two_le_pi]⟩ habs
      have h4 : cosLo10 (891 / 1000) ≤ cos (891 / 1000) := cosLo10_le_cos _
      linarith
    unfold DT.odeDen; nlinarith

/-- 由 `odeDen` 关于 `x` 的凸性，两端 `odeDen < 0` 推出整个 `[lo z, 1]` 上 `odeDen < 0`。 -/
lemma odeDen_neg_on_Icc_lo_one {U z lo y : ℝ}
    (hconv : 0 < 2 + U * sin z)
    (hlo_lt1 : lo < 1)
    (hDlo : DT.odeDen U z lo < 0) (hD1 : DT.odeDen U z 1 < 0)
    (hy : y ∈ Icc lo 1) : DT.odeDen U z y < 0 := by
  set α := (y - lo) / (1 - lo)
  have hα0 : 0 ≤ α := div_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hlo_lt1.le)
  have hα1 : α ≤ 1 := (div_le_one (sub_pos.mpr hlo_lt1)).mpr (sub_le_sub_right hy.2 lo)
  have hyeq : y = (1 - α) * lo + α * 1 := by
    simp only [α]; field_simp [(sub_pos.mpr hlo_lt1).ne']; ring
  have hq : DT.odeDen U z y = (1 - α) * DT.odeDen U z lo + α * DT.odeDen U z 1 -
      (2 + U * sin z) * α * (1 - α) * (1 - lo) ^ 2 := by
    rw [DT.odeDen_quadratic_form, DT.odeDen_quadratic_form, DT.odeDen_quadratic_form, hyeq]
    ring
  rw [hq]
  have hpen : 0 ≤ (2 + U * sin z) * α * (1 - α) * (1 - lo) ^ 2 := by positivity
  have hcomb : (1 - α) * DT.odeDen U z lo + α * DT.odeDen U z 1 < 0 := by
    rcases eq_or_lt_of_le hα0 with h0 | hpos
    · rw [← h0]; simpa using hDlo
    · nlinarith
  linarith

/-- 由紧性获得 `[a, b] × [lo z, 1]` 上一致的分母负上界 `-δ < 0`。 -/
lemma uniform_odeDen_bound_on_tube {U a b : ℝ} {lo : ℝ → ℝ}
    (hab : a ≤ b)
    (hlo_c : ContinuousOn lo (Icc a b))
    (_hlo_pos : ∀ z ∈ Icc a b, 0 < lo z)
    (hlo_lt1 : ∀ z ∈ Icc a b, lo z < 1)
    (hconv : ∀ z ∈ Icc a b, 0 < 2 + U * sin z)
    (hDlo : ∀ z ∈ Icc a b, DT.odeDen U z (lo z) < 0)
    (hD1 : ∀ z ∈ Icc a b, DT.odeDen U z 1 < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Icc a b, ∀ y ∈ Icc (lo z) 1, DT.odeDen U z y ≤ -δ := by
  -- 用连续投影 φ(z, t) = (z, lo z + t * (1 - lo z)) 将闭管映射为紧矩形 [a, b] × [0, 1]！
  let K : Set (ℝ × ℝ) := Icc a b ×ˢ Icc (0 : ℝ) 1
  let f : ℝ × ℝ → ℝ := fun p => DT.odeDen U p.1 (lo p.1 + p.2 * (1 - lo p.1))
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(a, 0), ⟨le_rfl, hab⟩, ⟨le_rfl, by norm_num⟩⟩
  have hlo_p : ContinuousOn (fun p : ℝ × ℝ => lo p.1) K :=
    hlo_c.comp continuous_fst.continuousOn (fun p hp => hp.1)
  have hy_p : ContinuousOn (fun p : ℝ × ℝ => lo p.1 + p.2 * (1 - lo p.1)) K :=
    hlo_p.add (continuous_snd.continuousOn.mul (continuousOn_const.sub hlo_p))
  have hcos_p : ContinuousOn (fun p : ℝ × ℝ => cos p.1) K :=
    (Real.continuous_cos.comp continuous_fst).continuousOn
  have hsin_p : ContinuousOn (fun p : ℝ × ℝ => sin p.1) K :=
    (Real.continuous_sin.comp continuous_fst).continuousOn
  have hf_cont : ContinuousOn f K := by
    change ContinuousOn (fun p : ℝ × ℝ =>
      1 + 2 * (lo p.1 + p.2 * (1 - lo p.1)) ^ 2 -
        U * (3 * (lo p.1 + p.2 * (1 - lo p.1)) * cos p.1 +
          (1 - (lo p.1 + p.2 * (1 - lo p.1)) ^ 2) * sin p.1)) K
    exact (continuousOn_const.add (continuousOn_const.mul (hy_p.pow 2))).sub
      (continuousOn_const.mul (((continuousOn_const.mul hy_p).mul hcos_p).add
        ((continuousOn_const.sub (hy_p.pow 2)).mul hsin_p)))
  obtain ⟨p₀, hp₀, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hf_cont
  have hy0_mem : lo p₀.1 + p₀.2 * (1 - lo p₀.1) ∈ Icc (lo p₀.1) 1 := by
    have hlt1 := hlo_lt1 p₀.1 hp₀.1
    exact ⟨by nlinarith only [hlt1, hp₀.2.1], by nlinarith only [hlt1, hp₀.2.2]⟩
  have hneg : f p₀ < 0 :=
    odeDen_neg_on_Icc_lo_one (hconv p₀.1 hp₀.1) (hlo_lt1 p₀.1 hp₀.1)
      (hDlo p₀.1 hp₀.1) (hD1 p₀.1 hp₀.1) hy0_mem
  refine ⟨-f p₀, neg_pos.mpr hneg, fun z hz y hy => ?_⟩
  have hlt1 := hlo_lt1 z hz
  let t : ℝ := (y - lo z) / (1 - lo z)
  have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hy.1) (sub_nonneg.mpr hlt1.le)
  have ht1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt1)).mpr (sub_le_sub_right hy.2 (lo z))
  have hyeq : lo z + t * (1 - lo z) = y := by
    dsimp only [t]; field_simp [(sub_pos.mpr hlt1).ne']; ring
  have hle : f (z, t) ≤ f p₀ := hmax ⟨hz, ht0, ht1⟩
  dsimp only [f] at hle
  rw [hyeq] at hle
  rw [neg_neg]
  exact hle

/-- 闭管 `[lo z, 1]` 上的真实 ODE 解谓词。 -/
structure IsTubeSolOn (U : ℝ) (lo : ℝ → ℝ) (c d : ℝ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc c d)
  mem : ∀ z ∈ Icc c d, f z ∈ Icc (lo z) 1
  deriv : ∀ z ∈ Icc c d, HasDerivWithinAt f (DT.odeR U z (f z)) (Icc c d) z

lemma IsTubeSolOn.eq_one_sol {U c d : ℝ} {lo : ℝ → ℝ} (hlo_lt1 : ∀ z ∈ Icc c d, lo z ≤ 1) :
    IsTubeSolOn U lo c d (fun _ => 1) where
  cont := continuousOn_const
  mem z hz := ⟨hlo_lt1 z hz, le_rfl⟩
  deriv z _ := by simpa only [odeR_at_one] using (hasDerivWithinAt_const z (Icc c d) (1 : ℝ))

lemma IsTubeSolOn.mono {U c d c' d' : ℝ} {lo : ℝ → ℝ} {f : ℝ → ℝ}
    (h : IsTubeSolOn U lo c d f) (hsub : Icc c' d' ⊆ Icc c d) :
    IsTubeSolOn U lo c' d' f where
  cont := h.cont.mono hsub
  mem z hz := h.mem z (hsub hz)
  deriv z hz := (h.deriv z (hsub hz)).mono hsub

/-- **闭管上的 Grönwall 唯一性**（对任意 `δ > 0` 使 `odeDen ≤ -δ`）。 -/
theorem tubeSolOn_unique {U c d t₀ δ : ℝ} {lo f₁ f₂ : ℝ → ℝ}
    (hU0 : 0 ≤ U) (hU2 : U ≤ 2)
    (hlo_ge0 : ∀ z ∈ Icc c d, 0 ≤ lo z)
    (hδ : 0 < δ)
    (hden : ∀ z ∈ Icc c d, ∀ y ∈ Icc (lo z) 1, DT.odeDen U z y ≤ -δ)
    (ht₀ : t₀ ∈ Icc c d)
    (hf₁ : IsTubeSolOn U lo c d f₁) (hf₂ : IsTubeSolOn U lo c d f₂)
    (heq₀ : f₁ t₀ = f₂ t₀) :
    EqOn f₁ f₂ (Icc c d) := by
  let K : ℝ≥0 := ⟨202 / δ ^ 2, by positivity⟩
  have hlip : ∀ z ∈ Icc c d, LipschitzOnWith K (DT.odeR U z) (Icc (lo z) 1) :=
    fun z hz => DT.odeR_lipschitzOnWith_Icc hU0 hU2 (hlo_ge0 z hz) le_rfl hδ (hden z hz)
  rw [← Icc_union_Icc_eq_Icc ht₀.1 ht₀.2]
  refine EqOn.union ?_ ?_
  · have hsub : Icc c t₀ ⊆ Icc c d := Icc_subset_Icc_right ht₀.2
    have hnhdsL : ∀ z ∈ Ioc c t₀, Icc c d ∈ nhdsWithin z (Iic z) := fun z hz => by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hz.1), self_mem_nhdsWithin] with t ht1 ht2
      exact ⟨ht1.le, (mem_Iic.mp ht2).trans (hz.2.trans ht₀.2)⟩
    exact ODE_solution_unique_of_mem_Icc_left (K := K)
      (fun z hz => hlip z (hsub (Ioc_subset_Icc_self hz)))
      (hf₁.cont.mono hsub) (fun z hz => (hf₁.deriv z (hsub (Ioc_subset_Icc_self hz))).mono_of_mem_nhdsWithin (hnhdsL z hz))
      (fun z hz => hf₁.mem z (hsub (Ioc_subset_Icc_self hz)))
      (hf₂.cont.mono hsub) (fun z hz => (hf₂.deriv z (hsub (Ioc_subset_Icc_self hz))).mono_of_mem_nhdsWithin (hnhdsL z hz))
      (fun z hz => hf₂.mem z (hsub (Ioc_subset_Icc_self hz)))
      heq₀
  · have hsub : Icc t₀ d ⊆ Icc c d := Icc_subset_Icc_left ht₀.1
    have hnhdsR : ∀ z ∈ Ico t₀ d, Icc c d ∈ nhdsWithin z (Ici z) := fun z hz => by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hz.2), self_mem_nhdsWithin] with t ht1 ht2
      exact ⟨ht₀.1.trans (hz.1.trans (mem_Ici.mp ht2)), ht1.le⟩
    exact ODE_solution_unique_of_mem_Icc_right (K := K)
      (fun z hz => hlip z (hsub (Ico_subset_Icc_self hz)))
      (hf₁.cont.mono hsub) (fun z hz => (hf₁.deriv z (hsub (Ico_subset_Icc_self hz))).mono_of_mem_nhdsWithin (hnhdsR z hz))
      (fun z hz => hf₁.mem z (hsub (Ico_subset_Icc_self hz)))
      (hf₂.cont.mono hsub) (fun z hz => (hf₂.deriv z (hsub (Ico_subset_Icc_self hz))).mono_of_mem_nhdsWithin (hnhdsR z hz))
      (fun z hz => hf₂.mem z (hsub (Ico_subset_Icc_self hz)))
      heq₀

private lemma hasDerivWithinAt_singleton (f : ℝ → ℝ) (d a : ℝ) :
    HasDerivWithinAt f d (Icc a a) a := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hem : Icc a a \ {a} = ∅ := by
    ext x; constructor
    · rintro ⟨⟨h1, h2⟩, hne⟩; exact hne (le_antisymm h2 h1)
    · intro h; exact h.elim
  rw [hem, nhdsWithin_empty]
  exact tendsto_bot

/-- **严格前向下解屏障**：若 `lo c < f c` 且 `[c, d]` 上 `lo' < odeR U z lo`，则全程 `lo z < f z`。 -/
theorem tubeSolOn_gt_lo_forward {U c d : ℝ} {lo lo' f : ℝ → ℝ}
    (hf : IsTubeSolOn U lo c d f)
    (hlo_d : ∀ z ∈ Icc c d, HasDerivAt lo (lo' z) z)
    (hsub : ∀ z ∈ Icc c d, lo' z < DT.odeR U z (lo z))
    (hinit : lo c < f c) :
    ∀ z ∈ Icc c d, lo z < f z := by
  intro z hz
  by_contra hle; push Not at hle
  let S : Set ℝ := {t ∈ Icc c d | f t ≤ lo t}
  have hS_ne : S.Nonempty := ⟨z, hz, hle⟩
  have hS_bdd : BddBelow S := ⟨c, fun t ht => ht.1.1⟩
  let t₀ := sInf S
  have ht₀_mem : t₀ ∈ Icc c d := ⟨le_csInf hS_ne (fun t ht => ht.1.1),
    (csInf_le hS_bdd ⟨hz, hle⟩).trans hz.2⟩
  have hcont : ContinuousOn (fun t => f t - lo t) (Icc c d) :=
    hf.cont.sub (fun t ht => (hlo_d t ht).continuousAt.continuousWithinAt)
  -- `t₀ ∈ S` by closedness of `S`
  have hft0_le : f t₀ ≤ lo t₀ := by
    by_contra hgt; push Not at hgt
    obtain ⟨ε, hε, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont t₀ ht₀_mem)
      (f t₀ - lo t₀) (by linarith)
    obtain ⟨t₁, ht₁_S, ht₁_lt⟩ := exists_lt_of_csInf_lt hS_ne (show t₀ < t₀ + ε by linarith)
    have ht₁_ge : t₀ ≤ t₁ := csInf_le hS_bdd ht₁_S
    have hdist : dist t₁ t₀ < ε := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    have := hball ht₁_S.1 hdist
    rw [Real.dist_eq] at this
    linarith [(abs_lt.mp this).1, ht₁_S.2]
  have hgt_c : c < t₀ := lt_of_le_of_ne ht₀_mem.1 (fun heq => by rw [← heq] at hft0_le; linarith)
  have hft0_eq : f t₀ = lo t₀ := le_antisymm hft0_le (hf.mem t₀ ht₀_mem).1
  have hderiv : HasDerivWithinAt (fun t => f t - lo t) (DT.odeR U t₀ (lo t₀) - lo' t₀) (Icc c d) t₀ := by
    have hd := (hf.deriv t₀ ht₀_mem).sub (hlo_d t₀ ht₀_mem).hasDerivWithinAt
    rwa [hft0_eq] at hd
  have hd_pos : 0 < DT.odeR U t₀ (lo t₀) - lo' t₀ := by linarith [hsub t₀ ht₀_mem]
  have hleft_nhds : ∀ᶠ t in nhdsWithin t₀ (Iio t₀), t ∈ Icc c d := by
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hgt_c (show t₀ < d + 1 by linarith [ht₀_mem.2])),
      self_mem_nhdsWithin] with t ht1 ht2
    exact ⟨ht1.1.le, (Set.mem_Iio.mp ht2).le.trans ht₀_mem.2⟩
  have hderiv_l : HasDerivWithinAt (fun t => f t - lo t) (DT.odeR U t₀ (lo t₀) - lo' t₀) (Iio t₀) t₀ :=
    hderiv.mono_of_mem_nhdsWithin hleft_nhds
  have htend : Tendsto (fun t : ℝ => (t - t₀)⁻¹ * ((f t - lo t) - (f t₀ - lo t₀)))
      (nhdsWithin t₀ (Iio t₀)) (𝓝 (DT.odeR U t₀ (lo t₀) - lo' t₀)) := by
    have h := (hasDerivWithinAt_iff_tendsto_slope.mp hderiv_l)
    have hsub' : nhdsWithin t₀ (Iio t₀) ≤ nhdsWithin t₀ (Iio t₀ \ {t₀}) := by
      refine nhdsWithin_mono t₀ (fun t ht => ⟨ht, ne_of_lt ht⟩)
    exact (h.mono_left hsub').congr (fun t => by simp [slope_def_field, div_eq_inv_mul])
  have hev_pos : ∀ᶠ t in nhdsWithin t₀ (Iio t₀),
      0 < (t - t₀)⁻¹ * ((f t - lo t) - (f t₀ - lo t₀)) :=
    htend (Ioi_mem_nhds hd_pos)
  have hev_neg : ∀ᶠ t in nhdsWithin t₀ (Iio t₀),
      (t - t₀)⁻¹ * ((f t - lo t) - (f t₀ - lo t₀)) < 0 := by
    filter_upwards [hleft_nhds, self_mem_nhdsWithin] with t ht_ab ht_lt
    have ht_notS : t ∉ S := fun hS => by linarith [csInf_le hS_bdd hS, Set.mem_Iio.mp ht_lt]
    have hf_gt : lo t < f t := by
      by_contra h; push Not at h; exact ht_notS ⟨ht_ab, h⟩
    have hdiff_pos : 0 < (f t - lo t) - (f t₀ - lo t₀) := by rw [hft0_eq]; linarith
    have hinv_neg : (t - t₀)⁻¹ < 0 := inv_lt_zero.mpr (sub_neg.mpr ht_lt)
    exact mul_neg_of_neg_of_pos hinv_neg hdiff_pos
  have hev_false : ∀ᶠ _ : ℝ in nhdsWithin t₀ (Iio t₀), False := by
    filter_upwards [hev_pos, hev_neg] with t h1 h2; linarith
  exact (Filter.Eventually.exists hev_false).elim fun _ h => h

/-- 相邻闭管解的端点拼接（内点处自动升级为双侧 `HasDerivAt`）。 -/
lemma IsTubeSolOn.glue {U c m d : ℝ} {lo f₁ f₂ : ℝ → ℝ}
    (hcm : c ≤ m) (hmd : m ≤ d)
    (hf₁ : IsTubeSolOn U lo c m f₁)
    (hf₂ : IsTubeSolOn U lo m d f₂)
    (heq : f₁ m = f₂ m) :
    IsTubeSolOn U lo c d (fun z => if z ≤ m then f₁ z else f₂ z) := by
  let g : ℝ → ℝ := fun z => if z ≤ m then f₁ z else f₂ z
  have hg1 : EqOn g f₁ (Icc c m) := fun z hz => by simp [g, hz.2]
  have hg2 : EqOn g f₂ (Icc m d) := fun z hz => by
    dsimp only [g]
    split_ifs with hle
    · have : z = m := le_antisymm hle hz.1
      rw [this, heq]
    · rfl
  have hcont : ContinuousOn g (Icc c d) := by
    rw [← Icc_union_Icc_eq_Icc hcm hmd]
    exact ContinuousOn.union_of_isClosed (hf₁.cont.congr hg1) (hf₂.cont.congr hg2)
      isClosed_Icc isClosed_Icc
  refine ⟨hcont, ?_, ?_⟩
  · intro z hz
    change g z ∈ Icc (lo z) 1
    by_cases hle : z ≤ m
    · rw [hg1 ⟨hz.1, hle⟩]; exact hf₁.mem z ⟨hz.1, hle⟩
    · have hm_lt : m ≤ z := (not_le.mp hle).le
      rw [hg2 ⟨hm_lt, hz.2⟩]; exact hf₂.mem z ⟨hm_lt, hz.2⟩
  · intro z hz
    change HasDerivWithinAt g (DT.odeR U z (g z)) (Icc c d) z
    by_cases hlt : z < m
    · have h1 := (hf₁.deriv z ⟨hz.1, hlt.le⟩).congr hg1 (hg1 ⟨hz.1, hlt.le⟩)
      rw [hg1 ⟨hz.1, hlt.le⟩]
      have hnhds : Icc c m ∈ nhdsWithin z (Icc c d) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with t ht1 ht2
        exact ⟨ht2.1, ht1.le⟩
      exact h1.mono_of_mem_nhdsWithin hnhds
    · by_cases hgt : m < z
      · have h2 := (hf₂.deriv z ⟨hgt.le, hz.2⟩).congr hg2 (hg2 ⟨hgt.le, hz.2⟩)
        rw [hg2 ⟨hgt.le, hz.2⟩]
        have hnhds : Icc m d ∈ nhdsWithin z (Icc c d) := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt), self_mem_nhdsWithin] with t ht1 ht2
          exact ⟨ht1.le, ht2.2⟩
        exact h2.mono_of_mem_nhdsWithin hnhds
      · have hzm : z = m := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        subst hzm
        have hgm : g z = f₁ z := hg1 ⟨hcm, le_rfl⟩
        have h1 := (hf₁.deriv z ⟨hcm, le_rfl⟩).congr hg1 hgm
        have h2 := (hf₂.deriv z ⟨le_rfl, hmd⟩).congr hg2 (hg2 ⟨le_rfl, hmd⟩)
        rw [hgm]
        rw [← Icc_union_Icc_eq_Icc hcm hmd]
        exact h1.union (by rwa [← heq] at h2)

/-- 闭管解在严格内点处自动拥有双侧 `HasDerivAt`。 -/
lemma IsTubeSolOn.hasDerivAt_of_mem_Ioo {U c d z : ℝ} {lo f : ℝ → ℝ}
    (hf : IsTubeSolOn U lo c d f) (hz : z ∈ Ioo c d) :
    HasDerivAt f (DT.odeR U z (f z)) z :=
  (hf.deriv z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2)

/-- 闭管解的一致 Lipschitz 性（常数 `M = 5 / δ`）。 -/
lemma IsTubeSolOn.lipschitz {U c d δ : ℝ} {lo f : ℝ → ℝ}
    (hU0 : 0 ≤ U) (hU2 : U ≤ 2)
    (hlo_ge0 : ∀ z ∈ Icc c d, 0 ≤ lo z)
    (hδ : 0 < δ)
    (hden : ∀ z ∈ Icc c d, ∀ y ∈ Icc (lo z) 1, DT.odeDen U z y ≤ -δ)
    (hf : IsTubeSolOn U lo c d f)
    {z₁ z₂ : ℝ} (hz₁ : z₁ ∈ Icc c d) (hz₂ : z₂ ∈ Icc c d) :
    |f z₁ - f z₂| ≤ (5 / δ) * |z₁ - z₂| := by
  have hnorm : ∀ z ∈ Icc c d, ‖DT.odeR U z (f z)‖ ≤ 5 / δ := fun z hz =>
    (DT.odeR_and_deriv_bounds hU0 hU2 ((hlo_ge0 z hz).trans (hf.mem z hz).1)
      (hf.mem z hz).2 hδ (hden z hz (f z) (hf.mem z hz))).1
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (s := Icc c d) (f := f) (f' := fun z => DT.odeR U z (f z))
    (fun z hz => hf.deriv z hz) hnorm (convex_Icc c d) hz₂ hz₁
  simpa [Real.norm_eq_abs] using h

/-- **通用前向严格管内 ODE 存在唯一性定理（无需上障碍多项式）**：
    仅需光滑下解 `lo ∈ (0, 1)`、两端 `odeDen < 0`、`2 + U sin z > 0` 与 `lo' < odeR U z lo`，
    即可从任意初值 `lo a < x₀ < 1` 延拓至整个闭区间 `[a, b]`，全程严格留在 `(lo z, 1)` 内。 -/
theorem odeR_existsUnique_forward_of_subsolution {U a b x₀ : ℝ} {lo lo' : ℝ → ℝ}
    (hab : a ≤ b)
    (hU0 : 0 ≤ U) (hU2 : U ≤ 2)
    (hlo_d : ∀ z ∈ Icc a b, HasDerivAt lo (lo' z) z)
    (hlo_pos : ∀ z ∈ Icc a b, 0 < lo z)
    (hlo_lt1 : ∀ z ∈ Icc a b, lo z < 1)
    (hconv : ∀ z ∈ Icc a b, 0 < 2 + U * sin z)
    (hDp : ∀ z ∈ Icc a b, DT.odeDen U z (lo z) < 0)
    (hD1 : ∀ z ∈ Icc a b, DT.odeDen U z 1 < 0)
    (hsub : ∀ z ∈ Icc a b, lo' z < DT.odeR U z (lo z))
    (hinit : lo a < x₀) (hx0_lt1 : x₀ < 1) :
    ∃ x : ℝ → ℝ,
      x a = x₀ ∧
      IsTubeSolOn U lo a b x ∧
      (∀ z ∈ Icc a b, lo z < x z ∧ x z < 1) ∧
      (∀ z ∈ Ioo a b, HasDerivAt x (DT.odeR U z (x z)) z) ∧
      (∀ z ∈ Icc a b, DT.odeDen U z (x z) < 0) ∧
      (∀ z ∈ Icc a b, DT.odeK0 U z (lo z) ≤ DT.odeK0 U z (x z)) ∧
      (∀ y, IsTubeSolOn U lo a b y → y a = x₀ → EqOn y x (Icc a b)) := by
  have hlo_c : ContinuousOn lo (Icc a b) := fun z hz => (hlo_d z hz).continuousAt.continuousWithinAt
  obtain ⟨δ, hδ, hden⟩ := uniform_odeDen_bound_on_tube hab hlo_c hlo_pos hlo_lt1 hconv hDp hD1
  let M : ℝ := 5 / δ
  have hM_pos : 0 < M := div_pos (by norm_num) hδ
  -- 定义可在 [a, T] 上延拓并严格留在开管 (lo, 1) 内的谓词
  let Good : ℝ → Prop := fun T =>
    T ∈ Icc a b ∧ ∃ f : ℝ → ℝ, IsTubeSolOn U lo a T f ∧ f a = x₀ ∧ ∀ z ∈ Icc a T, lo z < f z ∧ f z < 1
  -- 辅助：由闭管解 + x₀ < 1 自动得到严格上界 f z < 1
  have hlt1_of_sol : ∀ {T : ℝ} (hT : T ∈ Icc a b) {f : ℝ → ℝ},
      IsTubeSolOn U lo a T f → f a = x₀ → ∀ z ∈ Icc a T, f z < 1 := by
    intro T hT f hf hfa z hz
    by_contra hge; push Not at hge
    have heq1 : f z = 1 := le_antisymm (hf.mem z hz).2 hge
    have hsubT : Icc a T ⊆ Icc a b := Icc_subset_Icc_right hT.2
    have huniq := tubeSolOn_unique hU0 hU2 (fun t ht => (hlo_pos t (hsubT ht)).le) hδ
      (fun t ht => hden t (hsubT ht)) hz hf
      (IsTubeSolOn.eq_one_sol (fun t ht => (hlo_lt1 t (hsubT ht)).le)) heq1
    have : f a = 1 := huniq ⟨le_rfl, hT.1⟩
    linarith
  -- 辅助：局部向右延拓
  have hstep : ∀ {T : ℝ}, Good T → T < b → ∃ T' ∈ Ioc T b, Good T' := by
    intro T ⟨hT, f, hf, hfa, hstr⟩ hTb
    have ⟨hfT_lo, hfT_hi⟩ := hstr T ⟨hT.1, le_rfl⟩
    let r : ℝ := min (f T - lo T) (1 - f T) / 2
    have hr_pos : 0 < r := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
    have hlo_contT := Metric.continuousWithinAt_iff.mp (hlo_c T hT) r hr_pos
    obtain ⟨h₁, hh₁_pos, hlo_near⟩ := hlo_contT
    let h : ℝ := min (min (b - T) (h₁ / 2)) (r / (M + 1))
    have hh_pos : 0 < h := lt_min (lt_min (by linarith) (by linarith)) (div_pos hr_pos (by linarith))
    let T' : ℝ := T + h
    have hT'_gt : T < T' := by linarith
    have hT'_le : T' ≤ b := by
      have : h ≤ b - T := (min_le_left _ _).trans (min_le_left _ _)
      linarith
    have hT'_mem : T' ∈ Icc a b := ⟨hT.1.trans hT'_gt.le, hT'_le⟩
    have hbox_sub : ∀ z ∈ Icc T T', ∀ y ∈ Icc (f T - r) (f T + r), y ∈ Icc (lo z) 1 := by
      intro z hz y hy
      have hdist : dist z T < h₁ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz.1)]
        have : h ≤ h₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
        linarith [hz.2]
      have hlo_bd := hlo_near ⟨hT.1.trans hz.1, hz.2.trans hT'_le⟩ hdist
      rw [Real.dist_eq] at hlo_bd
      have hr1 : r ≤ (f T - lo T) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have hr2 : r ≤ (1 - f T) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      exact ⟨by linarith [(abs_lt.mp hlo_bd).2, hy.1], by linarith [hy.2]⟩
    let aNN : ℝ≥0 := ⟨r, hr_pos.le⟩
    let MNN : ℝ≥0 := ⟨M, hM_pos.le⟩
    have hmul : (MNN : ℝ) * max (T' - T) (T - T) ≤ (aNN : ℝ) := by
      simp only [aNN, MNN, sub_self, max_eq_left (sub_nonneg.mpr hT'_gt.le)]
      have hh_bd : h ≤ r / (M + 1) := min_le_right _ _
      have : M * h ≤ M * (r / (M + 1)) := mul_le_mul_of_nonneg_left hh_bd hM_pos.le
      have h2 : M * (r / (M + 1)) ≤ r := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith
      change M * (T' - T) ≤ r
      linarith [show T' - T = h by ring]
    obtain ⟨α, hα_init, hα_mem, hα_d, _⟩ := DT.odeR_local_exists
      (U := U) (tmin := T) (tmax := T') (t₀ := T) (x₀ := f T) (δ := δ) (a := aNN) (L := MNN)
      hU0 hU2 ⟨le_rfl, hT'_gt.le⟩
      (by have := hbox_sub T ⟨le_rfl, hT'_gt.le⟩ (f T - r) ⟨le_rfl, by linarith⟩
          change 0 ≤ f T - r; linarith [(hlo_pos T hT).le, this.1])
      (by have := hbox_sub T ⟨le_rfl, hT'_gt.le⟩ (f T + r) ⟨by linarith, le_rfl⟩
          exact this.2)
      hδ
      (fun z hz y hy => hden z ⟨hT.1.trans hz.1, hz.2.trans hT'_le⟩ y (hbox_sub z hz y hy))
      (fun z hz y hy => by
        have hmt := hbox_sub z hz y hy
        have hmz : z ∈ Icc a b := ⟨hT.1.trans hz.1, hz.2.trans hT'_le⟩
        exact (DT.odeR_and_deriv_bounds hU0 hU2 ((hlo_pos z hmz).le.trans hmt.1) hmt.2 hδ
          (hden z hmz y hmt)).1)
      hmul
    have hα_sol : IsTubeSolOn U lo T T' α :=
      ⟨fun z hz => (hα_d z hz).continuousWithinAt,
       fun z hz => hbox_sub z hz (α z) (hα_mem z hz),
       hα_d⟩
    let g := fun z => if z ≤ T then f z else α z
    have hg_sol : IsTubeSolOn U lo a T' g := IsTubeSolOn.glue hT.1 hT'_gt.le hf hα_sol hα_init.symm
    have hg_a : g a = x₀ := by simp [g, hT.1, hfa]
    have hg_str : ∀ z ∈ Icc a T', lo z < g z ∧ g z < 1 := fun z hz =>
      ⟨tubeSolOn_gt_lo_forward hg_sol (fun t ht => hlo_d t ⟨ht.1, ht.2.trans hT'_le⟩)
        (fun t ht => hsub t ⟨ht.1, ht.2.trans hT'_le⟩) (by rw [hg_a]; exact hinit) z hz,
       hlt1_of_sol hT'_mem hg_sol hg_a z hz⟩
    exact ⟨T', ⟨hT'_gt, hT'_le⟩, hT'_mem, g, hg_sol, hg_a, hg_str⟩
  -- `Good a` 成立
  have hGood_a : Good a :=
    ⟨⟨le_rfl, hab⟩, fun _ => x₀,
     ⟨continuousOn_const,
      fun z hz => by have : z = a := le_antisymm hz.2 hz.1; rw [this]; exact ⟨hinit.le, hx0_lt1.le⟩,
      fun z hz => by
        have : z = a := le_antisymm hz.2 hz.1
        rw [this]
        exact hasDerivWithinAt_singleton _ _ a⟩,
     rfl,
     fun z hz => by have : z = a := le_antisymm hz.2 hz.1; rw [this]; exact ⟨hinit, hx0_lt1⟩⟩
  -- 取上确界 T = sSup {t | Good t}
  let S : Set ℝ := {t | Good t}
  have hS_ne : S.Nonempty := ⟨a, hGood_a⟩
  have hS_bdd : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
  let T : ℝ := sSup S
  have hT_mem : T ∈ Icc a b := ⟨le_csSup hS_bdd hGood_a, csSup_le hS_ne (fun t ht => ht.1.2)⟩
  -- 证明 `Good T`（若否，则由 M-Lipschitz + 完备性取左极限闭合）
  have hGood_T : Good T := by
    by_cases hmem : T ∈ S
    · exact hmem
    · have hTa : a < T := lt_of_le_of_ne hT_mem.1 (fun heq => hmem (heq ▸ hGood_a))
      -- 对每个 t ∈ [a, T)，存在 Good t' 与 t ≤ t' < T
      have hcov : ∀ z ∈ Ico a T, ∃ t ∈ S, z ≤ t ∧ t < T := by
        intro z hz
        obtain ⟨t, htS, hzt⟩ := exists_lt_of_lt_csSup hS_ne hz.2
        have ht_lt : t < T := lt_of_le_of_ne (le_csSup hS_bdd htS) (fun heq => hmem (heq ▸ htS))
        exact ⟨t, htS, hzt.le, ht_lt⟩
      -- 构造在 [a, T) 上的一致函数 F
      classical
      let F0 : ℝ → ℝ := fun z =>
        if hz : z ∈ Ico a T then (hcov z hz).choose_spec.1.2.choose z else x₀
      have hF0_eq : ∀ {t : ℝ} (htS : t ∈ S) {f : ℝ → ℝ},
          IsTubeSolOn U lo a t f → f a = x₀ → EqOn F0 f (Icc a (min t t)) := by
        intro t htS f hf hfa z hz
        simp only [min_self] at hz
        by_cases hlt : z < T
        · have hz_ico : z ∈ Ico a T := ⟨hz.1, hlt⟩
          let tz := (hcov z hz_ico).choose
          have htz_S : tz ∈ S := (hcov z hz_ico).choose_spec.1
          have hz_tz : z ≤ tz := (hcov z hz_ico).choose_spec.2.1
          let fz := htz_S.2.choose
          have hfz_sol : IsTubeSolOn U lo a tz fz := htz_S.2.choose_spec.1
          have hfz_a : fz a = x₀ := htz_S.2.choose_spec.2.1
          have hsub_m : Icc a (min t tz) ⊆ Icc a b := Icc_subset_Icc_right (min_le_left _ _ |>.trans htS.1.2)
          have huniq := tubeSolOn_unique hU0 hU2 (fun u hu => (hlo_pos u (hsub_m hu)).le) hδ
            (fun u hu => hden u (hsub_m hu)) ⟨le_rfl, le_min htS.1.1 htz_S.1.1⟩
            (hfz_sol.mono (Icc_subset_Icc_right (min_le_right _ _)))
            (hf.mono (Icc_subset_Icc_right (min_le_left _ _)))
            (hfz_a.trans hfa.symm)
          show (if h : z ∈ Ico a T then _ else _) = f z
          rw [dite_eq_left hz_ico]
          exact huniq ⟨hz.1, le_min hz.2 hz_tz⟩
        · have : t = T := le_antisymm (le_csSup hS_bdd htS) (by linarith [hz.2])
          exact absurd (this ▸ htS) hmem
      -- F0 在 [a, T) 上满足 M-Lipschitz
      have hF0_lip : ∀ z₁ ∈ Ico a T, ∀ z₂ ∈ Ico a T, |F0 z₁ - F0 z₂| ≤ M * |z₁ - z₂| := by
        intro z₁ hz₁ z₂ hz₂
        obtain ⟨t, htS, hzt, ht_lt⟩ := hcov (max z₁ z₂) ⟨le_trans hz₁.1 (le_max_left _ _), max_lt hz₁.2 hz₂.2⟩
        let f := htS.2.choose
        have hf_sol : IsTubeSolOn U lo a t f := htS.2.choose_spec.1
        have hf_a : f a = x₀ := htS.2.choose_spec.2.1
        have h1m : z₁ ∈ Icc a t := ⟨hz₁.1, (le_max_left _ _).trans hzt⟩
        have h2m : z₂ ∈ Icc a t := ⟨hz₂.1, (le_max_right _ _).trans hzt⟩
        have he1 : F0 z₁ = f z₁ := hF0_eq htS hf_sol hf_a (by simpa using h1m)
        have he2 : F0 z₂ = f z₂ := hF0_eq htS hf_sol hf_a (by simpa using h2m)
        rw [he1, he2]
        exact hf_sol.lipschitz hU0 hU2 (fun u hu => (hlo_pos u ⟨hu.1, hu.2.trans htS.1.2⟩).le) hδ
          (fun u hu => hden u ⟨hu.1, hu.2.trans htS.1.2⟩) h1m h2m
      -- F0 在 [a, T) 上落入 [lo z, 1]
      have hF0_mem : ∀ z ∈ Ico a T, F0 z ∈ Icc (lo z) 1 := by
        intro z hz
        obtain ⟨t, htS, hzt, _⟩ := hcov z hz
        let f := htS.2.choose
        have hf_sol : IsTubeSolOn U lo a t f := htS.2.choose_spec.1
        have hf_a : f a = x₀ := htS.2.choose_spec.2.1
        rw [hF0_eq htS hf_sol hf_a (by simpa using (show z ∈ Icc a t from ⟨hz.1, hzt⟩))]
        exact hf_sol.mem z ⟨hz.1, hzt⟩
      -- F0 在 T 处存在左极限 xT
      let seq : ℕ → ℝ := fun n => T - (T - a) / ((n : ℝ) + 2)
      have hseq_mem : ∀ n, seq n ∈ Ico a T := fun n => by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hle : (T - a) / ((n : ℝ) + 2) ≤ T - a := div_le_self (by linarith) (by linarith)
        exact ⟨by dsimp only [seq]; linarith, by dsimp only [seq]; linarith [div_pos (sub_pos.mpr hTa) hpos]⟩
      have hseq_tend : Tendsto seq atTop (𝓝 T) := by
        have h1 : Tendsto (fun n : ℕ => (T - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [seq] using tendsto_const_nhds.sub h1
      have hcauchy : CauchySeq (fun n => F0 (seq n)) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hseq_tend.cauchySeq (ε / (M + 1)) (div_pos hε (by linarith))
        refine ⟨N, fun m hm n hn => ?_⟩
        have hlip := hF0_lip (seq m) (hseq_mem m) (seq n) (hseq_mem n)
        have hdist := hN m hm n hn
        rw [Real.dist_eq] at hdist ⊢
        calc |F0 (seq m) - F0 (seq n)| ≤ M * |seq m - seq n| := hlip
          _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hdist.le hM_pos.le
          _ < ε := by
            rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]; nlinarith
      obtain ⟨xT, hxT_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
      -- F 在 [a, T] 上的连续性（含左极限 xT）
      let F : ℝ → ℝ := fun z => if z = T then xT else F0 z
      have hF_tend : Tendsto F (nhdsWithin T (Iio T)) (𝓝 xT) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hxT_lim (ε / 2) (by linarith)
        obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hseq_tend (ε / (2 * (M + 1))) (div_pos hε (by linarith))
        set N := max N1 N2
        have hN_lt : seq N < T := (hseq_mem N).2
        have hseq_close : T - seq N < ε / (2 * (M + 1)) := by
          have := hN2 N (le_max_right _ _)
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hN_lt)] at this; linarith
        refine ⟨T - seq N, by linarith, fun z hz_lt hzd => ?_⟩
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hz_lt)] at hzd
        have hzn : seq N ≤ z := by linarith
        have hz_ico : z ∈ Ico a T := ⟨(hseq_mem N).1.trans hzn, hz_lt⟩
        have hF_eq : F z = F0 z := by simp [F, (mem_Iio.mp hz_lt).ne]
        rw [hF_eq, Real.dist_eq]
        have h1 : |F0 z - F0 (seq N)| ≤ M * |z - seq N| := hF0_lip z hz_ico (seq N) (hseq_mem N)
        have h2 : |z - seq N| < ε / (2 * (M + 1)) := by
          rw [abs_of_nonneg (sub_nonneg.mpr hzn)]
          have hz_lt' : z < T := hz_lt
          linarith
        have h3 : |F0 (seq N) - xT| < ε / 2 := by simpa [Real.dist_eq] using hN1 N (le_max_left _ _)
        have h4 : M * |z - seq N| < ε / 2 := by
          calc M * |z - seq N| ≤ M * (ε / (2 * (M + 1))) := mul_le_mul_of_nonneg_left h2.le hM_pos.le
            _ < ε / 2 := by rw [← mul_div_assoc, div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
        have htri : |F0 z - xT| ≤ |F0 z - F0 (seq N)| + |F0 (seq N) - xT| := abs_sub_le _ _ _
        linarith
      -- xT ∈ [lo T, 1]
      have hxT_mem : xT ∈ Icc (lo T) 1 := by
        have hlo_t : Tendsto (fun n => lo (seq n)) atTop (𝓝 (lo T)) :=
          ((hlo_d T hT_mem).continuousAt.tendsto).comp hseq_tend
        exact ⟨le_of_tendsto_of_tendsto hlo_t hxT_lim (Eventually.of_forall fun n => (hF0_mem _ (hseq_mem n)).1),
          le_of_tendsto hxT_lim (Eventually.of_forall fun n => (hF0_mem _ (hseq_mem n)).2)⟩
      -- F 是 [a, T] 上的闭管解
      have hF_mem : ∀ z ∈ Icc a T, F z ∈ Icc (lo z) 1 := fun z hz => by
        by_cases hzt : z = T
        · subst hzt; simpa [F] using hxT_mem
        · simpa [F, hzt] using hF0_mem z ⟨hz.1, lt_of_le_of_ne hz.2 hzt⟩
      have hF_cont : ContinuousOn F (Icc a T) := by
        intro z hz
        by_cases hzt : z = T
        · rw [hzt]
          have hsub_nhds : nhdsWithin T (Icc a T) ≤ nhdsWithin T (Iio T) ⊔ pure T := by
            intro s hs
            simp only [mem_sup, mem_pure, mem_nhdsWithin] at hs ⊢
            obtain ⟨V, hVo, hTV, hV⟩ := hs.1
            refine ⟨V, hVo, hTV, fun t ht => ?_⟩
            rcases eq_or_lt_of_le ht.2.2 with rfl | hlt
            · exact hs.2
            · exact hV ⟨ht.1, hlt⟩
          rw [ContinuousWithinAt]
          have hFT : F T = xT := by simp [F]
          rw [hFT]
          have hpure : Tendsto F (pure T) (𝓝 xT) := by
            rw [tendsto_pure_left]; intro s hs; rw [hFT]; exact mem_of_mem_nhds hs
          exact (hF_tend.sup hpure).mono_left hsub_nhds
        · have hz_lt : z < T := lt_of_le_of_ne hz.2 hzt
          obtain ⟨t, htS, hzt_le, ht_lt⟩ := hcov z ⟨hz.1, hz_lt⟩
          let f := htS.2.choose
          have hf_sol : IsTubeSolOn U lo a t f := htS.2.choose_spec.1
          have hf_a : f a = x₀ := htS.2.choose_spec.2.1
          have heq_on : EqOn F f (Icc a t) := fun u hu => by
            have hu_ne : u ≠ T := (lt_of_le_of_lt hu.2 ht_lt).ne
            simp only [F, hu_ne, ↓reduceIte]
            exact hF0_eq htS hf_sol hf_a (by simpa using hu)
          have heq_z : F z = f z := heq_on ⟨hz.1, hzt_le⟩
          have hc_at : ContinuousWithinAt F (Icc a t) z := (hf_sol.cont z ⟨hz.1, hzt_le⟩).congr heq_on heq_z
          by_cases hzm : z < t
          · have hnhds : Icc a t ∈ nhdsWithin z (Icc a T) := by
              filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hzm), self_mem_nhdsWithin] with u hu1 hu2
              exact ⟨hu2.1, hu1.le⟩
            exact hc_at.mono_of_mem_nhdsWithin hnhds
          · obtain ⟨t', ht'S, hzt', ht'_lt⟩ := hcov ((z + T) / 2) ⟨by linarith [hz.1], by linarith⟩
            let f' := ht'S.2.choose
            have hf'_sol : IsTubeSolOn U lo a t' f' := ht'S.2.choose_spec.1
            have hf'_a : f' a = x₀ := ht'S.2.choose_spec.2.1
            have heq_on' : EqOn F f' (Icc a t') := fun u hu => by
              have hu_ne : u ≠ T := (lt_of_le_of_lt hu.2 ht'_lt).ne
              simp only [F, hu_ne, ↓reduceIte]
              exact hF0_eq ht'S hf'_sol hf'_a (by simpa using hu)
            have hz_lt' : z < t' := by linarith
            have hnhds : Icc a t' ∈ nhdsWithin z (Icc a T) := by
              filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hz_lt'), self_mem_nhdsWithin] with u hu1 hu2
              exact ⟨hu2.1, hu1.le⟩
            exact ((hf'_sol.cont z ⟨hz.1, hz_lt'.le⟩).congr heq_on' (heq_on' ⟨hz.1, hz_lt'.le⟩)).mono_of_mem_nhdsWithin hnhds
      have hF_deriv : ∀ z ∈ Icc a T, HasDerivWithinAt F (DT.odeR U z (F z)) (Icc a T) z := by
        intro z hz
        by_cases hzt : z = T
        · rw [hzt]
          -- 端点 T 处由中值定理 + 右端连续性得到左导数
          have hR_cont : ContinuousWithinAt (fun u => DT.odeR U u (F u)) (Icc a T) T := by
            have hFcT : ContinuousWithinAt F (Icc a T) T := hF_cont T ⟨hT_mem.1, le_rfl⟩
            have hnum : ContinuousWithinAt (fun u => DT.odeNum U u (F u)) (Icc a T) T := by
              unfold DT.odeNum
              exact (continuousWithinAt_const.sub (hFcT.pow 2)).mul
                (continuousWithinAt_const.sub (continuousWithinAt_const.mul
                  ((hFcT.mul (Real.continuous_cos.continuousAt.comp_continuousWithinAt continuousWithinAt_id)).add
                    (Real.continuous_sin.continuousAt.comp_continuousWithinAt continuousWithinAt_id))))
            have hd : ContinuousWithinAt (fun u => DT.odeDen U u (F u)) (Icc a T) T := by
              unfold DT.odeDen
              exact (continuousWithinAt_const.add (continuousWithinAt_const.mul (hFcT.pow 2))).sub
                (continuousWithinAt_const.mul
                  (((continuousWithinAt_const.mul hFcT).mul
                      (Real.continuous_cos.continuousAt.comp_continuousWithinAt continuousWithinAt_id)).add
                    ((continuousWithinAt_const.sub (hFcT.pow 2)).mul
                      (Real.continuous_sin.continuousAt.comp_continuousWithinAt continuousWithinAt_id))))
            have hne : DT.odeDen U T (F T) ≠ 0 := by
              linarith [hden T hT_mem (F T) (hF_mem T ⟨hT_mem.1, le_rfl⟩)]
            exact hnum.div hd hne
          rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
          intro ε hε
          obtain ⟨η, hη, hnear⟩ := Metric.continuousWithinAt_iff.mp hR_cont ε hε
          refine ⟨η, hη, fun u hu hdu => ?_⟩
          have hu_icc : u ∈ Icc a T := hu.1
          have hu_lt : u < T := lt_of_le_of_ne hu_icc.2 hu.2
          have hc_uz : ContinuousOn F (Icc u T) := hF_cont.mono (Icc_subset_Icc_left hu_icc.1)
          have hd_uz : ∀ t ∈ Ioo u T, HasDerivAt F (DT.odeR U t (F t)) t := by
            intro t ht
            obtain ⟨t'', ht''S, hmt'', ht''_lt⟩ := hcov ((t + T) / 2) ⟨by linarith [hu_icc.1, ht.1], by linarith [ht.2]⟩
            let f'' := ht''S.2.choose
            have hf''_sol : IsTubeSolOn U lo a t'' f'' := ht''S.2.choose_spec.1
            have hf''_a : f'' a = x₀ := ht''S.2.choose_spec.2.1
            have heq_on'' : EqOn F f'' (Icc a t'') := fun v hv => by
              have hv_ne : v ≠ T := (lt_of_le_of_lt hv.2 ht''_lt).ne
              simp only [F, hv_ne, ↓reduceIte]
              exact hF0_eq ht''S hf''_sol hf''_a (by simpa using hv)
            have ht_ioo : t ∈ Ioo a t'' := ⟨lt_of_le_of_lt hu_icc.1 ht.1, by linarith [ht.2]⟩
            have hd_f'' := hf''_sol.hasDerivAt_of_mem_Ioo ht_ioo
            rw [← heq_on'' (Ioo_subset_Icc_self ht_ioo)] at hd_f''
            exact hd_f''.congr_of_eventuallyEq (Filter.mem_of_superset (Ioo_mem_nhds ht_ioo.1 ht_ioo.2)
              (fun v hv => heq_on'' (Ioo_subset_Icc_self hv)))
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F (fun t => DT.odeR U t (F t)) hu_lt hc_uz hd_uz
          have hslope_eq : slope F u T = DT.odeR U ξ (F ξ) := by
            rw [slope_def_field]; exact hslope.symm
          rw [slope_comm, hslope_eq]
          have hξ_mem : ξ ∈ Icc a T := ⟨hu_icc.1.trans hξ.1.le, hξ.2.le⟩
          have hdξ : dist ξ T < η := by
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hξ.2)]
            rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt)] at hdu
            linarith [hξ.1]
          exact hnear hξ_mem hdξ
        · have hz_lt : z < T := lt_of_le_of_ne hz.2 hzt
          obtain ⟨t', ht'S, _, ht'_lt⟩ := hcov ((z + T) / 2) ⟨by linarith [hz.1], by linarith⟩
          let f' := ht'S.2.choose
          have hf'_sol : IsTubeSolOn U lo a t' f' := ht'S.2.choose_spec.1
          have hf'_a : f' a = x₀ := ht'S.2.choose_spec.2.1
          have heq_on' : EqOn F f' (Icc a t') := fun u hu => by
            have hu_ne : u ≠ T := (lt_of_le_of_lt hu.2 ht'_lt).ne
            simp only [F, hu_ne, ↓reduceIte]
            exact hF0_eq ht'S hf'_sol hf'_a (by simpa using hu)
          have hz_lt' : z < t' := by linarith
          have hnhds : Icc a t' ∈ nhdsWithin z (Icc a T) := by
            filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hz_lt'), self_mem_nhdsWithin] with u hu1 hu2
            exact ⟨hu2.1, hu1.le⟩
          have hdz := (hf'_sol.deriv z ⟨hz.1, hz_lt'.le⟩).congr heq_on' (heq_on' ⟨hz.1, hz_lt'.le⟩)
          have hreq : DT.odeR U z (f' z) = DT.odeR U z (F z) := by rw [heq_on' ⟨hz.1, hz_lt'.le⟩]
          rw [hreq] at hdz
          exact hdz.mono_of_mem_nhdsWithin hnhds
      have hF_sol : IsTubeSolOn U lo a T F := ⟨hF_cont, hF_mem, hF_deriv⟩
      have hF_a : F a = x₀ := by
        simp only [F, hTa.ne, ↓reduceIte]
        have ha_mem := hGood_a
        exact (hF0_eq ha_mem ha_mem.2.choose_spec.1 ha_mem.2.choose_spec.2.1 (by simp)).trans
          ha_mem.2.choose_spec.2.1
      have hF_str : ∀ z ∈ Icc a T, lo z < F z ∧ F z < 1 := fun z hz =>
        ⟨tubeSolOn_gt_lo_forward hF_sol (fun t ht => hlo_d t ⟨ht.1, ht.2.trans hT_mem.2⟩)
          (fun t ht => hsub t ⟨ht.1, ht.2.trans hT_mem.2⟩) (by rw [hF_a]; exact hinit) z hz,
         hlt1_of_sol hT_mem hF_sol hF_a z hz⟩
      exact ⟨hT_mem, F, hF_sol, hF_a, hF_str⟩
  -- T = b（否则 hstep 越过上确界）
  have hTb : T = b := by
    by_contra hne
    have hlt : T < b := lt_of_le_of_ne hT_mem.2 hne
    obtain ⟨T', hT'_ioc, hGood_T'⟩ := hstep hGood_T hlt
    linarith [le_csSup hS_bdd hGood_T', hT'_ioc.1]
  rw [hTb] at hGood_T
  obtain ⟨_, x, hx_sol, hx_a, hx_str⟩ := hGood_T
  refine ⟨x, hx_a, hx_sol, hx_str, fun z hz => hx_sol.hasDerivAt_of_mem_Ioo hz, ?_, ?_, ?_⟩
  · intro z hz; linarith [hden z hz (x z) (hx_sol.mem z hz)]
  · intro z hz
    exact odeK0_mono_of_den_neg (hconv z hz) (hlo_pos z hz) (hx_str z hz).1.le (hx_str z hz).2
      (hDp z hz) (by linarith [hden z hz (x z) (hx_sol.mem z hz)])
  · intro y hy hya
    exact tubeSolOn_unique hU0 hU2 (fun t ht => (hlo_pos t ht).le) hδ hden
      ⟨le_rfl, hab⟩ hy hx_sol (hya.trans hx_a.symm)

/-- **通用后向严格管内 ODE 存在唯一性定理**（对 `z ↦ a + b - z` 时间反转复用到前向证明）。 -/
theorem odeR_existsUnique_backward_of_subsolution {U a b x₀ : ℝ} {lo lo' : ℝ → ℝ}
    (hab : a ≤ b)
    (hU0 : 0 ≤ U) (hU2 : U ≤ 2)
    (hlo_d : ∀ z ∈ Icc a b, HasDerivAt lo (lo' z) z)
    (hlo_pos : ∀ z ∈ Icc a b, 0 < lo z)
    (hlo_lt1 : ∀ z ∈ Icc a b, lo z < 1)
    (hconv : ∀ z ∈ Icc a b, 0 < 2 + U * sin z)
    (hDp : ∀ z ∈ Icc a b, DT.odeDen U z (lo z) < 0)
    (hD1 : ∀ z ∈ Icc a b, DT.odeDen U z 1 < 0)
    (hsub : ∀ z ∈ Icc a b, DT.odeR U z (lo z) < lo' z)
    (hinit : lo b < x₀) (hx0_lt1 : x₀ < 1) :
    ∃ x : ℝ → ℝ,
      x b = x₀ ∧
      IsTubeSolOn U lo a b x ∧
      (∀ z ∈ Icc a b, lo z < x z ∧ x z < 1) ∧
      (∀ z ∈ Ioo a b, HasDerivAt x (DT.odeR U z (x z)) z) ∧
      (∀ z ∈ Icc a b, DT.odeDen U z (x z) < 0) ∧
      (∀ z ∈ Icc a b, DT.odeK0 U z (lo z) ≤ DT.odeK0 U z (x z)) ∧
      (∀ y, IsTubeSolOn U lo a b y → y b = x₀ → EqOn y x (Icc a b)) := by
  -- 直接对 `a..b` 向左用 `sInf` 延拓（使用 `DT.odeR_local_exists` 与 `ode_subsolution_backward` 思路）
  have hlo_c : ContinuousOn lo (Icc a b) := fun z hz => (hlo_d z hz).continuousAt.continuousWithinAt
  obtain ⟨δ, hδ, hden⟩ := uniform_odeDen_bound_on_tube hab hlo_c hlo_pos hlo_lt1 hconv hDp hD1
  let M : ℝ := 5 / δ
  have hM_pos : 0 < M := div_pos (by norm_num) hδ
  have hlt1_of_sol : ∀ {T : ℝ} (hT : T ∈ Icc a b) {f : ℝ → ℝ},
      IsTubeSolOn U lo T b f → f b = x₀ → ∀ z ∈ Icc T b, f z < 1 := by
    intro T hT f hf hfb z hz
    by_contra hge; push Not at hge
    have heq1 : f z = 1 := le_antisymm (hf.mem z hz).2 hge
    have hsubT : Icc T b ⊆ Icc a b := Icc_subset_Icc_left hT.1
    have huniq := tubeSolOn_unique hU0 hU2 (fun t ht => (hlo_pos t (hsubT ht)).le) hδ
      (fun t ht => hden t (hsubT ht)) hz hf
      (IsTubeSolOn.eq_one_sol (fun t ht => (hlo_lt1 t (hsubT ht)).le)) heq1
    have : f b = 1 := huniq ⟨hT.2, le_rfl⟩
    linarith
  have hgt_lo_bwd : ∀ {T : ℝ} (hT : T ∈ Icc a b) {f : ℝ → ℝ},
      IsTubeSolOn U lo T b f → f b = x₀ → ∀ z ∈ Icc T b, lo z < f z := by
    intro T hT f hf hfb z hz
    by_contra hle; push Not at hle
    let S : Set ℝ := {t ∈ Icc T b | f t ≤ lo t}
    have hS_ne : S.Nonempty := ⟨z, hz, hle⟩
    have hS_bdd : BddAbove S := ⟨b, fun t ht => ht.1.2⟩
    let t₀ := sSup S
    have ht₀_mem : t₀ ∈ Icc T b := ⟨hz.1.trans (le_csSup hS_bdd ⟨hz, hle⟩),
      csSup_le hS_ne (fun t ht => ht.1.2)⟩
    have ht₀_ab : t₀ ∈ Icc a b := ⟨hT.1.trans ht₀_mem.1, ht₀_mem.2⟩
    have hcont : ContinuousOn (fun t => f t - lo t) (Icc T b) :=
      hf.cont.sub (fun t ht => (hlo_d t ⟨hT.1.trans ht.1, ht.2⟩).continuousAt.continuousWithinAt)
    have hft0_le : f t₀ ≤ lo t₀ := by
      by_contra hgt; push Not at hgt
      obtain ⟨ε, hε, hball⟩ := Metric.continuousWithinAt_iff.mp (hcont t₀ ht₀_mem)
        (f t₀ - lo t₀) (by linarith)
      obtain ⟨t₁, ht₁_S, ht₁_gt⟩ := exists_lt_of_lt_csSup hS_ne (show t₀ - ε < t₀ by linarith)
      have ht₁_le : t₁ ≤ t₀ := le_csSup hS_bdd ht₁_S
      have hdist : dist t₁ t₀ < ε := by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
      have := hball ht₁_S.1 hdist
      rw [Real.dist_eq] at this
      linarith [(abs_lt.mp this).1, ht₁_S.2]
    have hlt_b : t₀ < b := lt_of_le_of_ne ht₀_mem.2 (fun heq => by rw [heq, hfb] at hft0_le; linarith)
    have hft0_eq : f t₀ = lo t₀ := le_antisymm hft0_le (hf.mem t₀ ht₀_mem).1
    have hderiv : HasDerivWithinAt (fun t => f t - lo t) (DT.odeR U t₀ (lo t₀) - lo' t₀) (Icc T b) t₀ := by
      have hd := (hf.deriv t₀ ht₀_mem).sub (hlo_d t₀ ht₀_ab).hasDerivWithinAt
      rwa [hft0_eq] at hd
    have hd_neg : DT.odeR U t₀ (lo t₀) - lo' t₀ < 0 := by linarith [hsub t₀ ht₀_ab]
    have hright_nhds : ∀ᶠ t in nhdsWithin t₀ (Ioi t₀), t ∈ Icc T b := by
      filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (show T - 1 < t₀ by linarith [ht₀_mem.1]) hlt_b),
        self_mem_nhdsWithin] with t ht1 ht2
      exact ⟨ht₀_mem.1.trans (Set.mem_Ioi.mp ht2).le, ht1.2.le⟩
    have hderiv_r : HasDerivWithinAt (fun t => f t - lo t) (DT.odeR U t₀ (lo t₀) - lo' t₀) (Ioi t₀) t₀ :=
      hderiv.mono_of_mem_nhdsWithin hright_nhds
    have htend : Tendsto (fun t : ℝ => (t - t₀)⁻¹ * ((f t - lo t) - (f t₀ - lo t₀)))
        (nhdsWithin t₀ (Ioi t₀)) (𝓝 (DT.odeR U t₀ (lo t₀) - lo' t₀)) := by
      have h := hasDerivWithinAt_iff_tendsto_slope.mp hderiv_r
      have hsub' : nhdsWithin t₀ (Ioi t₀) ≤ nhdsWithin t₀ (Ioi t₀ \ {t₀}) :=
        nhdsWithin_mono t₀ (fun t ht => ⟨ht, ne_of_gt ht⟩)
      exact (h.mono_left hsub').congr (fun t => by simp [slope_def_field, div_eq_inv_mul])
    have hev_neg : ∀ᶠ t in nhdsWithin t₀ (Ioi t₀),
        (t - t₀)⁻¹ * ((f t - lo t) - (f t₀ - lo t₀)) < 0 := htend (Iio_mem_nhds hd_neg)
    have hev_pos : ∀ᶠ t in nhdsWithin t₀ (Ioi t₀),
        0 < (t - t₀)⁻¹ * ((f t - lo t) - (f t₀ - lo t₀)) := by
      filter_upwards [hright_nhds, self_mem_nhdsWithin] with t ht_ab ht_gt
      have ht_notS : t ∉ S := fun hS => by linarith [le_csSup hS_bdd hS, Set.mem_Ioi.mp ht_gt]
      have hf_gt : lo t < f t := by by_contra h; push Not at h; exact ht_notS ⟨ht_ab, h⟩
      have hdiff_pos : 0 < (f t - lo t) - (f t₀ - lo t₀) := by rw [hft0_eq]; linarith
      exact mul_pos (inv_pos.mpr (sub_pos.mpr ht_gt)) hdiff_pos
    exact (Filter.Eventually.exists (by filter_upwards [hev_pos, hev_neg] with t h1 h2; linarith :
      ∀ᶠ _ : ℝ in nhdsWithin t₀ (Ioi t₀), False)).elim fun _ h => h
  let Good : ℝ → Prop := fun T =>
    T ∈ Icc a b ∧ ∃ f : ℝ → ℝ, IsTubeSolOn U lo T b f ∧ f b = x₀ ∧ ∀ z ∈ Icc T b, lo z < f z ∧ f z < 1
  have hstep : ∀ {T : ℝ}, Good T → a < T → ∃ T' ∈ Ico a T, Good T' := by
    intro T ⟨hT, f, hf, hfb, hstr⟩ haT
    have ⟨hfT_lo, hfT_hi⟩ := hstr T ⟨le_rfl, hT.2⟩
    let r : ℝ := min (f T - lo T) (1 - f T) / 2
    have hr_pos : 0 < r := div_pos (lt_min (by linarith) (by linarith)) (by norm_num)
    obtain ⟨h₁, hh₁_pos, hlo_near⟩ := Metric.continuousWithinAt_iff.mp (hlo_c T hT) r hr_pos
    let h : ℝ := min (min (T - a) (h₁ / 2)) (r / (M + 1))
    have hh_pos : 0 < h := lt_min (lt_min (by linarith) (by linarith)) (div_pos hr_pos (by linarith))
    let T' : ℝ := T - h
    have hT'_lt : T' < T := by linarith
    have hT'_ge : a ≤ T' := by
      have : h ≤ T - a := (min_le_left _ _).trans (min_le_left _ _); linarith
    have hT'_mem : T' ∈ Icc a b := ⟨hT'_ge, hT'_lt.le.trans hT.2⟩
    have hbox_sub : ∀ z ∈ Icc T' T, ∀ y ∈ Icc (f T - r) (f T + r), y ∈ Icc (lo z) 1 := by
      intro z hz y hy
      have hdist : dist z T < h₁ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hz.2)]
        have : h ≤ h₁ / 2 := (min_le_left _ _).trans (min_le_right _ _)
        linarith [hz.1]
      have hlo_bd := hlo_near ⟨hT'_ge.trans hz.1, hz.2.trans hT.2⟩ hdist
      rw [Real.dist_eq] at hlo_bd
      have hr1 : r ≤ (f T - lo T) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have hr2 : r ≤ (1 - f T) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      exact ⟨by linarith [(abs_lt.mp hlo_bd).2, hy.1], by linarith [hy.2]⟩
    let aNN : ℝ≥0 := ⟨r, hr_pos.le⟩
    let MNN : ℝ≥0 := ⟨M, hM_pos.le⟩
    have hmul : (MNN : ℝ) * max (T - T) (T - T') ≤ (aNN : ℝ) := by
      simp only [aNN, MNN, sub_self, max_eq_right (sub_nonneg.mpr hT'_lt.le)]
      have hh_bd : h ≤ r / (M + 1) := min_le_right _ _
      have : M * h ≤ M * (r / (M + 1)) := mul_le_mul_of_nonneg_left hh_bd hM_pos.le
      have h2 : M * (r / (M + 1)) ≤ r := by
        rw [← mul_div_assoc, div_le_iff₀ (by linarith)]; nlinarith
      change M * (T - T') ≤ r
      linarith [show T - T' = h by ring]
    obtain ⟨α, hα_init, hα_mem, hα_d, _⟩ := DT.odeR_local_exists
      (U := U) (tmin := T') (tmax := T) (t₀ := T) (x₀ := f T) (δ := δ) (a := aNN) (L := MNN)
      hU0 hU2 ⟨hT'_lt.le, le_rfl⟩
      (by have := hbox_sub T ⟨hT'_lt.le, le_rfl⟩ (f T - r) ⟨le_rfl, by linarith⟩
          change 0 ≤ f T - r; linarith [(hlo_pos T hT).le, this.1])
      (by have := hbox_sub T ⟨hT'_lt.le, le_rfl⟩ (f T + r) ⟨by linarith, le_rfl⟩
          exact this.2)
      hδ
      (fun z hz y hy => hden z ⟨hT'_ge.trans hz.1, hz.2.trans hT.2⟩ y (hbox_sub z hz y hy))
      (fun z hz y hy => by
        have hmt := hbox_sub z hz y hy
        have hmz : z ∈ Icc a b := ⟨hT'_ge.trans hz.1, hz.2.trans hT.2⟩
        exact (DT.odeR_and_deriv_bounds hU0 hU2 ((hlo_pos z hmz).le.trans hmt.1) hmt.2 hδ
          (hden z hmz y hmt)).1)
      hmul
    have hα_sol : IsTubeSolOn U lo T' T α :=
      ⟨fun z hz => (hα_d z hz).continuousWithinAt,
       fun z hz => hbox_sub z hz (α z) (hα_mem z hz),
       hα_d⟩
    let g := fun z => if z ≤ T then α z else f z
    have hg_sol : IsTubeSolOn U lo T' b g := IsTubeSolOn.glue hT'_lt.le hT.2 hα_sol hf hα_init
    have hg_b : g b = x₀ := by
      dsimp only [g]
      split_ifs with hle
      · have : b = T := le_antisymm hle hT.2
        rw [this, hα_init, ← this, hfb]
      · exact hfb
    exact ⟨T', ⟨hT'_ge, hT'_lt⟩, hT'_mem, g, hg_sol, hg_b,
      fun z hz => ⟨hgt_lo_bwd hT'_mem hg_sol hg_b z hz, hlt1_of_sol hT'_mem hg_sol hg_b z hz⟩⟩
  have hGood_b : Good b :=
    ⟨⟨hab, le_rfl⟩, fun _ => x₀,
     ⟨continuousOn_const,
      fun z hz => by have : z = b := le_antisymm hz.2 hz.1; rw [this]; exact ⟨hinit.le, hx0_lt1.le⟩,
      fun z hz => by
        have : z = b := le_antisymm hz.2 hz.1; rw [this]; exact hasDerivWithinAt_singleton _ _ b⟩,
     rfl,
     fun z hz => by have : z = b := le_antisymm hz.2 hz.1; rw [this]; exact ⟨hinit, hx0_lt1⟩⟩
  let S : Set ℝ := {t | Good t}
  have hS_ne : S.Nonempty := ⟨b, hGood_b⟩
  have hS_bdd : BddBelow S := ⟨a, fun t ht => ht.1.1⟩
  let T : ℝ := sInf S
  have hT_mem : T ∈ Icc a b := ⟨le_csInf hS_ne (fun t ht => ht.1.1), csInf_le hS_bdd hGood_b⟩
  have hGood_T : Good T := by
    by_cases hmem : T ∈ S
    · exact hmem
    · have hTb : T < b := lt_of_le_of_ne hT_mem.2 (fun heq => hmem (heq ▸ hGood_b))
      have hcov : ∀ z ∈ Ioc T b, ∃ t ∈ S, t ≤ z ∧ T < t := by
        intro z hz
        obtain ⟨t, htS, htz⟩ := exists_lt_of_csInf_lt hS_ne hz.1
        have hTt : T < t := lt_of_le_of_ne (csInf_le hS_bdd htS) (fun heq => hmem (heq ▸ htS))
        exact ⟨t, htS, htz.le, hTt⟩
      classical
      let F0 : ℝ → ℝ := fun z =>
        if hz : z ∈ Ioc T b then (hcov z hz).choose_spec.1.2.choose z else x₀
      have hF0_eq : ∀ {t : ℝ} (htS : t ∈ S) {f : ℝ → ℝ},
          IsTubeSolOn U lo t b f → f b = x₀ → EqOn F0 f (Icc t b) := by
        intro t htS f hf hfb z hz
        by_cases hgt : T < z
        · have hz_ioc : z ∈ Ioc T b := ⟨hgt, hz.2⟩
          let tz := (hcov z hz_ioc).choose
          have htz_S : tz ∈ S := (hcov z hz_ioc).choose_spec.1
          have htz_z : tz ≤ z := (hcov z hz_ioc).choose_spec.2.1
          let fz := htz_S.2.choose
          have hfz_sol : IsTubeSolOn U lo tz b fz := htz_S.2.choose_spec.1
          have hfz_b : fz b = x₀ := htz_S.2.choose_spec.2.1
          have hsub_m : Icc (max t tz) b ⊆ Icc a b := Icc_subset_Icc_left (htS.1.1.trans (le_max_left _ _))
          have huniq := tubeSolOn_unique hU0 hU2 (fun u hu => (hlo_pos u (hsub_m hu)).le) hδ
            (fun u hu => hden u (hsub_m hu)) ⟨max_le htS.1.2 htz_S.1.2, le_rfl⟩
            (hfz_sol.mono (Icc_subset_Icc_left (le_max_right _ _)))
            (hf.mono (Icc_subset_Icc_left (le_max_left _ _)))
            (hfz_b.trans hfb.symm)
          show (if h : z ∈ Ioc T b then _ else _) = f z
          rw [dite_eq_left hz_ioc]
          exact huniq ⟨max_le hz.1 htz_z, hz.2⟩
        · have : t = T := le_antisymm (by linarith [hz.1]) (csInf_le hS_bdd htS)
          exact absurd (this ▸ htS) hmem
      have hF0_lip : ∀ z₁ ∈ Ioc T b, ∀ z₂ ∈ Ioc T b, |F0 z₁ - F0 z₂| ≤ M * |z₁ - z₂| := by
        intro z₁ hz₁ z₂ hz₂
        obtain ⟨t, htS, htz, _⟩ := hcov (min z₁ z₂) ⟨lt_min hz₁.1 hz₂.1, min_le_left _ _ |>.trans hz₁.2⟩
        let f := htS.2.choose
        have hf_sol : IsTubeSolOn U lo t b f := htS.2.choose_spec.1
        have hf_b : f b = x₀ := htS.2.choose_spec.2.1
        have h1m : z₁ ∈ Icc t b := ⟨htz.trans (min_le_left _ _), hz₁.2⟩
        have h2m : z₂ ∈ Icc t b := ⟨htz.trans (min_le_right _ _), hz₂.2⟩
        rw [hF0_eq htS hf_sol hf_b h1m, hF0_eq htS hf_sol hf_b h2m]
        exact hf_sol.lipschitz hU0 hU2 (fun u hu => (hlo_pos u ⟨htS.1.1.trans hu.1, hu.2⟩).le) hδ
          (fun u hu => hden u ⟨htS.1.1.trans hu.1, hu.2⟩) h1m h2m
      have hF0_mem : ∀ z ∈ Ioc T b, F0 z ∈ Icc (lo z) 1 := by
        intro z hz
        obtain ⟨t, htS, htz, _⟩ := hcov z hz
        let f := htS.2.choose
        have hf_sol : IsTubeSolOn U lo t b f := htS.2.choose_spec.1
        have hf_b : f b = x₀ := htS.2.choose_spec.2.1
        rw [hF0_eq htS hf_sol hf_b ⟨htz, hz.2⟩]
        exact hf_sol.mem z ⟨htz, hz.2⟩
      let seq : ℕ → ℝ := fun n => T + (b - T) / ((n : ℝ) + 2)
      have hseq_mem : ∀ n, seq n ∈ Ioc T b := fun n => by
        have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hle : (b - T) / ((n : ℝ) + 2) ≤ b - T := div_le_self (by linarith) (by linarith)
        exact ⟨by dsimp only [seq]; linarith [div_pos (sub_pos.mpr hTb) hpos], by dsimp only [seq]; linarith⟩
      have hseq_tend : Tendsto seq atTop (𝓝 T) := by
        have h1 : Tendsto (fun n : ℕ => (b - T) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa [seq] using tendsto_const_nhds.add h1
      have hcauchy : CauchySeq (fun n => F0 (seq n)) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hseq_tend.cauchySeq (ε / (M + 1)) (div_pos hε (by linarith))
        refine ⟨N, fun m hm n hn => ?_⟩
        have hlip := hF0_lip (seq m) (hseq_mem m) (seq n) (hseq_mem n)
        have hdist := hN m hm n hn
        rw [Real.dist_eq] at hdist ⊢
        calc |F0 (seq m) - F0 (seq n)| ≤ M * |seq m - seq n| := hlip
          _ ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hdist.le hM_pos.le
          _ < ε := by rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]; nlinarith
      obtain ⟨xT, hxT_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
      let F : ℝ → ℝ := fun z => if z = T then xT else F0 z
      have hF_tend : Tendsto F (nhdsWithin T (Ioi T)) (𝓝 xT) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp hxT_lim (ε / 2) (by linarith)
        obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hseq_tend (ε / (2 * (M + 1))) (div_pos hε (by linarith))
        set N := max N1 N2
        have hN_gt : T < seq N := (hseq_mem N).1
        have hseq_close : seq N - T < ε / (2 * (M + 1)) := by
          have := hN2 N (le_max_right _ _)
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hN_gt)] at this; linarith
        refine ⟨seq N - T, by linarith, fun z hz_gt hzd => ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hz_gt)] at hzd
        have hzn : z ≤ seq N := by linarith
        have hz_ioc : z ∈ Ioc T b := ⟨hz_gt, hzn.trans (hseq_mem N).2⟩
        have hF_eq : F z = F0 z := by simp [F, (mem_Ioi.mp hz_gt).ne']
        rw [hF_eq, Real.dist_eq]
        have h1 : |F0 z - F0 (seq N)| ≤ M * |z - seq N| := hF0_lip z hz_ioc (seq N) (hseq_mem N)
        have h2 : |z - seq N| < ε / (2 * (M + 1)) := by
          rw [abs_of_nonpos (sub_nonpos.mpr hzn)]
          have hz_gt' : T < z := hz_gt
          linarith
        have h3 : |F0 (seq N) - xT| < ε / 2 := by simpa [Real.dist_eq] using hN1 N (le_max_left _ _)
        have h4 : M * |z - seq N| < ε / 2 := by
          calc M * |z - seq N| ≤ M * (ε / (2 * (M + 1))) := mul_le_mul_of_nonneg_left h2.le hM_pos.le
            _ < ε / 2 := by rw [← mul_div_assoc, div_lt_div_iff₀ (by linarith) (by norm_num)]; nlinarith
        have htri : |F0 z - xT| ≤ |F0 z - F0 (seq N)| + |F0 (seq N) - xT| := abs_sub_le _ _ _
        linarith
      have hxT_mem : xT ∈ Icc (lo T) 1 := by
        have hlo_t : Tendsto (fun n => lo (seq n)) atTop (𝓝 (lo T)) :=
          ((hlo_d T hT_mem).continuousAt.tendsto).comp hseq_tend
        exact ⟨le_of_tendsto_of_tendsto hlo_t hxT_lim (Eventually.of_forall fun n => (hF0_mem _ (hseq_mem n)).1),
          le_of_tendsto hxT_lim (Eventually.of_forall fun n => (hF0_mem _ (hseq_mem n)).2)⟩
      have hF_mem : ∀ z ∈ Icc T b, F z ∈ Icc (lo z) 1 := fun z hz => by
        by_cases hzt : z = T
        · subst hzt; simpa [F] using hxT_mem
        · simpa [F, hzt] using hF0_mem z ⟨lt_of_le_of_ne hz.1 (Ne.symm hzt), hz.2⟩
      have hF_cont : ContinuousOn F (Icc T b) := by
        intro z hz
        by_cases hzt : z = T
        · rw [hzt]
          have hsub_nhds : nhdsWithin T (Icc T b) ≤ nhdsWithin T (Ioi T) ⊔ pure T := by
            intro s hs
            simp only [mem_sup, mem_pure, mem_nhdsWithin] at hs ⊢
            obtain ⟨V, hVo, hTV, hV⟩ := hs.1
            refine ⟨V, hVo, hTV, fun t ht => ?_⟩
            rcases eq_or_lt_of_le ht.2.1 with rfl | hgt
            · exact hs.2
            · exact hV ⟨ht.1, hgt⟩
          rw [ContinuousWithinAt]
          have hFT : F T = xT := by simp [F]
          rw [hFT]
          have hpure : Tendsto F (pure T) (𝓝 xT) := by
            rw [tendsto_pure_left]; intro s hs; rw [hFT]; exact mem_of_mem_nhds hs
          exact (hF_tend.sup hpure).mono_left hsub_nhds
        · have hz_gt : T < z := lt_of_le_of_ne hz.1 (Ne.symm hzt)
          obtain ⟨t', ht'S, htz', ht'_gt⟩ := hcov ((T + z) / 2) ⟨by linarith, by linarith [hz.2]⟩
          let f' := ht'S.2.choose
          have hf'_sol : IsTubeSolOn U lo t' b f' := ht'S.2.choose_spec.1
          have hf'_b : f' b = x₀ := ht'S.2.choose_spec.2.1
          have heq_on' : EqOn F f' (Icc t' b) := fun u hu => by
            have hu_ne : u ≠ T := (lt_of_lt_of_le ht'_gt hu.1).ne'
            simp only [F, hu_ne, ↓reduceIte]
            exact hF0_eq ht'S hf'_sol hf'_b hu
          have ht'_lt : t' < z := by linarith
          have hnhds : Icc t' b ∈ nhdsWithin z (Icc T b) := by
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht'_lt), self_mem_nhdsWithin] with u hu1 hu2
            exact ⟨hu1.le, hu2.2⟩
          exact ((hf'_sol.cont z ⟨ht'_lt.le, hz.2⟩).congr heq_on' (heq_on' ⟨ht'_lt.le, hz.2⟩)).mono_of_mem_nhdsWithin hnhds
      have hF_deriv : ∀ z ∈ Icc T b, HasDerivWithinAt F (DT.odeR U z (F z)) (Icc T b) z := by
        intro z hz
        by_cases hzt : z = T
        · rw [hzt]
          have hR_cont : ContinuousWithinAt (fun u => DT.odeR U u (F u)) (Icc T b) T := by
            have hFcT : ContinuousWithinAt F (Icc T b) T := hF_cont T ⟨le_rfl, hT_mem.2⟩
            have hnum : ContinuousWithinAt (fun u => DT.odeNum U u (F u)) (Icc T b) T := by
              unfold DT.odeNum
              exact (continuousWithinAt_const.sub (hFcT.pow 2)).mul
                (continuousWithinAt_const.sub (continuousWithinAt_const.mul
                  ((hFcT.mul (Real.continuous_cos.continuousAt.comp_continuousWithinAt continuousWithinAt_id)).add
                    (Real.continuous_sin.continuousAt.comp_continuousWithinAt continuousWithinAt_id))))
            have hd : ContinuousWithinAt (fun u => DT.odeDen U u (F u)) (Icc T b) T := by
              unfold DT.odeDen
              exact (continuousWithinAt_const.add (continuousWithinAt_const.mul (hFcT.pow 2))).sub
                (continuousWithinAt_const.mul
                  (((continuousWithinAt_const.mul hFcT).mul
                      (Real.continuous_cos.continuousAt.comp_continuousWithinAt continuousWithinAt_id)).add
                    ((continuousWithinAt_const.sub (hFcT.pow 2)).mul
                      (Real.continuous_sin.continuousAt.comp_continuousWithinAt continuousWithinAt_id))))
            have hne : DT.odeDen U T (F T) ≠ 0 := by linarith [hden T hT_mem (F T) (hF_mem T ⟨le_rfl, hT_mem.2⟩)]
            exact hnum.div hd hne
          rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
          intro ε hε
          obtain ⟨η, hη, hnear⟩ := Metric.continuousWithinAt_iff.mp hR_cont ε hε
          refine ⟨η, hη, fun u hu hdu => ?_⟩
          have hu_icc : u ∈ Icc T b := hu.1
          have hu_gt : T < u := lt_of_le_of_ne hu_icc.1 (Ne.symm hu.2)
          have hc_zu : ContinuousOn F (Icc T u) := hF_cont.mono (Icc_subset_Icc_right hu_icc.2)
          have hd_zu : ∀ t ∈ Ioo T u, HasDerivAt F (DT.odeR U t (F t)) t := by
            intro t ht
            obtain ⟨t'', ht''S, ht''_le, ht''_gt⟩ := hcov ((T + t) / 2) ⟨by linarith [ht.1], by linarith [ht.2, hu_icc.2]⟩
            let f'' := ht''S.2.choose
            have hf''_sol : IsTubeSolOn U lo t'' b f'' := ht''S.2.choose_spec.1
            have hf''_b : f'' b = x₀ := ht''S.2.choose_spec.2.1
            have heq_on'' : EqOn F f'' (Icc t'' b) := fun v hv => by
              have hv_ne : v ≠ T := (lt_of_lt_of_le ht''_gt hv.1).ne'
              simp only [F, hv_ne, ↓reduceIte]
              exact hF0_eq ht''S hf''_sol hf''_b hv
            have ht_ioo : t ∈ Ioo t'' b := ⟨by linarith [ht.1], lt_of_lt_of_le ht.2 hu_icc.2⟩
            have hd_f'' := hf''_sol.hasDerivAt_of_mem_Ioo ht_ioo
            rw [← heq_on'' (Ioo_subset_Icc_self ht_ioo)] at hd_f''
            exact hd_f''.congr_of_eventuallyEq
              (Filter.mem_of_superset (Ioo_mem_nhds ht_ioo.1 ht_ioo.2)
                (fun v hv => heq_on'' (Ioo_subset_Icc_self hv)))
          obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope F (fun t => DT.odeR U t (F t)) hu_gt hc_zu hd_zu
          rw [show slope F T u = DT.odeR U ξ (F ξ) by rw [slope_def_field]; exact hslope.symm]
          have hξ_mem : ξ ∈ Icc T b := ⟨hξ.1.le, hξ.2.le.trans hu_icc.2⟩
          have hdξ : dist ξ T < η := by
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ.1)]
            rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)] at hdu
            linarith [hξ.2]
          exact hnear hξ_mem hdξ
        · have hz_gt : T < z := lt_of_le_of_ne hz.1 (Ne.symm hzt)
          obtain ⟨t', ht'S, htz', ht'_gt⟩ := hcov ((T + z) / 2) ⟨by linarith, by linarith [hz.2]⟩
          let f' := ht'S.2.choose
          have hf'_sol : IsTubeSolOn U lo t' b f' := ht'S.2.choose_spec.1
          have hf'_b : f' b = x₀ := ht'S.2.choose_spec.2.1
          have heq_on' : EqOn F f' (Icc t' b) := fun u hu => by
            have hu_ne : u ≠ T := (lt_of_lt_of_le ht'_gt hu.1).ne'
            simp only [F, hu_ne, ↓reduceIte]
            exact hF0_eq ht'S hf'_sol hf'_b hu
          have ht'_lt : t' < z := by linarith
          have hnhds : Icc t' b ∈ nhdsWithin z (Icc T b) := by
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht'_lt), self_mem_nhdsWithin] with u hu1 hu2
            exact ⟨hu1.le, hu2.2⟩
          have hdz := (hf'_sol.deriv z ⟨ht'_lt.le, hz.2⟩).congr heq_on' (heq_on' ⟨ht'_lt.le, hz.2⟩)
          rw [← heq_on' ⟨ht'_lt.le, hz.2⟩] at hdz
          exact hdz.mono_of_mem_nhdsWithin hnhds
      have hF_sol : IsTubeSolOn U lo T b F := ⟨hF_cont, hF_mem, hF_deriv⟩
      have hF_b : F b = x₀ := by
        simp only [F, hTb.ne', ↓reduceIte]
        exact hF0_eq hGood_b hGood_b.2.choose_spec.1 hGood_b.2.choose_spec.2.1 ⟨le_rfl, le_rfl⟩
          |>.trans hGood_b.2.choose_spec.2.1
      exact ⟨hT_mem, F, hF_sol, hF_b,
        fun z hz => ⟨hgt_lo_bwd hT_mem hF_sol hF_b z hz, hlt1_of_sol hT_mem hF_sol hF_b z hz⟩⟩
  have hTa : T = a := by
    by_contra hne
    have hlt : a < T := lt_of_le_of_ne hT_mem.1 (Ne.symm hne)
    obtain ⟨T', hT'_ico, hGood_T'⟩ := hstep hGood_T hlt
    linarith [csInf_le hS_bdd hGood_T', hT'_ico.2]
  rw [hTa] at hGood_T
  obtain ⟨_, x, hx_sol, hx_b, hx_str⟩ := hGood_T
  refine ⟨x, hx_b, hx_sol, hx_str, fun z hz => hx_sol.hasDerivAt_of_mem_Ioo hz, ?_, ?_, ?_⟩
  · intro z hz; linarith [hden z hz (x z) (hx_sol.mem z hz)]
  · intro z hz
    exact odeK0_mono_of_den_neg (hconv z hz) (hlo_pos z hz) (hx_str z hz).1.le (hx_str z hz).2
      (hDp z hz) (by linarith [hden z hz (x z) (hx_sol.mem z hz)])
  · intro y hy hyb
    exact tubeSolOn_unique hU0 hU2 (fun t ht => (hlo_pos t ht).le) hδ hden
      ⟨hab, le_rfl⟩ hy hx_sol (hyb.trans hx_b.symm)

/-! ## 4. 收紧初值下界：`0.7390851 < X < 0.7390852` 与 `0.876836 ≤ x₀` -/

theorem dottie_X_bounds_tight {X : ℝ} (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X) :
    (7390851 / 10000000 : ℝ) < X ∧ X < (7390852 / 10000000 : ℝ) := by
  have hanti : StrictAntiOn (fun t : ℝ => cos t - t) (Icc 0 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
    · exact (continuous_cos.sub continuous_id).continuousOn
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      have hd : HasDerivAt (fun u : ℝ => cos u - u) (-sin t - 1) t :=
        (hasDerivAt_cos t).sub (hasDerivAt_id t)
      rw [hd.deriv]
      have hsn : 0 ≤ sin t := sin_nonneg_of_nonneg_of_le_pi ht'.1 (by linarith [ht'.2, Real.pi_gt_three])
      linarith
  have hlo : (0 : ℝ) < cos (7390851 / 10000000) - 7390851 / 10000000 := by
    have := cosLo10_le_cos (7390851 / 10000000)
    unfold cosLo10 cosHi8 cosLo6 at this; linarith
  have hhi : cos (7390852 / 10000000) - 7390852 / 10000000 < 0 := by
    have := cos_le_cosHi8 (7390852 / 10000000)
    unfold cosHi8 cosLo6 at this; linarith
  constructor
  · by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith
    · have := hanti ⟨hX0.le, hX1.le⟩ ⟨by norm_num, by norm_num⟩ hlt; linarith
  · by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hlt
    · linarith
    · have := hanti ⟨by norm_num, by norm_num⟩ ⟨hX0.le, hX1.le⟩ hlt; linarith

/-- 收紧中央初值下界：对 `U ∈ [UWideLo, UWideHi]` 与 Dottie 根 `X ∈ (0, 1)`，证毕 `0.876836 ≤ x₀`。 -/
theorem ode_init_lower_bound_tight {U X x₀ : ℝ}
    (hU : U ∈ Icc UWideLo UWideHi)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hx0_pos : 0 < x₀) (_hx0_lt1 : x₀ < 1)
    (hDx0 : DT.odeDen U (-X) x₀ < 0)
    (hinit : DT.odeK0 U (-X) x₀ = U * sin X - 1) :
    (876836 / 1000000 : ℝ) ≤ x₀ := by
  have ⟨hXlo, hXhi⟩ := dottie_X_bounds_tight hX0 hX1 hdot
  have hcos_bounds : (7390851 / 10000000 : ℝ) < cos (-X) ∧ cos (-X) < (7390852 / 10000000 : ℝ) := by
    rw [cos_neg, hdot]; exact ⟨hXlo, hXhi⟩
  have hsin_err := sin_taylor7_err_bound (-X)
  have hsin_lo9 : sinLo9 (-X) ≤ sin (-X) := sinLo9_le_sin_of_nonpos (by linarith)
  have hsin_hi7 : sin (-X) ≤ sinHi7 (-X) := sin_le_sinHi7_of_nonpos (by linarith)
  -- 单调性 + 直接数值界
  have hsin_neg_val : (-6736121 / 10000000 : ℝ) < sin (-X) ∧ sin (-X) < (-6736118 / 10000000 : ℝ) := by
    have hX_abs : |-X| < (7390852 / 10000000 : ℝ) := by rw [abs_of_neg (by linarith)]; linarith
    have herr_ub : |-X| ^ 9 / 362880 ≤ (2 / 10000000 : ℝ) := by
      have : |-X| ^ 9 ≤ (7390852 / 10000000 : ℝ) ^ 9 := pow_le_pow_left₀ (abs_nonneg _) hX_abs.le 9
      nlinarith
    have hsinHi7_mono : MonotoneOn sinHi7 (Icc (-74 / 100 : ℝ) (-739 / 1000)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact (by unfold sinHi7; fun_prop : Continuous sinHi7).continuousOn
      · exact (by unfold sinHi7; fun_prop : Differentiable ℝ sinHi7).differentiableOn
      · intro t ht
        have ht' : t ∈ Icc (-74 / 100 : ℝ) (-739 / 1000) := interior_subset ht
        have hd : HasDerivAt sinHi7 (cosLo6 t) t := by
          have h1 := (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
            ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)
          have hfeq : sinHi7 = (((id - fun u : ℝ => u ^ 3 / 6) + fun u : ℝ => u ^ 5 / 120) -
              fun u : ℝ => u ^ 7 / 5040) := by
            ext u; unfold sinHi7; simp [sub_eq_add_neg]
          rw [hfeq]; convert h1 using 1; unfold cosLo6; norm_num; ring
        rw [hd.deriv]; unfold cosLo6
        have ht2 : t ^ 2 ≤ (74 / 100 : ℝ) ^ 2 := by nlinarith [ht'.1, ht'.2]
        have ht4 : t ^ 4 ≤ (74 / 100 : ℝ) ^ 4 := by nlinarith [ht2, sq_nonneg t]
        have ht6 : t ^ 6 ≤ (74 / 100 : ℝ) ^ 6 := by nlinarith [ht4, ht2, sq_nonneg t]
        nlinarith
    have h7_lo : sinHi7 (-7390852 / 10000000) ≤ sinHi7 (-X) :=
      hsinHi7_mono ⟨by norm_num, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have h7_hi : sinHi7 (-X) ≤ sinHi7 (-7390851 / 10000000) :=
      hsinHi7_mono ⟨by linarith, by linarith⟩ ⟨by norm_num, by norm_num⟩ (by linarith)
    have hv1 : sinHi7 (-7390851 / 10000000) < (-6736118 / 10000000 : ℝ) := by
      unfold sinHi7; norm_num
    have hv2 : (-6736121 / 10000000 : ℝ) < sinHi7 (-7390852 / 10000000) - (2 / 10000000 : ℝ) := by
      unfold sinHi7; norm_num
    have hl := (abs_le.mp hsin_err).1
    constructor <;> linarith
  by_contra hlt; push Not at hlt
  set p : ℝ := 876836 / 1000000
  have hconv : 0 < 2 + U * sin (-X) := by
    unfold UWideLo UWideHi at hU; nlinarith [hU.1, hU.2, hsin_neg_val.1]
  have hDp : DT.odeDen U (-X) p < 0 := by
    unfold DT.odeDen; unfold UWideLo UWideHi at hU; dsimp only [p]
    nlinarith [hU.1, hU.2, hcos_bounds.1, hcos_bounds.2, hsin_neg_val.1, hsin_neg_val.2]
  have hK_le : DT.odeK0 U (-X) x₀ ≤ DT.odeK0 U (-X) p :=
    odeK0_mono_of_den_neg hconv hx0_pos hlt.le (by dsimp only [p]; norm_num) hDx0 hDp
  have hK_lt : DT.odeK0 U (-X) p < U * sin X - 1 := by
    have h1p : 0 < 1 - p ^ 2 := by dsimp only [p]; norm_num
    have hden_pos : 0 < (Real.sqrt (1 - p ^ 2)) ^ 3 := pow_pos (Real.sqrt_pos.mpr h1p) 3
    have hsinX_lo : (6736118 / 10000000 : ℝ) < sin X := by
      have : sin X = -sin (-X) := by rw [sin_neg, neg_neg]
      linarith [hsin_neg_val.2]
    have hrhs_lb : (733994 / 10000000 : ℝ) < U * sin X - 1 := by
      have hU1 : (159349860184617 / 10 ^ 14 : ℝ) ≤ U := hU.1
      nlinarith [hU1, hsinX_lo]
    unfold DT.odeK0
    rw [div_lt_iff₀ hden_pos]
    have hden_ge : (11113866 / 100000000 : ℝ) < (Real.sqrt (1 - p ^ 2)) ^ 3 := by
      have hsq : ((11113866 / 100000000 : ℝ)) ^ 2 < (Real.sqrt (1 - p ^ 2) ^ 3) ^ 2 := by
        rw [show (Real.sqrt (1 - p ^ 2) ^ 3) ^ 2 = (Real.sqrt (1 - p ^ 2) ^ 2) ^ 3 by ring,
          Real.sq_sqrt h1p.le]
        dsimp only [p]; norm_num
      by_contra hle; push Not at hle
      have hsq_le : (Real.sqrt (1 - p ^ 2) ^ 3) ^ 2 ≤ (11113866 / 100000000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hden_pos.le hle 2
      linarith
    have hnum_ub : 1 - 2 * p ^ 2 + U * (p ^ 3 * cos (-X) + (1 - p ^ 2) * sin (-X)) <
        (8157 / 1000000 : ℝ) := by
      unfold UWideLo UWideHi at hU; dsimp only [p]
      nlinarith [hU.1, hU.2, hcos_bounds.1, hcos_bounds.2, hsin_neg_val.1, hsin_neg_val.2]
    have hprod_lb : (8157 / 1000000 : ℝ) < (U * sin X - 1) * (Real.sqrt (1 - p ^ 2)) ^ 3 := by
      have h1 : (733994 / 10000000 : ℝ) * (11113866 / 100000000) <
          (U * sin X - 1) * (Real.sqrt (1 - p ^ 2)) ^ 3 :=
        mul_lt_mul'' hrhs_lb hden_ge (by norm_num) (by norm_num)
      linarith
    exact lt_trans hnum_ub hprod_lb
  linarith

/-! ## 5. 首段真实证书闭合、`odeSeg0..9` 双向拼接与 `ZDom` 全局解 -/

/-- 将单个已验证段证书直接转为严格管内存在唯一性结论（支持任意子区间 `[a, b] ⊆ [g0, g1]`）。 -/
theorem odeSeg_sub_existsUnique {seg : Data.OdeSegCert} {U a b x₀ : ℝ}
    (hsnd : SegSound seg)
    (hU : U ∈ Icc UWideLo UWideHi)
    (hdom : Icc (qToR seg.g0) (qToR seg.g1) ⊆ Icc (-891 / 1000 : ℝ) (592 / 1000))
    (hsub : Icc a b ⊆ Icc (qToR seg.g0) (qToR seg.g1))
    (hab : a ≤ b)
    (hinit : segPoly seg (if seg.dir < 0 then b else a) < x₀) (hx0_lt1 : x₀ < 1) :
    ∃ x : ℝ → ℝ,
      x (if seg.dir < 0 then b else a) = x₀ ∧
      IsTubeSolOn U (segPoly seg) a b x ∧
      (∀ z ∈ Icc a b, segPoly seg z < x z ∧ x z < 1) ∧
      (∀ z ∈ Ioo a b, HasDerivAt x (DT.odeR U z (x z)) z) ∧
      (∀ z ∈ Icc a b, DT.odeDen U z (x z) < 0) ∧
      (∀ z ∈ Icc a b, segKlb seg z ≤ DT.odeK0 U z (x z)) ∧
      (∀ y, IsTubeSolOn U (segPoly seg) a b y →
        y (if seg.dir < 0 then b else a) = x₀ → EqOn y x (Icc a b)) := by
  have hU0 : 0 ≤ U := by unfold UWideLo at hU; linarith [hU.1]
  have hU2 : U ≤ 2 := by unfold UWideHi at hU; linarith [hU.2]
  have hall : ∀ z ∈ Icc a b,
      HasDerivAt (segPoly seg) (segPoly' seg z) z ∧
      0 < segPoly seg z ∧ segPoly seg z < 1 ∧
      DT.odeDen U z (segPoly seg z) < 0 ∧
      (if seg.dir < 0 then DT.odeR U z (segPoly seg z) < segPoly' seg z
       else segPoly' seg z < DT.odeR U z (segPoly seg z)) ∧
      segKlb seg z ≤ DT.odeK0 U z (segPoly seg z) :=
    fun z hz => hsnd.2.2 hU (z := z) (hsub hz)
  have hcd : ∀ z ∈ Icc a b, 0 < 2 + U * sin z ∧ DT.odeDen U z 1 < 0 :=
    fun z hz => ode_convex_and_den_one_neg hU (hdom (hsub hz))
  by_cases hdir : seg.dir < 0
  · simp only [hdir, ↓reduceIte] at hinit ⊢
    obtain ⟨x, hxb, hx_sol, hx_str, hx_ioo, hx_den, hx_K, hx_uniq⟩ :=
      odeR_existsUnique_backward_of_subsolution hab hU0 hU2
        (fun z hz => (hall z hz).1)
        (fun z hz => (hall z hz).2.1)
        (fun z hz => (hall z hz).2.2.1)
        (fun z hz => (hcd z hz).1)
        (fun z hz => (hall z hz).2.2.2.1)
        (fun z hz => (hcd z hz).2)
        (fun z hz => by have := (hall z hz).2.2.2.2.1; simpa [hdir] using this)
        hinit hx0_lt1
    exact ⟨x, hxb, hx_sol, hx_str, hx_ioo, hx_den,
      fun z hz => (hall z hz).2.2.2.2.2.trans (hx_K z hz), hx_uniq⟩
  · simp only [hdir, ↓reduceIte] at hinit ⊢
    obtain ⟨x, hxa, hx_sol, hx_str, hx_ioo, hx_den, hx_K, hx_uniq⟩ :=
      odeR_existsUnique_forward_of_subsolution hab hU0 hU2
        (fun z hz => (hall z hz).1)
        (fun z hz => (hall z hz).2.1)
        (fun z hz => (hall z hz).2.2.1)
        (fun z hz => (hcd z hz).1)
        (fun z hz => (hall z hz).2.2.2.1)
        (fun z hz => (hcd z hz).2)
        (fun z hz => by have := (hall z hz).2.2.2.2.1; simpa [hdir] using this)
        hinit hx0_lt1
    exact ⟨x, hxa, hx_sol, hx_str, hx_ioo, hx_den,
      fun z hz => (hall z hz).2.2.2.2.2.trans (hx_K z hz), hx_uniq⟩

/-- **闭合首段真实证书（前向 `odeSeg4`）**：`[-0.739086, -0.5]`。 -/
theorem odeSeg4_existsUnique {U x₀ : ℝ} (hU : U ∈ Icc UWideLo UWideHi)
    (hinit : (876835 / 1000000 : ℝ) < x₀) (hx0_lt1 : x₀ < 1) :
    ∃ x : ℝ → ℝ,
      x (-369543 / 500000) = x₀ ∧
      IsTubeSolOn U (segPoly Data.odeSeg4) (-369543 / 500000) (-1 / 2) x ∧
      (∀ z ∈ Icc (-369543 / 500000 : ℝ) (-1 / 2), segPoly Data.odeSeg4 z < x z ∧ x z < 1) ∧
      (∀ z ∈ Icc (-369543 / 500000 : ℝ) (-1 / 2), DT.odeDen U z (x z) < 0) ∧
      (∀ z ∈ Icc (-369543 / 500000 : ℝ) (-1 / 2), segKlb Data.odeSeg4 z ≤ DT.odeK0 U z (x z)) := by
  have hp0 : segPoly Data.odeSeg4 (qToR Data.odeSeg4.g0) = 876835 / 1000000 := by
    rw [segPoly_at_g0 odeSeg4_sound.1]; norm_num [Data.odeSeg4]
  have hdir : ¬ (Data.odeSeg4.dir < 0) := by decide
  obtain ⟨x, hx0, hx_sol, hx_str, _, hx_den, hx_K, _⟩ :=
    odeSeg_sub_existsUnique odeSeg4_sound hU
      (fun z hz => by norm_num [qToR, Data.odeSeg4] at hz; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      (Subset.refl _) (by norm_num [qToR, Data.odeSeg4])
      (by simp only [hdir, ↓reduceIte, hp0]; exact hinit) hx0_lt1
  simp only [hdir, ↓reduceIte] at hx0
  have he4a : qToR Data.odeSeg4.g0 = -369543 / 500000 := by norm_num [qToR, Data.odeSeg4]
  have he4b : qToR Data.odeSeg4.g1 = -1 / 2 := by norm_num [qToR, Data.odeSeg4]
  rw [he4a, he4b] at hx_sol
  rw [he4a] at hx0
  exact ⟨x, hx0, hx_sol,
    fun z hz => hx_str z (by rw [he4a, he4b]; exact hz),
    fun z hz => hx_den z (by rw [he4a, he4b]; exact hz),
    fun z hz => hx_K z (by rw [he4a, he4b]; exact hz)⟩

/-- **闭合首段真实证书（后向 `odeSeg0`，最左侧强奇性近区）**：`[-0.879, -0.85]`。 -/
theorem odeSeg0_existsUnique {U x₀ : ℝ} (hU : U ∈ Icc UWideLo UWideHi)
    (hinit : (96489415 / 100000000 : ℝ) < x₀) (hx0_lt1 : x₀ < 1) :
    ∃ x : ℝ → ℝ,
      x (-17 / 20) = x₀ ∧
      IsTubeSolOn U (segPoly Data.odeSeg0) (-879 / 1000) (-17 / 20) x ∧
      (∀ z ∈ Icc (-879 / 1000 : ℝ) (-17 / 20), segPoly Data.odeSeg0 z < x z ∧ x z < 1) ∧
      (∀ z ∈ Icc (-879 / 1000 : ℝ) (-17 / 20), DT.odeDen U z (x z) < 0) ∧
      (∀ z ∈ Icc (-879 / 1000 : ℝ) (-17 / 20), segKlb Data.odeSeg0 z ≤ DT.odeK0 U z (x z)) := by
  have hp1 : segPoly Data.odeSeg0 (qToR Data.odeSeg0.g1) = 96489415 / 100000000 := by
    rw [segPoly_at_g1 odeSeg0_sound.1 odeSeg0_sound.2.1]; norm_num [Data.odeSeg0]
  have hdir : Data.odeSeg0.dir < 0 := by decide
  obtain ⟨x, hx0, hx_sol, hx_str, _, hx_den, hx_K, _⟩ :=
    odeSeg_sub_existsUnique odeSeg0_sound hU
      (fun z hz => by norm_num [qToR, Data.odeSeg0] at hz; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
      (Subset.refl _) (by norm_num [qToR, Data.odeSeg0])
      (by simp only [hdir, ↓reduceIte, hp1]; exact hinit) hx0_lt1
  simp only [hdir, ↓reduceIte] at hx0
  have he0a : qToR Data.odeSeg0.g0 = -879 / 1000 := by norm_num [qToR, Data.odeSeg0]
  have he0b : qToR Data.odeSeg0.g1 = -17 / 20 := by norm_num [qToR, Data.odeSeg0]
  rw [he0a, he0b] at hx_sol
  rw [he0b] at hx0
  exact ⟨x, hx0, hx_sol,
    fun z hz => hx_str z (by rw [he0a, he0b]; exact hz),
    fun z hz => hx_den z (by rw [he0a, he0b]; exact hz),
    fun z hz => hx_K z (by rw [he0a, he0b]; exact hz)⟩

/-- 分段下解定义（覆盖整个 `ZDom = [-0.879, 0.592]`）。 -/
def zDomLo (z : ℝ) : ℝ :=
  if z < -17 / 20 then segPoly Data.odeSeg0 z
  else if z < -41 / 50 then segPoly Data.odeSeg1 z
  else if z < -763 / 1000 then segPoly Data.odeSeg2 z
  else if z < -369543 / 500000 then segPoly Data.odeSeg3 z
  else if z < -1 / 2 then segPoly Data.odeSeg4 z
  else if z < -1 / 5 then segPoly Data.odeSeg5 z
  else if z < 1 / 20 then segPoly Data.odeSeg6 z
  else if z < 1 / 4 then segPoly Data.odeSeg7 z
  else if z < 21 / 50 then segPoly Data.odeSeg8 z
  else segPoly Data.odeSeg9 z

/-- 通用拼接辅助：在 `[c, d]` 上拼接两段已解的 ODE 解（任意下界函数 `lo`），
    得到全局闭区间上的 `ContinuousOn` + `HasDerivWithinAt` + 内点 `HasDerivAt`。 -/
private lemma glue_ode_pair {U c m d : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hcm : c ≤ m) (hmd : m ≤ d)
    (hc₁ : ContinuousOn f₁ (Icc c m)) (hc₂ : ContinuousOn f₂ (Icc m d))
    (hd₁ : ∀ z ∈ Icc c m, HasDerivWithinAt f₁ (DT.odeR U z (f₁ z)) (Icc c m) z)
    (hd₂ : ∀ z ∈ Icc m d, HasDerivWithinAt f₂ (DT.odeR U z (f₂ z)) (Icc m d) z)
    (heq : f₁ m = f₂ m) :
    let g := fun z => if z ≤ m then f₁ z else f₂ z
    ContinuousOn g (Icc c d) ∧
    (∀ z ∈ Icc c d, HasDerivWithinAt g (DT.odeR U z (g z)) (Icc c d) z) ∧
    (∀ z ∈ Icc c m, g z = f₁ z) ∧
    (∀ z ∈ Icc m d, g z = f₂ z) := by
  let g := fun z => if z ≤ m then f₁ z else f₂ z
  have hg1 : EqOn g f₁ (Icc c m) := fun z hz => by simp [g, hz.2]
  have hg2 : EqOn g f₂ (Icc m d) := fun z hz => by
    dsimp only [g]; split_ifs with hle
    · rw [le_antisymm hle hz.1, heq]
    · rfl
  refine ⟨?_, ?_, hg1, hg2⟩
  · rw [← Icc_union_Icc_eq_Icc hcm hmd]
    exact ContinuousOn.union_of_isClosed (hc₁.congr hg1) (hc₂.congr hg2) isClosed_Icc isClosed_Icc
  · intro z hz
    change HasDerivWithinAt g (DT.odeR U z (g z)) (Icc c d) z
    by_cases hlt : z < m
    · have hnhds : Icc c m ∈ nhdsWithin z (Icc c d) := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt), self_mem_nhdsWithin] with t ht1 ht2
        exact ⟨ht2.1, ht1.le⟩
      have h1 := (hd₁ z ⟨hz.1, hlt.le⟩).congr hg1 (hg1 ⟨hz.1, hlt.le⟩)
      rw [hg1 ⟨hz.1, hlt.le⟩]
      exact h1.mono_of_mem_nhdsWithin hnhds
    · by_cases hgt : m < z
      · have hnhds : Icc m d ∈ nhdsWithin z (Icc c d) := by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt), self_mem_nhdsWithin] with t ht1 ht2
          exact ⟨ht1.le, ht2.2⟩
        have h2 := (hd₂ z ⟨hgt.le, hz.2⟩).congr hg2 (hg2 ⟨hgt.le, hz.2⟩)
        rw [hg2 ⟨hgt.le, hz.2⟩]
        exact h2.mono_of_mem_nhdsWithin hnhds
      · have hzm : z = m := le_antisymm (not_lt.mp hgt) (not_lt.mp hlt)
        subst hzm
        have hgm : g z = f₁ z := hg1 ⟨hcm, le_rfl⟩
        have h1 := (hd₁ z ⟨hcm, le_rfl⟩).congr hg1 hgm
        have h2 := (hd₂ z ⟨le_rfl, hmd⟩).congr hg2 (hg2 ⟨le_rfl, hmd⟩)
        rw [hgm, ← Icc_union_Icc_eq_Icc hcm hmd]
        exact h1.union (by rwa [← heq] at h2)

/-- `odeSeg3` 在 `[-0.7390852, -0.7390851]` 上的值均严格小于 `0.876836`。 -/
lemma odeSeg3_at_negX_lt {X : ℝ} (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X) :
    segPoly Data.odeSeg3 (-X) < (876836 / 1000000 : ℝ) := by
  have ⟨hXlo, hXhi⟩ := dottie_X_bounds_tight hX0 hX1 hdot
  have hseg_eq : ∀ t : ℝ, segPoly Data.odeSeg3 t =
      let s := (t - (-763 / 1000)) / (-147817 / 200000 - (-763 / 1000))
      (89537850 - 1866138 * s + 11898 * s ^ 2 - 111 * s ^ 3) / 100000000 := by
    intro t; unfold segPoly; rw [spEval_spNorm odeSeg3_sound.1]
    unfold spEval evalPow1
    have hg0 : qToR Data.odeSeg3.g0 = -763 / 1000 := by norm_num [qToR, Data.odeSeg3]
    have hg1 : qToR Data.odeSeg3.g1 = -147817 / 200000 := by norm_num [qToR, Data.odeSeg3]
    rw [hg0, hg1]
    simp only [Data.odeSeg3, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ]
    push_cast; ring
  have hanti : AntitoneOn (segPoly Data.odeSeg3) (Icc (-7390852 / 10000000 : ℝ) (-7390851 / 10000000)) := by
    intro x hx y hy hxy
    rw [hseg_eq x, hseg_eq y]
    set sx := (x - (-763 / 1000 : ℝ)) / (-147817 / 200000 - (-763 / 1000))
    set sy := (y - (-763 / 1000 : ℝ)) / (-147817 / 200000 - (-763 / 1000))
    have hsx0 : 0 ≤ sx := by dsimp only [sx]; norm_num; linarith [hx.1]
    have hsx1 : sx ≤ 1 := by dsimp only [sx]; norm_num; linarith [hx.2]
    have hsy0 : 0 ≤ sy := by dsimp only [sy]; norm_num; linarith [hy.1]
    have hsy1 : sy ≤ 1 := by dsimp only [sy]; norm_num; linarith [hy.2]
    have hsle : sx ≤ sy := by dsimp only [sx, sy]; norm_num; linarith
    have hdiff : (89537850 - 1866138 * sx + 11898 * sx ^ 2 - 111 * sx ^ 3) -
        (89537850 - 1866138 * sy + 11898 * sy ^ 2 - 111 * sy ^ 3) =
        (sy - sx) * (1866138 - 11898 * (sx + sy) + 111 * (sx ^ 2 + sx * sy + sy ^ 2)) := by ring
    have hpos : 0 ≤ (sy - sx) * (1866138 - 11898 * (sx + sy) + 111 * (sx ^ 2 + sx * sy + sy ^ 2)) :=
      mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hle : segPoly Data.odeSeg3 (-X) ≤ segPoly Data.odeSeg3 (-7390852 / 10000000) :=
    hanti ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hval : segPoly Data.odeSeg3 (-7390852 / 10000000) < (876836 / 1000000 : ℝ) := by
    rw [hseg_eq]; norm_num
  linarith

/-- `odeSeg4` 在 `-X` 处的值严格小于 `0.876835`。 -/
lemma odeSeg4_at_negX_lt {X : ℝ} (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X) :
    segPoly Data.odeSeg4 (-X) < (876835 / 1000000 : ℝ) := by
  have ⟨hXlo, hXhi⟩ := dottie_X_bounds_tight hX0 hX1 hdot
  have hseg_eq : ∀ t : ℝ, segPoly Data.odeSeg4 t =
      let s := (t - (-369543 / 500000)) / (-1 / 2 - (-369543 / 500000))
      (876835000 - 184228584 * s + 11548506 * s ^ 2 - 1098858 * s ^ 3 +
        41163 * s ^ 4 + 7443 * s ^ 5 - 1153 * s ^ 6) / 1000000000 := by
    intro t; unfold segPoly; rw [spEval_spNorm odeSeg4_sound.1]
    unfold spEval evalPow1
    have hg0 : qToR Data.odeSeg4.g0 = -369543 / 500000 := by norm_num [qToR, Data.odeSeg4]
    have hg1 : qToR Data.odeSeg4.g1 = -1 / 2 := by norm_num [qToR, Data.odeSeg4]
    rw [hg0, hg1]
    simp only [Data.odeSeg4, List.length_cons, List.length_nil, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, List.getD_cons_zero, List.getD_cons_succ]
    push_cast; ring
  have hs0 : (0 : ℝ) ≤ (-X - (-369543 / 500000)) / (-1 / 2 - (-369543 / 500000)) := by
    norm_num; linarith
  have hs_lo : (3 / 1000000 : ℝ) ≤ (-X - (-369543 / 500000)) / (-1 / 2 - (-369543 / 500000)) := by
    norm_num; linarith
  have hs_hi : (-X - (-369543 / 500000)) / (-1 / 2 - (-369543 / 500000)) ≤ (1 / 100000 : ℝ) := by
    norm_num; linarith
  rw [hseg_eq]
  set s := (-X - (-369543 / 500000 : ℝ)) / (-1 / 2 - (-369543 / 500000))
  have hs2 : s ^ 2 ≤ (1 / 100000 : ℝ) ^ 2 := by nlinarith
  have hs3 : 0 ≤ s ^ 3 := by positivity
  have hs4 : s ^ 4 ≤ (1 / 100000 : ℝ) ^ 4 := by nlinarith [hs2]
  have hs5 : s ^ 5 ≤ (1 / 100000 : ℝ) ^ 5 := by nlinarith [hs4]
  have hs6 : 0 ≤ s ^ 6 := by positivity
  nlinarith

set_option maxHeartbeats 800000 in
/-- **全段双向总定理（`ZDom = [-0.879, 0.592]` 上 10 段 `odeSeg0..9` 全部闭合）**：
    对任意 `U ∈ [UWideLo, UWideHi]`、Dottie 根 `X ∈ (0, 1)` 与初值 `x₀ ∈ (0, 1)`
    （满足 `odeDen U (-X) x₀ < 0` 与 `odeK0 U (-X) x₀ = U sin X - 1`），
    在 `ZDom = [-0.879, 0.592]` 上存在唯一真实 ODE 解 `x`：
    - 满足 `x (-X) = x₀`；
    - 在 `ZDom` 上连续、满足 `HasDerivWithinAt x (DT.odeR U z (x z)) ZDom z`，且在所有内点 `Ioo (-0.879) 0.592` 满足双侧 `HasDerivAt`；
    - 全程严格留在 `(0, 1)` 内且 `DT.odeDen U z (x z) < 0`；
    - 对全部 10 段 `odeSeg0..9`，在每段覆盖域内严格满足 `segPoly seg z < x z` 与 `segKlb seg z ≤ DT.odeK0 U z (x z)`！ -/
theorem existsUnique_ode_on_ZDom {U X x₀ : ℝ}
    (hU : U ∈ Icc UWideLo UWideHi)
    (hX0 : 0 < X) (hX1 : X < 1) (hdot : cos X = X)
    (hx0_pos : 0 < x₀) (hx0_lt1 : x₀ < 1)
    (hDx0 : DT.odeDen U (-X) x₀ < 0)
    (hinit : DT.odeK0 U (-X) x₀ = U * sin X - 1) :
    ∃ x : ℝ → ℝ,
      x (-X) = x₀ ∧
      ContinuousOn x ZDom ∧
      (∀ z ∈ ZDom, HasDerivWithinAt x (DT.odeR U z (x z)) ZDom z) ∧
      (∀ z ∈ Ioo (-879 / 1000 : ℝ) (592 / 1000), HasDerivAt x (DT.odeR U z (x z)) z) ∧
      (∀ z ∈ ZDom, 0 < x z ∧ x z < 1 ∧ DT.odeDen U z (x z) < 0) ∧
      (∀ z ∈ Icc (-879 / 1000 : ℝ) (-17 / 20), segPoly Data.odeSeg0 z < x z ∧ segKlb Data.odeSeg0 z ≤ DT.odeK0 U z (x z)) ∧
      (∀ z ∈ Icc (-17 / 20 : ℝ) (-41 / 50), segPoly Data.odeSeg1 z < x z ∧ segKlb Data.odeSeg1 z ≤ DT.odeK0 U z (x z)) ∧
      (∀ z ∈ Icc (-41 / 50 : ℝ) (-763 / 1000), segPoly Data.odeSeg2 z < x z ∧ segKlb Data.odeSeg2 z ≤ DT.odeK0 U z (x z)) ∧
      (∀ z ∈ Icc (-763 / 1000 : ℝ) (-X), segPoly Data.odeSeg3 z < x z ∧ segKlb Data.odeSeg3 z ≤ DT.odeK0 U z (x z)) ∧
      (∀ z ∈ Icc (-X) (-1 / 2 : ℝ), segPoly Data.odeSeg4 z < x z ∧ segKlb Data.odeSeg4 z ≤ DT.odeK0 U z (x z)) ∧
      (∀ z ∈ Icc (-1 / 2 : ℝ) (-1 / 5 : ℝ), segPoly Data.odeSeg5 z < x z ∧ segKlb Data.odeSeg5 z ≤ DT.odeK0 U z (x z)) ∧
      (∀ z ∈ Icc (-1 / 5 : ℝ) (1 / 20 : ℝ), segPoly Data.odeSeg6 z < x z ∧ segKlb Data.odeSeg6 z ≤ DT.odeK0 U z (x z)) ∧
      (∀ z ∈ Icc (1 / 20 : ℝ) (1 / 4 : ℝ), segPoly Data.odeSeg7 z < x z ∧ segKlb Data.odeSeg7 z ≤ DT.odeK0 U z (x z)) ∧
      (∀ z ∈ Icc (1 / 4 : ℝ) (21 / 50 : ℝ), segPoly Data.odeSeg8 z < x z ∧ segKlb Data.odeSeg8 z ≤ DT.odeK0 U z (x z)) ∧
      (∀ z ∈ Icc (21 / 50 : ℝ) (592 / 1000 : ℝ), segPoly Data.odeSeg9 z < x z ∧ segKlb Data.odeSeg9 z ≤ DT.odeK0 U z (x z)) := by
  have ⟨hXlo, hXhi⟩ := dottie_X_bounds_tight hX0 hX1 hdot
  have hx0_lb : (876836 / 1000000 : ℝ) ≤ x₀ :=
    ode_init_lower_bound_tight hU hX0 hX1 hdot hx0_pos hx0_lt1 hDx0 hinit
  -- 后向 4 段：seg3 → seg2 → seg1 → seg0
  have hp3_init : segPoly Data.odeSeg3 (-X) < x₀ :=
    (odeSeg3_at_negX_lt hX0 hX1 hdot).trans_le hx0_lb
  obtain ⟨x3, hx3_r, hx3_s, hx3_b, _, hx3_d, hx3_k, _⟩ :=
    odeSeg_sub_existsUnique (a := -763 / 1000) (b := -X) odeSeg3_sound hU
      (fun z hz => ⟨by norm_num [qToR, Data.odeSeg3] at hz; linarith [hz.1],
                    by norm_num [qToR, Data.odeSeg3] at hz; linarith [hz.2]⟩)
      (fun z hz => ⟨by norm_num [qToR, Data.odeSeg3]; linarith [hz.1],
                    by norm_num [qToR, Data.odeSeg3]; linarith [hz.2]⟩)
      (by linarith) (by simpa [show Data.odeSeg3.dir < 0 by decide] using hp3_init) hx0_lt1
  have hx3_r' : x3 (-X) = x₀ := by simpa [show Data.odeSeg3.dir < 0 by decide] using hx3_r
  have hk23 : segPoly Data.odeSeg2 (-763 / 1000) ≤ segPoly Data.odeSeg3 (-763 / 1000) := by
    have h1 := segPoly_at_g1 odeSeg2_sound.1 odeSeg2_sound.2.1
    have h2 := segPoly_at_g0 odeSeg3_sound.1
    have hg1 : qToR Data.odeSeg2.g1 = -763 / 1000 := by norm_num [qToR, Data.odeSeg2]
    have hg2 : qToR Data.odeSeg3.g0 = -763 / 1000 := by norm_num [qToR, Data.odeSeg3]
    rw [hg1] at h1; rw [hg2] at h2; rw [h1, h2]; norm_num [Data.odeSeg2, Data.odeSeg3]
  have hx2_init : segPoly Data.odeSeg2 (-763 / 1000) < x3 (-763 / 1000) :=
    hk23.trans_lt (hx3_b (-763 / 1000) ⟨le_rfl, by linarith⟩).1
  obtain ⟨x2, hx2_r, hx2_s, hx2_b, _, hx2_d, hx2_k, _⟩ :=
    odeSeg_sub_existsUnique odeSeg2_sound hU
      (fun z hz => ⟨by norm_num [qToR, Data.odeSeg2] at hz; linarith [hz.1],
                    by norm_num [qToR, Data.odeSeg2] at hz; linarith [hz.2]⟩)
      (Subset.refl _) (by norm_num [qToR, Data.odeSeg2])
      (by simpa [show Data.odeSeg2.dir < 0 by decide, qToR, Data.odeSeg2] using hx2_init)
      (hx3_b (-763 / 1000) ⟨le_rfl, by linarith⟩).2
  have hx2_r' : x2 (-763 / 1000) = x3 (-763 / 1000) := by
    simpa [show Data.odeSeg2.dir < 0 by decide, qToR, Data.odeSeg2] using hx2_r
  have hk12 : segPoly Data.odeSeg1 (-41 / 50) ≤ segPoly Data.odeSeg2 (-41 / 50) := by
    have h1 := segPoly_at_g1 odeSeg1_sound.1 odeSeg1_sound.2.1
    have h2 := segPoly_at_g0 odeSeg2_sound.1
    have hg1 : qToR Data.odeSeg1.g1 = -41 / 50 := by norm_num [qToR, Data.odeSeg1]
    have hg2 : qToR Data.odeSeg2.g0 = -41 / 50 := by norm_num [qToR, Data.odeSeg2]
    rw [hg1] at h1; rw [hg2] at h2; rw [h1, h2]; norm_num [Data.odeSeg1, Data.odeSeg2]
  have hx1_init : segPoly Data.odeSeg1 (-41 / 50) < x2 (-41 / 50) :=
    hk12.trans_lt (hx2_b (-41 / 50) (by norm_num [qToR, Data.odeSeg2])).1
  obtain ⟨x1, hx1_r, hx1_s, hx1_b, _, hx1_d, hx1_k, _⟩ :=
    odeSeg_sub_existsUnique odeSeg1_sound hU
      (fun z hz => ⟨by norm_num [qToR, Data.odeSeg1] at hz; linarith [hz.1],
                    by norm_num [qToR, Data.odeSeg1] at hz; linarith [hz.2]⟩)
      (Subset.refl _) (by norm_num [qToR, Data.odeSeg1])
      (by simpa [show Data.odeSeg1.dir < 0 by decide, qToR, Data.odeSeg1] using hx1_init)
      (hx2_b (-41 / 50) (by norm_num [qToR, Data.odeSeg2])).2
  have hx1_r' : x1 (-41 / 50) = x2 (-41 / 50) := by
    simpa [show Data.odeSeg1.dir < 0 by decide, qToR, Data.odeSeg1] using hx1_r
  have hk01 : segPoly Data.odeSeg0 (-17 / 20) ≤ segPoly Data.odeSeg1 (-17 / 20) := by
    have h1 := segPoly_at_g1 odeSeg0_sound.1 odeSeg0_sound.2.1
    have h2 := segPoly_at_g0 odeSeg1_sound.1
    have hg1 : qToR Data.odeSeg0.g1 = -17 / 20 := by norm_num [qToR, Data.odeSeg0]
    have hg2 : qToR Data.odeSeg1.g0 = -17 / 20 := by norm_num [qToR, Data.odeSeg1]
    rw [hg1] at h1; rw [hg2] at h2; rw [h1, h2]; norm_num [Data.odeSeg0, Data.odeSeg1]
  have hx0_init' : segPoly Data.odeSeg0 (-17 / 20) < x1 (-17 / 20) :=
    hk01.trans_lt (hx1_b (-17 / 20) (by norm_num [qToR, Data.odeSeg1])).1
  obtain ⟨x0s, hx0_r, hx0_s, hx0_b, _, hx0_d, hx0_k, _⟩ :=
    odeSeg_sub_existsUnique odeSeg0_sound hU
      (fun z hz => ⟨by norm_num [qToR, Data.odeSeg0] at hz; linarith [hz.1],
                    by norm_num [qToR, Data.odeSeg0] at hz; linarith [hz.2]⟩)
      (Subset.refl _) (by norm_num [qToR, Data.odeSeg0])
      (by simpa [show Data.odeSeg0.dir < 0 by decide, qToR, Data.odeSeg0] using hx0_init')
      (hx1_b (-17 / 20) (by norm_num [qToR, Data.odeSeg1])).2
  have hx0_r' : x0s (-17 / 20) = x1 (-17 / 20) := by
    simpa [show Data.odeSeg0.dir < 0 by decide, qToR, Data.odeSeg0] using hx0_r
  -- 前向 6 段：seg4 → seg5 → seg6 → seg7 → seg8 → seg9
  have hp4_init : segPoly Data.odeSeg4 (-X) < x₀ :=
    (odeSeg4_at_negX_lt hX0 hX1 hdot).trans_le (by linarith)
  obtain ⟨x4, hx4_l, hx4_s, hx4_b, _, hx4_d, hx4_k, _⟩ :=
    odeSeg_sub_existsUnique (a := -X) (b := -1 / 2) odeSeg4_sound hU
      (fun z hz => ⟨by norm_num [qToR, Data.odeSeg4] at hz; linarith [hz.1],
                    by norm_num [qToR, Data.odeSeg4] at hz; linarith [hz.2]⟩)
      (fun z hz => ⟨by norm_num [qToR, Data.odeSeg4]; linarith [hz.1],
                    by norm_num [qToR, Data.odeSeg4]; linarith [hz.2]⟩)
      (by linarith) (by simpa [show ¬ (Data.odeSeg4.dir < 0) by decide] using hp4_init) hx0_lt1
  have hx4_l' : x4 (-X) = x₀ := by simpa [show ¬ (Data.odeSeg4.dir < 0) by decide] using hx4_l
  have hk54 : segPoly Data.odeSeg5 (-1 / 2) ≤ segPoly Data.odeSeg4 (-1 / 2) := by
    have h1 := segPoly_at_g0 odeSeg5_sound.1
    have h2 := segPoly_at_g1 odeSeg4_sound.1 odeSeg4_sound.2.1
    have hg1 : qToR Data.odeSeg5.g0 = -1 / 2 := by norm_num [qToR, Data.odeSeg5]
    have hg2 : qToR Data.odeSeg4.g1 = -1 / 2 := by norm_num [qToR, Data.odeSeg4]
    rw [hg1] at h1; rw [hg2] at h2; rw [h1, h2]; norm_num [Data.odeSeg5, Data.odeSeg4]
  have hx5_init : segPoly Data.odeSeg5 (-1 / 2) < x4 (-1 / 2) :=
    hk54.trans_lt (hx4_b (-1 / 2) ⟨by linarith, le_rfl⟩).1
  obtain ⟨x5, hx5_l, hx5_s, hx5_b, _, hx5_d, hx5_k, _⟩ :=
    odeSeg_sub_existsUnique odeSeg5_sound hU
      (fun z hz => ⟨by norm_num [qToR, Data.odeSeg5] at hz; linarith [hz.1],
                    by norm_num [qToR, Data.odeSeg5] at hz; linarith [hz.2]⟩)
      (Subset.refl _) (by norm_num [qToR, Data.odeSeg5])
      (by simpa [show ¬ (Data.odeSeg5.dir < 0) by decide, qToR, Data.odeSeg5] using hx5_init)
      (hx4_b (-1 / 2) ⟨by linarith, le_rfl⟩).2
  have hx5_l' : x5 (-1 / 2) = x4 (-1 / 2) := by
    simpa [show ¬ (Data.odeSeg5.dir < 0) by decide, qToR, Data.odeSeg5] using hx5_l
  have hk65 : segPoly Data.odeSeg6 (-1 / 5) ≤ segPoly Data.odeSeg5 (-1 / 5) := by
    have h1 := segPoly_at_g0 odeSeg6_sound.1
    have h2 := segPoly_at_g1 odeSeg5_sound.1 odeSeg5_sound.2.1
    have hg1 : qToR Data.odeSeg6.g0 = -1 / 5 := by norm_num [qToR, Data.odeSeg6]
    have hg2 : qToR Data.odeSeg5.g1 = -1 / 5 := by norm_num [qToR, Data.odeSeg5]
    rw [hg1] at h1; rw [hg2] at h2; rw [h1, h2]; norm_num [Data.odeSeg6, Data.odeSeg5]
  have hx6_init : segPoly Data.odeSeg6 (-1 / 5) < x5 (-1 / 5) :=
    hk65.trans_lt (hx5_b (-1 / 5) (by norm_num [qToR, Data.odeSeg5])).1
  obtain ⟨x6, hx6_l, hx6_s, hx6_b, _, hx6_d, hx6_k, _⟩ :=
    odeSeg_sub_existsUnique odeSeg6_sound hU
      (fun z hz => ⟨by norm_num [qToR, Data.odeSeg6] at hz; linarith [hz.1],
                    by norm_num [qToR, Data.odeSeg6] at hz; linarith [hz.2]⟩)
      (Subset.refl _) (by norm_num [qToR, Data.odeSeg6])
      (by simpa [show ¬ (Data.odeSeg6.dir < 0) by decide, qToR, Data.odeSeg6] using hx6_init)
      (hx5_b (-1 / 5) (by norm_num [qToR, Data.odeSeg5])).2
  have hx6_l' : x6 (-1 / 5) = x5 (-1 / 5) := by
    simpa [show ¬ (Data.odeSeg6.dir < 0) by decide, qToR, Data.odeSeg6] using hx6_l
  have hk76 : segPoly Data.odeSeg7 (1 / 20) ≤ segPoly Data.odeSeg6 (1 / 20) := by
    have h1 := segPoly_at_g0 odeSeg7_sound.1
    have h2 := segPoly_at_g1 odeSeg6_sound.1 odeSeg6_sound.2.1
    have hg1 : qToR Data.odeSeg7.g0 = 1 / 20 := by norm_num [qToR, Data.odeSeg7]
    have hg2 : qToR Data.odeSeg6.g1 = 1 / 20 := by norm_num [qToR, Data.odeSeg6]
    rw [hg1] at h1; rw [hg2] at h2; rw [h1, h2]; norm_num [Data.odeSeg7, Data.odeSeg6]
  have hx7_init : segPoly Data.odeSeg7 (1 / 20) < x6 (1 / 20) :=
    hk76.trans_lt (hx6_b (1 / 20) (by norm_num [qToR, Data.odeSeg6])).1
  obtain ⟨x7, hx7_l, hx7_s, hx7_b, _, hx7_d, hx7_k, _⟩ :=
    odeSeg_sub_existsUnique odeSeg7_sound hU
      (fun z hz => ⟨by norm_num [qToR, Data.odeSeg7] at hz; linarith [hz.1],
                    by norm_num [qToR, Data.odeSeg7] at hz; linarith [hz.2]⟩)
      (Subset.refl _) (by norm_num [qToR, Data.odeSeg7])
      (by simpa [show ¬ (Data.odeSeg7.dir < 0) by decide, qToR, Data.odeSeg7] using hx7_init)
      (hx6_b (1 / 20) (by norm_num [qToR, Data.odeSeg6])).2
  have hx7_l' : x7 (1 / 20) = x6 (1 / 20) := by
    simpa [show ¬ (Data.odeSeg7.dir < 0) by decide, qToR, Data.odeSeg7] using hx7_l
  have hk87 : segPoly Data.odeSeg8 (1 / 4) ≤ segPoly Data.odeSeg7 (1 / 4) := by
    have h1 := segPoly_at_g0 odeSeg8_sound.1
    have h2 := segPoly_at_g1 odeSeg7_sound.1 odeSeg7_sound.2.1
    have hg1 : qToR Data.odeSeg8.g0 = 1 / 4 := by norm_num [qToR, Data.odeSeg8]
    have hg2 : qToR Data.odeSeg7.g1 = 1 / 4 := by norm_num [qToR, Data.odeSeg7]
    rw [hg1] at h1; rw [hg2] at h2; rw [h1, h2]; norm_num [Data.odeSeg8, Data.odeSeg7]
  have hx8_init : segPoly Data.odeSeg8 (1 / 4) < x7 (1 / 4) :=
    hk87.trans_lt (hx7_b (1 / 4) (by norm_num [qToR, Data.odeSeg7])).1
  obtain ⟨x8, hx8_l, hx8_s, hx8_b, _, hx8_d, hx8_k, _⟩ :=
    odeSeg_sub_existsUnique odeSeg8_sound hU
      (fun z hz => ⟨by norm_num [qToR, Data.odeSeg8] at hz; linarith [hz.1],
                    by norm_num [qToR, Data.odeSeg8] at hz; linarith [hz.2]⟩)
      (Subset.refl _) (by norm_num [qToR, Data.odeSeg8])
      (by simpa [show ¬ (Data.odeSeg8.dir < 0) by decide, qToR, Data.odeSeg8] using hx8_init)
      (hx7_b (1 / 4) (by norm_num [qToR, Data.odeSeg7])).2
  have hx8_l' : x8 (1 / 4) = x7 (1 / 4) := by
    simpa [show ¬ (Data.odeSeg8.dir < 0) by decide, qToR, Data.odeSeg8] using hx8_l
  have hk98 : segPoly Data.odeSeg9 (21 / 50) ≤ segPoly Data.odeSeg8 (21 / 50) := by
    have h1 := segPoly_at_g0 odeSeg9_sound.1
    have h2 := segPoly_at_g1 odeSeg8_sound.1 odeSeg8_sound.2.1
    have hg1 : qToR Data.odeSeg9.g0 = 21 / 50 := by norm_num [qToR, Data.odeSeg9]
    have hg2 : qToR Data.odeSeg8.g1 = 21 / 50 := by norm_num [qToR, Data.odeSeg8]
    rw [hg1] at h1; rw [hg2] at h2; rw [h1, h2]; norm_num [Data.odeSeg9, Data.odeSeg8]
  have hx9_init : segPoly Data.odeSeg9 (21 / 50) < x8 (21 / 50) :=
    hk98.trans_lt (hx8_b (21 / 50) (by norm_num [qToR, Data.odeSeg8])).1
  obtain ⟨x9, hx9_l, hx9_s, hx9_b, _, hx9_d, hx9_k, _⟩ :=
    odeSeg_sub_existsUnique odeSeg9_sound hU
      (fun z hz => ⟨by norm_num [qToR, Data.odeSeg9] at hz; linarith [hz.1],
                    by norm_num [qToR, Data.odeSeg9] at hz; linarith [hz.2]⟩)
      (Subset.refl _) (by norm_num [qToR, Data.odeSeg9])
      (by simpa [show ¬ (Data.odeSeg9.dir < 0) by decide, qToR, Data.odeSeg9] using hx9_init)
      (hx8_b (21 / 50) (by norm_num [qToR, Data.odeSeg8])).2
  have hx9_l' : x9 (21 / 50) = x8 (21 / 50) := by
    simpa [show ¬ (Data.odeSeg9.dir < 0) by decide, qToR, Data.odeSeg9] using hx9_l
  -- 规范化各段端点（用显式等式避免 `-(a/b)` 与 `-a/b` 不一致）
  have hq0a : qToR Data.odeSeg0.g0 = -879 / 1000 := by norm_num [qToR, Data.odeSeg0]
  have hq0b : qToR Data.odeSeg0.g1 = -17 / 20 := by norm_num [qToR, Data.odeSeg0]
  have hq1a : qToR Data.odeSeg1.g0 = -17 / 20 := by norm_num [qToR, Data.odeSeg1]
  have hq1b : qToR Data.odeSeg1.g1 = -41 / 50 := by norm_num [qToR, Data.odeSeg1]
  have hq2a : qToR Data.odeSeg2.g0 = -41 / 50 := by norm_num [qToR, Data.odeSeg2]
  have hq2b : qToR Data.odeSeg2.g1 = -763 / 1000 := by norm_num [qToR, Data.odeSeg2]
  have hq5a : qToR Data.odeSeg5.g0 = -1 / 2 := by norm_num [qToR, Data.odeSeg5]
  have hq5b : qToR Data.odeSeg5.g1 = -1 / 5 := by norm_num [qToR, Data.odeSeg5]
  have hq6a : qToR Data.odeSeg6.g0 = -1 / 5 := by norm_num [qToR, Data.odeSeg6]
  have hq6b : qToR Data.odeSeg6.g1 = 1 / 20 := by norm_num [qToR, Data.odeSeg6]
  have hq7a : qToR Data.odeSeg7.g0 = 1 / 20 := by norm_num [qToR, Data.odeSeg7]
  have hq7b : qToR Data.odeSeg7.g1 = 1 / 4 := by norm_num [qToR, Data.odeSeg7]
  have hq8a : qToR Data.odeSeg8.g0 = 1 / 4 := by norm_num [qToR, Data.odeSeg8]
  have hq8b : qToR Data.odeSeg8.g1 = 21 / 50 := by norm_num [qToR, Data.odeSeg8]
  have hq9a : qToR Data.odeSeg9.g0 = 21 / 50 := by norm_num [qToR, Data.odeSeg9]
  have hq9b : qToR Data.odeSeg9.g1 = 592 / 1000 := by norm_num [qToR, Data.odeSeg9]
  rw [hq0a, hq0b] at hx0_s hx0_b hx0_d hx0_k
  rw [hq1a, hq1b] at hx1_s hx1_b hx1_d hx1_k
  rw [hq2a, hq2b] at hx2_s hx2_b hx2_d hx2_k
  rw [hq5a, hq5b] at hx5_s hx5_b hx5_d hx5_k
  rw [hq6a, hq6b] at hx6_s hx6_b hx6_d hx6_k
  rw [hq7a, hq7b] at hx7_s hx7_b hx7_d hx7_k
  rw [hq8a, hq8b] at hx8_s hx8_b hx8_d hx8_k
  rw [hq9a, hq9b] at hx9_s hx9_b hx9_d hx9_k
  -- 依次拼接后向 4 段：x0s | x1 | x2 | x3
  obtain ⟨h01c, h01d, h01_l, h01_r⟩ := glue_ode_pair (by norm_num) (by norm_num)
    hx0_s.cont hx1_s.cont hx0_s.deriv hx1_s.deriv hx0_r'
  set g01 := fun z => if z ≤ (-17 / 20 : ℝ) then x0s z else x1 z
  obtain ⟨h02c, h02d, h02_l, h02_r⟩ := glue_ode_pair (by norm_num) (by norm_num)
    h01c hx2_s.cont h01d hx2_s.deriv (by rw [h01_r (-41/50) (by norm_num)]; exact hx1_r')
  set g02 := fun z => if z ≤ (-41 / 50 : ℝ) then g01 z else x2 z
  obtain ⟨hLc, hLd, hL_l, hL_r⟩ := glue_ode_pair (by linarith) (by linarith)
    h02c hx3_s.cont h02d hx3_s.deriv (by rw [h02_r (-763/1000) (by norm_num)]; exact hx2_r')
  set gL := fun z => if z ≤ (-763 / 1000 : ℝ) then g02 z else x3 z
  -- 依次拼接前向 6 段：x4 | x5 | x6 | x7 | x8 | x9
  obtain ⟨h45c, h45d, h45_l, h45_r⟩ := glue_ode_pair (by linarith) (by norm_num)
    hx4_s.cont hx5_s.cont hx4_s.deriv hx5_s.deriv hx5_l'.symm
  set g45 := fun z => if z ≤ (-1 / 2 : ℝ) then x4 z else x5 z
  obtain ⟨h46c, h46d, h46_l, h46_r⟩ := glue_ode_pair (by linarith) (by norm_num)
    h45c hx6_s.cont h45d hx6_s.deriv (by rw [h45_r (-1/5) (by norm_num)]; exact hx6_l'.symm)
  set g46 := fun z => if z ≤ (-1 / 5 : ℝ) then g45 z else x6 z
  obtain ⟨h47c, h47d, h47_l, h47_r⟩ := glue_ode_pair (by linarith) (by norm_num)
    h46c hx7_s.cont h46d hx7_s.deriv (by rw [h46_r (1/20) (by norm_num)]; exact hx7_l'.symm)
  set g47 := fun z => if z ≤ (1 / 20 : ℝ) then g46 z else x7 z
  obtain ⟨h48c, h48d, h48_l, h48_r⟩ := glue_ode_pair (by linarith) (by norm_num)
    h47c hx8_s.cont h47d hx8_s.deriv (by rw [h47_r (1/4) (by norm_num)]; exact hx8_l'.symm)
  set g48 := fun z => if z ≤ (1 / 4 : ℝ) then g47 z else x8 z
  obtain ⟨hRc, hRd, hR_l, hR_r⟩ := glue_ode_pair (by linarith) (by norm_num)
    h48c hx9_s.cont h48d hx9_s.deriv (by rw [h48_r (21/50) (by norm_num)]; exact hx9_l'.symm)
  set gR := fun z => if z ≤ (21 / 50 : ℝ) then g48 z else x9 z
  -- 在 -X 处拼接左右两半
  have hmid_eq : gL (-X) = gR (-X) := by
    rw [hL_r (-X) ⟨by linarith, le_rfl⟩, hx3_r',
        hR_l (-X) ⟨le_rfl, by linarith⟩, h48_l (-X) ⟨le_rfl, by linarith⟩,
        h47_l (-X) ⟨le_rfl, by linarith⟩, h46_l (-X) ⟨le_rfl, by linarith⟩,
        h45_l (-X) ⟨le_rfl, by linarith⟩, hx4_l']
  obtain ⟨hAllC, hAllD, hAll_l, hAll_r⟩ := glue_ode_pair (by linarith) (by linarith)
    hLc hRc hLd hRd hmid_eq
  set g := fun z => if z ≤ -X then gL z else gR z
  have hg_eq0 : ∀ z ∈ Icc (-879 / 1000 : ℝ) (-17 / 20), g z = x0s z := fun z hz => by
    rw [hAll_l z ⟨hz.1, by linarith [hz.2]⟩, hL_l z ⟨hz.1, by linarith [hz.2]⟩,
        h02_l z ⟨hz.1, by linarith [hz.2]⟩, h01_l z hz]
  have hg_eq1 : ∀ z ∈ Icc (-17 / 20 : ℝ) (-41 / 50), g z = x1 z := fun z hz => by
    rw [hAll_l z ⟨by linarith [hz.1], by linarith [hz.2]⟩, hL_l z ⟨by linarith [hz.1], by linarith [hz.2]⟩,
        h02_l z ⟨by linarith [hz.1], by linarith [hz.2]⟩, h01_r z hz]
  have hg_eq2 : ∀ z ∈ Icc (-41 / 50 : ℝ) (-763 / 1000), g z = x2 z := fun z hz => by
    rw [hAll_l z ⟨by linarith [hz.1], by linarith [hz.2]⟩, hL_l z ⟨by linarith [hz.1], by linarith [hz.2]⟩,
        h02_r z hz]
  have hg_eq3 : ∀ z ∈ Icc (-763 / 1000 : ℝ) (-X), g z = x3 z := fun z hz => by
    rw [hAll_l z ⟨by linarith [hz.1], hz.2⟩, hL_r z hz]
  have hg_eq4 : ∀ z ∈ Icc (-X) (-1 / 2 : ℝ), g z = x4 z := fun z hz => by
    rw [hAll_r z ⟨hz.1, by linarith [hz.2]⟩, hR_l z ⟨hz.1, by linarith [hz.2]⟩,
        h48_l z ⟨hz.1, by linarith [hz.2]⟩, h47_l z ⟨hz.1, by linarith [hz.2]⟩,
        h46_l z ⟨hz.1, by linarith [hz.2]⟩, h45_l z hz]
  have hg_eq5 : ∀ z ∈ Icc (-1 / 2 : ℝ) (-1 / 5 : ℝ), g z = x5 z := fun z hz => by
    rw [hAll_r z ⟨by linarith [hz.1], by linarith [hz.2]⟩, hR_l z ⟨by linarith [hz.1], by linarith [hz.2]⟩,
        h48_l z ⟨by linarith [hz.1], by linarith [hz.2]⟩, h47_l z ⟨by linarith [hz.1], by linarith [hz.2]⟩,
        h46_l z ⟨by linarith [hz.1], by linarith [hz.2]⟩, h45_r z hz]
  have hg_eq6 : ∀ z ∈ Icc (-1 / 5 : ℝ) (1 / 20 : ℝ), g z = x6 z := fun z hz => by
    rw [hAll_r z ⟨by linarith [hz.1], by linarith [hz.2]⟩, hR_l z ⟨by linarith [hz.1], by linarith [hz.2]⟩,
        h48_l z ⟨by linarith [hz.1], by linarith [hz.2]⟩, h47_l z ⟨by linarith [hz.1], by linarith [hz.2]⟩,
        h46_r z hz]
  have hg_eq7 : ∀ z ∈ Icc (1 / 20 : ℝ) (1 / 4 : ℝ), g z = x7 z := fun z hz => by
    rw [hAll_r z ⟨by linarith [hz.1], by linarith [hz.2]⟩, hR_l z ⟨by linarith [hz.1], by linarith [hz.2]⟩,
        h48_l z ⟨by linarith [hz.1], by linarith [hz.2]⟩, h47_r z hz]
  have hg_eq8 : ∀ z ∈ Icc (1 / 4 : ℝ) (21 / 50 : ℝ), g z = x8 z := fun z hz => by
    rw [hAll_r z ⟨by linarith [hz.1], by linarith [hz.2]⟩, hR_l z ⟨by linarith [hz.1], by linarith [hz.2]⟩,
        h48_r z hz]
  have hg_eq9 : ∀ z ∈ Icc (21 / 50 : ℝ) (592 / 1000 : ℝ), g z = x9 z := fun z hz => by
    rw [hAll_r z ⟨by linarith [hz.1], hz.2⟩, hR_r z hz]
  refine ⟨g, ?_, hAllC, hAllD,
    fun z hz => (hAllD z (Ioo_subset_Icc_self hz)).hasDerivAt (Icc_mem_nhds hz.1 hz.2), ?_,
    fun z hz => by rw [hg_eq0 z hz]; exact ⟨(hx0_b z hz).1, hx0_k z hz⟩,
    fun z hz => by rw [hg_eq1 z hz]; exact ⟨(hx1_b z hz).1, hx1_k z hz⟩,
    fun z hz => by rw [hg_eq2 z hz]; exact ⟨(hx2_b z hz).1, hx2_k z hz⟩,
    fun z hz => by rw [hg_eq3 z hz]; exact ⟨(hx3_b z hz).1, hx3_k z hz⟩,
    fun z hz => by rw [hg_eq4 z hz]; exact ⟨(hx4_b z hz).1, hx4_k z hz⟩,
    fun z hz => by rw [hg_eq5 z hz]; exact ⟨(hx5_b z hz).1, hx5_k z hz⟩,
    fun z hz => by rw [hg_eq6 z hz]; exact ⟨(hx6_b z hz).1, hx6_k z hz⟩,
    fun z hz => by rw [hg_eq7 z hz]; exact ⟨(hx7_b z hz).1, hx7_k z hz⟩,
    fun z hz => by rw [hg_eq8 z hz]; exact ⟨(hx8_b z hz).1, hx8_k z hz⟩,
    fun z hz => by rw [hg_eq9 z hz]; exact ⟨(hx9_b z hz).1, hx9_k z hz⟩⟩
  · rw [hg_eq3 (-X) ⟨by linarith, le_rfl⟩, hx3_r']
  · intro z hz
    have pos_of {seg : Data.OdeSegCert} (hs : SegSound seg)
        (hm : z ∈ Icc (qToR seg.g0) (qToR seg.g1)) : 0 < segPoly seg z := (hs.2.2 hU hm).2.1
    by_cases h0 : z ≤ -17 / 20
    · rw [hg_eq0 z ⟨hz.1, h0⟩]
      exact ⟨(pos_of odeSeg0_sound ⟨by rw [hq0a]; linarith [hz.1], by rw [hq0b]; linarith [h0]⟩).trans
        (hx0_b z ⟨hz.1, h0⟩).1, (hx0_b z ⟨hz.1, h0⟩).2, hx0_d z ⟨hz.1, h0⟩⟩
    · by_cases h1 : z ≤ -41 / 50
      · rw [hg_eq1 z ⟨by linarith, h1⟩]
        exact ⟨(pos_of odeSeg1_sound ⟨by rw [hq1a]; linarith, by rw [hq1b]; linarith [h1]⟩).trans
          (hx1_b z ⟨by linarith, h1⟩).1, (hx1_b z ⟨by linarith, h1⟩).2, hx1_d z ⟨by linarith, h1⟩⟩
      · by_cases h2 : z ≤ -763 / 1000
        · rw [hg_eq2 z ⟨by linarith, h2⟩]
          exact ⟨(pos_of odeSeg2_sound ⟨by rw [hq2a]; linarith, by rw [hq2b]; linarith [h2]⟩).trans
            (hx2_b z ⟨by linarith, h2⟩).1, (hx2_b z ⟨by linarith, h2⟩).2, hx2_d z ⟨by linarith, h2⟩⟩
        · by_cases h3 : z ≤ -X
          · rw [hg_eq3 z ⟨by linarith, h3⟩]
            exact ⟨(pos_of odeSeg3_sound (by constructor <;> (norm_num [qToR, Data.odeSeg3]; linarith))).trans
              (hx3_b z ⟨by linarith, h3⟩).1, (hx3_b z ⟨by linarith, h3⟩).2, hx3_d z ⟨by linarith, h3⟩⟩
          · by_cases h4 : z ≤ -1 / 2
            · rw [hg_eq4 z ⟨by linarith, h4⟩]
              exact ⟨(pos_of odeSeg4_sound (by constructor <;> (norm_num [qToR, Data.odeSeg4]; linarith))).trans
                (hx4_b z ⟨by linarith, h4⟩).1, (hx4_b z ⟨by linarith, h4⟩).2, hx4_d z ⟨by linarith, h4⟩⟩
            · by_cases h5 : z ≤ -1 / 5
              · rw [hg_eq5 z ⟨by linarith, h5⟩]
                exact ⟨(pos_of odeSeg5_sound ⟨by rw [hq5a]; linarith, by rw [hq5b]; linarith [h5]⟩).trans
                  (hx5_b z ⟨by linarith, h5⟩).1, (hx5_b z ⟨by linarith, h5⟩).2, hx5_d z ⟨by linarith, h5⟩⟩
              · by_cases h6 : z ≤ 1 / 20
                · rw [hg_eq6 z ⟨by linarith, h6⟩]
                  exact ⟨(pos_of odeSeg6_sound ⟨by rw [hq6a]; linarith, by rw [hq6b]; linarith [h6]⟩).trans
                    (hx6_b z ⟨by linarith, h6⟩).1, (hx6_b z ⟨by linarith, h6⟩).2, hx6_d z ⟨by linarith, h6⟩⟩
                · by_cases h7 : z ≤ 1 / 4
                  · rw [hg_eq7 z ⟨by linarith, h7⟩]
                    exact ⟨(pos_of odeSeg7_sound ⟨by rw [hq7a]; linarith, by rw [hq7b]; linarith [h7]⟩).trans
                      (hx7_b z ⟨by linarith, h7⟩).1, (hx7_b z ⟨by linarith, h7⟩).2, hx7_d z ⟨by linarith, h7⟩⟩
                  · by_cases h8 : z ≤ 21 / 50
                    · rw [hg_eq8 z ⟨by linarith, h8⟩]
                      exact ⟨(pos_of odeSeg8_sound ⟨by rw [hq8a]; linarith, by rw [hq8b]; linarith [h8]⟩).trans
                        (hx8_b z ⟨by linarith, h8⟩).1, (hx8_b z ⟨by linarith, h8⟩).2, hx8_d z ⟨by linarith, h8⟩⟩
                    · rw [hg_eq9 z ⟨by linarith, hz.2⟩]
                      exact ⟨(pos_of odeSeg9_sound ⟨by rw [hq9a]; linarith, by rw [hq9b]; linarith [hz.2]⟩).trans
                        (hx9_b z ⟨by linarith, hz.2⟩).1, (hx9_b z ⟨by linarith, hz.2⟩).2, hx9_d z ⟨by linarith, hz.2⟩⟩

end

/-! ## 6. 公理审计 -/

#print axioms trilinear_pos_of_corners
#print axioms spSinBounds_sound
#print axioms odeSegCert_sound
#print axioms odeSeg0_sound
#print axioms odeSeg1_sound
#print axioms odeSeg2_sound
#print axioms odeSeg3_sound
#print axioms odeSeg4_sound
#print axioms odeSeg5_sound
#print axioms odeSeg6_sound
#print axioms odeSeg7_sound
#print axioms odeSeg8_sound
#print axioms odeSeg9_sound
#print axioms uniform_odeDen_bound_on_tube
#print axioms tubeSolOn_unique
#print axioms tubeSolOn_gt_lo_forward
#print axioms odeR_existsUnique_forward_of_subsolution
#print axioms odeR_existsUnique_backward_of_subsolution
#print axioms dottie_X_bounds_tight
#print axioms ode_init_lower_bound_tight
#print axioms odeSeg0_existsUnique
#print axioms odeSeg4_existsUnique
#print axioms existsUnique_ode_on_ZDom

end DT.Lean20E

