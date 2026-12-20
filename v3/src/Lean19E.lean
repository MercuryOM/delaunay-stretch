import PathBase

/-!
# Lean19E：急角同曲线换向（《精确上界证明.md》§5，式 (9)–(10)）

本模块在命名空间 `DT.Path19` 下形式化急角入门且左右两侧同时启用曲线分支的情形：
由 `Touching b α g h y v`、`b ≤ π / 2`、左启用 `enableRegion b g y` 与条件 (9)
`g + sin b ≤ 0.46 ∧ -0.72 ≤ h ∧ 0.24 ≤ v` 导出：

1. 接触角恒等式：`b - α = sin b + sin α`、`h + sin α = -(g + sin b)`、`h ≤ -g` 与 `(g - q) + (h + q) = -(b - α)`；
2. 右侧启用：`enableRegion α h v`（含严格界 `-0.72 ≤ h < 0.46`）；
3. 对所有 `q ∈ QDom = [-0.042, 0.042]`：`-q ∈ QDom`、`z = g - q ∈ ZDom = [-0.879, 0.592]`、`z' = h + q ∈ ZOutDom = [-0.762, 0.502]`；
4. 出门 kink（正部修正）严格为零：`-0.763 - (h + q) < 0`，从而 `max 0 (-0.763 - (h + q)) = 0` 且 `Kbar K0 (h + q) = K0 (h + q)`；
5. 在 `0 ≤ U ≤ 1.6` 与性质二（式 (1)）下，调用 `DelaunayLean.ExactUpper.acute_switch_both_curves`
   导出逐 `q ∈ QDom` 的 `F_Dq(b, g, y) ≥ F_D(-q)(α, h, v)`。

边界说明：本模块不做 `Dmin` / `inf` 拼接，也不使用 `sorry`、`admit`、`native_decide` 或自定义公理。
-/

open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section

/-- 急角双曲线条件（《精确上界证明.md》式 (9)）：`θ ≤ 0.46`、`h ≥ -0.72`、`v ≥ 0.24`。 -/
def BothCurveCond (b g h v : ℝ) : Prop :=
  g + sin b ≤ 46 / 100 ∧ -72 / 100 ≤ h ∧ yLo ≤ v

/-- 出门移位角区间（《精确上界证明.md》性质二）：`[-0.762, 0.502]`。 -/
def ZOutDom : Set ℝ := Icc (-762 / 1000 : ℝ) (502 / 1000)

/-- 性质二（《精确上界证明.md》式 (1)）的显式陈述。 -/
def Prop2 (U : ℝ) (K0 : ℝ → ℝ) : Prop :=
  ∀ b α z z' : ℝ,
    0 < b → b ≤ π / 2 →
    0 < α → α < b →
    α + sin α = b - sin b →
    z + z' = -(b - α) →
    z ∈ ZDom → z' ∈ ZOutDom →
    F_0 U K0 b z + (38 / 10 : ℝ) * sin b * max 0 (-763 / 1000 - z) ≥ F_0 U K0 α z'

/-! ## 1. 接触几何与移位恒等式 -/

theorem touching_delta_eq {b α g h y v : ℝ} (hT : Touching b α g h y v) :
    b - α = sin b + sin α := by
  linarith [hT.root]

theorem touching_phase_neg {b α g h y v : ℝ} (hT : Touching b α g h y v) :
    h + sin α = -(g + sin b) := by
  linarith [hT.angle, hT.root]

theorem touching_h_le_neg_g {b α g h y v : ℝ} (hT : Touching b α g h y v) :
    h ≤ -g := by
  linarith [hT.angle, hT.lt]

theorem touching_z_sum {b α g h y v : ℝ} (hT : Touching b α g h y v) (q : ℝ) :
    (g - q) + (h + q) = -(b - α) := by
  linarith [hT.angle]

theorem neg_mem_QDom {q : ℝ} (hq : q ∈ QDom) : -q ∈ QDom := by
  unfold QDom at hq ⊢
  exact ⟨by linarith [hq.2], by linarith [hq.1]⟩

/-! ## 2. 由左启用 + (9) 导出右启用 -/

theorem acute_both_sin_alpha_pos {b α g h y v : ℝ}
    (hT : Touching b α g h y v) (hb : b ≤ π / 2) :
    0 < sin α :=
  Real.sin_pos_of_pos_of_lt_pi hT.right.1 (by linarith [hT.lt, hb, Real.pi_pos])

theorem acute_both_h_bounds {b α g h y v : ℝ}
    (hT : Touching b α g h y v) (hb : b ≤ π / 2)
    (henL : enableRegion b g y) (h9 : BothCurveCond b g h v) :
    -72 / 100 ≤ h ∧ h < 46 / 100 := by
  have hphase : h + sin α = -(g + sin b) := touching_phase_neg hT
  have hsin_pos : 0 < sin α := acute_both_sin_alpha_pos hT hb
  have hθ_lo : (-46 / 100 : ℝ) ≤ g + sin b := by
    simpa [θLo] using henL.2.2.2
  exact ⟨h9.2.1, by linarith⟩

theorem acute_both_enable_right {b α g h y v : ℝ}
    (hT : Touching b α g h y v) (hb : b ≤ π / 2)
    (henL : enableRegion b g y) (h9 : BothCurveCond b g h v) :
    enableRegion α h v := by
  have hphase : h + sin α = -(g + sin b) := touching_phase_neg hT
  obtain ⟨hh_lo, hh_hi⟩ := acute_both_h_bounds hT hb henL h9
  unfold enableRegion gLo gHi θLo at *
  refine ⟨by linarith, by linarith, h9.2.2, ?_⟩
  linarith [h9.1]

/-! ## 3. 对所有 `q ∈ QDom` 的 `z, z'` 范围与出门 kink 为零 -/

theorem acute_both_z_mem_ZDom {b g y q : ℝ}
    (henL : enableRegion b g y) (hq : q ∈ QDom) :
    g - q ∈ ZDom :=
  sub_mem_ZDom ⟨henL.1, henL.2.1⟩ hq

theorem acute_both_z'_mem_ZOutDom {b α g h y v q : ℝ}
    (hT : Touching b α g h y v) (hb : b ≤ π / 2)
    (henL : enableRegion b g y) (h9 : BothCurveCond b g h v) (hq : q ∈ QDom) :
    h + q ∈ ZOutDom := by
  obtain ⟨hh_lo, hh_hi⟩ := acute_both_h_bounds hT hb henL h9
  unfold QDom qMax at hq
  unfold ZOutDom
  exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

theorem acute_both_out_kink_arg_neg {b g h v q : ℝ}
    (h9 : BothCurveCond b g h v) (hq : q ∈ QDom) :
    -763 / 1000 - (h + q) < 0 := by
  unfold QDom qMax at hq
  linarith [h9.2.1, hq.1]

theorem acute_both_out_kink_zero {b g h v q : ℝ}
    (h9 : BothCurveCond b g h v) (hq : q ∈ QDom) :
    max (0 : ℝ) (-763 / 1000 - (h + q)) = 0 :=
  max_eq_left (acute_both_out_kink_arg_neg h9 hq).le

theorem acute_both_out_kink_zero_neg_q {b g h v q : ℝ}
    (h9 : BothCurveCond b g h v) (hq : q ∈ QDom) :
    max (0 : ℝ) (-763 / 1000 - (h - -q)) = 0 := by
  have hsub : -763 / 1000 - (h - -q) = -763 / 1000 - (h + q) := by ring
  rw [hsub]
  exact acute_both_out_kink_zero h9 hq

theorem acute_both_out_Kbar_eq {b g h v q : ℝ} {K0 : ℝ → ℝ}
    (h9 : BothCurveCond b g h v) (hq : q ∈ QDom) :
    Kbar K0 (h + q) = K0 (h + q) := by
  unfold Kbar
  rw [acute_both_out_kink_zero h9 hq]
  ring

/-! ## 4. 逐 `q` 急角双曲线换向不等式（调用 `acute_switch_both_curves`） -/

theorem acute_both_switch_pointwise {U b α g h y v q : ℝ} {K0 : ℝ → ℝ}
    (hT : Touching b α g h y v)
    (hb : b ≤ π / 2)
    (henL : enableRegion b g y)
    (h9 : BothCurveCond b g h v)
    (hU0 : 0 ≤ U) (hU1 : U ≤ 16 / 10)
    (hprop2 : Prop2 U K0)
    (hq : q ∈ QDom) :
    F_K U (fun _ g' y' => D_q U K0 q g' y') b g y ≥
      F_K U (fun _ g' y' => D_q U K0 (-q) g' y') α h v := by
  have hz : g - q ∈ ZDom := acute_both_z_mem_ZDom henL hq
  have hz' : h + q ∈ ZOutDom := acute_both_z'_mem_ZOutDom hT hb henL h9 hq
  have hkink : -763 / 1000 - (h + q) ≤ 0 := (acute_both_out_kink_arg_neg h9 hq).le
  have hg1 : g ≤ 55 / 100 := by simpa [gHi] using henL.2.1
  have hh1 : h ≤ -g := touching_h_le_neg_g hT
  have hp2 :
      F_0 U K0 b (g - q) + (38 / 10 : ℝ) * sin b * max 0 (-763 / 1000 - (g - q)) ≥
        F_0 U K0 α (h + q) :=
    hprop2 b α (g - q) (h + q)
      hT.left.1 hb hT.right.1 hT.lt hT.root (touching_z_sum hT q) hz hz'
  exact acute_switch_both_curves
    hT.angle hT.right.1.le hT.lt.le hb
    hT.left.2.2.1.le hg1 hT.right.2.2.1.le hh1
    hU0 hU1 hT.inv hkink hp2

/-- E 组总成定理：一次给出右启用、全部 `q ∈ QDom` 的 `z, z'` 范围、出门 kink 为零及逐 `q` 换向比较（不做 `inf` 拼接）。 -/
theorem acute_both_curves_bundle {U b α g h y v : ℝ} {K0 : ℝ → ℝ}
    (hT : Touching b α g h y v)
    (hb : b ≤ π / 2)
    (henL : enableRegion b g y)
    (h9 : BothCurveCond b g h v)
    (hU0 : 0 ≤ U) (hU1 : U ≤ 16 / 10)
    (hprop2 : Prop2 U K0) :
    enableRegion α h v ∧
    (∀ q ∈ QDom, -q ∈ QDom) ∧
    (∀ q ∈ QDom, g - q ∈ ZDom ∧ h + q ∈ ZOutDom) ∧
    (∀ q ∈ QDom, max (0 : ℝ) (-763 / 1000 - (h + q)) = 0 ∧ Kbar K0 (h + q) = K0 (h + q)) ∧
    (∀ q ∈ QDom,
      F_K U (fun _ g' y' => D_q U K0 q g' y') b g y ≥
        F_K U (fun _ g' y' => D_q U K0 (-q) g' y') α h v) := by
  refine ⟨acute_both_enable_right hT hb henL h9, ?_, ?_, ?_, ?_⟩
  · intro q hq; exact neg_mem_QDom hq
  · intro q hq
    exact ⟨acute_both_z_mem_ZDom henL hq, acute_both_z'_mem_ZOutDom hT hb henL h9 hq⟩
  · intro q hq
    exact ⟨acute_both_out_kink_zero h9 hq, acute_both_out_Kbar_eq h9 hq⟩
  · intro q hq
    exact acute_both_switch_pointwise hT hb henL h9 hU0 hU1 hprop2 hq

/-! ## 公理审计 -/

#print axioms touching_delta_eq
#print axioms touching_phase_neg
#print axioms touching_h_le_neg_g
#print axioms touching_z_sum
#print axioms neg_mem_QDom
#print axioms acute_both_sin_alpha_pos
#print axioms acute_both_h_bounds
#print axioms acute_both_enable_right
#print axioms acute_both_z_mem_ZDom
#print axioms acute_both_z'_mem_ZOutDom
#print axioms acute_both_out_kink_arg_neg
#print axioms acute_both_out_kink_zero
#print axioms acute_both_out_kink_zero_neg_q
#print axioms acute_both_out_Kbar_eq
#print axioms acute_both_switch_pointwise
#print axioms acute_both_curves_bundle

end
end DT.Path19
