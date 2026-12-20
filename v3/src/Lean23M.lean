import Mixed22

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open scoped RealInnerProductSpace Classical

namespace DT.Lean23M
noncomputable section

set_option maxRecDepth 4096

/-! ## 1. 真实轨线坐标与标签的 Frame 恒等式 -/

/-- 由 `Mx, My, rho` 与真实法向 `sin z, cos z` 精确表示左右轨坐标（无需 `p.s.c z`）。 -/
lemma rail_coords_of_frame {p : Plan} {z : ℝ} (m : z ∈ times p.X) :
    p.s.rail 1 z 0 = Mx p z - rho p z * sin z ∧
    p.s.rail 1 z 1 = My p z + rho p z * cos z ∧
    p.s.rail (-1) z 0 = Mx p z + rho p z * sin z ∧
    p.s.rail (-1) z 1 = My p z - rho p z * cos z := by
  have k : z ∈ Icc p.s.lo p.s.hi := Ioo_subset_Icc_self (valid m)
  have hx : p.s.x z ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [p.s.hx_lo z k], by linarith [p.s.hx_hi z k]⟩
  obtain ⟨ht0, ht1⟩ := DT.Lean20D.rail_top_coords p.s z hx
  obtain ⟨hb0, hb1⟩ := DT.Lean20D.rail_bot_coords p.s z hx
  obtain ⟨hO0, hO1⟩ := center m
  have hc : sqrt (1 - p.s.x z ^ 2) = p.s.c z := rfl
  rw [hc] at ht0 ht1 hb0 hb1
  rw [hO0] at ht0 hb0
  rw [hO1] at ht1 hb1
  unfold rho at *
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- 以 `(x, y, label)` 三元组形式构造任意 `Frame` 与参数区间 `iv` 上的上轨（`σ = 1`）包围。 -/
def upperIvOf (f : Frame) (iv : Iv) : Iv × Iv × Iv :=
  (f.a.sub (f.r.mul (Iv.sinMacNeg iv)),
   f.b.add (f.r.mul (Iv.cosMac iv)),
   f.l.add f.r)

/-- 以 `(x, y, label)` 三元组形式构造任意 `Frame` 与参数区间 `iv` 上的下轨（`σ = -1`）包围。 -/
def lowerIvOf (f : Frame) (iv : Iv) : Iv × Iv × Iv :=
  (f.a.add (f.r.mul (Iv.sinMacNeg iv)),
   f.b.sub (f.r.mul (Iv.cosMac iv)),
   f.l.sub f.r)

/-- 第 `i` 段窗口参数区间 `iv` 上的上轨（`σ = 1`, 标签 `p.u`）包围三元组 `(x, y, label)`。 -/
def upperIv (i : ℕ) (iv : Iv) : Iv × Iv × Iv :=
  upperIvOf (frame i iv) iv

/-- 第 `i` 段窗口参数区间 `iv` 上的下轨（`σ = -1`, 标签 `p.v`）包围三元组 `(x, y, label)`。 -/
def lowerIv (i : ℕ) (iv : Iv) : Iv × Iv × Iv :=
  lowerIvOf (frame i iv) iv

/-- 统一左右轨包围三元组接口：`top = true` 为上轨 (`σ = 1`, `p.u`)，`top = false` 为下轨 (`σ = -1`, `p.v`)。 -/
def railIv (top : Bool) (i : ℕ) (iv : Iv) : Iv × Iv × Iv :=
  if top then upperIv i iv else lowerIv i iv

/-- 对任意持有 `f.Holds p z` 的 `Frame`，推出上轨三元组的真实 `Iv.mem`。 -/
lemma upper_mem_of_frame {p : Plan} {z : ℝ} {iv : Iv} {f : Frame}
    (m : z ∈ times p.X) (hf : f.Holds p z) (hz : iv.mem z) :
    (upperIvOf f iv).1.mem (p.s.rail 1 z 0) ∧
    (upperIvOf f iv).2.1.mem (p.s.rail 1 z 1) ∧
    (upperIvOf f iv).2.2.mem (p.u z) := by
  have hz_np : z ≤ 0 := by linarith [m.2]
  have hs : (Iv.sinMacNeg iv).mem (sin z) := Iv.mem_sinMacNeg hz_np hz
  have hc : (Iv.cosMac iv).mem (cos z) := Iv.mem_cosMac hz
  obtain ⟨ht0, ht1, _, _⟩ := rail_coords_of_frame m
  obtain ⟨hu, _⟩ := labels m
  rw [ht0, ht1, hu]
  exact ⟨Iv.mem_sub hf.2.2.1 (Iv.mem_mul hf.1 hs),
    Iv.mem_add hf.2.2.2 (Iv.mem_mul hf.1 hc),
    Iv.mem_add hf.2.1 hf.1⟩

/-- 对任意持有 `f.Holds p z` 的 `Frame`，推出下轨三元组的真实 `Iv.mem`。 -/
lemma lower_mem_of_frame {p : Plan} {z : ℝ} {iv : Iv} {f : Frame}
    (m : z ∈ times p.X) (hf : f.Holds p z) (hz : iv.mem z) :
    (lowerIvOf f iv).1.mem (p.s.rail (-1) z 0) ∧
    (lowerIvOf f iv).2.1.mem (p.s.rail (-1) z 1) ∧
    (lowerIvOf f iv).2.2.mem (p.v z) := by
  have hz_np : z ≤ 0 := by linarith [m.2]
  have hs : (Iv.sinMacNeg iv).mem (sin z) := Iv.mem_sinMacNeg hz_np hz
  have hc : (Iv.cosMac iv).mem (cos z) := Iv.mem_cosMac hz
  obtain ⟨_, _, hb0, hb1⟩ := rail_coords_of_frame m
  obtain ⟨_, hv⟩ := labels m
  rw [hb0, hb1, hv]
  exact ⟨Iv.mem_add hf.2.2.1 (Iv.mem_mul hf.1 hs),
    Iv.mem_sub hf.2.2.2 (Iv.mem_mul hf.1 hc),
    Iv.mem_sub hf.2.1 hf.1⟩

/-- 主定理（上轨）：对任意 `i < 16`、`z ∈ times p.X`、`Window i z`、`iv.mem z`，
    `upperIv i iv` 覆盖整个区间上的上轨坐标 `(p.s.rail 1 z 0, p.s.rail 1 z 1)` 与标签 `p.u z`。 -/
theorem upperIv_mem {p : Plan} {i : ℕ} {z : ℝ} {iv : Iv}
    (hi : i < 16) (m : z ∈ times p.X) (hw : DT.Radial21.Window i z) (hz : iv.mem z) :
    (upperIv i iv).1.mem (p.s.rail 1 z 0) ∧
    (upperIv i iv).2.1.mem (p.s.rail 1 z 1) ∧
    (upperIv i iv).2.2.mem (p.u z) :=
  upper_mem_of_frame m (frame_ok hi m hw hz) hz

/-- 主定理（下轨）：对任意 `i < 16`、`z ∈ times p.X`、`Window i z`、`iv.mem z`，
    `lowerIv i iv` 覆盖整个区间上的下轨坐标 `(p.s.rail (-1) z 0, p.s.rail (-1) z 1)` 与标签 `p.v z`。 -/
theorem lowerIv_mem {p : Plan} {i : ℕ} {z : ℝ} {iv : Iv}
    (hi : i < 16) (m : z ∈ times p.X) (hw : DT.Radial21.Window i z) (hz : iv.mem z) :
    (lowerIv i iv).1.mem (p.s.rail (-1) z 0) ∧
    (lowerIv i iv).2.1.mem (p.s.rail (-1) z 1) ∧
    (lowerIv i iv).2.2.mem (p.v z) :=
  lower_mem_of_frame m (frame_ok hi m hw hz) hz

/-- 统一主定理：`railIv top i iv` 同时覆盖左右轨 `(x, y, label)` 三个 `Iv.mem`。 -/
theorem railIv_mem {p : Plan} (top : Bool) {i : ℕ} {z : ℝ} {iv : Iv}
    (hi : i < 16) (m : z ∈ times p.X) (hw : DT.Radial21.Window i z) (hz : iv.mem z) :
    (railIv top i iv).1.mem (p.s.rail (if top then 1 else -1) z 0) ∧
    (railIv top i iv).2.1.mem (p.s.rail (if top then 1 else -1) z 1) ∧
    (railIv top i iv).2.2.mem (if top then p.u z else p.v z) := by
  cases top
  · simpa [railIv] using lowerIv_mem hi m hw hz
  · simpa [railIv] using upperIv_mem hi m hw hz

/-! ## 2. `G`、`H` 处字面量紧 `Iv` 锚定与 `p.u p.G`, `p.v p.G`, `p.hw`, `p.L` 全局常数有理界 -/

/-- `intervalG` 处 `rho` 与 `Ht` 的字面量紧 `Iv` 界（由 `frame 15 intervalG` 一次收紧）。 -/
def rhoGTightIv : Iv := ⟨38646888821000000000, 38646888895000000000⟩
def lGTightIv : Iv := ⟨126767737521000000000, 126767737736000000000⟩

/-- `intervalH` 处 `rho` 与 `Ht` 的字面量紧 `Iv` 界（由 `frame 11 intervalH` 一次收紧）。 -/
def rhoHTightIv : Iv := ⟨46860632574000000000, 46860632601000000000⟩
def lHTightIv : Iv := ⟨116506612641000000000, 116506612800000000000⟩

lemma rhoG_tight_mem (p : Plan) : rhoGTightIv.mem (rho p p.G) :=
  Iv.mem_mono (frameG p).1 (by decide) (by decide)

lemma lG_tight_mem (p : Plan) : lGTightIv.mem (Ht p p.G) :=
  Iv.mem_mono (frameG p).2.1 (by decide) (by decide)

lemma rhoH_tight_mem (p : Plan) : rhoHTightIv.mem (rho p p.H) :=
  Iv.mem_mono (frameH p).1 (by decide) (by decide)

lemma lH_tight_mem (p : Plan) : lHTightIv.mem (Ht p p.H) :=
  Iv.mem_mono (frameH p).2.1 (by decide) (by decide)

/-- `p.B` 的超紧 `Iv` 界（复用 `DT.Lean20A.ideal_root_tight`）。 -/
def intervalB : Iv := ⟨BBZ - DT.Lean20A.rBZ, BBZ + DT.Lean20A.rBZ⟩

lemma b_tight_mem (p : Plan) : intervalB.mem p.B := by
  obtain ⟨_, hb, _, _, _⟩ := DT.Lean20A.ideal_root_tight p.ideal
  rw [abs_le] at hb
  unfold BBR DT.Lean20A.rBR at hb
  simp only [Iv.mem, intervalB, Int.cast_sub, Int.cast_add, sub_div, add_div]
  constructor <;> linarith [hb.1, hb.2]

/-- `p.u p.G`、`p.v p.G`、`p.v p.H` 的全局常数有理 `Iv` 界（宽度均 `< 10^{-8}`）。 -/
def uGIv : Iv := ⟨165414626300000000000, 165414626700000000000⟩
def vGIv : Iv := ⟨88120848600000000000, 88120849000000000000⟩
def vHIv : Iv := ⟨69645980000000000000, 69645980300000000000⟩

/-- `p.R`、`p.hw`、`p.L` 的全局常数有理 `Iv` 界（宽度均 `< 5 × 10^{-8} < 10^{-7}`）。 -/
def RIv : Iv := ⟨59134618800000000000, 59134621900000000000⟩
def hwIv : Iv := ⟨168886306300000000000, 168886311400000000000⟩
def LIv : Iv := ⟨169098612200000000000, 169098615300000000000⟩

theorem uG_mem (p : Plan) : uGIv.mem (p.u p.G) := by
  have hu : p.u p.G = Ht p p.G + rho p p.G := (labels (goodG p).1).1
  rw [hu]
  exact Iv.mem_mono (Iv.mem_add (lG_tight_mem p) (rhoG_tight_mem p)) (by decide) (by decide)

theorem vG_mem (p : Plan) : vGIv.mem (p.v p.G) := by
  have hv : p.v p.G = Ht p p.G - rho p p.G := (labels (goodG p).1).2
  rw [hv]
  exact Iv.mem_mono (Iv.mem_sub (lG_tight_mem p) (rhoG_tight_mem p)) (by decide) (by decide)

theorem vH_mem (p : Plan) : vHIv.mem (p.v p.H) := by
  have hv : p.v p.H = Ht p p.H - rho p p.H := (labels (goodH p).1).2
  rw [hv]
  exact Iv.mem_mono (Iv.mem_sub (lH_tight_mem p) (rhoH_tight_mem p)) (by decide) (by decide)

theorem R_mem (p : Plan) : RIv.mem p.R := by
  have hR : p.R = rho p p.G / sin p.B := by
    unfold Plan.R swR switchRadius rho; rfl
  rw [hR]
  have hsb : DT.Lean20C.sinBIv.mem (sin p.B) := DT.Lean20C.sin_B_mem_of_ideal p.ideal
  exact Iv.mem_mono (Iv.mem_div_of_pos (by decide) (rhoG_tight_mem p) hsb) (by decide) (by decide)

theorem hw_mem (p : Plan) : hwIv.mem p.hw := by
  have hhw : p.hw = p.v p.G + (2 * p.R) * (p.B - p.α) := by
    unfold Plan.hw switchExitLabel; ring
  rw [hhw]
  have h2 : (Iv.ofIntScaled (2 * S)).mem (2 : ℝ) := by
    simp only [Iv.mem, Iv.ofIntScaled, Int.cast_mul, Int.cast_ofNat]
    change 2 * SR / SR ≤ 2 ∧ 2 ≤ 2 * SR / SR
    rw [mul_div_cancel_right₀ 2 SR_ne]
    exact ⟨le_rfl, le_rfl⟩
  have hα : aTIv.mem p.α := p.ideal.sel.stat.2.2.2.2.2.2.2.2.1
  have hterm := Iv.mem_add (vG_mem p) (Iv.mem_mul (Iv.mem_mul h2 (R_mem p)) (Iv.mem_sub (b_tight_mem p) hα))
  exact Iv.mem_mono hterm (by decide) (by decide)

theorem L_mem (p : Plan) : LIv.mem p.L := by
  have hL : p.L = (p.u p.G - p.k * p.v p.H) / (1 - p.k) := by
    unfold Plan.L valStar glueFixedLabel Plan.u Plan.v Plan.k Plan.H; rfl
  rw [hL]
  have h1 : (Iv.ofIntScaled S).mem (1 : ℝ) := by
    simp only [Iv.mem, Iv.ofIntScaled]
    change SR / SR ≤ 1 ∧ 1 ≤ SR / SR
    rw [div_self SR_ne]
    exact ⟨le_rfl, le_rfl⟩
  have hk : DT.Lean20C.scaleIv.mem p.k := DT.Lean20C.scale_mem_of_ideal p.ideal
  have hnum := Iv.mem_sub (uG_mem p) (Iv.mem_mul hk (vH_mem p))
  have hden := Iv.mem_sub h1 hk
  exact Iv.mem_mono (Iv.mem_div_of_pos (by decide) hnum hden) (by decide) (by decide)

/-! ### 简洁有理十进制界（分母 `10^8`）及显式宽度 `≤ 10^{-7}` 定理 -/

/-- `p.u p.G` 的全局常数有理界：`[1.65414626, 1.65414627]`，宽度 `10^{-8} ≤ 10^{-7}`。 -/
theorem uG_rational_bounds (p : Plan) :
    (165414626 : ℝ) / 10 ^ 8 ≤ p.u p.G ∧ p.u p.G ≤ (165414627 : ℝ) / 10 ^ 8 ∧
    ((165414627 : ℝ) / 10 ^ 8 - (165414626 : ℝ) / 10 ^ 8) ≤ (1 : ℝ) / 10 ^ 7 := by
  have h := uG_mem p
  refine ⟨le_trans (by unfold uGIv SR S; norm_num) h.1,
          le_trans h.2 (by unfold uGIv SR S; norm_num),
          by norm_num⟩

/-- `p.v p.G` 的全局常数有理界：`[0.88120848, 0.88120849]`，宽度 `10^{-8} ≤ 10^{-7}`。 -/
theorem vG_rational_bounds (p : Plan) :
    (88120848 : ℝ) / 10 ^ 8 ≤ p.v p.G ∧ p.v p.G ≤ (88120849 : ℝ) / 10 ^ 8 ∧
    ((88120849 : ℝ) / 10 ^ 8 - (88120848 : ℝ) / 10 ^ 8) ≤ (1 : ℝ) / 10 ^ 7 := by
  have h := vG_mem p
  refine ⟨le_trans (by unfold vGIv SR S; norm_num) h.1,
          le_trans h.2 (by unfold vGIv SR S; norm_num),
          by norm_num⟩

/-- `p.v p.H` 的全局常数有理界：`[0.69645980, 0.69645981]`，宽度 `10^{-8} ≤ 10^{-7}`。 -/
theorem vH_rational_bounds (p : Plan) :
    (69645980 : ℝ) / 10 ^ 8 ≤ p.v p.H ∧ p.v p.H ≤ (69645981 : ℝ) / 10 ^ 8 ∧
    ((69645981 : ℝ) / 10 ^ 8 - (69645980 : ℝ) / 10 ^ 8) ≤ (1 : ℝ) / 10 ^ 7 := by
  have h := vH_mem p
  refine ⟨le_trans (by unfold vHIv SR S; norm_num) h.1,
          le_trans h.2 (by unfold vHIv SR S; norm_num),
          by norm_num⟩

/-- `p.hw` 的全局常数有理界：`[1.68886306, 1.68886312]`，宽度 `6 × 10^{-8} ≤ 10^{-7}`。 -/
theorem hw_rational_bounds (p : Plan) :
    (168886306 : ℝ) / 10 ^ 8 ≤ p.hw ∧ p.hw ≤ (168886312 : ℝ) / 10 ^ 8 ∧
    ((168886312 : ℝ) / 10 ^ 8 - (168886306 : ℝ) / 10 ^ 8) ≤ (1 : ℝ) / 10 ^ 7 := by
  have h := hw_mem p
  refine ⟨le_trans (by unfold hwIv SR S; norm_num) h.1,
          le_trans h.2 (by unfold hwIv SR S; norm_num),
          by norm_num⟩

/-- `p.L` 的全局常数有理界：`[1.69098612, 1.69098616]`，宽度 `4 × 10^{-8} ≤ 10^{-7}`。 -/
theorem L_rational_bounds (p : Plan) :
    (169098612 : ℝ) / 10 ^ 8 ≤ p.L ∧ p.L ≤ (169098616 : ℝ) / 10 ^ 8 ∧
    ((169098616 : ℝ) / 10 ^ 8 - (169098612 : ℝ) / 10 ^ 8) ≤ (1 : ℝ) / 10 ^ 7 := by
  have h := L_mem p
  refine ⟨le_trans (by unfold LIv SR S; norm_num) h.1,
          le_trans h.2 (by unfold LIv SR S; norm_num),
          by norm_num⟩

/-- 合并接口：同时给出 `p.u p.G`, `p.v p.G`, `p.hw`, `p.L` 宽度均 `≤ 10^{-7}` 的全局常数有理界。 -/
theorem global_label_bounds (p : Plan) :
    (165414626 : ℝ) / 10 ^ 8 ≤ p.u p.G ∧ p.u p.G ≤ (165414627 : ℝ) / 10 ^ 8 ∧
    (88120848 : ℝ) / 10 ^ 8 ≤ p.v p.G ∧ p.v p.G ≤ (88120849 : ℝ) / 10 ^ 8 ∧
    (168886306 : ℝ) / 10 ^ 8 ≤ p.hw ∧ p.hw ≤ (168886312 : ℝ) / 10 ^ 8 ∧
    (169098612 : ℝ) / 10 ^ 8 ≤ p.L ∧ p.L ≤ (169098616 : ℝ) / 10 ^ 8 := by
  obtain ⟨u1, u2, _⟩ := uG_rational_bounds p
  obtain ⟨v1, v2, _⟩ := vG_rational_bounds p
  obtain ⟨h1, h2, _⟩ := hw_rational_bounds p
  obtain ⟨l1, l2, _⟩ := L_rational_bounds p
  exact ⟨u1, u2, v1, v2, h1, h2, l1, l2⟩

#print axioms rail_coords_of_frame
#print axioms upperIv_mem
#print axioms lowerIv_mem
#print axioms railIv_mem
#print axioms uG_mem
#print axioms vG_mem
#print axioms vH_mem
#print axioms R_mem
#print axioms hw_mem
#print axioms L_mem
#print axioms global_label_bounds

end
end DT.Lean23M
