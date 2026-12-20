import Lean23K
import Lean23M
import Lean23N

/-!
# Lean24H：保护射线 `p.rw0`、`p.rp0`、`p.rr0` 对 `range p.extra` 的 `Tiles` 完整证明

命名空间：`DT.Lean24H`
交付目录：`scratch/Lean24H`
依赖：`import Lean23K`、`import Lean23M`、`import Lean23N`

## 主要结论

对任意 `p : Plan`，在真实挡点集 `p.pool` 下完整闭合全部三条保护射线与 6 个辅助点 `range p.extra`
之间的 `Tiles` 关系（涵盖每条射线的基点/根点、有限前缀与全部无穷尾部）：

1. **`rw0_tiles_extra : Tiles p.built p.pool (range p.extra) p.rw0`**
   - 归一化坐标 `(p.W, p.hw, p.m)` 下 `rw0` 与 `extra` 完全不依赖 `p` 的数值误差。
   - 根点 `p.exitSite` 与 `l = 1`：全部 6 个 `extra` 点经 `checkDistZ`（精确无除法整数区间）直接满足 `|Δh| ≤ dist`。
   - `l = 0`：
     - `i = 0`（距离-标签差约 `-0.013868 * p.m`）：由真实挡点 `p.extra 1, p.extra 4 ∈ p.pool` 通过 `checkFourZ` 严格阻挡。
     - `i ∈ {1, 2, 3, 4, 5}`（含紧对 `(0, 4)`，间隙 `+1.926e-4`）：全部经 `checkDistZ` 直接满足 `|Δh| ≤ dist`。
   - 无穷尾部 `l ≥ 2`：由三角不等式与 `|coeffW0 l| ≤ 0.05` 统一闭合（`(1 + 0.05) * 0.381308 / 1.18^2 < 0.38`）。

2. **`rp0_tiles_extra : Tiles p.built p.pool (range p.extra) p.rp0`**
   - 利用 `Frames21.frameG`、`Frames21.frameH`、`Lean23M.upperIv`/`lowerIv`、`Lean20C.scaleIv`、
     `Lean23M.uG_mem`/`hw_mem`/`L_mem` 与精确相消恒等式 `p.Y - p.W = p.k • conjY (p.T - ptH)`、`p.m = p.k * dist p.T ptH`，
     导出归一化 `Y = p.rep 1 p.topSite` 的超紧 `Box` 包围（坐标宽 `< 5e-7`，标签宽 `< 1.2e-4`）。
   - 根点与前缀 `l = 0, 1, 2, 3, 4`（共 36 对，含最紧对 `(0, 4)`）：全部经 `checkDistZ` 直接满足 `|Δh| ≤ dist`。
   - 无穷尾部 `l ≥ 5`：由三角不等式与 `|coeffP0 l| ≤ 0.37` 统一闭合（`(1 + 0.37) * 0.329266 / 1.18^5 < 0.205`）。

3. **`rr0_tiles_extra : Tiles p.built p.pool (range p.extra) p.rr0`**
   - 导出归一化 `B2 = p.rep 2 p.botSite` 的紧 `Box` 包围（坐标宽 `< 7e-5`，标签宽 `< 1.2e-4`）。
   - 对 `i ∈ {0, 1, 2, 3, 5}`：整条射线（基点 `B2` 与全部 `l : ℕ`）由三角不等式与 `|coeffR0 l| ≤ 0.36` 一次性闭合（`(1 + 0.36) * 0.02 = 0.0272 < 0.35`）。
   - 对 `i = 4`：整条射线线段 `B2 + [0, 0.02] • unitVec (-0.938)`（基点 `B2` 与全部 `l : ℕ`）被真实挡点
     `p.extra 0 ∈ p.pool` 与 `guard (p.rep 1 p.topSite) (-0.971) (0.329266 * p.m) coeffP0 0 ∈ p.pool`
     通过单次 `checkFourZ` 统一严格阻挡。

零 `sorry`、零 `admit`、零 `native_decide`、零自定义公理。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23K DT.Lean23M DT.Lean23N
open scoped RealInnerProductSpace Classical

namespace DT.Lean24H

set_option maxRecDepth 4096

/-! ## 第零部分：可计算常数表与包围盒（置於 `noncomputable section` 之外以支持内核 `decide`） -/

/-- `extraZ i` 横坐标乘以 `10 ^ 6` 的精确整数值（可计算副本）。 -/
def exX6 (i : Fin 6) : ℤ :=
  match i with
  | ⟨0, _⟩ => 1125559
  | ⟨1, _⟩ => 1962016
  | ⟨2, _⟩ => 2591740
  | ⟨3, _⟩ => 3333759
  | ⟨4, _⟩ => 751379
  | ⟨5, _⟩ => 6000000

/-- `extraZ i` 纵坐标乘以 `10 ^ 6` 的精确整数值（可计算副本）。 -/
def exY6 (i : Fin 6) : ℤ :=
  match i with
  | ⟨0, _⟩ => 475346
  | ⟨1, _⟩ => -124644
  | ⟨2, _⟩ => 751475
  | ⟨3, _⟩ => -1292054
  | ⟨4, _⟩ => 321784
  | ⟨5, _⟩ => 120000

/-- `extraSlope i` 乘以 `10 ^ 17` 的精确整数值（可计算副本）。 -/
def exH17 (i : Fin 6) : ℤ :=
  match i with
  | ⟨0, _⟩ => 83272869230044190
  | ⟨1, _⟩ => 10015251545373012
  | ⟨2, _⟩ => 54009007016004810
  | ⟨3, _⟩ => -163315539403689500
  | ⟨4, _⟩ => 42841802647133420
  | ⟨5, _⟩ => -146896799257537740

/-- `ZIv` 辅助：在盒上直接检查 `d_lo² ≤ dist²(x, q)` 与 `(hq - hx)² ≤ h_hi²`。 -/
abbrev SBox := DT.Lean23N.Box

def checkTailGapZ (bx bq : SBox) (d_loZ h_hiZ : ℤ) : Bool :=
  let dx := (ZIv.ofIv bx.1).sub (ZIv.ofIv bq.1)
  let dy := (ZIv.ofIv bx.2.1).sub (ZIv.ofIv bq.2.1)
  let dh := (ZIv.ofIv bq.2.2).sub (ZIv.ofIv bx.2.2)
  decide (d_loZ * d_loZ ≤ (dx.sq.add dy.sq).lo) &&
  decide (dh.sq.hi ≤ h_hiZ * h_hiZ)

def extraBox (i : Fin 6) : SBox :=
  (Iv.ofIntScaled (exX6 i * (10 ^ 14 : ℤ)),
   Iv.ofIntScaled (exY6 i * (10 ^ 14 : ℤ)),
   Iv.ofIntScaled (exH17 i * (10 ^ 3 : ℤ)))

def zeroBox : SBox :=
  (Iv.ofIntScaled 0, Iv.ofIntScaled 0, Iv.ofIntScaled 0)

def ivScaled17 (z : ℤ) : Iv := Iv.ofIntScaled (z * (10 ^ 3 : ℤ))

def shiftBox (b : SBox) (cIv sIv stepIv sigIv : Iv) : SBox :=
  (b.1.add (stepIv.mul cIv),
   b.2.1.add (stepIv.mul sIv),
   b.2.2.add (stepIv.mul sigIv))

def cosW0Iv : Iv := ⟨99854235425956441632, 99854235425956441639⟩
def sinW0Iv : Iv := ⟨-5397375982610955103, -5397375982610955095⟩
def cosP0Iv : Iv := ⟨56447436293475478203, 56447436293475478234⟩
def sinP0Iv : Iv := ⟨-82545060033257152903, -82545060033257152892⟩
def cosR0Iv : Iv := ⟨59140196057950766963, 59140196057950766983⟩
def sinR0Iv : Iv := ⟨-80637691002577352832, -80637691002577352822⟩

def inv118Iv (l : Fin 5) : Iv :=
  match l with
  | ⟨0, _⟩ => ⟨100000000000000000000, 100000000000000000000⟩
  | ⟨1, _⟩ => ⟨84745762711864406779, 84745762711864406780⟩
  | ⟨2, _⟩ => ⟨71818442976156276931, 71818442976156276932⟩
  | ⟨3, _⟩ => ⟨60863087267929048247, 60863087267929048248⟩
  | ⟨4, _⟩ => ⟨51578887515194108684, 51578887515194108685⟩

def topG0Iv : Iv := ⟨104694056162933007042, 104694056415732972061⟩
def topG1Iv : Iv := ⟨-7584151307831482079, -7584151055238202863⟩
def botG0Iv : Iv := ⟨83043375474114873544, 83043375726914838563⟩
def botG1Iv : Iv := ⟨-81783720708132386903, -81783720455539107687⟩
def topH0Iv : Iv := ⟨104091083950813528920, 104091084128460431307⟩
def topH1Iv : Iv := ⟨-5627618942536755896, -5627618775142436023⟩
def botH0Iv : Iv := ⟨67681745266336018775, 67681745443982921162⟩
def botH1Iv : Iv := ⟨-91987537901521221534, -91987537734126901661⟩
def dTptHIv : Iv := ⟨2047338072324154406, 2047338600457101283⟩

def oneIv : Iv := Iv.ofIntScaled S
def mIv : Iv := DT.Lean20C.scaleIv.mul dTptHIv
def E0Iv : Iv := (topG0Iv.sub (DT.Lean20C.scaleIv.mul botH0Iv)).div (oneIv.sub DT.Lean20C.scaleIv)
def E1Iv : Iv := (topG1Iv.add (DT.Lean20C.scaleIv.mul botH1Iv)).div (oneIv.add DT.Lean20C.scaleIv)
def W0Iv : Iv := E0Iv.add (DT.Lean20C.scaleIv.mul (topH0Iv.sub E0Iv))
def W1Iv : Iv := E1Iv.sub (DT.Lean20C.scaleIv.mul (topH1Iv.sub E1Iv))

def YnBoxLit : SBox :=
  (⟨29451505000000000000, 29451534000000000000⟩,
   ⟨95564656000000000000, 95564703000000000000⟩,
   ⟨99996400000000000000, 100007600000000000000⟩)

def B1_0Iv : Iv := E0Iv.add (DT.Lean20C.scaleIv.mul (botG0Iv.sub E0Iv))
def B1_1Iv : Iv := E1Iv.sub (DT.Lean20C.scaleIv.mul (botG1Iv.sub E1Iv))
def B2_0Iv : Iv := E0Iv.add (DT.Lean20C.scaleIv.mul (B1_0Iv.sub E0Iv))
def B2_1Iv : Iv := E1Iv.sub (DT.Lean20C.scaleIv.mul (B1_1Iv.sub E1Iv))

def B2nBoxLit : SBox :=
  (⟨57242000000000000000, 57249000000000000000⟩,
   ⟨114024000000000000000, 114029000000000000000⟩,
   ⟨133422000000000000000, 133435000000000000000⟩)

def wW0Iv : Iv := Iv.ofIntScaled (381308 * (10 ^ 14 : ℤ))
def rw0Box (l : Fin 2) : SBox :=
  let sigIv := match l with
    | ⟨0, _⟩ => ivScaled17 (-19917340968779884)
    | ⟨1, _⟩ => ⟨(ivScaled17 (-5509332035124891)).lo - 1000,
                 (ivScaled17 (-5509332035124891)).hi + 1000⟩
  shiftBox zeroBox cosW0Iv sinW0Iv ((inv118Iv ⟨l.val, by omega⟩).mul wW0Iv) sigIv

def wP0Iv : Iv := Iv.ofIntScaled (329266 * (10 ^ 14 : ℤ))
def coeffP0Iv (l : Fin 5) : Iv :=
  match l with
  | ⟨0, _⟩ => ⟨-36298418583943776001, -36298418583943775999⟩
  | ⟨1, _⟩ => ⟨-29632622733090347001, -29632622733090346999⟩
  | ⟨2, _⟩ => ⟨-16973364515469264001, -16973364515469263999⟩
  | ⟨3, _⟩ => ⟨-16906030747061934001, -16906030747061933999⟩
  | ⟨4, _⟩ => ⟨-16847492064876340001, -16847492064876339999⟩

def rp0Box (l : Fin 5) : SBox :=
  shiftBox YnBoxLit cosP0Iv sinP0Iv ((inv118Iv l).mul wP0Iv) (coeffP0Iv l)

def rr0SegPBox : PBox :=
  let stepIv : Iv := ⟨0, 2000000000000000000⟩
  (B2nBoxLit.1.add (stepIv.mul cosR0Iv),
   B2nBoxLit.2.1.add (stepIv.mul sinR0Iv))

noncomputable section

/-! ## 第一部分：通用 `pool` 隶属、归一化坐标与尾界引理 -/

private lemma norm_sq_eq (v : P) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [norm2]; ring

private lemma dist_sq_eq (u v : P) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq]
  simp only [PiLp.sub_apply]

/-- `p.unit` 中的任一站点其投影点均属于 `p.pool`。 -/
lemma mem_pool_of_mem_unit (p : Plan) {s : Site} (hs : s ∈ p.unit) : s.1 ∈ p.pool := by
  left
  refine mem_iUnion.mpr ⟨0, ?_⟩
  rw [Plan.pt, simIter_zero_image]
  exact ⟨s, hs, rfl⟩

lemma extra_fst_mem_pool (p : Plan) (i : Fin 6) : (p.extra i).1 ∈ p.pool :=
  mem_pool_of_mem_unit p (extra_mem_unit p i)

lemma exitSite_mem_unit (p : Plan) : p.exitSite ∈ p.unit :=
  Or.inr (Or.inl (Or.inl (Or.inl (mem_insert p.exitSite _))))

lemma exitSite_fst_mem_pool (p : Plan) : p.W ∈ p.pool :=
  mem_pool_of_mem_unit p (exitSite_mem_unit p)

lemma rp0_guard_mem_unit (p : Plan) (l : ℕ) :
    guard (p.rep 1 p.topSite) (-0.971) (0.329266 * p.m) coeffP0 l ∈ p.unit :=
  Or.inr (Or.inl (Or.inl (Or.inr (mem_insert_of_mem _ ⟨l, rfl⟩))))

lemma rp0_guard_fst_mem_pool (p : Plan) (l : ℕ) :
    (guard (p.rep 1 p.topSite) (-0.971) (0.329266 * p.m) coeffP0 l).1 ∈ p.pool :=
  mem_pool_of_mem_unit p (rp0_guard_mem_unit p l)

/-- 以 `(p.W, p.hw, p.m)` 归一化的站点：`x ↦ (p.W + p.m • x, p.hw + p.m * h)`。 -/
def normSite (p : Plan) (x : P) (h : ℝ) : Site :=
  (p.W + p.m • x, p.hw + p.m * h)

lemma extra_eq_normSite (p : Plan) (i : Fin 6) :
    p.extra i = normSite p (extraZ i) (extraSlope i) := rfl

lemma site_eq_normSite (p : Plan) (s : Site) :
    s = normSite p ((p.m)⁻¹ • (s.1 - p.W)) ((s.2 - p.hw) / p.m) := by
  have hm : p.m ≠ 0 := (plan_m_pos p).ne'
  apply Prod.ext
  · change s.1 = p.W + p.m • ((p.m)⁻¹ • (s.1 - p.W))
    rw [smul_smul, mul_inv_cancel₀ hm, one_smul, add_sub_cancel]
  · change s.2 = p.hw + p.m * ((s.2 - p.hw) / p.m)
    rw [mul_div_cancel₀ _ hm, add_sub_cancel]

lemma normSite_guard_eq (p : Plan) (q : P) (hq θ w : ℝ) (σ : ℕ → ℝ) (l : ℕ) :
    guard (normSite p q hq) θ (w * p.m) σ l =
      normSite p (q + (w * ((1.18 : ℝ) ^ l)⁻¹) • unitVec θ)
        (hq + w * ((1.18 : ℝ) ^ l)⁻¹ * σ l) := by
  apply Prod.ext
  · change p.W + p.m • q + (w * p.m * ((1.18 : ℝ) ^ l)⁻¹) • unitVec θ =
      p.W + p.m • (q + (w * ((1.18 : ℝ) ^ l)⁻¹) • unitVec θ)
    rw [smul_add, smul_smul, ← add_assoc]
    congr 2; ring
  · change p.hw + p.m * hq + (w * p.m) * ((1.18 : ℝ) ^ l)⁻¹ * σ l =
      p.hw + p.m * (hq + w * ((1.18 : ℝ) ^ l)⁻¹ * σ l)
    ring

/-- 归一化坐标下的距离判定直接产出 `Agrees p.built W`。 -/
lemma agrees_norm_of_checkDistZ (p : Plan) {W : Set P}
    {bx by_ : SBox} {x y : P} {hx hy : ℝ}
    (hc : checkDistZ bx by_ = true)
    (hxm : bx.mem (x, hx)) (hym : by_.mem (y, hy)) :
    Agrees p.built W (normSite p x hx) (normSite p y hy) := by
  have hd : |hy - hx| ≤ dist x y :=
    checkDistZ_sound (x := (x, hx)) (y := (y, hy)) hc hxm hym
  have hm : 0 < p.m := plan_m_pos p
  apply agrees_of_dist_ge
  have h1 : dist (p.W + p.m • x) (p.W + p.m • y) = p.m * dist x y := by
    rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hm, ← dist_eq_norm]
  have h2 : |(p.hw + p.m * hy) - (p.hw + p.m * hx)| = p.m * |hy - hx| := by
    rw [show (p.hw + p.m * hy) - (p.hw + p.m * hx) = p.m * (hy - hx) by ring,
      abs_mul, abs_of_pos hm]
  change |(p.hw + p.m * hy) - (p.hw + p.m * hx)| ≤ dist (p.W + p.m • x) (p.W + p.m • y)
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left hd hm.le

/-- 归一化坐标下的 `Four` 判定直接产出 `Agrees p.built W`。 -/
lemma agrees_norm_of_checkFourZ (p : Plan) {W : Set P}
    {bp bq ba bb : PBox} {x y a b : P} {hx hy : ℝ}
    (hc : checkFourZ bp bq ba bb = true)
    (hxm : bp.mem x) (hym : bq.mem y) (ham : ba.mem a) (hbm : bb.mem b)
    (haW : p.W + p.m • a ∈ W) (hbW : p.W + p.m • b ∈ W) :
    Agrees p.built W (normSite p x hx) (normSite p y hy) := by
  have hm : 0 < p.m := plan_m_pos p
  have hf := checkFourZ_sound hc hxm hym ham hbm
  rcases hf with ⟨ta, tb, det⟩ | ⟨tb, ta, det⟩
  · exact agrees_of_four (four_translate_scale hm haW hbW ta tb det)
  · exact agrees_of_four (four_translate_scale hm hbW haW tb ta det)

/-- 归一化尾界引理：若基点满足 `(d_lo)^2 ≤ dist² x q` 且 `|hq - hx| ≤ h_hi`，
    且保护步长 `step ≤ step_hi`、斜率绝对值 `|σ| ≤ σ_hi` 满足 `(1 + σ_hi) * step_hi ≤ d_lo - h_hi`，
    则整条射线尾部与 `x` 自动满足 `Agrees p.built W`。 -/
lemma agrees_norm_tail (p : Plan) {W : Set P}
    {x q : P} {hx hq θ step σ d_lo h_hi step_hi σ_hi : ℝ}
    (hstep_nn : 0 ≤ step) (hstep_le : step ≤ step_hi) (hσ_le : |σ| ≤ σ_hi)
    (_hd_lo_nn : 0 ≤ d_lo)
    (hd : d_lo ^ 2 ≤ (x 0 - q 0) ^ 2 + (x 1 - q 1) ^ 2)
    (hh : (hq - hx) ^ 2 ≤ h_hi ^ 2) (hh_nn : 0 ≤ h_hi)
    (hgap : (1 + σ_hi) * step_hi ≤ d_lo - h_hi) :
    Agrees p.built W (normSite p x hx)
      (normSite p (q + step • unitVec θ) (hq + step * σ)) := by
  have hm : 0 < p.m := plan_m_pos p
  have hd_q : d_lo ≤ dist x q := by
    rw [← dist_sq_eq] at hd
    nlinarith [dist_nonneg (x := x) (y := q)]
  have hh_q : |hq - hx| ≤ h_hi := by
    have : |hq - hx| ^ 2 ≤ h_hi ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (hq - hx)]
  have hshift : dist q (q + step • unitVec θ) = step := by
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_unitVec, mul_one,
      Real.norm_eq_abs, abs_of_nonneg hstep_nn]
  have htri : dist x q ≤ dist x (q + step • unitVec θ) + step := by
    calc dist x q ≤ dist x (q + step • unitVec θ) + dist (q + step • unitVec θ) q :=
            dist_triangle x (q + step • unitVec θ) q
      _ = dist x (q + step • unitVec θ) + step := by rw [dist_comm (q + step • unitVec θ) q, hshift]
  have hlab : |(hq + step * σ) - hx| ≤ |hq - hx| + step * σ_hi := by
    have h1 : |(hq + step * σ) - hx| ≤ |hq - hx| + |step * σ| := by
      rw [show (hq + step * σ) - hx = (hq - hx) + step * σ by ring]
      exact abs_add_le _ _
    have h2 : |step * σ| ≤ step * σ_hi := by
      rw [abs_mul, abs_of_nonneg hstep_nn]
      exact mul_le_mul_of_nonneg_left hσ_le hstep_nn
    linarith
  have hσ_nn : 0 ≤ σ_hi := (abs_nonneg σ).trans hσ_le
  have hstep_gap : (1 + σ_hi) * step ≤ (1 + σ_hi) * step_hi :=
    mul_le_mul_of_nonneg_left hstep_le (by linarith)
  have hnorm : |(hq + step * σ) - hx| ≤ dist x (q + step • unitVec θ) := by linarith
  apply agrees_of_dist_ge
  have h1 : dist (p.W + p.m • x) (p.W + p.m • (q + step • unitVec θ)) =
      p.m * dist x (q + step • unitVec θ) := by
    rw [dist_add_left, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos hm, ← dist_eq_norm]
  have h2 : |(p.hw + p.m * (hq + step * σ)) - (p.hw + p.m * hx)| =
      p.m * |(hq + step * σ) - hx| := by
    rw [show (p.hw + p.m * (hq + step * σ)) - (p.hw + p.m * hx) =
      p.m * ((hq + step * σ) - hx) by ring, abs_mul, abs_of_pos hm]
  change |(p.hw + p.m * (hq + step * σ)) - (p.hw + p.m * hx)| ≤
    dist (p.W + p.m • x) (p.W + p.m • (q + step • unitVec θ))
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left hnorm hm.le

/-- `ZIv` 辅助引理： soundness。 -/
lemma checkTailGapZ_sound {bx bq : SBox} {x q : P} {hx hq : ℝ} {d_loZ h_hiZ : ℤ}
    (hc : checkTailGapZ bx bq d_loZ h_hiZ = true)
    (hxm : bx.mem (x, hx)) (hqm : bq.mem (q, hq)) :
    ((d_loZ : ℝ) / SR) ^ 2 ≤ (x 0 - q 0) ^ 2 + (x 1 - q 1) ^ 2 ∧
    (hq - hx) ^ 2 ≤ ((h_hiZ : ℝ) / SR) ^ 2 := by
  unfold checkTailGapZ at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  have dx := (ZIv.mem_ofIv hxm.1).sub (ZIv.mem_ofIv hqm.1)
  have dy := (ZIv.mem_ofIv hxm.2.1).sub (ZIv.mem_ofIv hqm.2.1)
  have dh := (ZIv.mem_ofIv hqm.2.2).sub (ZIv.mem_ofIv hxm.2.2)
  have hds := dx.sq.add dy.sq
  have hhs := dh.sq
  have hS2 : (0 : ℝ) < SR ^ 2 := sq_pos_of_pos SR_pos
  constructor
  · have hlo : ((d_loZ * d_loZ : ℤ) : ℝ) ≤ (x 0 * SR - q 0 * SR) ^ 2 + (x 1 * SR - q 1 * SR) ^ 2 :=
      (show ((d_loZ * d_loZ : ℤ) : ℝ) ≤
        ((((ZIv.ofIv bx.1).sub (ZIv.ofIv bq.1)).sq.add
          ((ZIv.ofIv bx.2.1).sub (ZIv.ofIv bq.2.1)).sq).lo : ℝ) by
        exact_mod_cast hc.1).trans hds.1
    rw [div_pow, show (d_loZ : ℝ) ^ 2 = ((d_loZ * d_loZ : ℤ) : ℝ) by push_cast; ring]
    rw [div_le_iff₀ hS2]
    linarith
  · have hhi : (hq * SR - hx * SR) ^ 2 ≤ ((h_hiZ * h_hiZ : ℤ) : ℝ) :=
      hhs.2.trans (show (((ZIv.ofIv bq.2.2).sub (ZIv.ofIv bx.2.2)).sq.hi : ℝ) ≤
        ((h_hiZ * h_hiZ : ℤ) : ℝ) by exact_mod_cast hc.2)
    rw [div_pow, show (h_hiZ : ℝ) ^ 2 = ((h_hiZ * h_hiZ : ℤ) : ℝ) by push_cast; ring]
    rw [le_div_iff₀ hS2]
    linarith

/-- 由 `((1.18 : ℝ) ^ N)⁻¹ ≤ ((1.18 : ℝ) ^ l)⁻¹` 的反向不等式：对 `N ≤ l`，有 `(1.18^l)⁻¹ ≤ (1.18^N)⁻¹`。 -/
lemma inv_pow_118_antitone {N l : ℕ} (h : N ≤ l) :
    ((1.18 : ℝ) ^ l)⁻¹ ≤ ((1.18 : ℝ) ^ N)⁻¹ := by
  apply inv_anti₀ (pow_pos (by norm_num) N)
  exact pow_le_pow_right₀ (by norm_num) h

/-! ## 第二部分：精确 `extra` 盒、三角包围与射线步长常数 -/

private lemma extraZ_apply_zero_h (i : Fin 6) :
    extraZ i 0 = (exX6 i : ℝ) / (10 ^ 6 : ℝ) := by
  fin_cases i <;> simp [extraZ, exX6, vec2] <;> norm_num

private lemma extraZ_apply_one_h (i : Fin 6) :
    extraZ i 1 = (exY6 i : ℝ) / (10 ^ 6 : ℝ) := by
  fin_cases i <;> simp [extraZ, exY6, vec2] <;> norm_num

private lemma extraSlope_eq_h (i : Fin 6) :
    extraSlope i = (exH17 i : ℝ) / (10 ^ 17 : ℝ) := by
  fin_cases i <;> simp [extraSlope, exH17] <;> norm_num

lemma extra_mem_extraBox (i : Fin 6) : (extraBox i).mem (extraZ i, extraSlope i) := by
  have hS : SR = (10 : ℝ) ^ 20 := by unfold SR S; norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [Iv.mem, Iv.ofIntScaled, extraBox, extraZ_apply_zero_h, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, hS]
    constructor <;> linarith
  · simp only [Iv.mem, Iv.ofIntScaled, extraBox, extraZ_apply_one_h, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, hS]
    constructor <;> linarith
  · simp only [Iv.mem, Iv.ofIntScaled, extraBox, extraSlope_eq_h, Int.cast_mul, Int.cast_pow,
      Int.cast_ofNat, hS]
    constructor <;> linarith

lemma zero_mem_zeroBox : zeroBox.mem ((0 : P), (0 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [Iv.mem, Iv.ofIntScaled, zeroBox]

lemma mem_ivScaled17 {z : ℤ} {x : ℝ} (hx : x = (z : ℝ) / (10 : ℝ) ^ 17) :
    (ivScaled17 z).mem x := by
  have hS : SR = (10 : ℝ) ^ 20 := by unfold SR S; norm_num
  simp only [Iv.mem, ivScaled17, Iv.ofIntScaled, hx, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, hS]
  constructor <;> linarith

lemma shiftBox_mem {b : SBox} {cIv sIv stepIv sigIv : Iv} {q : P} {hq θ step sig : ℝ}
    (hb : b.mem (q, hq)) (hc : cIv.mem (cos θ)) (hs : sIv.mem (sin θ))
    (hst : stepIv.mem step) (hsg : sigIv.mem sig) :
    (shiftBox b cIv sIv stepIv sigIv).mem (q + step • unitVec θ, hq + step * sig) := by
  refine ⟨?_, ?_, ?_⟩
  · change (b.1.add (stepIv.mul cIv)).mem (q 0 + step * cos θ)
    exact Iv.mem_add hb.1 (Iv.mem_mul hst hc)
  · change (b.2.1.add (stepIv.mul sIv)).mem (q 1 + step * sin θ)
    exact Iv.mem_add hb.2.1 (Iv.mem_mul hst hs)
  · exact Iv.mem_add hb.2.2 (Iv.mem_mul hst hsg)

private lemma mem_ang {z : ℤ} {x : ℝ} (h : x = (z : ℝ) / SR) : (Iv.ofIntScaled z).mem x := by
  rw [h]; exact Iv.mem_ofIntScaled z

lemma cosW0_mem : cosW0Iv.mem (cos (-0.054 : ℝ)) :=
  Iv.mem_mono (Iv.mem_cosMac (mem_ang (z := -5400000000000000000) (by unfold SR S; norm_num)))
    (by decide) (by decide)

lemma sinW0_mem : sinW0Iv.mem (sin (-0.054 : ℝ)) :=
  Iv.mem_mono (Iv.mem_sinMacNeg (by norm_num)
    (mem_ang (z := -5400000000000000000) (by unfold SR S; norm_num)))
    (by decide) (by decide)

lemma cosP0_mem : cosP0Iv.mem (cos (-0.971 : ℝ)) :=
  Iv.mem_mono (Iv.mem_cosMac (mem_ang (z := -97100000000000000000) (by unfold SR S; norm_num)))
    (by decide) (by decide)

lemma sinP0_mem : sinP0Iv.mem (sin (-0.971 : ℝ)) :=
  Iv.mem_mono (Iv.mem_sinMacNeg (by norm_num)
    (mem_ang (z := -97100000000000000000) (by unfold SR S; norm_num)))
    (by decide) (by decide)

lemma cosR0_mem : cosR0Iv.mem (cos (-0.938 : ℝ)) :=
  Iv.mem_mono (Iv.mem_cosMac (mem_ang (z := -93800000000000000000) (by unfold SR S; norm_num)))
    (by decide) (by decide)

lemma sinR0_mem : sinR0Iv.mem (sin (-0.938 : ℝ)) :=
  Iv.mem_mono (Iv.mem_sinMacNeg (by norm_num)
    (mem_ang (z := -93800000000000000000) (by unfold SR S; norm_num)))
    (by decide) (by decide)

lemma inv118_mem (l : Fin 5) : (inv118Iv l).mem (((1.18 : ℝ) ^ l.val)⁻¹) := by
  fin_cases l <;> simp only [Iv.mem, inv118Iv, SR, S] <;> norm_num

/-! ## 第三部分：归一化 `Y = p.rep 1 p.topSite` 与 `B2 = p.rep 2 p.botSite` 的紧 `Iv` 包围 -/

lemma topG_mem (p : Plan) : topG0Iv.mem (p.T 0) ∧ topG1Iv.mem (p.T 1) := by
  have h := upperIv_mem (by decide) (goodG p).1 (goodG p).2.1 (goodG p).2.2
  exact ⟨Iv.mem_mono h.1 (by decide) (by decide), Iv.mem_mono h.2.1 (by decide) (by decide)⟩

lemma botG_mem (p : Plan) : botG0Iv.mem (p.bot 0) ∧ botG1Iv.mem (p.bot 1) := by
  have h := lowerIv_mem (by decide) (goodG p).1 (goodG p).2.1 (goodG p).2.2
  exact ⟨Iv.mem_mono h.1 (by decide) (by decide), Iv.mem_mono h.2.1 (by decide) (by decide)⟩

lemma topH_mem (p : Plan) : topH0Iv.mem (p.s.rail 1 p.H 0) ∧ topH1Iv.mem (p.s.rail 1 p.H 1) := by
  have h := upperIv_mem (by decide) (goodH p).1 (goodH p).2.1 (goodH p).2.2
  exact ⟨Iv.mem_mono h.1 (by decide) (by decide), Iv.mem_mono h.2.1 (by decide) (by decide)⟩

lemma botH_mem (p : Plan) :
    botH0Iv.mem (p.s.rail (-1) p.H 0) ∧ botH1Iv.mem (p.s.rail (-1) p.H 1) := by
  have h := lowerIv_mem (by decide) (goodH p).1 (goodH p).2.1 (goodH p).2.2
  exact ⟨Iv.mem_mono h.1 (by decide) (by decide), Iv.mem_mono h.2.1 (by decide) (by decide)⟩

lemma dTptH_mem (p : Plan) : dTptHIv.mem (dist p.T (p.s.rail 1 p.H)) := by
  obtain ⟨hT0, hT1⟩ := topG_mem p
  obtain ⟨hH0, hH1⟩ := topH_mem p
  have hsq : (Iv.add (topG0Iv.sub topH0Iv).sq (topG1Iv.sub topH1Iv).sq).mem
      (dist p.T (p.s.rail 1 p.H) ^ 2) := by
    rw [dist_sq_eq]
    exact Iv.mem_add (Iv.mem_sq (Iv.mem_sub hT0 hH0)) (Iv.mem_sq (Iv.mem_sub hT1 hH1))
  have hr := Iv.mem_sqrtWith (2047338072324154406, 2047338600457101283)
    (by decide) (by decide) (by decide) hsq
  rwa [Real.sqrt_sq dist_nonneg] at hr

private lemma oneIv_mem : oneIv.mem (1 : ℝ) := by
  simp only [Iv.mem, oneIv, Iv.ofIntScaled]
  change SR / SR ≤ 1 ∧ 1 ≤ SR / SR
  rw [div_self SR_ne]; exact ⟨le_rfl, le_rfl⟩

lemma m_mem (p : Plan) : mIv.mem p.m := by
  have hm_eq : p.m = p.k * dist p.T (p.s.rail 1 p.H) :=
    (DT.Lean20D.ideal_glue_and_width_eq p.ideal).2.2.2
  rw [hm_eq]
  exact Iv.mem_mul (DT.Lean20C.scale_mem_of_ideal p.ideal) (dTptH_mem p)

lemma E_mem (p : Plan) : E0Iv.mem (p.E 0) ∧ E1Iv.mem (p.E 1) := by
  obtain ⟨hT0, hT1⟩ := topG_mem p
  obtain ⟨hbH0, hbH1⟩ := botH_mem p
  have hk := DT.Lean20C.scale_mem_of_ideal p.ideal
  have hk_lt1 : p.k < 1 := p.ideal.k.2
  have hk_gt0 : 0 < p.k := p.ideal.k.1
  have hk_ne_m1 : p.k ≠ -1 := by intro h; linarith
  have hE0 : p.E 0 = (p.T 0 - p.k * p.s.rail (-1) p.H 0) / (1 - p.k) :=
    DT.Lean20D.glueFixedPoint_coord_zero hk_lt1.ne hk_ne_m1
  have hE1 : p.E 1 = (p.T 1 + p.k * p.s.rail (-1) p.H 1) / (1 + p.k) :=
    DT.Lean20D.glueFixedPoint_coord_one hk_lt1.ne hk_ne_m1
  have hsub_pos : 0 < (oneIv.sub DT.Lean20C.scaleIv).lo := by
    norm_num [oneIv, Iv.ofIntScaled, Iv.sub, DT.Lean20C.scaleIv, S]
  have hadd_pos : 0 < (oneIv.add DT.Lean20C.scaleIv).lo := by
    norm_num [oneIv, Iv.ofIntScaled, Iv.add, DT.Lean20C.scaleIv, S]
  constructor
  · rw [hE0]
    exact Iv.mem_div_of_pos hsub_pos (Iv.mem_sub hT0 (Iv.mem_mul hk hbH0))
      (Iv.mem_sub oneIv_mem hk)
  · rw [hE1]
    exact Iv.mem_div_of_pos hadd_pos (Iv.mem_add hT1 (Iv.mem_mul hk hbH1))
      (Iv.mem_add oneIv_mem hk)

lemma W_mem (p : Plan) : W0Iv.mem (p.W 0) ∧ W1Iv.mem (p.W 1) := by
  obtain ⟨hE0, hE1⟩ := E_mem p
  obtain ⟨hH0, hH1⟩ := topH_mem p
  have hk := DT.Lean20C.scale_mem_of_ideal p.ideal
  have hW_eq : simIter p.E p.k 1 (p.s.rail 1 p.H) = p.W :=
    (DT.Lean20D.ideal_glue_and_width_eq p.ideal).2.1
  have hW0 : p.W 0 = p.E 0 + p.k * (p.s.rail 1 p.H 0 - p.E 0) := by
    rw [← hW_eq]; unfold simIter simStep
    simp only [Function.iterate_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      conjY_apply_zero, PiLp.sub_apply]
  have hW1 : p.W 1 = p.E 1 - p.k * (p.s.rail 1 p.H 1 - p.E 1) := by
    rw [← hW_eq]; unfold simIter simStep
    simp only [Function.iterate_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      conjY_apply_one, PiLp.sub_apply]; ring
  constructor
  · rw [hW0]; exact Iv.mem_add hE0 (Iv.mem_mul hk (Iv.mem_sub hH0 hE0))
  · rw [hW1]; exact Iv.mem_sub hE1 (Iv.mem_mul hk (Iv.mem_sub hH1 hE1))

lemma labelIter_one_eq (z k l : ℝ) : labelIter z k 1 l = z + k * (l - z) := by
  simp [labelIter]

lemma labelIter_two_eq (z k l : ℝ) :
    labelIter z k 2 l = z + k * ((z + k * (l - z)) - z) := by
  simp [labelIter]; ring

lemma Yn_mem (p : Plan) :
    YnBoxLit.mem ((p.m)⁻¹ • ((p.rep 1 p.topSite).1 - p.W),
      ((p.rep 1 p.topSite).2 - p.hw) / p.m) := by
  obtain ⟨hT0, hT1⟩ := topG_mem p
  obtain ⟨hH0, hH1⟩ := topH_mem p
  have hk_pos : 0 < p.k := p.ideal.k.1
  have hk_ne : p.k ≠ 0 := hk_pos.ne'
  have hvec : simIter p.E p.k 1 p.T - p.W = p.k • conjY (p.T - p.s.rail 1 p.H) :=
    (DT.Lean20D.ideal_glue_and_width_eq p.ideal).2.2.1
  have hm_eq : p.m = p.k * dist p.T (p.s.rail 1 p.H) :=
    (DT.Lean20D.ideal_glue_and_width_eq p.ideal).2.2.2
  have h0 : ((p.m)⁻¹ • ((p.rep 1 p.topSite).1 - p.W)) 0 =
      (p.T 0 - p.s.rail 1 p.H 0) / dist p.T (p.s.rail 1 p.H) := by
    change (p.m)⁻¹ * (simIter p.E p.k 1 p.T - p.W) 0 = _
    rw [hvec, hm_eq]
    simp only [PiLp.smul_apply, smul_eq_mul, conjY_apply_zero, PiLp.sub_apply]
    field_simp [hk_ne]
  have h1 : ((p.m)⁻¹ • ((p.rep 1 p.topSite).1 - p.W)) 1 =
      (p.s.rail 1 p.H 1 - p.T 1) / dist p.T (p.s.rail 1 p.H) := by
    change (p.m)⁻¹ * (simIter p.E p.k 1 p.T - p.W) 1 = _
    rw [hvec, hm_eq]
    simp only [PiLp.smul_apply, smul_eq_mul, conjY_apply_one, PiLp.sub_apply]
    field_simp [hk_ne]; ring
  have hh : ((p.rep 1 p.topSite).2 - p.hw) / p.m =
      ((p.L + p.k * (p.u p.G - p.L)) - p.hw) / p.m := by
    change (labelIter p.L p.k 1 (p.u p.G) - p.hw) / p.m = _
    rw [labelIter_one_eq]
  have hd_pos : 0 < dTptHIv.lo := by norm_num [dTptHIv]
  have hm_pos_iv : 0 < mIv.lo := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [h0]
    exact Iv.mem_mono (Iv.mem_div_of_pos hd_pos (Iv.mem_sub hT0 hH0) (dTptH_mem p))
      (by decide) (by decide)
  · rw [h1]
    exact Iv.mem_mono (Iv.mem_div_of_pos hd_pos (Iv.mem_sub hH1 hT1) (dTptH_mem p))
      (by decide) (by decide)
  · rw [hh]
    have hL := L_mem p
    have hu := uG_mem p
    have hhw := hw_mem p
    have hk := DT.Lean20C.scale_mem_of_ideal p.ideal
    have hm := m_mem p
    exact Iv.mem_mono
      (Iv.mem_div_of_pos hm_pos_iv (Iv.mem_sub (Iv.mem_add hL (Iv.mem_mul hk (Iv.mem_sub hu hL))) hhw) hm)
      (by decide) (by decide)

lemma B2n_mem (p : Plan) :
    B2nBoxLit.mem ((p.m)⁻¹ • ((p.rep 2 p.botSite).1 - p.W),
      ((p.rep 2 p.botSite).2 - p.hw) / p.m) := by
  obtain ⟨hE0, hE1⟩ := E_mem p
  obtain ⟨hW0, hW1⟩ := W_mem p
  obtain ⟨hb0, hb1⟩ := botG_mem p
  have hk := DT.Lean20C.scale_mem_of_ideal p.ideal
  have hm := m_mem p
  have h10 : (simIter p.E p.k 1 p.bot) 0 = p.E 0 + p.k * (p.bot 0 - p.E 0) := by
    unfold simIter simStep
    simp only [Function.iterate_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      conjY_apply_zero, PiLp.sub_apply]
  have h11 : (simIter p.E p.k 1 p.bot) 1 = p.E 1 - p.k * (p.bot 1 - p.E 1) := by
    unfold simIter simStep
    simp only [Function.iterate_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      conjY_apply_one, PiLp.sub_apply]; ring
  have hB10 : B1_0Iv.mem ((simIter p.E p.k 1 p.bot) 0) := by
    rw [h10]; exact Iv.mem_add hE0 (Iv.mem_mul hk (Iv.mem_sub hb0 hE0))
  have hB11 : B1_1Iv.mem ((simIter p.E p.k 1 p.bot) 1) := by
    rw [h11]; exact Iv.mem_sub hE1 (Iv.mem_mul hk (Iv.mem_sub hb1 hE1))
  have h20 : (simIter p.E p.k 2 p.bot) 0 =
      p.E 0 + p.k * ((simIter p.E p.k 1 p.bot) 0 - p.E 0) := by
    rw [simIter_succ]; unfold simStep
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, conjY_apply_zero, PiLp.sub_apply]
  have h21 : (simIter p.E p.k 2 p.bot) 1 =
      p.E 1 - p.k * ((simIter p.E p.k 1 p.bot) 1 - p.E 1) := by
    rw [simIter_succ]; unfold simStep
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, conjY_apply_one, PiLp.sub_apply]; ring
  have hB20 : B2_0Iv.mem ((simIter p.E p.k 2 p.bot) 0) := by
    rw [h20]; exact Iv.mem_add hE0 (Iv.mem_mul hk (Iv.mem_sub hB10 hE0))
  have hB21 : B2_1Iv.mem ((simIter p.E p.k 2 p.bot) 1) := by
    rw [h21]; exact Iv.mem_sub hE1 (Iv.mem_mul hk (Iv.mem_sub hB11 hE1))
  have hm_pos_iv : 0 < mIv.lo := by decide
  refine ⟨?_, ?_, ?_⟩
  · change B2nBoxLit.1.mem ((p.m)⁻¹ * ((simIter p.E p.k 2 p.bot) 0 - p.W 0))
    rw [← div_eq_inv_mul]
    exact Iv.mem_mono (Iv.mem_div_of_pos hm_pos_iv (Iv.mem_sub hB20 hW0) hm)
      (by decide) (by decide)
  · change B2nBoxLit.2.1.mem ((p.m)⁻¹ * ((simIter p.E p.k 2 p.bot) 1 - p.W 1))
    rw [← div_eq_inv_mul]
    exact Iv.mem_mono (Iv.mem_div_of_pos hm_pos_iv (Iv.mem_sub hB21 hW1) hm)
      (by decide) (by decide)
  · change B2nBoxLit.2.2.mem ((labelIter p.L p.k 2 (p.v p.G) - p.hw) / p.m)
    rw [labelIter_two_eq]
    have hL := L_mem p
    have hv := vG_mem p
    have hhw := hw_mem p
    exact Iv.mem_mono
      (Iv.mem_div_of_pos hm_pos_iv
        (Iv.mem_sub (Iv.mem_add hL (Iv.mem_mul hk (Iv.mem_sub (Iv.mem_add hL (Iv.mem_mul hk (Iv.mem_sub hv hL))) hL))) hhw) hm)
      (by decide) (by decide)

/-! ## 第四部分：保护射线 `p.rw0` 对 `range p.extra` 的 `Tiles` 证明 -/

lemma coeffW0_abs_le_tail {l : ℕ} (hl : 2 ≤ l) : |coeffW0 l| ≤ (0.05 : ℝ) := by
  have hk : min l 45 < 46 := by omega
  have hk2 : 2 ≤ min l 45 := by omega
  unfold coeffW0
  generalize min l 45 = k at hk hk2
  interval_cases k <;> norm_num

lemma coeffW0_0_mem : (ivScaled17 (-19917340968779884)).mem (coeffW0 0) :=
  mem_ivScaled17 (by unfold coeffW0; norm_num)

lemma coeffW0_1_mem : (⟨(ivScaled17 (-5509332035124891)).lo - 1000,
    (ivScaled17 (-5509332035124891)).hi + 1000⟩ : Iv).mem (coeffW0 1) := by
  simp only [Iv.mem, ivScaled17, Iv.ofIntScaled, coeffW0, SR, S]
  norm_num

lemma wW0_mem : wW0Iv.mem (0.381308 : ℝ) := by
  simp only [Iv.mem, wW0Iv, Iv.ofIntScaled, SR, S]; norm_num

lemma rw0_root_tiles_extra (p : Plan) (i : Fin 6) :
    Agrees p.built p.pool (p.extra i) p.exitSite := by
  rw [extra_eq_normSite]
  have hE : p.exitSite = normSite p 0 0 := by
    apply Prod.ext <;> simp [normSite, Plan.exitSite]
  rw [hE]
  have hc : checkDistZ (extraBox i) zeroBox = true := by
    fin_cases i <;> decide
  exact agrees_norm_of_checkDistZ p hc (extra_mem_extraBox i) zero_mem_zeroBox

lemma rw0_guard0_tiles_extra (p : Plan) (i : Fin 6) :
    Agrees p.built p.pool (p.extra i) (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 0) := by
  rw [extra_eq_normSite]
  have hE : p.exitSite = normSite p 0 0 := by
    apply Prod.ext <;> simp [normSite, Plan.exitSite]
  rw [hE, normSite_guard_eq]
  have hgm : (rw0Box 0).mem ((0 : P) + (0.381308 * ((1.18 : ℝ) ^ (0 : ℕ))⁻¹) • unitVec (-0.054),
      0 + 0.381308 * ((1.18 : ℝ) ^ (0 : ℕ))⁻¹ * coeffW0 0) := by
    refine shiftBox_mem zero_mem_zeroBox cosW0_mem sinW0_mem ?_ coeffW0_0_mem
    have hmul := Iv.mem_mul (inv118_mem 0) wW0_mem
    rwa [mul_comm] at hmul
  by_cases hi : i = 0
  · subst hi
    have hc : checkFourZ (extraBox 0).xy (rw0Box 0).xy (extraBox 1).xy (extraBox 4).xy = true := by
      decide
    exact agrees_norm_of_checkFourZ p hc (extra_mem_extraBox 0).xy hgm.xy
      (extra_mem_extraBox 1).xy (extra_mem_extraBox 4).xy
      (extra_fst_mem_pool p 1) (extra_fst_mem_pool p 4)
  · have hc : checkDistZ (extraBox i) (rw0Box 0) = true := by
      fin_cases i
      · exact absurd rfl hi
      · decide
      · decide
      · decide
      · decide
      · decide
    exact agrees_norm_of_checkDistZ p hc (extra_mem_extraBox i) hgm

lemma rw0_guard1_tiles_extra (p : Plan) (i : Fin 6) :
    Agrees p.built p.pool (p.extra i) (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 1) := by
  rw [extra_eq_normSite]
  have hE : p.exitSite = normSite p 0 0 := by
    apply Prod.ext <;> simp [normSite, Plan.exitSite]
  rw [hE, normSite_guard_eq]
  have hgm : (rw0Box 1).mem ((0 : P) + (0.381308 * ((1.18 : ℝ) ^ (1 : ℕ))⁻¹) • unitVec (-0.054),
      0 + 0.381308 * ((1.18 : ℝ) ^ (1 : ℕ))⁻¹ * coeffW0 1) := by
    refine shiftBox_mem zero_mem_zeroBox cosW0_mem sinW0_mem ?_ coeffW0_1_mem
    have hmul := Iv.mem_mul (inv118_mem 1) wW0_mem
    rwa [mul_comm] at hmul
  have hc : checkDistZ (extraBox i) (rw0Box 1) = true := by
    fin_cases i <;> decide
  exact agrees_norm_of_checkDistZ p hc (extra_mem_extraBox i) hgm

lemma rw0_tail_tiles_extra (p : Plan) (i : Fin 6) {l : ℕ} (hl : 2 ≤ l) :
    Agrees p.built p.pool (p.extra i) (guard p.exitSite (-0.054) (0.381308 * p.m) coeffW0 l) := by
  rw [extra_eq_normSite]
  have hE : p.exitSite = normSite p 0 0 := by
    apply Prod.ext <;> simp [normSite, Plan.exitSite]
  rw [hE, normSite_guard_eq]
  have hstep_nn : 0 ≤ 0.381308 * ((1.18 : ℝ) ^ l)⁻¹ := by positivity
  have hstep_le : 0.381308 * ((1.18 : ℝ) ^ l)⁻¹ ≤ (0.30 : ℝ) := by
    have h1 := inv_pow_118_antitone hl
    have h2 : (0.381308 : ℝ) * ((1.18 : ℝ) ^ 2)⁻¹ ≤ 0.30 := by norm_num
    nlinarith
  have hσ := coeffW0_abs_le_tail hl
  have hcheck :
      ∃ dZ hZ : ℤ,
        0 ≤ dZ ∧ 0 ≤ hZ ∧
        checkTailGapZ (extraBox i) zeroBox dZ hZ = true ∧
        (1 + (0.05 : ℝ)) * (0.30 : ℝ) ≤ (dZ : ℝ) / SR - (hZ : ℝ) / SR := by
    fin_cases i
    · exact ⟨122000000000000000000, 84000000000000000000, by decide, by decide, by decide, by unfold SR S; norm_num⟩
    · exact ⟨196000000000000000000, 11000000000000000000, by decide, by decide, by decide, by unfold SR S; norm_num⟩
    · exact ⟨269000000000000000000, 55000000000000000000, by decide, by decide, by decide, by unfold SR S; norm_num⟩
    · exact ⟨357000000000000000000, 164000000000000000000, by decide, by decide, by decide, by unfold SR S; norm_num⟩
    · exact ⟨81000000000000000000, 43000000000000000000, by decide, by decide, by decide, by unfold SR S; norm_num⟩
    · exact ⟨600000000000000000000, 147000000000000000000, by decide, by decide, by decide, by unfold SR S; norm_num⟩
  obtain ⟨dZ, hZ, hdZ, hhZ, hc, hgap⟩ := hcheck
  obtain ⟨hd, hh⟩ := checkTailGapZ_sound hc (extra_mem_extraBox i) zero_mem_zeroBox
  exact agrees_norm_tail p hstep_nn hstep_le hσ
    (div_nonneg (by exact_mod_cast hdZ) SR_pos.le) hd hh
    (div_nonneg (by exact_mod_cast hhZ) SR_pos.le) hgap

/-- **H 组主定理 1（`p.rw0` 对 `range p.extra`）**：
    对任意 `p : Plan`，`Tiles p.built p.pool (range p.extra) p.rw0` 成立。 -/
theorem rw0_tiles_extra (p : Plan) : Tiles p.built p.pool (range p.extra) p.rw0 := by
  rintro _ ⟨i, rfl⟩ y hy
  unfold Plan.rw0 ray at hy
  rcases hy with rfl | ⟨l, rfl⟩
  · exact rw0_root_tiles_extra p i
  · match l with
    | 0 => exact rw0_guard0_tiles_extra p i
    | 1 => exact rw0_guard1_tiles_extra p i
    | l + 2 => exact rw0_tail_tiles_extra p i (by omega)

/-! ## 第五部分：保护射线 `p.rp0` 对 `range p.extra` 的 `Tiles` 证明 -/

lemma coeffP0_abs_le (l : ℕ) : |coeffP0 l| ≤ (0.37 : ℝ) := by
  have hk : min l 45 < 46 := by omega
  unfold coeffP0
  generalize min l 45 = k at hk
  interval_cases k <;> norm_num

lemma wP0_mem : wP0Iv.mem (0.329266 : ℝ) := by
  simp only [Iv.mem, wP0Iv, Iv.ofIntScaled, SR, S]; norm_num

lemma coeffP0_mem (l : Fin 5) : (coeffP0Iv l).mem (coeffP0 l.val) := by
  fin_cases l <;> simp only [Iv.mem, coeffP0Iv, coeffP0, SR, S] <;> norm_num

lemma rp0_root_tiles_extra (p : Plan) (i : Fin 6) :
    Agrees p.built p.pool (p.extra i) (p.rep 1 p.topSite) := by
  rw [extra_eq_normSite, site_eq_normSite p (p.rep 1 p.topSite)]
  have hc : checkDistZ (extraBox i) YnBoxLit = true := by
    fin_cases i <;> decide
  exact agrees_norm_of_checkDistZ p hc (extra_mem_extraBox i) (Yn_mem p)

lemma rp0_guard_prefix_tiles_extra (p : Plan) (i : Fin 6) (l : Fin 5) :
    Agrees p.built p.pool (p.extra i)
      (guard (p.rep 1 p.topSite) (-0.971) (0.329266 * p.m) coeffP0 l.val) := by
  rw [extra_eq_normSite, site_eq_normSite p (p.rep 1 p.topSite), normSite_guard_eq]
  have hgm : (rp0Box l).mem
      ((p.m)⁻¹ • ((p.rep 1 p.topSite).1 - p.W) + (0.329266 * ((1.18 : ℝ) ^ l.val)⁻¹) • unitVec (-0.971),
       ((p.rep 1 p.topSite).2 - p.hw) / p.m + 0.329266 * ((1.18 : ℝ) ^ l.val)⁻¹ * coeffP0 l.val) := by
    refine shiftBox_mem (Yn_mem p) cosP0_mem sinP0_mem ?_ (coeffP0_mem l)
    have hmul := Iv.mem_mul (inv118_mem l) wP0_mem
    rwa [mul_comm] at hmul
  have hc : checkDistZ (extraBox i) (rp0Box l) = true := by
    fin_cases i <;> fin_cases l <;> decide
  exact agrees_norm_of_checkDistZ p hc (extra_mem_extraBox i) hgm

lemma rp0_tail_tiles_extra (p : Plan) (i : Fin 6) {l : ℕ} (hl : 5 ≤ l) :
    Agrees p.built p.pool (p.extra i)
      (guard (p.rep 1 p.topSite) (-0.971) (0.329266 * p.m) coeffP0 l) := by
  rw [extra_eq_normSite, site_eq_normSite p (p.rep 1 p.topSite), normSite_guard_eq]
  have hstep_nn : 0 ≤ 0.329266 * ((1.18 : ℝ) ^ l)⁻¹ := by positivity
  have hstep_le : 0.329266 * ((1.18 : ℝ) ^ l)⁻¹ ≤ (0.145 : ℝ) := by
    have h1 := inv_pow_118_antitone hl
    have h2 : (0.329266 : ℝ) * ((1.18 : ℝ) ^ 5)⁻¹ ≤ 0.145 := by norm_num
    nlinarith
  have hσ := coeffP0_abs_le l
  -- For all i ∈ Fin 6, checkTailGapZ YnBoxLit against extraBox i with (d_lo, h_hi) satisfying d_lo - h_hi ≥ 0.20
  have hcheck :
      ∃ dZ hZ : ℤ,
        0 ≤ dZ ∧ 0 ≤ hZ ∧
        checkTailGapZ (extraBox i) YnBoxLit dZ hZ = true ∧
        (1 + (0.37 : ℝ)) * (0.145 : ℝ) ≤ (dZ : ℝ) / SR - (hZ : ℝ) / SR := by
    fin_cases i
    · exact ⟨95000000000000000000, 17000000000000000000, by decide, by decide, by decide, by unfold SR S; norm_num⟩
    · exact ⟨198000000000000000000, 91000000000000000000, by decide, by decide, by decide, by unfold SR S; norm_num⟩
    · exact ⟨230000000000000000000, 47000000000000000000, by decide, by decide, by decide, by unfold SR S; norm_num⟩
    · exact ⟨377000000000000000000, 264000000000000000000, by decide, by decide, by decide, by unfold SR S; norm_num⟩
    · exact ⟨78000000000000000000, 57500000000000000000, by decide, by decide, by decide, by unfold SR S; norm_num⟩
    · exact ⟨576000000000000000000, 248000000000000000000, by decide, by decide, by decide, by unfold SR S; norm_num⟩
  obtain ⟨dZ, hZ, hdZ, hhZ, hc, hgap⟩ := hcheck
  obtain ⟨hd, hh⟩ := checkTailGapZ_sound hc (extra_mem_extraBox i) (Yn_mem p)
  exact agrees_norm_tail p hstep_nn hstep_le hσ
    (div_nonneg (by exact_mod_cast hdZ) SR_pos.le) hd hh
    (div_nonneg (by exact_mod_cast hhZ) SR_pos.le) hgap

/-- **H 组主定理 2（`p.rp0` 对 `range p.extra`）**：
    对任意 `p : Plan`，`Tiles p.built p.pool (range p.extra) p.rp0` 成立。 -/
theorem rp0_tiles_extra (p : Plan) : Tiles p.built p.pool (range p.extra) p.rp0 := by
  rintro _ ⟨i, rfl⟩ y hy
  unfold Plan.rp0 ray at hy
  rcases hy with rfl | ⟨l, rfl⟩
  · exact rp0_root_tiles_extra p i
  · by_cases hl : l < 5
    · exact rp0_guard_prefix_tiles_extra p i ⟨l, hl⟩
    · exact rp0_tail_tiles_extra p i (by omega)

/-! ## 第六部分：保护射线 `p.rr0` 对 `range p.extra` 的 `Tiles` 证明 -/

lemma coeffR0_abs_le (l : ℕ) : |coeffR0 l| ≤ (0.36 : ℝ) := by
  have hk : min l 45 < 46 := by omega
  unfold coeffR0
  generalize min l 45 = k at hk
  interval_cases k <;> norm_num

lemma rr0_step_le (l : ℕ) : 0.02 * ((1.18 : ℝ) ^ l)⁻¹ ≤ (0.02 : ℝ) := by
  have h1 : ((1.18 : ℝ) ^ l)⁻¹ ≤ 1 := by
    simpa using inv_pow_118_antitone (Nat.zero_le l)
  nlinarith

lemma rr0_base_mem_seg (p : Plan) :
    rr0SegPBox.mem ((p.m)⁻¹ • ((p.rep 2 p.botSite).1 - p.W)) := by
  have hB := B2n_mem p
  have h0 : (⟨0, 2000000000000000000⟩ : Iv).mem (0 : ℝ) := by
    simp only [Iv.mem, SR, S]; norm_num
  have hadd := (shiftBox_mem hB cosR0_mem sinR0_mem h0 (Iv.mem_ofIntScaled 0))
  exact ⟨by simpa [rr0SegPBox, shiftBox] using hadd.1,
         by simpa [rr0SegPBox, shiftBox] using hadd.2.1⟩

lemma rr0_guard_mem_seg (p : Plan) (l : ℕ) :
    rr0SegPBox.mem
      ((p.m)⁻¹ • ((p.rep 2 p.botSite).1 - p.W) + (0.02 * ((1.18 : ℝ) ^ l)⁻¹) • unitVec (-0.938)) := by
  have hB := B2n_mem p
  have hst : (⟨0, 2000000000000000000⟩ : Iv).mem (0.02 * ((1.18 : ℝ) ^ l)⁻¹) := by
    simp only [Iv.mem, SR, S]
    exact ⟨by norm_num, by linarith [rr0_step_le l]⟩
  have hadd := (shiftBox_mem hB cosR0_mem sinR0_mem hst (Iv.mem_ofIntScaled 0))
  exact ⟨by simpa [rr0SegPBox, shiftBox] using hadd.1,
         by simpa [rr0SegPBox, shiftBox] using hadd.2.1⟩

lemma rr0_4_blocked_by_ex0_rp0 (p : Plan) {y : P} {hy : ℝ} (hym : rr0SegPBox.mem y) :
    Agrees p.built p.pool (normSite p (extraZ 4) (extraSlope 4)) (normSite p y hy) := by
  have hrp0_m : (rp0Box 0).xy.mem
      ((p.m)⁻¹ • ((p.rep 1 p.topSite).1 - p.W) + (0.329266 * ((1.18 : ℝ) ^ (0 : ℕ))⁻¹) • unitVec (-0.971)) :=
    (shiftBox_mem (Yn_mem p) cosP0_mem sinP0_mem
      (by have h := Iv.mem_mul (inv118_mem 0) wP0_mem; rwa [mul_comm] at h)
      (coeffP0_mem 0)).xy
  have hc : checkFourZ (extraBox 4).xy rr0SegPBox (extraBox 0).xy (rp0Box 0).xy = true := by
    decide
  have hrp0_in_pool :
      p.W + p.m • ((p.m)⁻¹ • ((p.rep 1 p.topSite).1 - p.W) +
        (0.329266 * ((1.18 : ℝ) ^ (0 : ℕ))⁻¹) • unitVec (-0.971)) ∈ p.pool := by
    have heq := congrArg Prod.fst (normSite_guard_eq p ((p.m)⁻¹ • ((p.rep 1 p.topSite).1 - p.W))
      (((p.rep 1 p.topSite).2 - p.hw) / p.m) (-0.971) 0.329266 coeffP0 0)
    rw [← site_eq_normSite p (p.rep 1 p.topSite)] at heq
    have heq' : p.W + p.m • ((p.m)⁻¹ • ((p.rep 1 p.topSite).1 - p.W) +
        (0.329266 * ((1.18 : ℝ) ^ (0 : ℕ))⁻¹) • unitVec (-0.971)) =
      (guard (p.rep 1 p.topSite) (-0.971) (0.329266 * p.m) coeffP0 0).1 := heq.symm
    rw [heq']
    exact rp0_guard_fst_mem_pool p 0
  exact agrees_norm_of_checkFourZ p hc (extra_mem_extraBox 4).xy hym
    (extra_mem_extraBox 0).xy hrp0_m (extra_fst_mem_pool p 0) hrp0_in_pool

lemma rr0_non4_gap (p : Plan) (i : Fin 6) (hi : i ≠ 4) {step σ : ℝ}
    (hstep_nn : 0 ≤ step) (hstep_le : step ≤ (0.02 : ℝ)) (hσ : |σ| ≤ (0.36 : ℝ)) :
    Agrees p.built p.pool (normSite p (extraZ i) (extraSlope i))
      (normSite p ((p.m)⁻¹ • ((p.rep 2 p.botSite).1 - p.W) + step • unitVec (-0.938))
        (((p.rep 2 p.botSite).2 - p.hw) / p.m + step * σ)) := by
  have hcheck :
      ∃ dZ hZ : ℤ,
        0 ≤ dZ ∧ 0 ≤ hZ ∧
        checkTailGapZ (extraBox i) B2nBoxLit dZ hZ = true ∧
        (1 + (0.36 : ℝ)) * (0.02 : ℝ) ≤ (dZ : ℝ) / SR - (hZ : ℝ) / SR := by
    fin_cases i
    · exact ⟨86000000000000000000, 51000000000000000000, by decide, by decide, by decide, by unfold SR S; norm_num⟩
    · exact ⟨187000000000000000000, 124000000000000000000, by decide, by decide, by decide, by unfold SR S; norm_num⟩
    · exact ⟨205000000000000000000, 80000000000000000000, by decide, by decide, by decide, by unfold SR S; norm_num⟩
    · exact ⟨367000000000000000000, 297000000000000000000, by decide, by decide, by decide, by unfold SR S; norm_num⟩
    · exact absurd rfl hi
    · exact ⟨552000000000000000000, 281000000000000000000, by decide, by decide, by decide, by unfold SR S; norm_num⟩
  obtain ⟨dZ, hZ, hdZ, hhZ, hc, hgap⟩ := hcheck
  obtain ⟨hd, hh⟩ := checkTailGapZ_sound hc (extra_mem_extraBox i) (B2n_mem p)
  exact agrees_norm_tail p hstep_nn hstep_le hσ
    (div_nonneg (by exact_mod_cast hdZ) SR_pos.le) hd hh
    (div_nonneg (by exact_mod_cast hhZ) SR_pos.le) hgap

/-- **H 组主定理 3（`p.rr0` 对 `range p.extra`）**：
    对任意 `p : Plan`，`Tiles p.built p.pool (range p.extra) p.rr0` 成立。 -/
theorem rr0_tiles_extra (p : Plan) : Tiles p.built p.pool (range p.extra) p.rr0 := by
  rintro _ ⟨i, rfl⟩ y hy
  unfold Plan.rr0 ray at hy
  rw [extra_eq_normSite]
  rcases hy with rfl | ⟨l, rfl⟩
  · rw [site_eq_normSite p (p.rep 2 p.botSite)]
    by_cases hi : i = 4
    · subst hi
      exact rr0_4_blocked_by_ex0_rp0 p (rr0_base_mem_seg p)
    · simpa using rr0_non4_gap p i hi (step := 0) (σ := 0) le_rfl (by norm_num) (by norm_num)
  · rw [site_eq_normSite p (p.rep 2 p.botSite), normSite_guard_eq]
    by_cases hi : i = 4
    · subst hi
      exact rr0_4_blocked_by_ex0_rp0 p (rr0_guard_mem_seg p l)
    · exact rr0_non4_gap p i hi (by positivity) (rr0_step_le l) (coeffR0_abs_le l)

/-! ## 第七部分：汇总接口与公理审计 -/

/-- **H 组汇总定理**：全部三条保护射线 `p.rw0, p.rp0, p.rr0` 均对 `range p.extra` 在 `p.pool` 上满足 `Tiles`。 -/
theorem all_guard_rays_tiles_extra (p : Plan) :
    Tiles p.built p.pool (range p.extra) p.rw0 ∧
    Tiles p.built p.pool (range p.extra) p.rp0 ∧
    Tiles p.built p.pool (range p.extra) p.rr0 :=
  ⟨rw0_tiles_extra p, rp0_tiles_extra p, rr0_tiles_extra p⟩

#print axioms rw0_root_tiles_extra
#print axioms rw0_guard0_tiles_extra
#print axioms rw0_guard1_tiles_extra
#print axioms rw0_tail_tiles_extra
#print axioms rw0_tiles_extra
#print axioms rp0_root_tiles_extra
#print axioms rp0_guard_prefix_tiles_extra
#print axioms rp0_tail_tiles_extra
#print axioms rp0_tiles_extra
#print axioms rr0_4_blocked_by_ex0_rp0
#print axioms rr0_non4_gap
#print axioms rr0_tiles_extra
#print axioms all_guard_rays_tiles_extra

end

end DT.Lean24H
