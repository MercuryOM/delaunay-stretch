import Joint19

/-!
# Lean20A: 窄区间根收紧（依赖性消去 + 一步 Krawczyk 收缩）

独立命名空间：`DT.Lean20A`

本模块直接复用 `Anchored19` 已有 16 段 `10` 阶 Taylor 模型（**零重跑 ODE**）、`Transfer19` 与 `Joint19`，
通过**消去 `(xg, xh)` 在 `d = J₀ ∇m` 中的重复依赖性**并结合 `gTIv × bTIv` 上的极小收缩常数
`L_∞ ≤ 1.08 × 10⁻⁴`，将 `rootTableCore` 与 `DT.Path19.Ideal` 给出的根包围从
`Anchored19` 的 `1.25 × 10⁻⁸`（及 `hTIv` 的 `±2.65 × 10⁻⁸`）收紧超过 **25×（`G, B`）和 180×（`H`）**：

- `|G - GGR| ≤ 4.9696229001 × 10⁻¹⁰`（`G ∈ [-0.283907625042, -0.283907624048]`）
- `|B - BBR| ≤ 4.0448053022 × 10⁻¹⁰`（`B ∈ [ 0.712253165480,  0.712253166290]`）
- `|hOf G B - h0MidR| ≤ 1.4458143303 × 10⁻¹⁰`（`hOf G B ∈ [-0.398987264996, -0.398987264706]`）

从而无条件推出目标区间（左右裕度均 `> 4.0 × 10⁻⁹`）：
- `G ∈ [-28390763 / 10^8, -28390762 / 10^8]`
- `hOf G B ∈ [-39898727 / 10^8, -39898726 / 10^8]`

并直接导出 `DT.Lean18N.tight_strip_enclosure_R` 的 `Ideal` 版本 `ideal_tight_strip_enclosure_R`。
-/

open Set Real Filter Topology Metric
open DT.Anchored19 DT.Transfer19 DT.Path19

namespace DT.Lean20A

/-! ## 1. 精确整数常量（基于 Anchored19 既有 16 段 Taylor 模型） -/

def xgmZ : ℤ := 56116097107346136235
def xhmZ : ℤ := 63523474785568437175
def rxgZ : ℤ := 533511423
def rxhZ : ℤ := 229879715
def xgMSW : Nat × Nat := (82770668992336280387, 82770668992336280388)
def xhMSW : Nat × Nat := (77231911482024391201, 77231911482024391203)
def q0Z : ℤ := -87841943535877117389
def h0MidZ : ℤ := -39898726485124003367
def rh0Z : ℤ := 11
def L_tightZ : ℤ := 10793389778147612
def rem_TZ : ℤ := 134917373
def d0BoundZ : ℤ := 49561311628
def d1BoundZ : ℤ := 40313135649
def dhBoundZ : ℤ := 14204711680
def dqMaxZ : ℤ := 484138603684
def rGZ : ℤ := 49696229001
def rBZ : ℤ := 40448053022
def rHZ : ℤ := 14458143303

def xgMIv : Iv := Iv.ofIntScaled xgmZ
def xhMIv : Iv := Iv.ofIntScaled xhmZ
def q0Iv : Iv := Iv.ofIntScaled q0Z
def j00Iv : Iv := Iv.ofIntScaled J00Z
def j01Iv : Iv := Iv.ofIntScaled J01Z
def j11Iv : Iv := Iv.ofIntScaled J11Z
def cqgIv : Iv := Iv.sub j00Iv (Iv.mul q0Iv j01Iv)
def cqbIv : Iv := Iv.sub j01Iv (Iv.mul q0Iv j11Iv)

noncomputable def xgmR : ℝ := (xgmZ : ℝ) / SR
noncomputable def xhmR : ℝ := (xhmZ : ℝ) / SR
noncomputable def rxgR : ℝ := (rxgZ : ℝ) / SR
noncomputable def rxhR : ℝ := (rxhZ : ℝ) / SR
noncomputable def q0R : ℝ := (q0Z : ℝ) / SR
noncomputable def h0MidR : ℝ := (h0MidZ : ℝ) / SR
noncomputable def rGR : ℝ := (rGZ : ℝ) / SR
noncomputable def rBR : ℝ := (rBZ : ℝ) / SR
noncomputable def rHR : ℝ := (rHZ : ℝ) / SR

/-! ## 2. 精确区间函数：`K'(x), D'(x)` 与线性组合 `d_comb` -/

/-- `odeK0 U z` 对 `x` 的精确导数（在 `1 - x² > 0` 处）。 -/
noncomputable def odeKp (U z x : ℝ) : ℝ :=
  let omx2 := 1 - x ^ 2
  let c := Real.sqrt omx2
  let NK := 1 - 2 * x ^ 2 + U * (x ^ 3 * Real.cos z + omx2 * Real.sin z)
  let NKp := -4 * x + U * (3 * x ^ 2 * Real.cos z - 2 * x * Real.sin z)
  (NKp * omx2 + 3 * x * NK) / c ^ 5

/-- `odeD0 U z` 对 `x` 的精确导数（在 `1 - x² > 0` 处）。 -/
noncomputable def odeDp (U z x : ℝ) : ℝ :=
  let omx2 := 1 - x ^ 2
  let c := Real.sqrt omx2
  let ND := U * (Real.cos z + x * omx2 * Real.sin z) - x
  let NDp := U * (1 - 3 * x ^ 2) * Real.sin z - 1
  (NDp * omx2 + 3 * x * ND) / c ^ 5

/-- 显式（去函数依赖）的 `c₀ * mg + c₁ * mb`。 -/
noncomputable def dComb (U g b a c0 c1 xg xh : ℝ) : ℝ :=
  let h := -g - b + a
  let f1 := -1 + U * (Real.sin b * Real.cos g) + Real.cos b * odeK0 U g xg
  let f2 := U * (Real.cos b * Real.sin g) + Real.sin b * odeD0 U g xg
  let j1 := -1 + U * (Real.sin a * Real.cos h) + Real.cos a * odeK0 U h xh
  let j2 := U * (Real.cos a * Real.sin h) + Real.sin a * odeD0 U h xh
  let p := (1 - Real.cos b) / (1 + Real.cos a)
  let q := p - 1
  c0 * (f2 + j2) + c1 * (f1 - p * j1 - q * j2)

noncomputable def dCombDxg (U g b _a c0 c1 xg : ℝ) : ℝ :=
  c0 * (Real.sin b * odeDp U g xg) + c1 * (Real.cos b * odeKp U g xg)

noncomputable def dCombDxh (U g b a c0 c1 xh : ℝ) : ℝ :=
  let h := -g - b + a
  let p := (1 - Real.cos b) / (1 + Real.cos a)
  let q := p - 1
  c0 * (Real.sin a * odeDp U h xh) +
    c1 * (-(p * Real.cos a * odeKp U h xh) - q * Real.sin a * odeDp U h xh)

lemma dComb_eq_lin {U g b c0 c1 : ℝ} {x : ℝ → ℝ} :
    dComb U g b (switchA b) c0 c1 (x g) (x (hOf g b)) =
      c0 * mgFn U x g b + c1 * mbFn U x g b := by
  unfold dComb mgFn mbFn hOf F1 F2 switchAP
  ring

private lemma hasDerivAt_c3 {x : ℝ} (hpos : 0 < 1 - x ^ 2) :
    HasDerivAt (fun t : ℝ => (Real.sqrt (1 - t ^ 2)) ^ 3)
      (-(3 * x * Real.sqrt (1 - x ^ 2))) x := by
  have hd_om : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
    have := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x))
    exact this.congr_deriv (by ring)
  have hd_c : HasDerivAt (fun t : ℝ => Real.sqrt (1 - t ^ 2)) (-x / Real.sqrt (1 - x ^ 2)) x := by
    exact (hd_om.sqrt hpos.ne').congr_deriv (by ring)
  have hd_c3 := hd_c.pow 3
  refine hd_c3.congr_deriv ?_
  have hc_ne : Real.sqrt (1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hc_ne]
  ring

lemma hasDerivAt_odeK0_x {U z x : ℝ} (hpos : 0 < 1 - x ^ 2) :
    HasDerivAt (odeK0 U z) (odeKp U z x) x := by
  set omx2 := 1 - x ^ 2
  set c := Real.sqrt omx2
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hpos
  have hc_sq : c ^ 2 = omx2 := Real.sq_sqrt hpos.le
  have hc3_ne : c ^ 3 ≠ 0 := (pow_pos hc_pos 3).ne'
  have hd_om : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).congr_deriv (by ring)
  have hd_N : HasDerivAt (fun t : ℝ => 1 - 2 * t ^ 2 + U * (t ^ 3 * Real.cos z + (1 - t ^ 2) * Real.sin z))
      (-4 * x + U * (3 * x ^ 2 * Real.cos z - 2 * x * Real.sin z)) x := by
    have h1 := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).const_mul 2)
    have h2 := (((hasDerivAt_pow 3 x).mul_const (Real.cos z)).add
      (hd_om.mul_const (Real.sin z))).const_mul U
    exact (h1.add h2).congr_deriv (by ring)
  have hd_D := hasDerivAt_c3 hpos
  have hd := hd_N.div hd_D hc3_ne
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    change odeK0 U z t = (1 - 2 * t ^ 2 + U * (t ^ 3 * Real.cos z + (1 - t ^ 2) * Real.sin z)) / (Real.sqrt (1 - t ^ 2)) ^ 3
    unfold odeK0; rw [div_eq_mul_inv])).congr_deriv ?_
  unfold odeKp
  dsimp only
  field_simp [hc_pos.ne']
  rw [show c ^ 2 = omx2 from hc_sq]
  ring

lemma hasDerivAt_odeD0_x {U z x : ℝ} (hpos : 0 < 1 - x ^ 2) :
    HasDerivAt (odeD0 U z) (odeDp U z x) x := by
  set omx2 := 1 - x ^ 2
  set c := Real.sqrt omx2
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hpos
  have hc_sq : c ^ 2 = omx2 := Real.sq_sqrt hpos.le
  have hc3_ne : c ^ 3 ≠ 0 := (pow_pos hc_pos 3).ne'
  have hd_om : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x :=
    ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)).congr_deriv (by ring)
  have hd_N : HasDerivAt (fun t : ℝ => U * (Real.cos z + t * (1 - t ^ 2) * Real.sin z) - t)
      (U * (1 - 3 * x ^ 2) * Real.sin z - 1) x := by
    have h1 := ((hasDerivAt_id' x).mul hd_om).mul_const (Real.sin z)
    have h2 := ((hasDerivAt_const x (Real.cos z)).add h1).const_mul U
    exact (h2.sub (hasDerivAt_id' x)).congr_deriv (by ring)
  have hd_D := hasDerivAt_c3 hpos
  have hd := hd_N.div hd_D hc3_ne
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun t => by
    change odeD0 U z t = (U * (Real.cos z + t * (1 - t ^ 2) * Real.sin z) - t) / (Real.sqrt (1 - t ^ 2)) ^ 3
    unfold odeD0; rw [div_eq_mul_inv])).congr_deriv ?_
  unfold odeDp
  dsimp only
  field_simp [hc_pos.ne']
  rw [show c ^ 2 = omx2 from hc_sq]
  ring

lemma hasDerivAt_dComb_xg {U g b a c0 c1 xg xh : ℝ} (hpos : 0 < 1 - xg ^ 2) :
    HasDerivAt (fun t => dComb U g b a c0 c1 t xh) (dCombDxg U g b a c0 c1 xg) xg := by
  unfold dComb dCombDxg
  dsimp only
  have hk := hasDerivAt_odeK0_x (U := U) (z := g) hpos
  have hd := hasDerivAt_odeD0_x (U := U) (z := g) hpos
  have hf1 := (hasDerivAt_const xg (-1 + U * (Real.sin b * Real.cos g))).add (hk.const_mul (Real.cos b))
  have hf2 := (hasDerivAt_const xg (U * (Real.cos b * Real.sin g))).add (hd.const_mul (Real.sin b))
  have hj1 := hasDerivAt_const xg (-1 + U * (Real.sin a * Real.cos (-g - b + a)) + Real.cos a * odeK0 U (-g - b + a) xh)
  have hj2 := hasDerivAt_const xg (U * (Real.cos a * Real.sin (-g - b + a)) + Real.sin a * odeD0 U (-g - b + a) xh)
  have hres := ((hf2.add hj2).const_mul c0).add
    (((hf1.sub (hj1.const_mul ((1 - Real.cos b) / (1 + Real.cos a)))).sub
      (hj2.const_mul ((1 - Real.cos b) / (1 + Real.cos a) - 1))).const_mul c1)
  exact hres.congr_deriv (by ring)

lemma hasDerivAt_dComb_xh {U g b a c0 c1 xg xh : ℝ} (hpos : 0 < 1 - xh ^ 2) :
    HasDerivAt (fun t => dComb U g b a c0 c1 xg t) (dCombDxh U g b a c0 c1 xh) xh := by
  unfold dComb dCombDxh
  dsimp only
  have hk := hasDerivAt_odeK0_x (U := U) (z := -g - b + a) hpos
  have hd := hasDerivAt_odeD0_x (U := U) (z := -g - b + a) hpos
  have hf1 := hasDerivAt_const xh (-1 + U * (Real.sin b * Real.cos g) + Real.cos b * odeK0 U g xg)
  have hf2 := hasDerivAt_const xh (U * (Real.cos b * Real.sin g) + Real.sin b * odeD0 U g xg)
  have hj1 := (hasDerivAt_const xh (-1 + U * (Real.sin a * Real.cos (-g - b + a)))).add (hk.const_mul (Real.cos a))
  have hj2 := (hasDerivAt_const xh (U * (Real.cos a * Real.sin (-g - b + a)))).add (hd.const_mul (Real.sin a))
  have hres := ((hf2.add hj2).const_mul c0).add
    (((hf1.sub (hj1.const_mul ((1 - Real.cos b) / (1 + Real.cos a)))).sub
      (hj2.const_mul ((1 - Real.cos b) / (1 + Real.cos a) - 1))).const_mul c1)
  exact hres.congr_deriv (by ring)

/-! ## 3. 区间版 `ivKD_deriv`, `ivDComb`, `ivDCombErr` 及可靠性证明 -/

def ivKD_deriv (xI gI : Iv) (sw : Nat × Nat) : Iv × Iv :=
  let cg := Iv.cosMac gI
  let sg := Iv.sinMacNeg gI
  let one := Iv.ofIntScaled S
  let two := Iv.ofIntScaled (2 * S)
  let three := Iv.ofIntScaled (3 * S)
  let four := Iv.ofIntScaled (4 * S)
  let x2 := Iv.sq xI
  let x3 := Iv.mul x2 xI
  let omx2 := Iv.sub one x2
  let c : Iv := ⟨sw.1, sw.2⟩
  let c2 := Iv.mul c c
  let c3 := Iv.mul c c2
  let c5 := Iv.mul c3 c2
  let NK := Iv.add (Iv.sub one (Iv.mul two x2))
    (Iv.mul UIv (Iv.add (Iv.mul x3 cg) (Iv.mul omx2 sg)))
  let NKp := Iv.add (Iv.neg (Iv.mul four xI))
    (Iv.mul UIv (Iv.sub (Iv.mul (Iv.mul three x2) cg) (Iv.mul (Iv.mul two xI) sg)))
  let Kp := Iv.div (Iv.add (Iv.mul NKp omx2) (Iv.mul (Iv.mul three xI) NK)) c5
  let ND := Iv.sub (Iv.mul UIv (Iv.add cg (Iv.mul (Iv.mul xI omx2) sg))) xI
  let NDp := Iv.sub (Iv.mul UIv (Iv.mul (Iv.sub one (Iv.mul three x2)) sg)) one
  let Dp := Iv.div (Iv.add (Iv.mul NDp omx2) (Iv.mul (Iv.mul three xI) ND)) c5
  (Kp, Dp)

def kdhDerivPremOk (xI : Iv) (sw : Nat × Nat) : Bool :=
  let omx2 := Iv.sub (Iv.ofIntScaled S) (Iv.sq xI)
  let c : Iv := ⟨sw.1, sw.2⟩
  let c2 := Iv.mul c c
  let c3 := Iv.mul c c2
  let c5 := Iv.mul c3 c2
  (0 < omx2.lo) && (0 < sw.1) &&
  ((sw.1 : ℤ) * (sw.1 : ℤ) ≤ omx2.lo * S) &&
  (omx2.hi * S ≤ (sw.2 : ℤ) * (sw.2 : ℤ)) &&
  (0 < c3.lo) && (0 < c5.lo)

def ivDComb (gI bI aI xgI xhI c0I c1I : Iv) (swg swh : Nat × Nat) : Iv :=
  let (Kg, Dg, _, cg, sg) := ivKDH xgI gI swg
  let cb := Iv.cosMac bI; let sb := Iv.sinMacPos bI
  let ca := Iv.cosMac aI; let sa := Iv.sinMacPos aI
  let hI := Iv.add (Iv.sub (Iv.neg gI) bI) aI
  let (Kh, Dh, _, ch, sh) := ivKDH xhI hI swh
  let one := Iv.ofIntScaled S
  let f1 := Iv.add (Iv.add (Iv.neg one) (Iv.mul UIv (Iv.mul sb cg))) (Iv.mul cb Kg)
  let f2 := Iv.add (Iv.mul UIv (Iv.mul cb sg)) (Iv.mul sb Dg)
  let j1 := Iv.add (Iv.add (Iv.neg one) (Iv.mul UIv (Iv.mul sa ch))) (Iv.mul ca Kh)
  let j2 := Iv.add (Iv.mul UIv (Iv.mul ca sh)) (Iv.mul sa Dh)
  let p := Iv.div (Iv.sub one cb) (Iv.add one ca)
  let q := Iv.sub p one
  Iv.add (Iv.mul c0I (Iv.add f2 j2)) (Iv.mul c1I (Iv.sub (Iv.sub f1 (Iv.mul p j1)) (Iv.mul q j2)))

def ivDCombErr (gI bI aI xgI xhI c0I c1I : Iv) (swg swh : Nat × Nat) : Iv × Iv :=
  let (Kgp, Dgp) := ivKD_deriv xgI gI swg
  let hI := Iv.add (Iv.sub (Iv.neg gI) bI) aI
  let (Khp, Dhp) := ivKD_deriv xhI hI swh
  let cb := Iv.cosMac bI; let sb := Iv.sinMacPos bI
  let ca := Iv.cosMac aI; let sa := Iv.sinMacPos aI
  let one := Iv.ofIntScaled S
  let p := Iv.div (Iv.sub one cb) (Iv.add one ca)
  let q := Iv.sub p one
  let dmg_xg := Iv.mul sb Dgp
  let dmg_xh := Iv.mul sa Dhp
  let dmb_xg := Iv.mul cb Kgp
  let dmb_xh := Iv.sub (Iv.neg (Iv.mul (Iv.mul p ca) Khp)) (Iv.mul (Iv.mul q sa) Dhp)
  (Iv.add (Iv.mul c0I dmg_xg) (Iv.mul c1I dmb_xg),
   Iv.add (Iv.mul c0I dmg_xh) (Iv.mul c1I dmb_xh))

def cdivMul (a b : ℤ) : ℤ := cdiv (a * b)

private lemma mem_one_iv : (Iv.ofIntScaled S).mem (1 : ℝ) := by
  have heq : (S : ℝ) / SR = 1 := by change SR / SR = 1; exact div_self SR_ne
  exact ⟨by change (S : ℝ) / SR ≤ 1; linarith, by change 1 ≤ (S : ℝ) / SR; linarith⟩

private lemma mem_nat_iv (n : ℕ) : (Iv.ofIntScaled ((n : ℤ) * S)).mem (n : ℝ) := by
  have heq : (((n : ℤ) * S : ℤ) : ℝ) / SR = (n : ℝ) := by
    rw [Int.cast_mul]; change (n : ℝ) * SR / SR = (n : ℝ); field_simp [SR_ne]
  exact ⟨by change (((n : ℤ) * S : ℤ) : ℝ) / SR ≤ (n : ℝ); linarith,
         by change (n : ℝ) ≤ (((n : ℤ) * S : ℤ) : ℝ) / SR; linarith⟩

private lemma mem_two_iv : (Iv.ofIntScaled (2 * S)).mem (2 : ℝ) := by
  simpa using mem_nat_iv 2

private lemma mem_three_iv : (Iv.ofIntScaled (3 * S)).mem (3 : ℝ) := by
  simpa using mem_nat_iv 3

private lemma mem_four_iv : (Iv.ofIntScaled (4 * S)).mem (4 : ℝ) := by
  simpa using mem_nat_iv 4

private theorem mem_ivKDH_local {U g : ℝ} {xI gI : Iv} {sw : Nat × Nat} {xv : ℝ}
    (hU : UIv.mem U) (hg_np : g ≤ 0) (hg : gI.mem g) (hx : xI.mem xv)
    (hsw : kdhPremOk xI sw = true) :
    let (K, D, H, cg, sg) := ivKDH xI gI sw
    K.mem (odeK0 U g xv) ∧ D.mem (odeD0 U g xv) ∧ H.mem (odeH0 U g xv) ∧
    cg.mem (Real.cos g) ∧ sg.mem (Real.sin g) := by
  simp only [kdhPremOk, Bool.and_eq_true, decide_eq_true_eq] at hsw
  rcases hsw with ⟨⟨⟨⟨homx_pos, _⟩, hsw1⟩, hsw2⟩, hc3_pos⟩
  have h1 := mem_one_iv; have h2 := mem_two_iv
  have hcg := Iv.mem_cosMac hg; have hsg := Iv.mem_sinMacNeg hg_np hg
  have hx2 := Iv.mem_sq hx
  have hx3 : (Iv.mul (Iv.sq xI) xI).mem (xv ^ 3) := by
    have := Iv.mem_mul hx2 hx; rwa [show xv ^ 2 * xv = xv ^ 3 by ring] at this
  have homx2 := Iv.mem_sub h1 hx2
  have hc := Iv.mem_sqrtWith sw homx_pos.le hsw1 hsw2 homx2
  have hc3 : (Iv.mul ⟨sw.1, sw.2⟩ (Iv.mul ⟨sw.1, sw.2⟩ ⟨sw.1, sw.2⟩)).mem
      ((Real.sqrt (1 - xv ^ 2)) ^ 3) := by
    have := Iv.mem_mul hc (Iv.mem_mul hc hc)
    rwa [show Real.sqrt (1 - xv ^ 2) * (Real.sqrt (1 - xv ^ 2) * Real.sqrt (1 - xv ^ 2)) =
      (Real.sqrt (1 - xv ^ 2)) ^ 3 by ring] at this
  have hnumK := Iv.mem_add (Iv.mem_sub h1 (Iv.mem_mul h2 hx2))
    (Iv.mem_mul hU (Iv.mem_add (Iv.mem_mul hx3 hcg) (Iv.mem_mul homx2 hsg)))
  have hnumD := Iv.mem_sub
    (Iv.mem_mul hU (Iv.mem_add hcg (Iv.mem_mul (Iv.mem_mul hx homx2) hsg))) hx
  have hnumH := Iv.mem_sub (Iv.mem_mul (Iv.mem_mul (Iv.mem_sub h2 hx2) hU) (Iv.mem_mul hx hcg)) h1
  rw [show (2 - xv ^ 2) * U * (xv * Real.cos g) - 1 = (2 - xv ^ 2) * U * xv * Real.cos g - 1 by ring] at hnumH
  exact ⟨Iv.mem_div_of_pos hc3_pos hnumK hc3,
         Iv.mem_div_of_pos hc3_pos hnumD hc3,
         Iv.mem_div_of_pos hc3_pos hnumH hc3, hcg, hsg⟩

private theorem mem_ivKD_deriv {U g : ℝ} {xI gI : Iv} {sw : Nat × Nat} {xv : ℝ}
    (hU : UIv.mem U) (hg_np : g ≤ 0) (hg : gI.mem g) (hx : xI.mem xv)
    (hsw : kdhDerivPremOk xI sw = true) :
    let (Kp, Dp) := ivKD_deriv xI gI sw
    Kp.mem (odeKp U g xv) ∧ Dp.mem (odeDp U g xv) := by
  simp only [kdhDerivPremOk, Bool.and_eq_true, decide_eq_true_eq] at hsw
  rcases hsw with ⟨⟨⟨⟨⟨homx_pos, _⟩, hsw1⟩, hsw2⟩, _⟩, hc5_pos⟩
  have h1 := mem_one_iv; have h2 := mem_two_iv; have h3 := mem_three_iv; have h4 := mem_four_iv
  have hcg := Iv.mem_cosMac hg; have hsg := Iv.mem_sinMacNeg hg_np hg
  have hx2 := Iv.mem_sq hx
  have hx3 : (Iv.mul (Iv.sq xI) xI).mem (xv ^ 3) := by
    have := Iv.mem_mul hx2 hx; rwa [show xv ^ 2 * xv = xv ^ 3 by ring] at this
  have homx2 := Iv.mem_sub h1 hx2
  have hc := Iv.mem_sqrtWith sw homx_pos.le hsw1 hsw2 homx2
  have hc2 := Iv.mem_mul hc hc
  have hc5 : (Iv.mul (Iv.mul ⟨sw.1, sw.2⟩ (Iv.mul ⟨sw.1, sw.2⟩ ⟨sw.1, sw.2⟩))
      (Iv.mul ⟨sw.1, sw.2⟩ ⟨sw.1, sw.2⟩)).mem ((Real.sqrt (1 - xv ^ 2)) ^ 5) := by
    have hc3' := Iv.mem_mul hc hc2
    have := Iv.mem_mul hc3' hc2
    rwa [show Real.sqrt (1 - xv ^ 2) * (Real.sqrt (1 - xv ^ 2) * Real.sqrt (1 - xv ^ 2)) *
      (Real.sqrt (1 - xv ^ 2) * Real.sqrt (1 - xv ^ 2)) = (Real.sqrt (1 - xv ^ 2)) ^ 5 by ring] at this
  have hNK := Iv.mem_add (Iv.mem_sub h1 (Iv.mem_mul h2 hx2))
    (Iv.mem_mul hU (Iv.mem_add (Iv.mem_mul hx3 hcg) (Iv.mem_mul homx2 hsg)))
  have hNKp := Iv.mem_add (Iv.mem_neg (Iv.mem_mul h4 hx))
    (Iv.mem_mul hU (Iv.mem_sub (Iv.mem_mul (Iv.mem_mul h3 hx2) hcg) (Iv.mem_mul (Iv.mem_mul h2 hx) hsg)))
  have hnumKp := Iv.mem_add (Iv.mem_mul hNKp homx2) (Iv.mem_mul (Iv.mem_mul h3 hx) hNK)
  have hND := Iv.mem_sub
    (Iv.mem_mul hU (Iv.mem_add hcg (Iv.mem_mul (Iv.mem_mul hx homx2) hsg))) hx
  have hNDp := Iv.mem_sub (Iv.mem_mul hU (Iv.mem_mul (Iv.mem_sub h1 (Iv.mem_mul h3 hx2)) hsg)) h1
  have hnumDp := Iv.mem_add (Iv.mem_mul hNDp homx2) (Iv.mem_mul (Iv.mem_mul h3 hx) hND)
  constructor
  · have hres := Iv.mem_div_of_pos hc5_pos hnumKp hc5
    have heq : (-(4 * xv) + U * (3 * xv ^ 2 * Real.cos g - 2 * xv * Real.sin g)) * (1 - xv ^ 2) +
        3 * xv * (1 - 2 * xv ^ 2 + U * (xv ^ 3 * Real.cos g + (1 - xv ^ 2) * Real.sin g)) =
        (-4 * xv + U * (3 * xv ^ 2 * Real.cos g - 2 * xv * Real.sin g)) * (1 - xv ^ 2) +
        3 * xv * (1 - 2 * xv ^ 2 + U * (xv ^ 3 * Real.cos g + (1 - xv ^ 2) * Real.sin g)) := by ring
    simpa [odeKp, heq] using hres
  · have hres := Iv.mem_div_of_pos hc5_pos hnumDp hc5
    have heq : (U * ((1 - 3 * xv ^ 2) * Real.sin g) - 1) * (1 - xv ^ 2) +
        3 * xv * (U * (Real.cos g + xv * (1 - xv ^ 2) * Real.sin g) - xv) =
        (U * (1 - 3 * xv ^ 2) * Real.sin g - 1) * (1 - xv ^ 2) +
        3 * xv * (U * (Real.cos g + xv * (1 - xv ^ 2) * Real.sin g) - xv) := by ring
    simpa [odeDp, heq] using hres

private theorem mem_ivDComb {U g b a c0 c1 xg xh : ℝ} {gI bI aI xgI xhI c0I c1I : Iv}
    {swg swh : Nat × Nat}
    (hU : UIv.mem U) (hg_np : g ≤ 0) (hh_np : -g - b + a ≤ 0)
    (hb_nn : 0 ≤ b) (ha_nn : 0 ≤ a)
    (hg : gI.mem g) (hb : bI.mem b) (ha : aI.mem a)
    (hxg : xgI.mem xg) (hxh : xhI.mem xh) (hc0 : c0I.mem c0) (hc1 : c1I.mem c1)
    (hswg : kdhPremOk xgI swg = true) (hswh : kdhPremOk xhI swh = true)
    (h1pca : 0 < (Iv.add (Iv.ofIntScaled S) (Iv.cosMac aI)).lo) :
    (ivDComb gI bI aI xgI xhI c0I c1I swg swh).mem (dComb U g b a c0 c1 xg xh) := by
  have h1 := mem_one_iv
  have hh_mem : (Iv.add (Iv.sub (Iv.neg gI) bI) aI).mem (-g - b + a) :=
    Iv.mem_add (Iv.mem_sub (Iv.mem_neg hg) hb) ha
  have hKDHg := mem_ivKDH_local hU hg_np hg hxg hswg
  have hKDHh := mem_ivKDH_local hU hh_np hh_mem hxh hswh
  have hcb := Iv.mem_cosMac hb; have hsb := Iv.mem_sinMacPos hb_nn hb
  have hca := Iv.mem_cosMac ha; have hsa := Iv.mem_sinMacPos ha_nn ha
  have hf1 := Iv.mem_add (Iv.mem_add (Iv.mem_neg h1) (Iv.mem_mul hU (Iv.mem_mul hsb hKDHg.2.2.2.1)))
    (Iv.mem_mul hcb hKDHg.1)
  have hf2 := Iv.mem_add (Iv.mem_mul hU (Iv.mem_mul hcb hKDHg.2.2.2.2)) (Iv.mem_mul hsb hKDHg.2.1)
  have hj1 := Iv.mem_add (Iv.mem_add (Iv.mem_neg h1) (Iv.mem_mul hU (Iv.mem_mul hsa hKDHh.2.2.2.1)))
    (Iv.mem_mul hca hKDHh.1)
  have hj2 := Iv.mem_add (Iv.mem_mul hU (Iv.mem_mul hca hKDHh.2.2.2.2)) (Iv.mem_mul hsa hKDHh.2.1)
  have hp := Iv.mem_div_of_pos h1pca (Iv.mem_sub h1 hcb) (Iv.mem_add h1 hca)
  have hq := Iv.mem_sub hp h1
  exact Iv.mem_add (Iv.mem_mul hc0 (Iv.mem_add hf2 hj2))
    (Iv.mem_mul hc1 (Iv.mem_sub (Iv.mem_sub hf1 (Iv.mem_mul hp hj1)) (Iv.mem_mul hq hj2)))

private theorem mem_ivDCombErr {U g b a c0 c1 xg xh : ℝ} {gI bI aI xgI xhI c0I c1I : Iv}
    {swg swh : Nat × Nat}
    (hU : UIv.mem U) (hg_np : g ≤ 0) (hh_np : -g - b + a ≤ 0)
    (hb_nn : 0 ≤ b) (ha_nn : 0 ≤ a)
    (hg : gI.mem g) (hb : bI.mem b) (ha : aI.mem a)
    (hxg : xgI.mem xg) (hxh : xhI.mem xh) (hc0 : c0I.mem c0) (hc1 : c1I.mem c1)
    (hswg : kdhDerivPremOk xgI swg = true) (hswh : kdhDerivPremOk xhI swh = true)
    (h1pca : 0 < (Iv.add (Iv.ofIntScaled S) (Iv.cosMac aI)).lo) :
    (ivDCombErr gI bI aI xgI xhI c0I c1I swg swh).1.mem (dCombDxg U g b a c0 c1 xg) ∧
    (ivDCombErr gI bI aI xgI xhI c0I c1I swg swh).2.mem (dCombDxh U g b a c0 c1 xh) := by
  have h1 := mem_one_iv
  have hh_mem : (Iv.add (Iv.sub (Iv.neg gI) bI) aI).mem (-g - b + a) :=
    Iv.mem_add (Iv.mem_sub (Iv.mem_neg hg) hb) ha
  have hdg := mem_ivKD_deriv hU hg_np hg hxg hswg
  have hdh := mem_ivKD_deriv hU hh_np hh_mem hxh hswh
  have hcb := Iv.mem_cosMac hb; have hsb := Iv.mem_sinMacPos hb_nn hb
  have hca := Iv.mem_cosMac ha; have hsa := Iv.mem_sinMacPos ha_nn ha
  have hp := Iv.mem_div_of_pos h1pca (Iv.mem_sub h1 hcb) (Iv.mem_add h1 hca)
  have hq := Iv.mem_sub hp h1
  constructor
  · exact Iv.mem_add (Iv.mem_mul hc0 (Iv.mem_mul hsb hdg.2))
      (Iv.mem_mul hc1 (Iv.mem_mul hcb hdg.1))
  · exact Iv.mem_add (Iv.mem_mul hc0 (Iv.mem_mul hsa hdh.2))
      (Iv.mem_mul hc1 (Iv.mem_sub (Iv.mem_neg (Iv.mem_mul (Iv.mem_mul hp hca) hdh.1))
        (Iv.mem_mul (Iv.mem_mul hq hsa) hdh.2)))

private theorem mem_ivM_local {U g b : ℝ} {x : ℝ → ℝ}
    {gI bI aI xgI xhI : Iv} {swg swh : Nat × Nat}
    (hU : UIv.mem U) (hg_np : g ≤ 0) (hh_np : hOf g b ≤ 0)
    (hb_nn : 0 ≤ b) (ha_nn : 0 ≤ switchA b)
    (hg : gI.mem g) (hb : bI.mem b) (ha : aI.mem (switchA b))
    (hxg : xgI.mem (x g)) (hxh : xhI.mem (x (hOf g b)))
    (hswg : kdhPremOk xgI swg = true) (hswh : kdhPremOk xhI swh = true)
    (h1pca : 0 < (Iv.add (Iv.ofIntScaled S) (Iv.cosMac aI)).lo) :
    let mb := ivM gI bI aI xgI xhI swg swh
    mb.mgg.mem (mggFn U x g b) ∧ mb.mgb.mem (mgbFn U x g b) ∧ mb.mbb.mem (mbbFn U x g b) := by
  have h1 := mem_one_iv; have h2 := mem_two_iv
  have hKDHg := mem_ivKDH_local hU hg_np hg hxg hswg
  have hh_mem : (Iv.add (Iv.sub (Iv.neg gI) bI) aI).mem (hOf g b) :=
    Iv.mem_add (Iv.mem_sub (Iv.mem_neg hg) hb) ha
  have hKDHh := mem_ivKDH_local hU hh_np hh_mem hxh hswh
  have hcb := Iv.mem_cosMac hb; have hsb := Iv.mem_sinMacPos hb_nn hb
  have hca := Iv.mem_cosMac ha; have hsa := Iv.mem_sinMacPos ha_nn ha
  have hKg := hKDHg.1; have hDg := hKDHg.2.1; have hHg := hKDHg.2.2.1
  have hcg := hKDHg.2.2.2.1; have hsg := hKDHg.2.2.2.2
  have hKh := hKDHh.1; have hDh := hKDHh.2.1; have hHh := hKDHh.2.2.1
  have hch := hKDHh.2.2.2.1; have hsh := hKDHh.2.2.2.2
  have hf3 := Iv.mem_sub (Iv.mem_mul hU (Iv.mem_mul hcb hcg)) (Iv.mem_mul hsb hKg)
  rw [show U * (Real.cos b * Real.cos g) - Real.sin b * odeK0 U g (x g) = F3 U g b (odeK0 U g (x g)) by unfold F3; ring] at hf3
  have hf4 := Iv.mem_add (Iv.mem_neg (Iv.mem_mul hU (Iv.mem_mul hsb hsg))) (Iv.mem_mul hcb hDg)
  rw [show -(U * (Real.sin b * Real.sin g)) + Real.cos b * odeD0 U g (x g) = F4 U g b (odeD0 U g (x g)) by unfold F4; ring] at hf4
  have hf5 := Iv.mem_add (Iv.mem_mul hU (Iv.mem_mul hcb hcg)) (Iv.mem_mul hsb hHg)
  rw [show U * (Real.cos b * Real.cos g) + Real.sin b * odeH0 U g (x g) = F5 U g b (odeH0 U g (x g)) by unfold F5; ring] at hf5
  have hj1 := Iv.mem_add (Iv.mem_add (Iv.mem_neg h1) (Iv.mem_mul hU (Iv.mem_mul hsa hch))) (Iv.mem_mul hca hKh)
  rw [show -1 + U * (Real.sin (switchA b) * Real.cos (hOf g b)) + Real.cos (switchA b) * odeK0 U (hOf g b) (x (hOf g b)) =
    F1 U (hOf g b) (switchA b) (odeK0 U (hOf g b) (x (hOf g b))) by unfold F1; ring] at hj1
  have hj2 := Iv.mem_add (Iv.mem_mul hU (Iv.mem_mul hca hsh)) (Iv.mem_mul hsa hDh)
  rw [show U * (Real.cos (switchA b) * Real.sin (hOf g b)) + Real.sin (switchA b) * odeD0 U (hOf g b) (x (hOf g b)) =
    F2 U (hOf g b) (switchA b) (odeD0 U (hOf g b) (x (hOf g b))) by unfold F2; ring] at hj2
  have hj3 := Iv.mem_sub (Iv.mem_mul hU (Iv.mem_mul hca hch)) (Iv.mem_mul hsa hKh)
  rw [show U * (Real.cos (switchA b) * Real.cos (hOf g b)) - Real.sin (switchA b) * odeK0 U (hOf g b) (x (hOf g b)) =
    F3 U (hOf g b) (switchA b) (odeK0 U (hOf g b) (x (hOf g b))) by unfold F3; ring] at hj3
  have hj4 := Iv.mem_add (Iv.mem_neg (Iv.mem_mul hU (Iv.mem_mul hsa hsh))) (Iv.mem_mul hca hDh)
  rw [show -(U * (Real.sin (switchA b) * Real.sin (hOf g b))) + Real.cos (switchA b) * odeD0 U (hOf g b) (x (hOf g b)) =
    F4 U (hOf g b) (switchA b) (odeD0 U (hOf g b) (x (hOf g b))) by unfold F4; ring] at hj4
  have hj5 := Iv.mem_add (Iv.mem_mul hU (Iv.mem_mul hca hch)) (Iv.mem_mul hsa hHh)
  rw [show U * (Real.cos (switchA b) * Real.cos (hOf g b)) + Real.sin (switchA b) * odeH0 U (hOf g b) (x (hOf g b)) =
    F5 U (hOf g b) (switchA b) (odeH0 U (hOf g b) (x (hOf g b))) by unfold F5; ring] at hj5
  have hp := Iv.mem_div_of_pos h1pca (Iv.mem_sub h1 hcb) (Iv.mem_add h1 hca)
  have hq := Iv.mem_sub hp h1
  have hr := Iv.mem_div_of_pos h1pca (Iv.mem_add hsb (Iv.mem_mul hsa (Iv.mem_sq hp))) (Iv.mem_add h1 hca)
  refine ⟨Iv.mem_sub hf5 hj5,
    Iv.mem_add (Iv.mem_add hf4 (Iv.mem_mul hp hj4)) (Iv.mem_mul hq hj5), ?_⟩
  have hres := Iv.mem_sub
    (Iv.mem_sub (Iv.mem_sub (Iv.mem_sub hf3 (Iv.mem_mul (Iv.mem_sq hp) hj3))
      (Iv.mem_mul h2 (Iv.mem_mul (Iv.mem_mul hp hq) hj4)))
      (Iv.mem_mul (Iv.mem_sq hq) hj5))
    (Iv.mem_mul hr (Iv.mem_add hj1 hj2))
  -- Cleanly rewrite to mbbFn
  have heq :
      F3 U g b (odeK0 U g (x g)) -
        ((1 - Real.cos b) / (1 + Real.cos (switchA b))) ^ 2 * F3 U (hOf g b) (switchA b) (odeK0 U (hOf g b) (x (hOf g b))) -
        2 * ((1 - Real.cos b) / (1 + Real.cos (switchA b)) * ((1 - Real.cos b) / (1 + Real.cos (switchA b)) - 1) *
          F4 U (hOf g b) (switchA b) (odeD0 U (hOf g b) (x (hOf g b)))) -
        ((1 - Real.cos b) / (1 + Real.cos (switchA b)) - 1) ^ 2 * F5 U (hOf g b) (switchA b) (odeH0 U (hOf g b) (x (hOf g b))) -
        (Real.sin b + Real.sin (switchA b) * ((1 - Real.cos b) / (1 + Real.cos (switchA b))) ^ 2) / (1 + Real.cos (switchA b)) *
          (F1 U (hOf g b) (switchA b) (odeK0 U (hOf g b) (x (hOf g b))) + F2 U (hOf g b) (switchA b) (odeD0 U (hOf g b) (x (hOf g b)))) =
      mbbFn U x g b := by
    unfold mbbFn switchAR switchAP; ring
  exact heq ▸ hres

private lemma aBoxCheck_sound_local {b : ℝ} {bI aI : Iv} (hb : bI.mem b) (ha_le : aI.lo ≤ aI.hi)
    (hok : aBoxCheck bI aI = true) : aI.mem (switchA b) := by
  simp only [aBoxCheck, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨hb1, hb2⟩, ha1⟩, ha2⟩, hlo⟩, hhi⟩
  refine switchA_mem_iv hb ⟨?_, ?_⟩ ⟨ha1, ?_⟩ ha_le hlo hhi
  · have : (0.70 : ℝ) = (70000000000000000000 : ℝ) / SR := by unfold SR S; norm_num
    rw [this]; exact div_le_div_of_nonneg_right (by exact_mod_cast hb1) SR_pos.le
  · have : (0.72 : ℝ) = (72000000000000000000 : ℝ) / SR := by unfold SR S; norm_num
    rw [this]; exact div_le_div_of_nonneg_right (by exact_mod_cast hb2) SR_pos.le
  · have : (0.5 : ℝ) = (50000000000000000000 : ℝ) / SR := by unfold SR S; norm_num
    rw [this]; exact div_le_div_of_nonneg_right (by exact_mod_cast ha2) SR_pos.le

private lemma seg15_get_local : ∃ sc, segs[15]? = some sc ∧
    sc.m - segWZ ≤ g0Iv.lo ∧ g0Iv.hi ≤ sc.m + segWZ ∧ g0Iv.hi ≤ -28300000000000000000 ∧
    sc.m - segWZ ≤ gTIv.lo ∧ gTIv.hi ≤ sc.m + segWZ ∧ gTIv.hi ≤ -28300000000000000000 := by
  refine ⟨segs[15]'(by decide), List.getElem?_eq_getElem (by decide),
    by decide, by decide, by decide,
    by decide, by decide, by decide⟩

private lemma seg11_get_local : ∃ sc, segs[11]? = some sc ∧
    sc.m - segWZ ≤ h0Iv.lo ∧ h0Iv.hi ≤ sc.m + segWZ ∧ h0Iv.hi ≤ -28300000000000000000 ∧
    sc.m - segWZ ≤ hTIv.lo ∧ hTIv.hi ≤ sc.m + segWZ ∧ hTIv.hi ≤ -28300000000000000000 := by
  refine ⟨segs[11]'(by decide), List.getElem?_eq_getElem (by decide),
    by decide, by decide, by decide,
    by decide, by decide, by decide⟩

/-! ## 4. 分片内核证书（全部纯 `decide` / `rfl`，零公理） -/

private theorem cert_a_h :
    (aBoxCheck b0Iv a0Iv && aBoxCheck bTIv aTIv &&
     (h0Iv.lo ≤ (Iv.add (Iv.sub (Iv.neg g0Iv) b0Iv) a0Iv).lo) &&
     ((Iv.add (Iv.sub (Iv.neg g0Iv) b0Iv) a0Iv).hi ≤ h0Iv.hi) &&
     (hTIv.lo ≤ (Iv.add (Iv.sub (Iv.neg gTIv) bTIv) aTIv).lo) &&
     ((Iv.add (Iv.sub (Iv.neg gTIv) bTIv) aTIv).hi ≤ hTIv.hi) &&
     (h0MidZ - rh0Z ≤ h0Iv.lo) && (h0Iv.hi ≤ h0MidZ + rh0Z) &&
     (0 < (Iv.add (Iv.ofIntScaled S) (Iv.cosMac a0Iv)).lo) &&
     (0 < (Iv.add (Iv.ofIntScaled S) (Iv.cosMac aTIv)).lo)) = true := by decide

private theorem cert_sw :
    (kdhPremOk xgMIv xgMSW && kdhPremOk xhMIv xhMSW &&
     kdhDerivPremOk xg0Iv xg0SW && kdhDerivPremOk xh0Iv xh0SW &&
     kdhPremOk xgTIv xgTSW && kdhPremOk xhTIv xhTSW &&
     (xg0Iv.lo ≤ xgmZ) && (xgmZ ≤ xg0Iv.hi) &&
     (xh0Iv.lo ≤ xhmZ) && (xhmZ ≤ xh0Iv.hi) &&
     (xgmZ - xg0Iv.lo ≤ rxgZ) && (xg0Iv.hi - xgmZ ≤ rxgZ) &&
     (xhmZ - xh0Iv.lo ≤ rxhZ) && (xh0Iv.hi - xhmZ ≤ rxhZ) &&
     (0 < (Iv.sub (Iv.ofIntScaled S) (Iv.sq xg0Iv)).lo) &&
     (0 < (Iv.sub (Iv.ofIntScaled S) (Iv.sq xh0Iv)).lo)) = true := by decide

set_option maxRecDepth 4096 in
private theorem cert_x :
    ((xg0Iv.lo ≤ (evalXAt 15 g0Iv).lo) && ((evalXAt 15 g0Iv).hi ≤ xg0Iv.hi) &&
     (xh0Iv.lo ≤ (evalXAt 11 h0Iv).lo) && ((evalXAt 11 h0Iv).hi ≤ xh0Iv.hi) &&
     (xgTIv.lo ≤ (evalXAt 15 gTIv).lo) && ((evalXAt 15 gTIv).hi ≤ xgTIv.hi) &&
     (xhTIv.lo ≤ (evalXAt 11 hTIv).lo) && ((evalXAt 11 hTIv).hi ≤ xhTIv.hi)) = true := by decide

set_option maxRecDepth 4096 in
private theorem cert_d0 :
    let d0m := ivDComb g0Iv b0Iv a0Iv xgMIv xhMIv j00Iv j01Iv xgMSW xhMSW
    let (e0g, e0h) := ivDCombErr g0Iv b0Iv a0Iv xg0Iv xh0Iv j00Iv j01Iv xg0SW xh0SW
    (d0m.absMax + cdivMul e0g.absMax rxgZ + cdivMul e0h.absMax rxhZ ≤ d0BoundZ) := by
  exact of_decide_eq_true (by decide)

set_option maxRecDepth 4096 in
private theorem cert_d1 :
    let d1m := ivDComb g0Iv b0Iv a0Iv xgMIv xhMIv j01Iv j11Iv xgMSW xhMSW
    let (e1g, e1h) := ivDCombErr g0Iv b0Iv a0Iv xg0Iv xh0Iv j01Iv j11Iv xg0SW xh0SW
    (d1m.absMax + cdivMul e1g.absMax rxgZ + cdivMul e1h.absMax rxhZ ≤ d1BoundZ) := by
  exact of_decide_eq_true (by decide)

set_option maxRecDepth 4096 in
private theorem cert_dh :
    let dhm := ivDComb g0Iv b0Iv a0Iv xgMIv xhMIv cqgIv cqbIv xgMSW xhMSW
    let (ehg, ehh) := ivDCombErr g0Iv b0Iv a0Iv xg0Iv xh0Iv cqgIv cqbIv xg0SW xh0SW
    (dhm.absMax + cdivMul ehg.absMax rxgZ + cdivMul ehh.absMax rxhZ ≤ dhBoundZ) := by
  exact of_decide_eq_true (by decide)

set_option maxRecDepth 4096 in
private theorem cert_krawT :
    let one := Iv.ofIntScaled S
    let mT := ivM gTIv bTIv aTIv xgTIv xhTIv xgTSW xhTSW
    let e00 := Iv.sub one (Iv.add (Iv.mul j00Iv mT.mgg) (Iv.mul j01Iv mT.mgb))
    let e01 := Iv.neg (Iv.add (Iv.mul j00Iv mT.mgb) (Iv.mul j01Iv mT.mbb))
    let e10 := Iv.neg (Iv.add (Iv.mul j01Iv mT.mgg) (Iv.mul j11Iv mT.mgb))
    let e11 := Iv.sub one (Iv.add (Iv.mul j01Iv mT.mgb) (Iv.mul j11Iv mT.mbb))
    let L_inf := max (e00.absMax + e01.absMax) (e10.absMax + e11.absMax)
    (L_inf ≤ L_tightZ && cdivMul L_tightZ RTIGHTZ ≤ rem_TZ) = true := by decide

private theorem cert_dq :
    let one := Iv.ofIntScaled S
    let pT := Iv.div (Iv.sub one (Iv.cosMac bTIv)) (Iv.add one (Iv.cosMac aTIv))
    let qT := Iv.sub pT one
    ((qT.lo ≥ q0Z - dqMaxZ) && (qT.hi ≤ q0Z + dqMaxZ)) = true := by decide

private theorem cert_final :
    ((d0BoundZ + rem_TZ ≤ rGZ) &&
     (d1BoundZ + rem_TZ ≤ rBZ) &&
     (dhBoundZ + rem_TZ + cdivMul q0Z.natAbs rem_TZ + cdivMul dqMaxZ rBZ + rh0Z ≤ rHZ) &&
     (-28390763000000000000 ≤ GGZ - rGZ) &&
     (GGZ + rGZ ≤ -28390762000000000000) &&
     (-39898727000000000000 ≤ h0MidZ - rHZ) &&
     (h0MidZ + rHZ ≤ -39898726000000000000)) = true := by decide

/-! ## 5. 通用辅助：从 `cdivMul` 与一维 MVT 得到实数误差界 -/

private lemma absMax_nonneg (I : Iv) : (0 : ℤ) ≤ I.absMax := by
  unfold Iv.absMax; omega

private lemma cdivMul_bound {a b : ℤ} {x y : ℝ}
    (ha : 0 ≤ a) (_hb : 0 ≤ b)
    (hx : |x| ≤ (a : ℝ) / SR) (hy : |y| ≤ (b : ℝ) / SR) :
    |x * y| ≤ (cdivMul a b : ℝ) / SR := by
  have ha' : (0 : ℝ) ≤ (a : ℝ) / SR := div_nonneg (by exact_mod_cast ha) SR_pos.le
  calc |x * y| = |x| * |y| := abs_mul x y
    _ ≤ ((a : ℝ) / SR) * ((b : ℝ) / SR) := mul_le_mul hx hy (abs_nonneg y) ha'
    _ = ((a * b : ℤ) : ℝ) / SR / SR := by push_cast; ring
    _ ≤ (cdiv (a * b) : ℝ) / SR := div_le_div_of_nonneg_right (le_cdiv (a * b)) SR_pos.le

private lemma dComb_mvt_bound {U g b a c0 c1 xg xh : ℝ} {xgI xhI : Iv}
    {dgZ dhZ : ℤ}
    (hxg_mem : xgI.mem xg) (hxgm_mem : xgI.mem xgmR)
    (hxh_mem : xhI.mem xh) (hxhm_mem : xhI.mem xhmR)
    (hxg_om : 0 < (Iv.sub (Iv.ofIntScaled S) (Iv.sq xgI)).lo)
    (hxh_om : 0 < (Iv.sub (Iv.ofIntScaled S) (Iv.sq xhI)).lo)
    (hdg : ∀ t, xgI.mem t → |dCombDxg U g b a c0 c1 t| ≤ (dgZ : ℝ) / SR)
    (hdh : ∀ t, xhI.mem t → |dCombDxh U g b a c0 c1 t| ≤ (dhZ : ℝ) / SR)
    (hxg_diff : |xg - xgmR| ≤ rxgR) (hxh_diff : |xh - xhmR| ≤ rxhR)
    (hdg_nn : 0 ≤ dgZ) (hdh_nn : 0 ≤ dhZ) :
    |dComb U g b a c0 c1 xg xh - dComb U g b a c0 c1 xgmR xhmR| ≤
      ((cdivMul dgZ rxgZ + cdivMul dhZ rxhZ : ℤ) : ℝ) / SR := by
  have h1_om : ∀ t, xgI.mem t → 0 < 1 - t ^ 2 := fun t ht => by
    have hm := Iv.mem_sub mem_one_iv (Iv.mem_sq ht)
    exact (div_pos (by exact_mod_cast hxg_om) SR_pos).trans_le hm.1
  have h2_om : ∀ t, xhI.mem t → 0 < 1 - t ^ 2 := fun t ht => by
    have hm := Iv.mem_sub mem_one_iv (Iv.mem_sq ht)
    exact (div_pos (by exact_mod_cast hxh_om) SR_pos).trans_le hm.1
  have hstep1 : |dComb U g b a c0 c1 xg xh - dComb U g b a c0 c1 xgmR xh| ≤
      ((dgZ : ℝ) / SR) * |xg - xgmR| := by
    let f : ℝ → ℝ := fun t => dComb U g b a c0 c1 t xh
    let s := Icc (xgI.lo / SR : ℝ) ((xgI.hi : ℝ) / SR)
    have hmem : ∀ t ∈ s, xgI.mem t := fun t ht => ht
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
      (f' := dCombDxg U g b a c0 c1) (C := (dgZ : ℝ) / SR) (s := s) (x := xgmR) (y := xg)
      (fun t ht => (hasDerivAt_dComb_xg (h1_om t (hmem t ht))).hasDerivWithinAt)
      (fun t ht => by simpa [Real.norm_eq_abs] using hdg t (hmem t ht))
      (convex_Icc _ _) hxgm_mem hxg_mem
    simpa [f, Real.norm_eq_abs] using hmvt
  have hstep2 : |dComb U g b a c0 c1 xgmR xh - dComb U g b a c0 c1 xgmR xhmR| ≤
      ((dhZ : ℝ) / SR) * |xh - xhmR| := by
    let f : ℝ → ℝ := fun t => dComb U g b a c0 c1 xgmR t
    let s := Icc ((xhI.lo : ℝ) / SR) ((xhI.hi : ℝ) / SR)
    have hmem : ∀ t ∈ s, xhI.mem t := fun t ht => ht
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
      (f' := dCombDxh U g b a c0 c1) (C := (dhZ : ℝ) / SR) (s := s) (x := xhmR) (y := xh)
      (fun t ht => (hasDerivAt_dComb_xh (h2_om t (hmem t ht))).hasDerivWithinAt)
      (fun t ht => by simpa [Real.norm_eq_abs] using hdh t (hmem t ht))
      (convex_Icc _ _) hxhm_mem hxh_mem
    simpa [f, Real.norm_eq_abs] using hmvt
  have hrxg_nn : 0 ≤ rxgZ := by decide
  have hrxh_nn : 0 ≤ rxhZ := by decide
  have hb1 : ((dgZ : ℝ) / SR) * |xg - xgmR| ≤ (cdivMul dgZ rxgZ : ℝ) / SR := by
    calc ((dgZ : ℝ) / SR) * |xg - xgmR|
        = |((dgZ : ℝ) / SR) * (xg - xgmR)| := by
          rw [abs_mul, abs_of_nonneg (div_nonneg (by exact_mod_cast hdg_nn) SR_pos.le)]
      _ ≤ (cdivMul dgZ rxgZ : ℝ) / SR :=
          cdivMul_bound hdg_nn hrxg_nn (by rw [abs_of_nonneg (div_nonneg (by exact_mod_cast hdg_nn) SR_pos.le)]) hxg_diff
  have hb2 : ((dhZ : ℝ) / SR) * |xh - xhmR| ≤ (cdivMul dhZ rxhZ : ℝ) / SR := by
    calc ((dhZ : ℝ) / SR) * |xh - xhmR|
        = |((dhZ : ℝ) / SR) * (xh - xhmR)| := by
          rw [abs_mul, abs_of_nonneg (div_nonneg (by exact_mod_cast hdh_nn) SR_pos.le)]
      _ ≤ (cdivMul dhZ rxhZ : ℝ) / SR :=
          cdivMul_bound hdh_nn hrxh_nn (by rw [abs_of_nonneg (div_nonneg (by exact_mod_cast hdh_nn) SR_pos.le)]) hxh_diff
  have htri : |dComb U g b a c0 c1 xg xh - dComb U g b a c0 c1 xgmR xhmR| ≤
      |dComb U g b a c0 c1 xg xh - dComb U g b a c0 c1 xgmR xh| +
      |dComb U g b a c0 c1 xgmR xh - dComb U g b a c0 c1 xgmR xhmR| := by
    simpa [sub_add_sub_cancel] using abs_add_le
      (dComb U g b a c0 c1 xg xh - dComb U g b a c0 c1 xgmR xh)
      (dComb U g b a c0 c1 xgmR xh - dComb U g b a c0 c1 xgmR xhmR)
  rw [Int.cast_add, add_div]
  linarith

private lemma kdhPremOk_of_deriv {xI : Iv} {sw : Nat × Nat}
    (h : kdhDerivPremOk xI sw = true) : kdhPremOk xI sw = true := by
  unfold kdhDerivPremOk at h
  unfold kdhPremOk
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨⟨⟨⟨h.1.1.1.1.1, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩

private lemma target_G_of_abs {G : ℝ} (h : |G - GGR| ≤ rGR) :
    G ∈ Icc ((-28390763 : ℝ) / 10 ^ 8) ((-28390762 : ℝ) / 10 ^ 8) := by
  have hab := abs_le.mp h
  have hfin := cert_final
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfin
  have hGlo_ok : (-28390763000000000000 : ℤ) ≤ GGZ - rGZ := hfin.1.1.1.2
  have hGhi_ok : GGZ + rGZ ≤ (-28390762000000000000 : ℤ) := hfin.1.1.2
  constructor
  · have h1 : (-28390763 : ℝ) / 10 ^ 8 = (-28390763000000000000 : ℝ) / SR := by unfold SR S; norm_num
    have h2 : (-28390763000000000000 : ℝ) / SR ≤ ((GGZ - rGZ : ℤ) : ℝ) / SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast hGlo_ok) SR_pos.le
    rw [Int.cast_sub, sub_div] at h2; unfold GGR rGR at hab; linarith
  · have h1 : (-28390762 : ℝ) / 10 ^ 8 = (-28390762000000000000 : ℝ) / SR := by unfold SR S; norm_num
    have h2 : ((GGZ + rGZ : ℤ) : ℝ) / SR ≤ (-28390762000000000000 : ℝ) / SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast hGhi_ok) SR_pos.le
    rw [Int.cast_add, add_div] at h2; unfold GGR rGR at hab; linarith

private lemma target_H_of_abs {H : ℝ} (h : |H - h0MidR| ≤ rHR) :
    H ∈ Icc ((-39898727 : ℝ) / 10 ^ 8) ((-39898726 : ℝ) / 10 ^ 8) := by
  have hab := abs_le.mp h
  have hfin := cert_final
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfin
  have hHlo_ok : (-39898727000000000000 : ℤ) ≤ h0MidZ - rHZ := hfin.1.2
  have hHhi_ok : h0MidZ + rHZ ≤ (-39898726000000000000 : ℤ) := hfin.2
  constructor
  · have h1 : (-39898727 : ℝ) / 10 ^ 8 = (-39898727000000000000 : ℝ) / SR := by unfold SR S; norm_num
    have h2 : (-39898727000000000000 : ℝ) / SR ≤ ((h0MidZ - rHZ : ℤ) : ℝ) / SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast hHlo_ok) SR_pos.le
    rw [Int.cast_sub, sub_div] at h2; unfold h0MidR rHR at hab; linarith
  · have h1 : (-39898726 : ℝ) / 10 ^ 8 = (-39898726000000000000 : ℝ) / SR := by unfold SR S; norm_num
    have h2 : ((h0MidZ + rHZ : ℤ) : ℝ) / SR ≤ (-39898726000000000000 : ℝ) / SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast hHhi_ok) SR_pos.le
    rw [Int.cast_add, add_div] at h2; unfold h0MidR rHR at hab; linarith

private lemma dComb_abs_bound {U g b a c0 c1 xg xh : ℝ} {c0I c1I : Iv} {boundZ : ℤ}
    (hU : UIv.mem U) (hg_np : g ≤ 0) (hh_np : -g - b + a ≤ 0)
    (hb_nn : 0 ≤ b) (ha_nn : 0 ≤ a)
    (hg : g0Iv.mem g) (hb : b0Iv.mem b) (ha : a0Iv.mem a)
    (hxg : xg0Iv.mem xg) (hxh : xh0Iv.mem xh)
    (hc0 : c0I.mem c0) (hc1 : c1I.mem c1)
    (hcert : let dm := ivDComb g0Iv b0Iv a0Iv xgMIv xhMIv c0I c1I xgMSW xhMSW
             let (eg, eh) := ivDCombErr g0Iv b0Iv a0Iv xg0Iv xh0Iv c0I c1I xg0SW xh0SW
             (dm.absMax + cdivMul eg.absMax rxgZ + cdivMul eh.absMax rxhZ ≤ boundZ)) :
    |dComb U g b a c0 c1 xg xh| ≤ (boundZ : ℝ) / SR := by
  have hsw := cert_sw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsw
  rcases hsw with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hswgM, hswhM⟩, hswgD⟩, hswhD⟩, _⟩, _⟩, hxgm_l⟩, hxgm_h⟩, hxhm_l⟩, hxhm_h⟩,
    hrxg_l⟩, hrxg_h⟩, hrxh_l⟩, hrxh_h⟩, hxg_om⟩, hxh_om⟩
  have hswg0 : kdhPremOk xg0Iv xg0SW = true := kdhPremOk_of_deriv hswgD
  have hswh0 : kdhPremOk xh0Iv xh0SW = true := kdhPremOk_of_deriv hswhD
  have hah := cert_a_h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hah
  have h1pca0 := hah.1.2
  have hxgm_mem : xg0Iv.mem xgmR :=
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast hxgm_l) SR_pos.le,
     div_le_div_of_nonneg_right (by exact_mod_cast hxgm_h) SR_pos.le⟩
  have hxhm_mem : xh0Iv.mem xhmR :=
    ⟨div_le_div_of_nonneg_right (by exact_mod_cast hxhm_l) SR_pos.le,
     div_le_div_of_nonneg_right (by exact_mod_cast hxhm_h) SR_pos.le⟩
  have hxg_diff : |xg - xgmR| ≤ rxgR := by
    rw [abs_le]; constructor
    · have h1 : (rxgZ : ℝ) / SR ≥ (xgmZ : ℝ) / SR - (xg0Iv.lo : ℝ) / SR := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hrxg_l) SR_pos.le
      unfold xgmR rxgR; linarith [hxg.1]
    · have h1 : (rxgZ : ℝ) / SR ≥ (xg0Iv.hi : ℝ) / SR - (xgmZ : ℝ) / SR := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hrxg_h) SR_pos.le
      unfold xgmR rxgR; linarith [hxg.2]
  have hxh_diff : |xh - xhmR| ≤ rxhR := by
    rw [abs_le]; constructor
    · have h1 : (rxhZ : ℝ) / SR ≥ (xhmZ : ℝ) / SR - (xh0Iv.lo : ℝ) / SR := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hrxh_l) SR_pos.le
      unfold xhmR rxhR; linarith [hxh.1]
    · have h1 : (rxhZ : ℝ) / SR ≥ (xh0Iv.hi : ℝ) / SR - (xhmZ : ℝ) / SR := by
        rw [← sub_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast hrxh_h) SR_pos.le
      unfold xhmR rxhR; linarith [hxh.2]
  have hm := mem_ivDComb hU hg_np hh_np hb_nn ha_nn hg hb ha
    (Iv.mem_ofIntScaled xgmZ) (Iv.mem_ofIntScaled xhmZ) hc0 hc1 hswgM hswhM h1pca0
  have hm_abs := Iv.abs_le_absMax hm
  have herr_mvt := dComb_mvt_bound (U := U) (g := g) (b := b) (a := a) (c0 := c0) (c1 := c1)
    hxg hxgm_mem hxh hxhm_mem hxg_om hxh_om
    (fun t ht => Iv.abs_le_absMax (mem_ivDCombErr hU hg_np hh_np hb_nn ha_nn hg hb ha ht hxh hc0 hc1 hswgD hswhD h1pca0).1)
    (fun t ht => Iv.abs_le_absMax (mem_ivDCombErr hU hg_np hh_np hb_nn ha_nn hg hb ha hxg ht hc0 hc1 hswgD hswhD h1pca0).2)
    hxg_diff hxh_diff (absMax_nonneg _) (absMax_nonneg _)
  have hcert' : (ivDComb g0Iv b0Iv a0Iv xgMIv xhMIv c0I c1I xgMSW xhMSW).absMax +
      cdivMul (ivDCombErr g0Iv b0Iv a0Iv xg0Iv xh0Iv c0I c1I xg0SW xh0SW).1.absMax rxgZ +
      cdivMul (ivDCombErr g0Iv b0Iv a0Iv xg0Iv xh0Iv c0I c1I xg0SW xh0SW).2.absMax rxhZ ≤ boundZ := hcert
  have hle : (((ivDComb g0Iv b0Iv a0Iv xgMIv xhMIv c0I c1I xgMSW xhMSW).absMax +
      (cdivMul (ivDCombErr g0Iv b0Iv a0Iv xg0Iv xh0Iv c0I c1I xg0SW xh0SW).1.absMax rxgZ +
       cdivMul (ivDCombErr g0Iv b0Iv a0Iv xg0Iv xh0Iv c0I c1I xg0SW xh0SW).2.absMax rxhZ) : ℤ) : ℝ) / SR ≤
      (boundZ : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast (by omega : _ ≤ boundZ)) SR_pos.le
  rw [Int.cast_add, add_div] at hle
  have htri : |dComb U g b a c0 c1 xg xh| ≤
      |dComb U g b a c0 c1 xgmR xhmR| +
      |dComb U g b a c0 c1 xg xh - dComb U g b a c0 c1 xgmR xhmR| := by
    simpa [add_sub_cancel] using abs_add_le
      (dComb U g b a c0 c1 xgmR xhmR)
      (dComb U g b a c0 c1 xg xh - dComb U g b a c0 c1 xgmR xhmR)
  change |dComb U g b a c0 c1 xgmR xhmR| ≤
    ((ivDComb g0Iv b0Iv a0Iv xgMIv xhMIv c0I c1I xgMSW xhMSW).absMax : ℝ) / SR at hm_abs
  linarith

/-! ## 6. 主定理：从 `rootTableCore` 与 `DT.Path19.Ideal` 导出窄区间紧根包围 -/

/-- **核心收紧定理（适用于任意 `rootTableCore`）**：
    零重跑 ODE，仅利用既有 16 段 Taylor 模型 + 依赖性消去 + 一步收缩界，
    给出 `|G - GGR| ≤ 4.97e-10`、`|B - BBR| ≤ 4.05e-10`、`|hOf G B - h0MidR| ≤ 1.45e-10`。 -/
theorem rootTableCore_tight {U X G B : ℝ} {x : ℝ → ℝ}
    (hU : UIv.mem U)
    (hX_ioo : X ∈ Ioo (0 : ℝ) 1) (hcosX : Real.cos X = X)
    (hx₀_ioo : x (-X) ∈ Ioo (0.875 : ℝ) 0.879)
    (hx₀_eq : odeK0 U (-X) (x (-X)) = U * Real.sin X - 1)
    (hode_sub : ∀ g ∈ Icc (-X) (-0.283 : ℝ), HasDerivAt x (odeR U g (x g)) g)
    (hcore : rootTableCore U x G B) :
    |G - GGR| ≤ rGR ∧
    |B - BBR| ≤ rBR ∧
    |hOf G B - h0MidR| ≤ rHR ∧
    G ∈ Icc ((-28390763 : ℝ) / 10 ^ 8) ((-28390762 : ℝ) / 10 ^ 8) ∧
    hOf G B ∈ Icc ((-39898727 : ℝ) / 10 ^ 8) ((-39898726 : ℝ) / 10 ^ 8) := by
  have hX_lb : (0.739 : ℝ) < X := by
    have hXt : (XLoZ : ℝ) / SR ≤ X := (dottie_X_tight hX_ioo hcosX).1
    have : (0.739 : ℝ) < (XLoZ : ℝ) / SR := by unfold XLoZ SR S; norm_num
    linarith
  have hU_wide : U ∈ Icc (1.59 : ℝ) 1.60 := UIv_subset_tube hU
  -- Unpack rootTableCore
  have hmg0 : mgFn U x G B = 0 := hcore.2.2.1
  have hmb0 : mbFn U x G B = 0 := hcore.2.2.2.1
  have hG_rt : |G - GGR| ≤ RTIGHTR := hcore.2.2.2.2.2.1
  have hB_rt : |B - BBR| ≤ RTIGHTR := hcore.2.2.2.2.2.2.1
  have hgT_mem : gTIv.mem G := by
    have h := abs_le.mp hG_rt; constructor
    · change ((GGZ - RTIGHTZ : ℤ) : ℝ) / SR ≤ G; rw [Int.cast_sub, sub_div]; unfold GGR RTIGHTR at h; linarith
    · change G ≤ ((GGZ + RTIGHTZ : ℤ) : ℝ) / SR; rw [Int.cast_add, add_div]; unfold GGR RTIGHTR at h; linarith
  have hbT_mem : bTIv.mem B := by
    have h := abs_le.mp hB_rt; constructor
    · change ((BBZ - RTIGHTZ : ℤ) : ℝ) / SR ≤ B; rw [Int.cast_sub, sub_div]; unfold BBR RTIGHTR at h; linarith
    · change B ≤ ((BBZ + RTIGHTZ : ℤ) : ℝ) / SR; rw [Int.cast_add, add_div]; unfold BBR RTIGHTR at h; linarith
  -- Unpack certificates
  have hah := cert_a_h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hah
  rcases hah with ⟨⟨⟨⟨⟨⟨⟨⟨⟨ha0ok, haTok⟩, hh0l⟩, hh0h⟩, hhTl⟩, hhTh⟩, h0m_l⟩, h0m_h⟩, h1pca0⟩, h1pcaT⟩
  have hxc := cert_x
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hxc
  rcases hxc with ⟨⟨⟨⟨⟨⟨⟨hxg0l, hxg0h⟩, hxh0l⟩, hxh0h⟩, hxgTl⟩, hxgTh⟩, hxhTl⟩, hxhTh⟩
  have hsw := cert_sw
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsw
  have hswgT := hsw.1.1.1.1.1.1.1.1.1.1.1.2
  have hswhT := hsw.1.1.1.1.1.1.1.1.1.1.2
  obtain ⟨sc15, hsc15, h15g0l, h15g0h, h15g0e, h15gTl, h15gTh, h15gTe⟩ := seg15_get_local
  obtain ⟨sc11, hsc11, h11h0l, h11h0h, h11h0e, h11hTl, h11hTh, h11hTe⟩ := seg11_get_local
  -- Step 1: Center evaluations at (GGR, BBR) with dependency cancellation
  have hg0 : g0Iv.mem GGR := Iv.mem_ofIntScaled GGZ
  have hb0 : b0Iv.mem BBR := Iv.mem_ofIntScaled BBZ
  have ha0 : a0Iv.mem (switchA BBR) := aBoxCheck_sound_local hb0 (by decide) ha0ok
  have hh0 : h0Iv.mem (hOf GGR BBR) :=
    Iv.mem_mono (Iv.mem_add (Iv.mem_sub (Iv.mem_neg hg0) hb0) ha0) hh0l hh0h
  have hh0_mid : |hOf GGR BBR - h0MidR| ≤ (rh0Z : ℝ) / SR := by
    rw [abs_le]; constructor
    · have h1 : ((h0MidZ - rh0Z : ℤ) : ℝ) / SR ≤ (h0Iv.lo : ℝ) / SR :=
        div_le_div_of_nonneg_right (by exact_mod_cast h0m_l) SR_pos.le
      rw [Int.cast_sub, sub_div] at h1; unfold h0MidR; linarith [hh0.1]
    · have h1 : (h0Iv.hi : ℝ) / SR ≤ ((h0MidZ + rh0Z : ℤ) : ℝ) / SR :=
        div_le_div_of_nonneg_right (by exact_mod_cast h0m_h) SR_pos.le
      rw [Int.cast_add, add_div] at h1; unfold h0MidR; linarith [hh0.2]
  have hxg0 : xg0Iv.mem (x GGR) := Iv.mem_mono
    (mem_evalXAt hU hX_ioo hcosX hx₀_ioo hx₀_eq rfl hode_sub hsc15 h15g0l h15g0h h15g0e hg0
      (by linarith [hX_lb, show (-0.284 : ℝ) ≤ GGR by unfold GGR GGZ SR S; norm_num])) hxg0l hxg0h
  have hxh0 : xh0Iv.mem (x (hOf GGR BBR)) := Iv.mem_mono
    (mem_evalXAt hU hX_ioo hcosX hx₀_ioo hx₀_eq rfl hode_sub hsc11 h11h0l h11h0h h11h0e hh0
      (by linarith [hX_lb, hh0.1, show (-0.40 : ℝ) ≤ (h0Iv.lo : ℝ) / SR by unfold h0Iv SR S; norm_num])) hxh0l hxh0h
  have hg0_np : GGR ≤ 0 := by unfold GGR GGZ SR S; norm_num
  have hh0_np : -GGR - BBR + switchA BBR ≤ 0 := hh0.2.trans (by unfold h0Iv SR S; norm_num)
  have hb0_nn : 0 ≤ BBR := by unfold BBR BBZ SR S; norm_num
  have ha0_nn : 0 ≤ switchA BBR := (by unfold a0Iv SR S; norm_num : (0 : ℝ) ≤ (a0Iv.lo : ℝ) / SR).trans ha0.1
  let J00R : ℝ := (J00Z : ℝ) / SR
  let J01R : ℝ := (J01Z : ℝ) / SR
  let J11R : ℝ := (J11Z : ℝ) / SR
  have hd0_bound : |J00R * mgFn U x GGR BBR + J01R * mbFn U x GGR BBR| ≤ (d0BoundZ : ℝ) / SR := by
    rw [← dComb_eq_lin]
    exact dComb_abs_bound hU hg0_np hh0_np hb0_nn ha0_nn hg0 hb0 ha0 hxg0 hxh0
      (Iv.mem_ofIntScaled J00Z) (Iv.mem_ofIntScaled J01Z) cert_d0
  have hd1_bound : |J01R * mgFn U x GGR BBR + J11R * mbFn U x GGR BBR| ≤ (d1BoundZ : ℝ) / SR := by
    rw [← dComb_eq_lin]
    exact dComb_abs_bound hU hg0_np hh0_np hb0_nn ha0_nn hg0 hb0 ha0 hxg0 hxh0
      (Iv.mem_ofIntScaled J01Z) (Iv.mem_ofIntScaled J11Z) cert_d1
  have hcqg_mem : cqgIv.mem (J00R - q0R * J01R) :=
    Iv.mem_sub (Iv.mem_ofIntScaled J00Z) (Iv.mem_mul (Iv.mem_ofIntScaled q0Z) (Iv.mem_ofIntScaled J01Z))
  have hcqb_mem : cqbIv.mem (J01R - q0R * J11R) :=
    Iv.mem_sub (Iv.mem_ofIntScaled J01Z) (Iv.mem_mul (Iv.mem_ofIntScaled q0Z) (Iv.mem_ofIntScaled J11Z))
  have hdh_bound : |(J00R - q0R * J01R) * mgFn U x GGR BBR + (J01R - q0R * J11R) * mbFn U x GGR BBR| ≤
      (dhBoundZ : ℝ) / SR := by
    rw [← dComb_eq_lin]
    exact dComb_abs_bound hU hg0_np hh0_np hb0_nn ha0_nn hg0 hb0 ha0 hxg0 hxh0 hcqg_mem hcqb_mem cert_dh
  -- Step 2: One-step Krawczyk contraction bound on segment from (GGR, BBR) to (G, B) inside gTIv × bTIv
  let T : ℝ × ℝ → ℝ × ℝ := fun z =>
    (z.1 - (J00R * mgFn U x z.1 z.2 + J01R * mbFn U x z.1 z.2),
     z.2 - (J01R * mgFn U x z.1 z.2 + J11R * mbFn U x z.1 z.2))
  have hkraw := cert_krawT
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hkraw
  have hL_ok := hkraw.1
  have hrem_ok := hkraw.2
  have hT_lip : |((T (G, B)).1 - (T (GGR, BBR)).1)| ≤ (rem_TZ : ℝ) / SR ∧
                |((T (G, B)).2 - (T (GGR, BBR)).2)| ≤ (rem_TZ : ℝ) / SR := by
    let γ : ℝ → ℝ × ℝ := fun t => (GGR + t * (G - GGR), BBR + t * (B - BBR))
    let φ1 : ℝ → ℝ := fun t => (T (γ t)).1
    let φ2 : ℝ → ℝ := fun t => (T (γ t)).2
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, gTIv.mem (γ t).1 ∧ bTIv.mem (γ t).2 := fun t ht => by
      have hg_lo : (gTIv.lo : ℝ) / SR ≤ GGR := by unfold gTIv GGR GGZ RTIGHTZ SR S; norm_num
      have hg_hi : GGR ≤ (gTIv.hi : ℝ) / SR := by unfold gTIv GGR GGZ RTIGHTZ SR S; norm_num
      have hb_lo : (bTIv.lo : ℝ) / SR ≤ BBR := by unfold bTIv BBR BBZ RTIGHTZ SR S; norm_num
      have hb_hi : BBR ≤ (bTIv.hi : ℝ) / SR := by unfold bTIv BBR BBZ RTIGHTZ SR S; norm_num
      exact ⟨⟨by change (gTIv.lo : ℝ) / SR ≤ GGR + t * (G - GGR)
                 have : 0 ≤ (1 - t) * (GGR - (gTIv.lo : ℝ) / SR) := mul_nonneg (by linarith [ht.2]) (by linarith)
                 have : 0 ≤ t * (G - (gTIv.lo : ℝ) / SR) := mul_nonneg ht.1 (by linarith [hgT_mem.1])
                 linarith,
              by change GGR + t * (G - GGR) ≤ (gTIv.hi : ℝ) / SR
                 have : 0 ≤ (1 - t) * ((gTIv.hi : ℝ) / SR - GGR) := mul_nonneg (by linarith [ht.2]) (by linarith)
                 have : 0 ≤ t * ((gTIv.hi : ℝ) / SR - G) := mul_nonneg ht.1 (by linarith [hgT_mem.2])
                 linarith⟩,
             ⟨by change (bTIv.lo : ℝ) / SR ≤ BBR + t * (B - BBR)
                 have : 0 ≤ (1 - t) * (BBR - (bTIv.lo : ℝ) / SR) := mul_nonneg (by linarith [ht.2]) (by linarith)
                 have : 0 ≤ t * (B - (bTIv.lo : ℝ) / SR) := mul_nonneg ht.1 (by linarith [hbT_mem.1])
                 linarith,
              by change BBR + t * (B - BBR) ≤ (bTIv.hi : ℝ) / SR
                 have : 0 ≤ (1 - t) * ((bTIv.hi : ℝ) / SR - BBR) := mul_nonneg (by linarith [ht.2]) (by linarith)
                 have : 0 ≤ t * ((bTIv.hi : ℝ) / SR - B) := mul_nonneg ht.1 (by linarith [hbT_mem.2])
                 linarith⟩⟩
    have hMVT_coord : ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ d1 d2 : ℝ, HasDerivAt φ1 d1 t ∧ HasDerivAt φ2 d2 t ∧
          |d1| ≤ ((L_tightZ : ℝ) / SR) * RTIGHTR ∧ |d2| ≤ ((L_tightZ : ℝ) / SR) * RTIGHTR := by
      intro t ht
      have hγt := hγ_mem t ht
      set gt := (γ t).1; set bt := (γ t).2
      have hbt_ioo : bt ∈ Ioo (0.70 : ℝ) 0.72 :=
        ⟨by linarith [hγt.2.1, show (0.70 : ℝ) < (bTIv.lo : ℝ) / SR by unfold bTIv BBZ RTIGHTZ SR S; norm_num],
         by linarith [hγt.2.2, show (bTIv.hi : ℝ) / SR < (0.72 : ℝ) by unfold bTIv BBZ RTIGHTZ SR S; norm_num]⟩
      have hat := aBoxCheck_sound_local hγt.2 (by decide) haTok
      have hht := Iv.mem_mono (Iv.mem_add (Iv.mem_sub (Iv.mem_neg hγt.1) hγt.2) hat) hhTl hhTh
      have hxgt := Iv.mem_mono (mem_evalXAt hU hX_ioo hcosX hx₀_ioo hx₀_eq rfl hode_sub hsc15
        h15gTl h15gTh h15gTe hγt.1
        (by linarith [hX_lb, hγt.1.1, show (-0.284 : ℝ) ≤ (gTIv.lo : ℝ) / SR by unfold gTIv GGZ RTIGHTZ SR S; norm_num])) hxgTl hxgTh
      have hxht := Iv.mem_mono (mem_evalXAt hU hX_ioo hcosX hx₀_ioo hx₀_eq rfl hode_sub hsc11
        h11hTl h11hTh h11hTe hht
        (by linarith [hX_lb, hht.1, show (-0.40 : ℝ) ≤ (hTIv.lo : ℝ) / SR by unfold hTIv SR S; norm_num])) hxhTl hxhTh
      have hgt_np : gt ≤ 0 := hγt.1.2.trans (by unfold gTIv GGZ RTIGHTZ SR S; norm_num)
      have hht_np : hOf gt bt ≤ 0 := hht.2.trans (by unfold hTIv SR S; norm_num)
      have hbt_nn : 0 ≤ bt := (by unfold bTIv BBZ RTIGHTZ SR S; norm_num : (0 : ℝ) ≤ (bTIv.lo : ℝ) / SR).trans hγt.2.1
      have hat_nn : 0 ≤ switchA bt := (by unfold aTIv SR S; norm_num : (0 : ℝ) ≤ (aTIv.lo : ℝ) / SR).trans hat.1
      have hM := mem_ivM_local hU hgt_np hht_np hbt_nn hat_nn hγt.1 hγt.2 hat hxgt hxht hswgT hswhT h1pcaT
      have h1 := mem_one_iv
      have he00 := Iv.abs_le_absMax (Iv.mem_sub h1 (Iv.mem_add (Iv.mem_mul (Iv.mem_ofIntScaled J00Z) hM.1)
        (Iv.mem_mul (Iv.mem_ofIntScaled J01Z) hM.2.1)))
      have he01 := Iv.abs_le_absMax (Iv.mem_neg (Iv.mem_add (Iv.mem_mul (Iv.mem_ofIntScaled J00Z) hM.2.1)
        (Iv.mem_mul (Iv.mem_ofIntScaled J01Z) hM.2.2)))
      have he10 := Iv.abs_le_absMax (Iv.mem_neg (Iv.mem_add (Iv.mem_mul (Iv.mem_ofIntScaled J01Z) hM.1)
        (Iv.mem_mul (Iv.mem_ofIntScaled J11Z) hM.2.1)))
      have he11 := Iv.abs_le_absMax (Iv.mem_sub h1 (Iv.mem_add (Iv.mem_mul (Iv.mem_ofIntScaled J01Z) hM.2.1)
        (Iv.mem_mul (Iv.mem_ofIntScaled J11Z) hM.2.2)))
      have hEb1 : |1 - (J00R * mggFn U x gt bt + J01R * mgbFn U x gt bt)| +
          |-(J00R * mgbFn U x gt bt + J01R * mbbFn U x gt bt)| ≤ (L_tightZ : ℝ) / SR := by
        have hle := div_le_div_of_nonneg_right (Int.cast_le.mpr ((le_max_left _ _).trans hL_ok)) SR_pos.le
        rw [Int.cast_add, add_div] at hle
        change |1 - (J00R * mggFn U x gt bt + J01R * mgbFn U x gt bt)| ≤ _ at he00
        change |-(J00R * mgbFn U x gt bt + J01R * mbbFn U x gt bt)| ≤ _ at he01
        change _ ≤ (L_tightZ : ℝ) / SR at hle
        dsimp only [j00Iv, j01Iv] at hle
        linarith
      have hEb2 : |-(J01R * mggFn U x gt bt + J11R * mgbFn U x gt bt)| +
          |1 - (J01R * mgbFn U x gt bt + J11R * mbbFn U x gt bt)| ≤ (L_tightZ : ℝ) / SR := by
        have hle := div_le_div_of_nonneg_right (Int.cast_le.mpr ((le_max_right _ _).trans hL_ok)) SR_pos.le
        rw [Int.cast_add, add_div] at hle
        change |-(J01R * mggFn U x gt bt + J11R * mgbFn U x gt bt)| ≤ _ at he10
        change |1 - (J01R * mgbFn U x gt bt + J11R * mbbFn U x gt bt)| ≤ _ at he11
        dsimp only [j01Iv, j11Iv] at hle
        linarith
      have hht' : hTIv.mem (hOf gt bt) := hht
      have hgt_in : gt ∈ Icc (-X) (-0.283 : ℝ) :=
        ⟨by linarith [hX_lb, hγt.1.1, show (-0.284 : ℝ) ≤ (gTIv.lo : ℝ) / SR by unfold gTIv GGZ RTIGHTZ SR S; norm_num],
         by linarith [hγt.1.2, show (gTIv.hi : ℝ) / SR ≤ (-0.283 : ℝ) by unfold gTIv GGZ RTIGHTZ SR S; norm_num]⟩
      have hht_in : hOf gt bt ∈ Icc (-X) (-0.283 : ℝ) :=
        ⟨by linarith [hX_lb, hht'.1, show (-0.40 : ℝ) ≤ (hTIv.lo : ℝ) / SR by unfold hTIv SR S; norm_num],
         by linarith [hht'.2, show (hTIv.hi : ℝ) / SR ≤ (-0.39 : ℝ) by unfold hTIv SR S; norm_num]⟩
      have hxgt_lo : (0.55 : ℝ) < x gt :=
        lt_of_lt_of_le (by unfold xgTIv SR S; norm_num) hxgt.1
      have hxgt_hi : x gt < (0.6 : ℝ) :=
        lt_of_le_of_lt hxgt.2 (by unfold xgTIv SR S; norm_num)
      have hxht_lo : (0.6 : ℝ) < x (hOf gt bt) :=
        lt_of_lt_of_le (by unfold xhTIv SR S; norm_num) hxht.1
      have hxht_hi : x (hOf gt bt) < (0.7 : ℝ) :=
        lt_of_le_of_lt hxht.2 (by unfold xhTIv SR S; norm_num)
      have hxgt_lt : 0 < 1 - (x gt) ^ 2 := by
        have hsq : (x gt) ^ 2 < 1 := by
          calc (x gt) ^ 2 = x gt * x gt := sq _
            _ < 0.6 * 0.6 := mul_lt_mul hxgt_hi hxgt_hi.le (by linarith) (by norm_num)
            _ < 1 := by norm_num
        linarith
      have hxht_lt : 0 < 1 - (x (hOf gt bt)) ^ 2 := by
        have hsq : (x (hOf gt bt)) ^ 2 < 1 := by
          calc (x (hOf gt bt)) ^ 2 = x (hOf gt bt) * x (hOf gt bt) := sq _
            _ < 0.7 * 0.7 := mul_lt_mul hxht_hi hxht_hi.le (by linarith) (by norm_num)
            _ < 1 := by norm_num
        linarith
      have hdg_ne : odeDen U gt (x gt) ≠ 0 :=
        odeDen_ne_zero_on_admissibleTube hU_wide
          ⟨by linarith [hγt.1.1, show (-0.284 : ℝ) ≤ (gTIv.lo : ℝ) / SR by unfold gTIv GGZ RTIGHTZ SR S; norm_num],
           by linarith [hγt.1.2, show (gTIv.hi : ℝ) / SR ≤ (-0.283 : ℝ) by unfold gTIv GGZ RTIGHTZ SR S; norm_num]⟩
          ⟨max_le hxgt_lo.le
                  (by linarith [hxgt_lo, hγt.1.1, show (-0.284 : ℝ) ≤ (gTIv.lo : ℝ) / SR by unfold gTIv GGZ RTIGHTZ SR S; norm_num]),
           by linarith [hxgt_hi]⟩
      have hdh_ne : odeDen U (hOf gt bt) (x (hOf gt bt)) ≠ 0 :=
        odeDen_ne_zero_on_admissibleTube hU_wide
          ⟨by linarith [hht'.1, show (-0.40 : ℝ) ≤ (hTIv.lo : ℝ) / SR by unfold hTIv SR S; norm_num],
           by linarith [hht'.2, show (hTIv.hi : ℝ) / SR ≤ (-0.39 : ℝ) by unfold hTIv SR S; norm_num]⟩
          ⟨max_le (by linarith [hxht_lo])
                  (by linarith [hxht_lo, hht'.1, show (-0.40 : ℝ) ≤ (hTIv.lo : ℝ) / SR by unfold hTIv SR S; norm_num]),
           by linarith [hxht_hi]⟩
      let dg := G - GGR; let db := B - BBR
      have hd_g : HasDerivAt (fun s => (γ s).1) dg t :=
        ((hasDerivAt_const t GGR).add ((hasDerivAt_id t).mul_const dg)).congr_deriv (by ring)
      have hd_b : HasDerivAt (fun s => (γ s).2) db t :=
        ((hasDerivAt_const t BBR).add ((hasDerivAt_id t).mul_const db)).congr_deriv (by ring)
      have hd_a : HasDerivAt (fun s => switchA (γ s).2) (switchAP bt * db) t :=
        HasDerivAt.comp (h := fun s => (γ s).2) (h₂ := switchA) t (hasDerivAt_switchA hbt_ioo) hd_b
      have hd_p : HasDerivAt (fun s => switchAP (γ s).2) (switchAR bt * db) t :=
        HasDerivAt.comp (h := fun s => (γ s).2) (h₂ := switchAP) t (hasDerivAt_switchAP hbt_ioo) hd_b
      have hd_h : HasDerivAt (fun s => hOf (γ s).1 (γ s).2) (-dg + (switchAP bt - 1) * db) t :=
        ((hd_g.neg.sub hd_b).add hd_a).congr_deriv (by ring)
      have hd_Kg : HasDerivAt (fun s => odeK0 U (γ s).1 (x (γ s).1)) (odeD0 U gt (x gt) * dg) t :=
        HasDerivAt.comp (h := fun s => (γ s).1) (h₂ := fun u => odeK0 U u (x u)) t
          (DT.Anchored19.hasDerivAt_odeK0_along_ODE hxgt_lt hdg_ne (hode_sub gt hgt_in)) hd_g
      have hd_Dg : HasDerivAt (fun s => odeD0 U (γ s).1 (x (γ s).1)) (odeH0 U gt (x gt) * dg) t :=
        HasDerivAt.comp (h := fun s => (γ s).1) (h₂ := fun u => odeD0 U u (x u)) t
          (DT.Anchored19.hasDerivAt_odeD0_along_ODE hxgt_lt hdg_ne (hode_sub gt hgt_in)) hd_g
      have hd_Kh : HasDerivAt (fun s => odeK0 U (hOf (γ s).1 (γ s).2) (x (hOf (γ s).1 (γ s).2)))
          (odeD0 U (hOf gt bt) (x (hOf gt bt)) * (-dg + (switchAP bt - 1) * db)) t :=
        HasDerivAt.comp (h := fun s => hOf (γ s).1 (γ s).2) (h₂ := fun u => odeK0 U u (x u)) t
          (DT.Anchored19.hasDerivAt_odeK0_along_ODE hxht_lt hdh_ne (hode_sub (hOf gt bt) hht_in)) hd_h
      have hd_Dh : HasDerivAt (fun s => odeD0 U (hOf (γ s).1 (γ s).2) (x (hOf (γ s).1 (γ s).2)))
          (odeH0 U (hOf gt bt) (x (hOf gt bt)) * (-dg + (switchAP bt - 1) * db)) t :=
        HasDerivAt.comp (h := fun s => hOf (γ s).1 (γ s).2) (h₂ := fun u => odeD0 U u (x u)) t
          (DT.Anchored19.hasDerivAt_odeD0_along_ODE hxht_lt hdh_ne (hode_sub (hOf gt bt) hht_in)) hd_h
      have hd_cg : HasDerivAt (fun s => Real.cos (γ s).1) (-Real.sin gt * dg) t :=
        HasDerivAt.comp (h := fun s => (γ s).1) (h₂ := Real.cos) t (Real.hasDerivAt_cos gt) hd_g
      have hd_sg : HasDerivAt (fun s => Real.sin (γ s).1) (Real.cos gt * dg) t :=
        HasDerivAt.comp (h := fun s => (γ s).1) (h₂ := Real.sin) t (Real.hasDerivAt_sin gt) hd_g
      have hd_cb : HasDerivAt (fun s => Real.cos (γ s).2) (-Real.sin bt * db) t :=
        HasDerivAt.comp (h := fun s => (γ s).2) (h₂ := Real.cos) t (Real.hasDerivAt_cos bt) hd_b
      have hd_sb : HasDerivAt (fun s => Real.sin (γ s).2) (Real.cos bt * db) t :=
        HasDerivAt.comp (h := fun s => (γ s).2) (h₂ := Real.sin) t (Real.hasDerivAt_sin bt) hd_b
      have hd_ca : HasDerivAt (fun s => Real.cos (switchA (γ s).2)) (-Real.sin (switchA bt) * (switchAP bt * db)) t :=
        HasDerivAt.comp (h := fun s => switchA (γ s).2) (h₂ := Real.cos) t (Real.hasDerivAt_cos (switchA bt)) hd_a
      have hd_sa : HasDerivAt (fun s => Real.sin (switchA (γ s).2)) (Real.cos (switchA bt) * (switchAP bt * db)) t :=
        HasDerivAt.comp (h := fun s => switchA (γ s).2) (h₂ := Real.sin) t (Real.hasDerivAt_sin (switchA bt)) hd_a
      have hd_ch : HasDerivAt (fun s => Real.cos (hOf (γ s).1 (γ s).2))
          (-Real.sin (hOf gt bt) * (-dg + (switchAP bt - 1) * db)) t :=
        HasDerivAt.comp (h := fun s => hOf (γ s).1 (γ s).2) (h₂ := Real.cos) t (Real.hasDerivAt_cos _) hd_h
      have hd_sh : HasDerivAt (fun s => Real.sin (hOf (γ s).1 (γ s).2))
          (Real.cos (hOf gt bt) * (-dg + (switchAP bt - 1) * db)) t :=
        HasDerivAt.comp (h := fun s => hOf (γ s).1 (γ s).2) (h₂ := Real.sin) t (Real.hasDerivAt_sin _) hd_h
      have hd_mg : HasDerivAt (fun s => mgFn U x (γ s).1 (γ s).2)
          (mggFn U x gt bt * dg + mgbFn U x gt bt * db) t := by
        have hf2g := ((hd_cb.const_mul U).mul hd_sg).add (hd_sb.mul hd_Dg)
        have hf2h := ((hd_ca.const_mul U).mul hd_sh).add (hd_sa.mul hd_Dh)
        exact (hf2g.add hf2h).congr_deriv (by unfold mggFn mgbFn F4 F5; ring)
      have hd_mb : HasDerivAt (fun s => mbFn U x (γ s).1 (γ s).2)
          (mgbFn U x gt bt * dg + mbbFn U x gt bt * db) t := by
        have hf1g := ((hasDerivAt_const t (-1 : ℝ)).add ((hd_sb.const_mul U).mul hd_cg)).add (hd_cb.mul hd_Kg)
        have hf1h := ((hasDerivAt_const t (-1 : ℝ)).add ((hd_sa.const_mul U).mul hd_ch)).add (hd_ca.mul hd_Kh)
        have hf2h := ((hd_ca.const_mul U).mul hd_sh).add (hd_sa.mul hd_Dh)
        have hdq : HasDerivAt (fun s => switchAP (γ s).2 - 1) (switchAR bt * db) t :=
          (hd_p.sub (hasDerivAt_const t (1 : ℝ))).congr_deriv (by ring)
        exact ((hf1g.sub (hd_p.mul hf1h)).sub (hdq.mul hf2h)).congr_deriv
          (by dsimp only [Pi.add_apply, Pi.mul_apply, gt, bt]; unfold mgbFn mbbFn F1 F2 F3 F4 F5; ring)
      let e00 := 1 - (J00R * mggFn U x gt bt + J01R * mgbFn U x gt bt)
      let e01 := -(J00R * mgbFn U x gt bt + J01R * mbbFn U x gt bt)
      let e10 := -(J01R * mggFn U x gt bt + J11R * mgbFn U x gt bt)
      let e11 := 1 - (J01R * mgbFn U x gt bt + J11R * mbbFn U x gt bt)
      have hφ1 : HasDerivAt φ1 (e00 * dg + e01 * db) t :=
        (hd_g.sub ((hd_mg.const_mul J00R).add (hd_mb.const_mul J01R))).congr_deriv (by dsimp [e00, e01]; ring)
      have hφ2 : HasDerivAt φ2 (e10 * dg + e11 * db) t :=
        (hd_b.sub ((hd_mg.const_mul J01R).add (hd_mb.const_mul J11R))).congr_deriv (by dsimp [e10, e11]; ring)
      have hRT_nn : (0 : ℝ) ≤ RTIGHTR := by unfold RTIGHTR RTIGHTZ SR S; norm_num
      have hd1_le : |e00 * dg + e01 * db| ≤ ((L_tightZ : ℝ) / SR) * RTIGHTR :=
        (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul]
          linarith [mul_le_mul_of_nonneg_left hG_rt (abs_nonneg e00),
                    mul_le_mul_of_nonneg_left hB_rt (abs_nonneg e01),
                    mul_le_mul_of_nonneg_right hEb1 hRT_nn])
      have hd2_le : |e10 * dg + e11 * db| ≤ ((L_tightZ : ℝ) / SR) * RTIGHTR :=
        (abs_add_le _ _).trans (by
          rw [abs_mul, abs_mul]
          linarith [mul_le_mul_of_nonneg_left hG_rt (abs_nonneg e10),
                    mul_le_mul_of_nonneg_left hB_rt (abs_nonneg e11),
                    mul_le_mul_of_nonneg_right hEb2 hRT_nn])
      exact ⟨_, _, hφ1, hφ2, hd1_le, hd2_le⟩
    have hrem_mul : ((L_tightZ : ℝ) / SR) * RTIGHTR ≤ (rem_TZ : ℝ) / SR := by
      have hL_nn : (0 : ℝ) ≤ (L_tightZ : ℝ) / SR := by unfold L_tightZ SR S; norm_num
      calc ((L_tightZ : ℝ) / SR) * RTIGHTR
          = |((L_tightZ : ℝ) / SR) * RTIGHTR| := by
            rw [abs_of_nonneg (mul_nonneg hL_nn (by unfold RTIGHTR RTIGHTZ SR S; norm_num))]
        _ ≤ (cdivMul L_tightZ RTIGHTZ : ℝ) / SR :=
            cdivMul_bound (by decide) (by decide) (by rw [abs_of_nonneg hL_nn])
              (by unfold RTIGHTR; rw [abs_of_nonneg (by unfold RTIGHTZ SR S; norm_num)])
        _ ≤ (rem_TZ : ℝ) / SR := div_le_div_of_nonneg_right (by exact_mod_cast hrem_ok) SR_pos.le
    have hγ0 : γ 0 = (GGR, BBR) := by ext <;> simp [γ]
    have hγ1 : γ 1 = (G, B) := by ext <;> simp [γ]
    constructor
    · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ1) (f' := deriv φ1)
        (C := ((L_tightZ : ℝ) / SR) * RTIGHTR) (s := Icc (0 : ℝ) 1) (x := 0) (y := 1)
        (fun t ht => by obtain ⟨d1, _, hd1, _, _, _⟩ := hMVT_coord t ht; simpa [hd1.deriv] using hd1.hasDerivWithinAt)
        (fun t ht => by obtain ⟨d1, _, hd1, _, hb1, _⟩ := hMVT_coord t ht; simpa [hd1.deriv, Real.norm_eq_abs] using hb1)
        (convex_Icc 0 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
      simp only [φ1, hγ0, hγ1, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h
      exact h.trans hrem_mul
    · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ2) (f' := deriv φ2)
        (C := ((L_tightZ : ℝ) / SR) * RTIGHTR) (s := Icc (0 : ℝ) 1) (x := 0) (y := 1)
        (fun t ht => by obtain ⟨_, d2, _, hd2, _, _⟩ := hMVT_coord t ht; simpa [hd2.deriv] using hd2.hasDerivWithinAt)
        (fun t ht => by obtain ⟨_, d2, _, hd2, _, hb2⟩ := hMVT_coord t ht; simpa [hd2.deriv, Real.norm_eq_abs] using hb2)
        (convex_Icc 0 1) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩
      simp only [φ2, hγ0, hγ1, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h
      exact h.trans hrem_mul
  -- Step 3: Combine T(G, B) = (G, B) with center bounds
  have hT_fix1 : (T (G, B)).1 = G := by dsimp only [T]; rw [hmg0, hmb0]; ring
  have hT_fix2 : (T (G, B)).2 = B := by dsimp only [T]; rw [hmg0, hmb0]; ring
  set eT1 := (T (G, B)).1 - (T (GGR, BBR)).1
  set eT2 := (T (G, B)).2 - (T (GGR, BBR)).2
  set d0v := J00R * mgFn U x GGR BBR + J01R * mbFn U x GGR BBR
  set d1v := J01R * mgFn U x GGR BBR + J11R * mbFn U x GGR BBR
  have hG_eq : G - GGR = eT1 - d0v := by
    have : G = (T (G, B)).1 := hT_fix1.symm
    dsimp only [eT1, d0v, T] at *; linarith
  have hB_eq : B - BBR = eT2 - d1v := by
    have : B = (T (G, B)).2 := hT_fix2.symm
    dsimp only [eT2, d1v, T] at *; linarith
  have hfin := cert_final
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfin
  rcases hfin with ⟨⟨⟨⟨⟨⟨hrG_ok, hrB_ok⟩, hrH_ok⟩, _⟩, _⟩, _⟩, _⟩
  have hG_tight : |G - GGR| ≤ rGR := by
    have htri : |G - GGR| ≤ |eT1| + |d0v| := by rw [hG_eq]; simpa [sub_eq_add_neg, abs_neg] using abs_add_le eT1 (-d0v)
    have hle : ((d0BoundZ + rem_TZ : ℤ) : ℝ) / SR ≤ rGR :=
      div_le_div_of_nonneg_right (by exact_mod_cast hrG_ok) SR_pos.le
    rw [Int.cast_add, add_div] at hle
    linarith [hT_lip.1, hd0_bound]
  have hB_tight : |B - BBR| ≤ rBR := by
    have htri : |B - BBR| ≤ |eT2| + |d1v| := by rw [hB_eq]; simpa [sub_eq_add_neg, abs_neg] using abs_add_le eT2 (-d1v)
    have hle : ((d1BoundZ + rem_TZ : ℤ) : ℝ) / SR ≤ rBR :=
      div_le_div_of_nonneg_right (by exact_mod_cast hrB_ok) SR_pos.le
    rw [Int.cast_add, add_div] at hle
    linarith [hT_lip.2, hd1_bound]
  -- Step 4: Tight bound for hOf G B via switchA MVT + dh combination
  have hdq := cert_dq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hdq
  have hsw_mvt : ∃ ξ, bTIv.mem ξ ∧ switchA B - switchA BBR = switchAP ξ * (B - BBR) := by
    have hbt_lo : (0.70 : ℝ) < (bTIv.lo : ℝ) / SR := by unfold bTIv BBZ RTIGHTZ SR S; norm_num
    have hbt_hi : (bTIv.hi : ℝ) / SR < (0.72 : ℝ) := by unfold bTIv BBZ RTIGHTZ SR S; norm_num
    have hb0_lo : (bTIv.lo : ℝ) / SR ≤ BBR := by unfold bTIv BBR BBZ RTIGHTZ SR S; norm_num
    have hb0_hi : BBR ≤ (bTIv.hi : ℝ) / SR := by unfold bTIv BBR BBZ RTIGHTZ SR S; norm_num
    by_cases heqB : B = BBR
    · exact ⟨BBR, ⟨hb0_lo, hb0_hi⟩, by rw [heqB]; ring⟩
    · rcases lt_or_gt_of_ne heqB with hlt | hgt
      · have hmv := exists_deriv_eq_slope switchA hlt
          (fun z hz => (hasDerivAt_switchA ⟨by linarith [hz.1, hbT_mem.1], by linarith [hz.2, hb0_hi]⟩).continuousAt.continuousWithinAt)
          (fun z hz => (hasDerivAt_switchA ⟨by linarith [hz.1, hbT_mem.1], by linarith [hz.2, hb0_hi]⟩).differentiableAt.differentiableWithinAt)
        obtain ⟨ξ, hξ, hslope⟩ := hmv
        have hξ_ioo : ξ ∈ Ioo (0.70 : ℝ) 0.72 := ⟨by linarith [hξ.1, hbT_mem.1], by linarith [hξ.2, hb0_hi]⟩
        rw [(hasDerivAt_switchA hξ_ioo).deriv, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
        exact ⟨ξ, ⟨by linarith [hξ.1, hbT_mem.1], by linarith [hξ.2, hb0_hi]⟩, by linarith⟩
      · have hmv := exists_deriv_eq_slope switchA hgt
          (fun z hz => (hasDerivAt_switchA ⟨by linarith [hz.1, hb0_lo], by linarith [hz.2, hbT_mem.2]⟩).continuousAt.continuousWithinAt)
          (fun z hz => (hasDerivAt_switchA ⟨by linarith [hz.1, hb0_lo], by linarith [hz.2, hbT_mem.2]⟩).differentiableAt.differentiableWithinAt)
        obtain ⟨ξ, hξ, hslope⟩ := hmv
        have hξ_ioo : ξ ∈ Ioo (0.70 : ℝ) 0.72 := ⟨by linarith [hξ.1, hb0_lo], by linarith [hξ.2, hbT_mem.2]⟩
        rw [(hasDerivAt_switchA hξ_ioo).deriv, eq_div_iff (sub_ne_zero.mpr hgt.ne')] at hslope
        exact ⟨ξ, ⟨by linarith [hξ.1, hb0_lo], by linarith [hξ.2, hbT_mem.2]⟩, hslope.symm⟩
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := hsw_mvt
  have hξa : aTIv.mem (switchA ξ) := aBoxCheck_sound_local hξ_mem (by decide) haTok
  have hqξ_mem : (Iv.sub (Iv.div (Iv.sub (Iv.ofIntScaled S) (Iv.cosMac bTIv))
      (Iv.add (Iv.ofIntScaled S) (Iv.cosMac aTIv))) (Iv.ofIntScaled S)).mem (switchAP ξ - 1) :=
    Iv.mem_sub (Iv.mem_div_of_pos h1pcaT (Iv.mem_sub mem_one_iv (Iv.mem_cosMac hξ_mem))
      (Iv.mem_add mem_one_iv (Iv.mem_cosMac hξa))) mem_one_iv
  have hdq_bound : |(switchAP ξ - 1) - q0R| ≤ (dqMaxZ : ℝ) / SR := by
    rw [abs_le]; constructor
    · have h1 : ((q0Z - dqMaxZ : ℤ) : ℝ) / SR ≤ _ := div_le_div_of_nonneg_right (Int.cast_le.mpr hdq.1.le) SR_pos.le
      rw [Int.cast_sub, sub_div] at h1; unfold q0R; linarith [hqξ_mem.1]
    · have h1 : _ ≤ ((q0Z + dqMaxZ : ℤ) : ℝ) / SR := div_le_div_of_nonneg_right (Int.cast_le.mpr hdq.2) SR_pos.le
      rw [Int.cast_add, add_div] at h1; unfold q0R; linarith [hqξ_mem.2]
  have hh_decomp : hOf G B - hOf GGR BBR =
      ((J00R - q0R * J01R) * mgFn U x GGR BBR + (J01R - q0R * J11R) * mbFn U x GGR BBR) -
      eT1 + q0R * eT2 + ((switchAP ξ - 1) - q0R) * (B - BBR) := by
    have : hOf G B - hOf GGR BBR = -(G - GGR) + (switchAP ξ - 1) * (B - BBR) := by
      unfold hOf; linarith [hξ_eq]
    rw [this, hG_eq, hB_eq]
    dsimp only [d0v, d1v]; ring
  have hq0_term : |q0R * eT2| ≤ (cdivMul q0Z.natAbs rem_TZ : ℝ) / SR :=
    cdivMul_bound (Int.natCast_nonneg _) (by decide)
      (by
        unfold q0R; rw [abs_div, abs_of_pos SR_pos]
        exact div_le_div_of_nonneg_right (by unfold q0Z; norm_num) SR_pos.le)
      hT_lip.2
  have hdq_term : |((switchAP ξ - 1) - q0R) * (B - BBR)| ≤ (cdivMul dqMaxZ rBZ : ℝ) / SR :=
    cdivMul_bound (by decide) (by decide) hdq_bound hB_tight
  have hh_tight : |hOf G B - h0MidR| ≤ rHR := by
    have htri1 : |hOf G B - h0MidR| ≤ |hOf G B - hOf GGR BBR| + |hOf GGR BBR - h0MidR| := by
      simpa [sub_add_sub_cancel] using abs_add_le (hOf G B - hOf GGR BBR) (hOf GGR BBR - h0MidR)
    have htri2 : |hOf G B - hOf GGR BBR| ≤
        |(J00R - q0R * J01R) * mgFn U x GGR BBR + (J01R - q0R * J11R) * mbFn U x GGR BBR| +
        |eT1| + |q0R * eT2| + |((switchAP ξ - 1) - q0R) * (B - BBR)| := by
      rw [hh_decomp]
      have a1 := abs_add_le
        (((J00R - q0R * J01R) * mgFn U x GGR BBR + (J01R - q0R * J11R) * mbFn U x GGR BBR) - eT1 + q0R * eT2)
        (((switchAP ξ - 1) - q0R) * (B - BBR))
      have a2 := abs_add_le
        (((J00R - q0R * J01R) * mgFn U x GGR BBR + (J01R - q0R * J11R) * mbFn U x GGR BBR) - eT1)
        (q0R * eT2)
      have a3 := abs_add_le
        ((J00R - q0R * J01R) * mgFn U x GGR BBR + (J01R - q0R * J11R) * mbFn U x GGR BBR) (-eT1)
      rw [abs_neg] at a3; rw [sub_eq_add_neg] at a2 a1 ⊢; linarith
    have hsum_le : ((dhBoundZ + rem_TZ + cdivMul q0Z.natAbs rem_TZ + cdivMul dqMaxZ rBZ + rh0Z : ℤ) : ℝ) / SR ≤ rHR :=
      div_le_div_of_nonneg_right (by exact_mod_cast hrH_ok) SR_pos.le
    repeat rw [Int.cast_add, add_div] at hsum_le
    linarith [hdh_bound, hT_lip.1, hq0_term, hdq_term, hh0_mid]
  -- Step 5: Convert to target decimal intervals
  exact ⟨hG_tight, hB_tight, hh_tight, target_G_of_abs hG_tight, target_H_of_abs hh_tight⟩

/-- **从 `DT.Path19.Ideal` 直接推出紧根包围与 `Lean18N` 所需目标区间**。 -/
theorem ideal_root_tight {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s) :
    |G - GGR| ≤ rGR ∧
    |B - BBR| ≤ rBR ∧
    |hOf G B - h0MidR| ≤ rHR ∧
    G ∈ Icc ((-28390763 : ℝ) / 10 ^ 8) ((-28390762 : ℝ) / 10 ^ 8) ∧
    hOf G B ∈ Icc ((-39898727 : ℝ) / 10 ^ 8) ((-39898726 : ℝ) / 10 ^ 8) := by
  have hc := h.sel.a
  have hode_sub : ∀ g ∈ Icc (-X) (-0.283 : ℝ), HasDerivAt s.x (odeR U g (s.x g)) g :=
    fun g hg => hc.ode g ⟨hg.1, by linarith [hg.2]⟩
  exact rootTableCore_tight hc.u hc.hx hc.eq hc.ix hc.init hode_sub h.sel.stat

/-- 目标区间快捷推论：`G ∈ [-0.28390763, -0.28390762]`。 -/
theorem ideal_G_mem {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s) :
    G ∈ Icc ((-28390763 : ℝ) / 10 ^ 8) ((-28390762 : ℝ) / 10 ^ 8) :=
  (ideal_root_tight h).2.2.2.1

/-- 目标区间快捷推论：`hOf G B ∈ [-0.39898727, -0.39898726]`。 -/
theorem ideal_h_mem {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s) :
    hOf G B ∈ Icc ((-39898727 : ℝ) / 10 ^ 8) ((-39898726 : ℝ) / 10 ^ 8) :=
  (ideal_root_tight h).2.2.2.2

/-- `U` 落入 `Lean18N.tight_strip_enclosure_R` 所需区间。 -/
theorem ideal_U_mem_lean18N {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s) :
    U ∈ Icc ((15934986018 : ℝ) / 10 ^ 10) ((15934986019 : ℝ) / 10 ^ 10) := by
  have hu := h.sel.a.u
  exact ⟨le_trans (by unfold ULoZ SR S; norm_num : ((15934986018 : ℝ) / 10 ^ 10) ≤ (ULoZ : ℝ) / SR) hu.1,
         le_trans hu.2 (by unfold UHiZ SR S; norm_num : (UHiZ : ℝ) / SR ≤ ((15934986019 : ℝ) / 10 ^ 10))⟩

/-- **端到端接入 `DT.Lean18N.tight_strip_enclosure_R`**：无额外数值前提！ -/
theorem ideal_tight_strip_enclosure_R {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s) :
    ∀ g ∈ Icc DT.Lean18N.aR G,
      DT.Lean16J.qEval DT.Lean18N.xLo_R ((g - DT.Lean18N.aR) / DT.Lean18N.hR) ≤ s.x g ∧
      s.x g ≤ DT.Lean16J.qEval DT.Lean18N.xHi_R ((g - DT.Lean18N.aR) / DT.Lean18N.hR) ∧
      DT.Lean16J.qEval DT.Lean18N.rLo_R ((g - DT.Lean18N.aR) / DT.Lean18N.hR) ≤ s.r g ∧
      s.r g ≤ DT.Lean16J.qEval DT.Lean18N.rHi_R ((g - DT.Lean18N.aR) / DT.Lean18N.hR) ∧
      DT.Lean16J.qEval DT.Lean18N.oxLo_R ((g - DT.Lean18N.aR) / DT.Lean18N.hR) ≤ s.O g 0 ∧
      s.O g 0 ≤ DT.Lean16J.qEval DT.Lean18N.oxHi_R ((g - DT.Lean18N.aR) / DT.Lean18N.hR) ∧
      DT.Lean16J.qEval DT.Lean18N.oyLo_R ((g - DT.Lean18N.aR) / DT.Lean18N.hR) ≤ s.O g 1 ∧
      s.O g 1 ≤ DT.Lean16J.qEval DT.Lean18N.oyHi_R ((g - DT.Lean18N.aR) / DT.Lean18N.hR) := by
  have hc := h.sel.a
  exact DT.Lean18N.tight_strip_enclosure_R s
    (ideal_U_mem_lean18N h) hc.hx hc.eq hc.ix hc.init (ideal_G_mem h)
    (by linarith [h.lo])
    (by rw [h.hi]; unfold DT.Lean18N.bR; norm_num)
    rfl h.ode h.top h.bot

/-! ## 7. 公理审计 -/

#print axioms rootTableCore_tight
#print axioms ideal_root_tight
#print axioms ideal_G_mem
#print axioms ideal_h_mem
#print axioms ideal_tight_strip_enclosure_R

end DT.Lean20A
