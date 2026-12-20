import Fit

open DT.Ladder DT.Penalty

namespace DT.Lean18A
noncomputable section

/-- 平面点按标量 `c` 缩放。 -/
def scaleP (c : ℝ) (v : P) : P := c • v

@[simp] theorem scaleP_apply (c : ℝ) (v : P) (i : Fin 2) :
    scaleP c v i = c * v i := rfl

theorem scaleP_xy (c x y : ℝ) : scaleP c (xy x y) = xy (c * x) (c * y) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [scaleP, xy]

theorem dist_scaleP {c : ℝ} (hc : 0 ≤ c) (u v : P) :
    dist (scaleP c u) (scaleP c v) = c * dist u v := by
  rw [dist_eq_norm, dist_eq_norm, show scaleP c u - scaleP c v = c • (u - v) by
    exact (smul_sub c u v).symm, norm_smul, Real.norm_of_nonneg hc]

/-- 门站点按标量 `c` 缩放。 -/
def scaleSites (c : ℝ) (p : Sites) : Sites := fun i => scaleP c (p i)

theorem scaleSites_pole (c x : ℝ) : scaleSites c (pole x) = pole (c * x) := by
  funext i
  simp [scaleSites, pole, scaleP_xy]

theorem toll_scaleSites {c : ℝ} (hc : 0 ≤ c) (p : Sites) :
    toll (scaleSites c p) = c * toll p := by
  unfold toll scaleSites
  exact dist_scaleP hc (p true) (p false)

theorem splitGate_scaleSites {c : ℝ} {p : Sites} (hc : 0 < c) (hp : SplitGate p) :
    SplitGate (scaleSites c p) := by
  refine ⟨?_, ?_⟩
  · simpa [scaleSites] using mul_pos hc hp.1
  · simpa [scaleSites] using mul_neg_of_pos_of_neg hc hp.2

theorem atX_scaleSites {c : ℝ} {p : Sites} (hc : c ≠ 0) :
    atX (scaleSites c p) = c * atX p := by
  unfold atX scaleSites
  simp only [scaleP_apply]
  by_cases hd : p true 1 - p false 1 = 0
  · have hcd : c * p true 1 - c * p false 1 = 0 := by linarith [congrArg (c * ·) hd]
    simp [hd, hcd]
  · field_simp [hc, hd]

theorem xyArc_scale (c x r a : ℝ) (i : Bool) (t : ℝ) :
    scaleP c (xyArc x r a i t) = xyArc (c * x) (c * r) a i t := by
  unfold xyArc
  rw [scaleP_xy]
  congr 1 <;> ring

/-- 真实缩放 `DiskData`（保持半角 `a` 与弧角参数 `u, v`，横坐标与半径同乘 `c`）。 -/
def scaleDisk {p q : Sites} (c : ℝ) (hc : 0 ≤ c) (d : DiskData p q) :
    DiskData (scaleSites c p) (scaleSites c q) where
  x := c * d.x
  r := c * d.r
  a := d.a
  hr := mul_nonneg hc d.hr
  ha := d.ha
  bound := d.bound
  u := d.u
  v := d.v
  lo := d.lo
  order := d.order
  hi := d.hi
  start := fun i => by
    simp only [scaleSites, d.start i, xyArc_scale]
  stop := fun i => by
    simp only [scaleSites, d.stop i, xyArc_scale]

theorem scaleDisk_leftX {p q : Sites} (c : ℝ) (hc : 0 ≤ c) (d : DiskData p q) :
    (scaleDisk c hc d).leftX = c * d.leftX := by
  unfold DiskData.leftX scaleDisk
  ring

theorem scaleDisk_rightX {p q : Sites} (c : ℝ) (hc : 0 ≤ c) (d : DiskData p q) :
    (scaleDisk c hc d).rightX = c * d.rightX := by
  unfold DiskData.rightX scaleDisk
  ring

theorem scaleDisk_cost {p q : Sites} (c : ℝ) (hc : 0 ≤ c) (d : DiskData p q) :
    (scaleDisk c hc d).cost = mulStep c d.cost := by
  unfold DiskData.cost mulStep scaleDisk
  simp only [toll_scaleSites hc]
  congr 1
  funext i
  ring

theorem scaleDisk_resetLeft_cost {p q : Sites} (c : ℝ) (hc : 0 ≤ c) (d : DiskData p q) :
    (scaleDisk c hc d).resetLeft.cost = mulStep c d.resetLeft.cost := by
  unfold DiskData.resetLeft DiskData.cost mulStep scaleDisk
  simp only [toll_scaleSites hc]
  congr 1
  funext i
  ring

theorem scaleDisk_resetRight_cost {p q : Sites} (c : ℝ) (hc : 0 ≤ c) (d : DiskData p q) :
    (scaleDisk c hc d).resetRight.cost = mulStep c d.resetRight.cost := by
  unfold DiskData.resetRight DiskData.cost mulStep scaleDisk
  simp only [toll, pole, dist_self, mul_zero]
  congr 1
  funext i
  ring

/-- 真实缩放 `StrictTail`。 -/
theorem scale_strictTail {c x v : ℝ} {p : Sites} {ss : List Step}
    (hc : 0 < c) (h : StrictTail x p ss v) :
    StrictTail (c * x) (scaleSites c p) (ss.map (mulStep c)) (c * v) := by
  induction h with
  | @last x p q d hlt hat =>
    let sd := scaleDisk c hc.le d
    have h1 : c * x < sd.x := mul_lt_mul_of_pos_left hlt hc
    have h2 : atX (scaleSites c p) < sd.rightX := by
      rw [atX_scaleSites hc.ne', scaleDisk_rightX]
      exact mul_lt_mul_of_pos_left hat hc
    have H := StrictTail.last sd h1 h2
    rw [scaleDisk_resetRight_cost, scaleDisk_rightX] at H
    simpa only [List.map_cons, List.map_nil] using H
  | @next x v p q ss d hlt hq hat _ ih =>
    let sd := scaleDisk c hc.le d
    have h1 : c * x < sd.x := mul_lt_mul_of_pos_left hlt hc
    have h2 : SplitGate (scaleSites c q) := splitGate_scaleSites hc hq
    have h3 : atX (scaleSites c p) < atX (scaleSites c q) := by
      rw [atX_scaleSites hc.ne', atX_scaleSites hc.ne']
      exact mul_lt_mul_of_pos_left hat hc
    have H := StrictTail.next sd h1 h2 h3 ih
    rw [scaleDisk_cost] at H
    simpa only [List.map_cons] using H

/-- 真实缩放 `StrictRun`。 -/
theorem scale_strictRun {c l r : ℝ} {ss : List Step}
    (hc : 0 < c) (h : StrictRun l ss r) :
    StrictRun (c * l) (ss.map (mulStep c)) (c * r) := by
  cases h with
  | @first v p q ss d hq hat htail =>
    let sd := scaleDisk c hc.le d
    have h1 : SplitGate (scaleSites c q) := splitGate_scaleSites hc hq
    have h2 : sd.leftX < atX (scaleSites c q) := by
      rw [scaleDisk_leftX, atX_scaleSites hc.ne']
      exact mul_lt_mul_of_pos_left hat hc
    have h3 := scale_strictTail hc htail
    have H := StrictRun.first sd h1 h2 h3
    rw [scaleDisk_resetLeft_cost, scaleDisk_leftX] at H
    simpa only [List.map_cons] using H

theorem mulStep_comp (a b : ℝ) (s : Step) :
    mulStep a (mulStep b s) = mulStep (a * b) s := by
  cases s
  simp [mulStep, mul_assoc]

theorem mulStep_one (s : Step) : mulStep 1 s = s := by
  cases s
  simp [mulStep]

/-- 由端距 `D > 0` 的 `StrictRun 0 ss D` 真实缩放到 `[0, 1]`，得到 `Fits ss D`。 -/
theorem fit_of_strict {ss : List Step} {D : ℝ} (h : StrictRun 0 ss D) (hd : 0 < D) :
    Fits ss D := by
  refine ⟨hd, ss.map (mulStep D⁻¹), ?_, ?_⟩
  · have hs := scale_strictRun (inv_pos.mpr hd) h
    simpa [mul_zero, inv_mul_cancel₀ hd.ne'] using hs
  · rw [List.map_map]
    have hcomp : mulStep D ∘ mulStep D⁻¹ = id := by
      funext s
      simp [mulStep_comp, mul_inv_cancel₀ hd.ne', mulStep_one]
    rw [hcomp, List.map_id]

#print axioms scaleDisk
#print axioms scale_strictTail
#print axioms scale_strictRun
#print axioms fit_of_strict

end
end DT.Lean18A
