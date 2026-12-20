import Lean23H
import Lean23J
import Lean23M
import Lean23N
import Lean23R
import Lean24H
import Series25
import Rails25

/-!
# SolvedT25：完全闭合 `p.ru × p.rep 1 '' p.lower p.H`（`W = p.built.K`）与 `p.rr0 × p.rep 2 '' p.lower p.H`（`W = p.pool`）

命名空间：`DT.SolvedT25`
交付目录：`scratch/SolvedT25`
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23E DT.Lean23H DT.Lean23J DT.Lean23M DT.Lean23N DT.Lean23R DT.Lean24H DT.Tiles25
open scoped RealInnerProductSpace Classical

namespace DT.SolvedT25

set_option maxRecDepth 4096

/-! ## 第 1 部分：可计算 `Iv` 辅助（显式 `sqrtWith` 见证，毫秒级 `decide`） -/

def checkSqrt (I : Iv) (wlo whi : ℕ) : Bool :=
  decide (0 ≤ I.lo) && decide ((wlo : ℤ) * (wlo : ℤ) ≤ I.lo * S) &&
  decide (I.hi * S ≤ (whi : ℤ) * (whi : ℤ))

def cIvOfW (wlo whi : ℕ) : Iv := ⟨wlo, whi⟩

def xIvOf (i : ℕ) (gIv : Iv) : Iv :=
  let sc := readSeg i
  let u := gIv.sub (Iv.ofIntScaled sc.m)
  ⟨(evalZIv sc.pLo u).lo, (evalZIv sc.pHi u).hi⟩

def rIvOf (i : ℕ) (gIv : Iv) : Iv :=
  (frame i gIv).r.div (xIvOf i gIv)

def nIvOfW (i : ℕ) (gIv : Iv) (wlo whi : ℕ) : Iv × Iv :=
  let xIv := xIvOf i gIv
  let cIv := cIvOfW wlo whi
  let cg := Iv.cosMac gIv
  let sg := Iv.sinMacNeg gIv
  ((cg.mul cIv).add (sg.mul xIv), (sg.mul cIv).sub (cg.mul xIv))

def curvIvOfW (i : ℕ) (gIv : Iv) (wlo whi : ℕ) : Iv :=
  let xIv := xIvOf i gIv
  let cIv := cIvOfW wlo whi
  let rIv := rIvOf i gIv
  let cg := Iv.cosMac gIv
  let sg := Iv.sinMacNeg gIv
  let x2 := xIv.sq
  let omx2 := One.sub x2
  let num := omx2.mul (One.sub (UIv.mul ((xIv.mul cg).add sg)))
  let den := (One.add ((Iv.ofIntScaled (2 * S)).mul x2)).sub
    (UIv.mul ((((Iv.ofIntScaled (3 * S)).mul xIv).mul cg).add (omx2.mul sg)))
  let xp := num.neg.div den.neg
  (cIv.sub xp).div (rIv.mul (One.add cIv))

def checkCurvBox (i : ℕ) (gIv : Iv) (wlo whi : ℕ) (kLoZ kHiZ : ℤ) : Bool :=
  let xIv := xIvOf i gIv
  let omx2 := One.sub xIv.sq
  let cIv := cIvOfW wlo whi
  let rIv := rIvOf i gIv
  let cg := Iv.cosMac gIv
  let sg := Iv.sinMacNeg gIv
  let x2 := xIv.sq
  let den := (One.add ((Iv.ofIntScaled (2 * S)).mul x2)).sub
    (UIv.mul ((((Iv.ofIntScaled (3 * S)).mul xIv).mul cg).add (omx2.mul sg)))
  let kv := curvIvOfW i gIv wlo whi
  inPanel gIv && decide (panel gIv = i) &&
  checkSqrt omx2 wlo whi &&
  decide (0 < xIv.lo) && decide (0 < den.neg.lo) &&
  decide (0 < (rIv.mul (One.add cIv)).lo) &&
  decide (kLoZ ≤ kv.lo) && decide (kv.hi ≤ kHiZ)

def segGIv (a8 b8 : ℤ) : Iv := ⟨a8 * 1000000000000, b8 * 1000000000000⟩

def curvSegList : List (ℕ × ℤ × ℤ × ℕ × ℕ) :=
  [(11, -39910000, -39698000, 77225524402060130536, 77340682624923663391),
   (12, -39698000, -38272500, 77340351848781831415, 78097272578228386793),
   (12, -38272500, -36847000, 78097272577813183806, 78833772412596101629),
   (13, -36847000, -35421500, 78831726685613708097, 79544589031471745903),
   (13, -35421500, -33996000, 79544589030983988022, 80238563562753405549),
   (14, -33996000, -32570500, 80236677983244569559, 80908760160364407393),
   (14, -32570500, -31857750, 80908760159791818770, 81237966979477739957),
   (14, -31857750, -31145000, 81237083309736489406, 81562425666557441703),
   (15, -31145000, -30456250, 81561554582625256512, 81870252141685848820),
   (15, -30456250, -29767500, 81870252140886487167, 82174677943337959143),
   (15, -29767500, -29078750, 82174677942667778213, 82475258622845774794),
   (15, -29078750, -28390000, 82474546535293937895, 82771723278350488935)]

def checkAllCurvSegs : Bool :=
  curvSegList.all (fun (i, a, b, wl, wh) =>
    checkCurvBox i (segGIv a b) wl wh 100000000000000000000 122500000000000000000)

theorem checkAllCurvSegs_ok : checkAllCurvSegs = true := by decide

def nearGSegList : List (ℕ × ℤ × ℤ × ℕ × ℕ) :=
  [(15, -29200000, -28795000, 82422181460790983394, 82597683098529527492),
   (15, -28795000, -28390000, 82597082349871268884, 82771423050664285314)]

def checkNearGCurv : Bool :=
  nearGSegList.all (fun (i, a, b, wl, wh) =>
    checkCurvBox i (segGIv a b) wl wh 111800000000000000000 119600000000000000000)

theorem checkNearGCurv_ok : checkNearGCurv = true := by decide

def checkXHIv : Bool :=
  let xv := xIvOf 11 intervalH
  decide (63000000000000000000 ≤ xv.lo) && decide (xv.hi ≤ 64000000000000000000)

theorem checkXHIv_ok : checkXHIv = true := by decide

def dCosIv : Iv := (Beam.milli (-938)).cosMac
def dSinIv : Iv := sine (Beam.milli (-938))

def w0Iv : Iv := ((Beam.milli 20).mul mIv).div (DT.Lean20C.scaleIv.sq)

def q0URoom : DT.Lean23N.Box :=
  (botCB.1.add (w0Iv.mul dCosIv),
   botCB.2.1.add (w0Iv.mul dSinIv),
   botCB.2.2.add (w0Iv.mul (Iv.ofIntScaled (intscoeffU.getD 0 0 * 100))))

def q0R0Room : DT.Lean23N.Box :=
  (botCB.1.add (w0Iv.mul dCosIv),
   botCB.2.1.add (w0Iv.mul dSinIv),
   botCB.2.2.add (w0Iv.mul (Iv.ofIntScaled (intscoeffR0.getD 0 0 * 100))))

def raySegQBox : PBox :=
  let wSeg : Iv := ⟨0, w0Iv.hi⟩
  (botCB.1.add (wSeg.mul dCosIv), botCB.2.1.add (wSeg.mul dSinIv))

def rt21PullBox : PBox :=
  let b := Beam.single .t 21
  (b.1.div DT.Lean20C.scaleIv, (b.2.1.div DT.Lean20C.scaleIv).neg)

theorem endpoint_H_clash_ok :
    let pHB := centerB (lowerIv 11 intervalH)
    let uHB := centerB (upperIv 11 intervalH)
    let mB := centerB (lowerIv 13 (segGIv (-35300000) (-35300000)))
    inPanel (segGIv (-35300000) (-35300000)) &&
    decide (panel (segGIv (-35300000) (-35300000)) = 13) &&
    clash (pHB.1, pHB.2.1) raySegQBox (uHB.1, uHB.2.1) (mB.1, mB.2.1) = true := by decide

def checkPointGap (i : ℕ) (gIv : Iv) (qR : DT.Lean23N.Box) : Bool :=
  let pB := centerB (lowerIv i gIv)
  let dx := (ZIv.ofIv pB.1).sub (ZIv.ofIv qR.1)
  let dy := (ZIv.ofIv pB.2.1).sub (ZIv.ofIv qR.2.1)
  let dh := (ZIv.ofIv qR.2.2).sub (ZIv.ofIv pB.2.2)
  inPanel gIv && decide (panel gIv = i) &&
  decide (0 ≤ dh.lo) && decide (dh.sq.hi ≤ (dx.sq.add dy.sq).lo)

theorem r0_l0_gap_at_H_ok : checkPointGap 11 intervalH q0R0Room = true := by decide
theorem u0_gap_at_m03133_ok : checkPointGap 14 (segGIv (-31330000) (-31330000)) q0URoom = true := by decide

def checkNegNdot (i : ℕ) (gIv : Iv) (wlo whi : ℕ) (qB : PBox) : Bool :=
  let pB := centerB (lowerIv i gIv)
  let nI := nIvOfW i gIv wlo whi
  let dx := qB.1.sub pB.1
  let dy := qB.2.sub pB.2.1
  let nd := (nI.1.mul dx).add (nI.2.mul dy)
  inPanel gIv && decide (panel gIv = i) &&
  checkSqrt (One.sub (xIvOf i gIv).sq) wlo whi &&
  decide (nd.hi < 0)

def checkPosTdot (i : ℕ) (gIv : Iv) (wlo whi : ℕ) (qB : PBox) : Bool :=
  let pB := centerB (lowerIv i gIv)
  let nI := nIvOfW i gIv wlo whi
  let dx := qB.1.sub pB.1
  let dy := qB.2.sub pB.2.1
  let td := (nI.2.neg.mul dx).add (nI.1.mul dy)
  inPanel gIv && decide (panel gIv = i) &&
  checkSqrt (One.sub (xIvOf i gIv).sq) wlo whi &&
  decide (0 < td.lo)

theorem u0_neg_ndot_at_m03726_ok :
    checkNegNdot 12 (segGIv (-37260000) (-37260000))
      78621197710991777891 78621197711431134210 (q0URoom.1, q0URoom.2.1) = true := by decide

theorem u0_pos_tdot_ok :
    checkPosTdot 11 (segGIv (-39910000) (-39698000))
      77225524402060130536 77340682624923663391 (q0URoom.1, q0URoom.2.1) &&
    checkPosTdot 12 (segGIv (-39698000) (-37260000))
      77340351847909664907 78623718839986047000 (q0URoom.1, q0URoom.2.1) = true := by decide

def checkBlockDetBox (i : ℕ) (gIv : Iv) (wlo whi : ℕ) (qB zB : PBox) : Bool :=
  let pB := centerB (lowerIv i gIv)
  let nI := nIvOfW i gIv wlo whi
  let dqx := (ZIv.ofIv qB.1).sub (ZIv.ofIv pB.1)
  let dqy := (ZIv.ofIv qB.2).sub (ZIv.ofIv pB.2.1)
  let dzx := (ZIv.ofIv zB.1).sub (ZIv.ofIv pB.1)
  let dzy := (ZIv.ofIv zB.2).sub (ZIv.ofIv pB.2.1)
  let dq2 := dqx.sq.add dqy.sq
  let dz2 := dzx.sq.add dzy.sq
  let iq := ((ZIv.ofIv nI.1).mul dqx).add ((ZIv.ofIv nI.2).mul dqy)
  let iz := ((ZIv.ofIv nI.1).mul dzx).add ((ZIv.ofIv nI.2).mul dzy)
  let det := (dz2.mul iq).sub (dq2.mul iz)
  inPanel gIv && decide (panel gIv = i) &&
  checkSqrt (One.sub (xIvOf i gIv).sq) wlo whi &&
  decide (det.hi < 0)

def u0RT21Boxes : List (ℕ × ℤ × ℤ × ℕ × ℕ) :=
  [(12, -37260000, -36847000, 78620773035324648543, 78832319415771290224),
   (13, -36847000, -35421500, 78831726685613708097, 79544589031471745903),
   (13, -35421500, -33996000, 79544589030983988022, 80238563562753405549),
   (14, -33996000, -33329500, 80236677984207960872, 80553359000773330801),
   (14, -33329500, -32663000, 80553359000088657579, 80865741762538492259),
   (14, -32663000, -32329750, 80865741761968830208, 81020414515042602856),
   (14, -32329750, -31996500, 81020273598767372783, 81174065626898359322),
   (14, -31996500, -31829875, 81173815378674914892, 81250393351518691000),
   (14, -31829875, -31663250, 81250178810014806308, 81326545714518431547),
   (14, -31663250, -31496625, 81326283784719020223, 81402440374382598608),
   (14, -31496625, -31413313, 81402208625437448488, 81440208068598976861),
   (14, -31413313, -31371657, 81440083412844351467, 81459063518431277632),
   (14, -31371657, -31350829, 81458999000398438106, 81468484154342737146),
   (14, -31350829, -31340415, 81468451348244648473, 81473192701348434757),
   (14, -31340415, -31330000, 81473170647202052045, 81477911639586461587)]

def checkAllU0RT21Boxes : Bool :=
  u0RT21Boxes.all (fun (i, a, b, wl, wh) =>
    checkBlockDetBox i (segGIv a b) wl wh (q0URoom.1, q0URoom.2.1) rt21PullBox)

theorem checkAllU0RT21Boxes_ok : checkAllU0RT21Boxes = true := by decide

theorem arc_bounds_check_ok :
    inPanel (segGIv (-29200000) (-29200000)) &&
    decide (panel (segGIv (-29200000) (-29200000)) = 15) &&
    decide (1200000000000000000 ≤ (vGIv.sub (lowerIv 15 (segGIv (-29200000) (-29200000))).2.2).lo) &&
    decide ((vGIv.sub (lowerIv 11 intervalH).2.2).hi ≤ 18600000000000000000) = true := by decide

def checkCoeffU_lin : Bool :=
  (List.range 44).all (fun k =>
    let l := k + 2
    let z := intscoeffU.getD (min l 45) 0
    let t := ((Beam.milli 11052).div (Iv.ofIntScaled (1000 * S))).mul (ratioB l)
    let ub := (Iv.ofIntScaled 34618000000000000000).add ((Iv.ofIntScaled 65000000000000000000).mul t)
    decide (0 ≤ z) && decide (z * 100 ≤ ub.lo))

def checkCoeffR0_lin : Bool :=
  (List.range 43).all (fun k =>
    let l := k + 3
    let z := intscoeffR0.getD (min l 45) 0
    let t := ((Beam.milli 11052).div (Iv.ofIntScaled (1000 * S))).mul (ratioB l)
    let ub := (Iv.ofIntScaled 34618000000000000000).add ((Iv.ofIntScaled 65000000000000000000).mul t)
    decide (0 ≤ z) && decide (z * 100 ≤ ub.lo))

theorem checkCoeffU_lin_ok : checkCoeffU_lin = true := by decide
theorem checkCoeffR0_lin_ok : checkCoeffR0_lin = true := by decide

noncomputable section

/-! ## 第 2 部分：相似回拉与 `Iv` 可靠性引理 -/

def w0 (p : Plan) : ℝ := 0.02 * p.m / p.k ^ 2
def rayDir : P := unitVec (-0.938)

private lemma hHG_le (p : Plan) : p.H ≤ p.G := p.pars.hHG.elim le_of_lt le_of_eq

private lemma dot2_eq (a b : P) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma norm_eVec' (θ : ℝ) : ‖eVec θ‖ = 1 := by
  have hsq : ‖eVec θ‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, dot2_eq, eVec_zero, eVec_one]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (eVec θ)]

private lemma unitVec_eq_eVec (θ : ℝ) : unitVec θ = eVec θ := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [unitVec, eVec, vec2]

private lemma norm_rayDir : ‖rayDir‖ = 1 := by
  change ‖unitVec (-0.938)‖ = 1
  rw [unitVec_eq_eVec]; exact norm_eVec' (-0.938)

private lemma norm_lower_tangent (S : StripData) (g : ℝ) : ‖S.tangent (-1) g‖ = 1 := by
  have h : S.tangent (-1) g = rot90 (S.normal (-1) g) := by
    unfold StripData.tangent railTangent StripData.normal StripData.normalAngle StripData.angle
    apply PiLp.ext; intro i; fin_cases i <;> simp [rot90, eVec]
  rw [h]
  have hn : ‖S.normal (-1) g‖ = 1 := norm_eVec' (S.normalAngle (-1) g)
  have hsq : ‖rot90 (S.normal (-1) g)‖ ^ 2 = ‖S.normal (-1) g‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, dot2_eq, dot2_eq,
      rot90_zero, rot90_one]
    ring
  nlinarith [norm_nonneg (rot90 (S.normal (-1) g))]

private lemma inner_eVec_eVec (a b : ℝ) : ⟪eVec a, eVec b⟫ = cos (a - b) := by
  rw [dot2_eq, eVec_zero, eVec_one, eVec_zero, eVec_one, cos_sub]

private lemma inner_eVec_unitVec (a b : ℝ) : ⟪eVec a, unitVec b⟫ = cos (a - b) := by
  rw [unitVec_eq_eVec]; exact inner_eVec_eVec a b

private lemma inner_neg_lower_tangent_eVec (S : StripData) (g b : ℝ) :
    ⟪-S.tangent (-1) g, eVec b⟫ = sin (S.normalAngle (-1) g - b) := by
  have ht : S.tangent (-1) g = rot90 (S.normal (-1) g) := by
    unfold StripData.tangent railTangent StripData.normal StripData.normalAngle StripData.angle
    apply PiLp.ext; intro i; fin_cases i <;> simp [rot90, eVec]
  rw [ht, inner_neg_left, dot2_eq, rot90_zero, rot90_one, StripData.normal, eVec_zero, eVec_one,
    eVec_zero, eVec_one, sin_sub]
  ring

private lemma inner_neg_lower_tangent_unitVec (S : StripData) (g b : ℝ) :
    ⟪-S.tangent (-1) g, unitVec b⟫ = sin (S.normalAngle (-1) g - b) := by
  rw [unitVec_eq_eVec]; exact inner_neg_lower_tangent_eVec S g b

private lemma inner_lower_tangent_eVec (S : StripData) (g b : ℝ) :
    ⟪S.tangent (-1) g, eVec b⟫ = -sin (S.normalAngle (-1) g - b) := by
  have := inner_neg_lower_tangent_eVec S g b
  rw [inner_neg_left] at this; linarith

lemma conjY_add (x y : P) : conjY (x + y) = conjY x + conjY y := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [conjY]; ring

lemma conjY_smul (c : ℝ) (x : P) : conjY (c • x) = c • conjY x := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [conjY]

lemma conjY_invol (x : P) : conjY (conjY x) = x := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [conjY]

lemma conjY_unitVec (θ : ℝ) : conjY (unitVec θ) = unitVec (-θ) := by
  apply PiLp.ext; intro i; fin_cases i <;> simp [conjY, unitVec, cos_neg, sin_neg]

lemma simStep_add_smul (E : P) (k : ℝ) (z v : P) (t : ℝ) :
    simStep E k (z + t • v) = simStep E k z + (k * t) • conjY v := by
  unfold simStep
  have hsub : z + t • v - E = (z - E) + t • v := by module
  rw [hsub, conjY_add, conjY_smul, smul_add, smul_smul]
  module

lemma simIter1_add_smul (E : P) (k : ℝ) (z v : P) (t : ℝ) :
    simIter E k 1 (z + t • v) = simIter E k 1 z + (k * t) • conjY v := by
  change simStep E k (z + t • v) = simStep E k z + (k * t) • conjY v
  exact simStep_add_smul E k z v t

lemma simIter2_add_smul (E : P) (k : ℝ) (z v : P) (t : ℝ) :
    simIter E k 2 (z + t • v) = simIter E k 2 z + (k ^ 2 * t) • v := by
  have h1 : simIter E k 2 (z + t • v) = simStep E k (simIter E k 1 (z + t • v)) := rfl
  have h2 : simIter E k 2 z = simStep E k (simIter E k 1 z) := rfl
  rw [h1, h2, simIter1_add_smul, simStep_add_smul, conjY_invol]
  have hmul : k * (k * t) = k ^ 2 * t := by ring
  rw [hmul]

lemma labelIter_add (L k : ℝ) (j : ℕ) (h d : ℝ) :
    labelIter L k j (h + d) = labelIter L k j h + k ^ j * d := by
  unfold labelIter; ring

lemma simStep_surjective (E : P) {k : ℝ} (hk : k ≠ 0) : Function.Surjective (simStep E k) := by
  intro y
  refine ⟨E + k⁻¹ • conjY (y - E), ?_⟩
  unfold simStep
  rw [show E + k⁻¹ • conjY (y - E) - E = k⁻¹ • conjY (y - E) by module,
    conjY_smul, conjY_invol, smul_smul, mul_inv_cancel₀ hk, one_smul]
  module

lemma simIter_surjective (E : P) {k : ℝ} (hk : k ≠ 0) (j : ℕ) :
    Function.Surjective (simIter E k j) := by
  induction j with
  | zero => exact Function.surjective_id
  | succ n ih =>
    intro y
    obtain ⟨z, hz⟩ := simStep_surjective E hk y
    obtain ⟨x, hx⟩ := ih z
    exact ⟨x, by rw [simIter_succ, hx, hz]⟩

theorem rep1_image_ray_eq_ru (p : Plan) :
    p.rep 1 '' ray p.botSite (-0.938) (w0 p) coeffU = p.ru := by
  have hk0 : p.k ≠ 0 := p.pars.hk_pos.ne'
  ext y
  simp only [mem_image, Plan.ru, ray, mem_insert_iff, mem_range]
  constructor
  · rintro ⟨x, rfl | ⟨n, rfl⟩, rfl⟩
    · exact Or.inl rfl
    · right; refine ⟨n, ?_⟩
      apply Prod.ext
      · change guardRayPt (simIter p.E p.k 1 p.bot) 0.938 (0.02 * p.m / p.k) 1.18 n =
          simIter p.E p.k 1 (guardRayPt p.bot (-0.938) (w0 p) 1.18 n)
        unfold guardRayPt
        rw [simIter1_add_smul, conjY_unitVec, show -(-0.938 : ℝ) = 0.938 by norm_num]
        congr 2; unfold w0; field_simp [hk0]
      · change labelIter p.L p.k 1 (p.v p.G) + 0.02 * p.m / p.k * ((1.18 : ℝ) ^ n)⁻¹ * coeffU n =
          labelIter p.L p.k 1 (p.v p.G + w0 p * ((1.18 : ℝ) ^ n)⁻¹ * coeffU n)
        rw [labelIter_add, pow_one]; congr 1; unfold w0; field_simp [hk0]
  · rintro (rfl | ⟨n, rfl⟩)
    · exact ⟨p.botSite, Or.inl rfl, rfl⟩
    · refine ⟨guard p.botSite (-0.938) (w0 p) coeffU n, Or.inr ⟨n, rfl⟩, ?_⟩
      apply Prod.ext
      · change simIter p.E p.k 1 (guardRayPt p.bot (-0.938) (w0 p) 1.18 n) =
          guardRayPt (simIter p.E p.k 1 p.bot) 0.938 (0.02 * p.m / p.k) 1.18 n
        unfold guardRayPt
        rw [simIter1_add_smul, conjY_unitVec, show -(-0.938 : ℝ) = 0.938 by norm_num]
        congr 2; unfold w0; field_simp [hk0]
      · change labelIter p.L p.k 1 (p.v p.G + w0 p * ((1.18 : ℝ) ^ n)⁻¹ * coeffU n) =
          labelIter p.L p.k 1 (p.v p.G) + 0.02 * p.m / p.k * ((1.18 : ℝ) ^ n)⁻¹ * coeffU n
        rw [labelIter_add, pow_one]; congr 1; unfold w0; field_simp [hk0]

theorem rep2_image_ray_eq_rr0 (p : Plan) :
    p.rep 2 '' ray p.botSite (-0.938) (w0 p) coeffR0 = p.rr0 := by
  have hk0 : p.k ≠ 0 := p.pars.hk_pos.ne'
  ext y
  simp only [mem_image, Plan.rr0, ray, mem_insert_iff, mem_range]
  constructor
  · rintro ⟨x, rfl | ⟨n, rfl⟩, rfl⟩
    · exact Or.inl rfl
    · right; refine ⟨n, ?_⟩
      apply Prod.ext
      · change guardRayPt (simIter p.E p.k 2 p.bot) (-0.938) (0.02 * p.m) 1.18 n =
          simIter p.E p.k 2 (guardRayPt p.bot (-0.938) (w0 p) 1.18 n)
        unfold guardRayPt; rw [simIter2_add_smul]; congr 2; unfold w0; field_simp [hk0]
      · change labelIter p.L p.k 2 (p.v p.G) + 0.02 * p.m * ((1.18 : ℝ) ^ n)⁻¹ * coeffR0 n =
          labelIter p.L p.k 2 (p.v p.G + w0 p * ((1.18 : ℝ) ^ n)⁻¹ * coeffR0 n)
        rw [labelIter_add]; congr 1; unfold w0; field_simp [hk0]
  · rintro (rfl | ⟨n, rfl⟩)
    · exact ⟨p.botSite, Or.inl rfl, rfl⟩
    · refine ⟨guard p.botSite (-0.938) (w0 p) coeffR0 n, Or.inr ⟨n, rfl⟩, ?_⟩
      apply Prod.ext
      · change simIter p.E p.k 2 (guardRayPt p.bot (-0.938) (w0 p) 1.18 n) =
          guardRayPt (simIter p.E p.k 2 p.bot) (-0.938) (0.02 * p.m) 1.18 n
        unfold guardRayPt; rw [simIter2_add_smul]; congr 2; unfold w0; field_simp [hk0]
      · change labelIter p.L p.k 2 (p.v p.G + w0 p * ((1.18 : ℝ) ^ n)⁻¹ * coeffR0 n) =
          labelIter p.L p.k 2 (p.v p.G) + 0.02 * p.m * ((1.18 : ℝ) ^ n)⁻¹ * coeffR0 n
        rw [labelIter_add]; congr 1; unfold w0; field_simp [hk0]

theorem agrees_rep_of_label_or_no_support (p : Plan) (n : ℕ) {W W' : Set P} {x y : Site}
    (hW : p.pt n '' W ⊆ W')
    (h : |y.2 - x.2| ≤ dist x.1 y.1 ∨ ∀ s v, ¬ Support W x.1 y.1 s v) :
    Agrees p.built W' (p.rep n x) (p.rep n y) := by
  intro s v hsupp hgap
  rcases h with hle | hno
  · rw [rep_dist p n x y, rep_label_diff p n x y] at hgap
    have hk_pos : 0 < p.k ^ n := pow_pos p.built.hk0 n
    linarith [lt_of_mul_lt_mul_left hgap hk_pos.le]
  · obtain ⟨s0, v0, hpull⟩ := support_pull_pt p n hW hsupp
    exact (hno s0 v0 hpull).elim

lemma w0Iv_mem (p : Plan) : w0Iv.mem (w0 p) := by
  have hm := DT.Lean24H.m_mem p
  have hk := DT.Lean20C.scale_mem_of_ideal p.ideal
  have h20 : (Beam.milli 20).mem (0.02 : ℝ) := by norm_num [Beam.milli, Iv.mem, Iv.ofIntScaled, SR, S]
  have hk2 := Iv.mem_sq hk
  have hk2_pos : 0 < DT.Lean20C.scaleIv.sq.lo := by decide
  exact Iv.mem_div_of_pos hk2_pos (Iv.mem_mul h20 hm) hk2

theorem w0_bounds (p : Plan) :
    (0.011052 : ℝ) < w0 p ∧ w0 p < (0.011056 : ℝ) := by
  have hw := w0Iv_mem p
  have hlo : (1105200000000000000 : ℤ) < w0Iv.lo := by decide
  have hhi : w0Iv.hi < (1105600000000000000 : ℤ) := by decide
  have h1 : (1105200000000000000 : ℝ) / SR < (w0Iv.lo : ℝ) / SR :=
    div_lt_div_of_pos_right (by exact_mod_cast hlo) SR_pos
  have h2 : (w0Iv.hi : ℝ) / SR < (1105600000000000000 : ℝ) / SR :=
    div_lt_div_of_pos_right (by exact_mod_cast hhi) SR_pos
  constructor
  · have e : (1105200000000000000 : ℝ) / SR = 0.011052 := by norm_num [SR, S]
    linarith [hw.1, h1, e]
  · have e : (1105600000000000000 : ℝ) / SR = 0.011056 := by norm_num [SR, S]
    linarith [hw.2, h2, e]

private lemma intervalH_bounds (p : Plan) :
    (-0.3991 : ℝ) ≤ p.H ∧ p.H ≤ (-0.3989 : ℝ) := by
  have hh := (goodH p).2.2
  have h1 : (-39910000000000000000 : ℤ) ≤ intervalH.lo := by decide
  have h2 : intervalH.hi ≤ (-39890000000000000000 : ℤ) := by decide
  have ha : (-39910000000000000000 : ℝ) / SR ≤ (intervalH.lo : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast h1) SR_pos.le
  have hb : (intervalH.hi : ℝ) / SR ≤ (-39890000000000000000 : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast h2) SR_pos.le
  have ea : (-39910000000000000000 : ℝ) / SR = -0.3991 := by norm_num [SR, S]
  have eb : (-39890000000000000000 : ℝ) / SR = -0.3989 := by norm_num [SR, S]
  exact ⟨by linarith [hh.1, ha, ea], by linarith [hh.2, hb, eb]⟩

private lemma intervalG_bounds (p : Plan) :
    (-0.2840 : ℝ) ≤ p.G ∧ p.G ≤ (-0.2839 : ℝ) := by
  have hh := (goodG p).2.2
  have h1 : (-28400000000000000000 : ℤ) ≤ intervalG.lo := by decide
  have h2 : intervalG.hi ≤ (-28390000000000000000 : ℤ) := by decide
  have ha : (-28400000000000000000 : ℝ) / SR ≤ (intervalG.lo : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast h1) SR_pos.le
  have hb : (intervalG.hi : ℝ) / SR ≤ (-28390000000000000000 : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast h2) SR_pos.le
  have ea : (-28400000000000000000 : ℝ) / SR = -0.2840 := by norm_num [SR, S]
  have eb : (-28390000000000000000 : ℝ) / SR = -0.2839 := by norm_num [SR, S]
  exact ⟨by linarith [hh.1, ha, ea], by linarith [hh.2, hb, eb]⟩

lemma checkSqrt_sound {I : Iv} {wlo whi : ℕ} {x : ℝ}
    (hk : checkSqrt I wlo whi = true) (hI : I.mem x) :
    (cIvOfW wlo whi).mem (sqrt x) := by
  simp only [checkSqrt, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨hlo0, hwl⟩, hwh⟩ := hk
  have hwlR : ((wlo : ℝ) / SR) ^ 2 ≤ x := by
    rw [div_pow, div_le_iff₀ (sq_pos_of_pos SR_pos)]
    have h1 : (I.lo : ℝ) ≤ x * SR := (div_le_iff₀ SR_pos).mp hI.1
    have h2 : (wlo : ℝ) ^ 2 ≤ (I.lo : ℝ) * SR := by
      have h : ((wlo : ℝ) * (wlo : ℝ)) ≤ (I.lo : ℝ) * (S : ℝ) := by exact_mod_cast hwl
      have hSR : (S : ℝ) = SR := rfl
      rw [hSR] at h; linarith [sq (wlo : ℝ)]
    have h3 : (I.lo : ℝ) * SR ≤ x * SR ^ 2 := by
      have := mul_le_mul_of_nonneg_right h1 SR_pos.le
      nlinarith
    exact h2.trans h3
  have hwhR : x ≤ ((whi : ℝ) / SR) ^ 2 := by
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos SR_pos)]
    have h1 : x * SR ≤ (I.hi : ℝ) := (le_div_iff₀ SR_pos).mp hI.2
    have h2 : (I.hi : ℝ) * SR ≤ (whi : ℝ) ^ 2 := by
      have h : (I.hi : ℝ) * (S : ℝ) ≤ (whi : ℝ) * (whi : ℝ) := by exact_mod_cast hwh
      have hSR : (S : ℝ) = SR := rfl
      rw [hSR] at h; linarith [sq (whi : ℝ)]
    have h3 : x * SR ^ 2 ≤ (I.hi : ℝ) * SR := by
      have := mul_le_mul_of_nonneg_right h1 SR_pos.le
      nlinarith
    exact h3.trans h2
  exact ⟨le_sqrt_of_sq_le hwlR, sqrt_le_iff.mpr ⟨div_nonneg (Nat.cast_nonneg _) SR_pos.le, hwhR⟩⟩

lemma segGIv_mem {a8 b8 : ℤ} {g : ℝ}
    (ha : (a8 : ℝ) / 10 ^ 8 ≤ g) (hb : g ≤ (b8 : ℝ) / 10 ^ 8) :
    (segGIv a8 b8).mem g := by
  simp only [Iv.mem, segGIv, Int.cast_mul, SR, S]
  have h : (1000000000000 : ℝ) / 100000000000000000000 = 1 / (10 ^ 8 : ℝ) := by norm_num
  constructor
  · have : ((a8 : ℝ) * 1000000000000) / 100000000000000000000 = (a8 : ℝ) / 10 ^ 8 := by rw [mul_div_assoc, h]; ring
    linarith
  · have : ((b8 : ℝ) * 1000000000000) / 100000000000000000000 = (b8 : ℝ) / 10 ^ 8 := by rw [mul_div_assoc, h]; ring
    linarith

lemma xIvOf_mem {p : Plan} {i : ℕ} {gIv : Iv} {g : ℝ}
    (hi : i < 16) (m : g ∈ times p.X) (hw : Radial21.Window i g) (hg : gIv.mem g) :
    (xIvOf i gIv).mem (p.s.x g) := by
  have hlen : segs.length = 16 := DT.Lean21A.segs_length_eq
  have hsc_some : segs[i]? = some (segs[i]'(by omega)) := List.getElem?_eq_getElem (by omega)
  have hread : readSeg i = segs[i]'(by omega) := by simp [readSeg, hsc_some]
  have hm_int : (readSeg i).m = -72484500000000000000 + (i : ℤ) * 2851000000000000000 := by
    have hall : ∀ j ∈ List.range 16, (readSeg j).m = -72484500000000000000 + (j : ℤ) * 2851000000000000000 := by decide
    exact hall i (by simp [List.mem_range]; omega)
  have hm_eq : ((readSeg i).m : ℝ) / SR = -0.724845 + (i : ℝ) * 0.02851 := by
    rw [hm_int]; push_cast; norm_num [SR, S]; ring
  have hwz_eq : (segWZ : ℝ) / SR = 0.014255 := by norm_num [segWZ, SR, S]
  have hgl : (((segs[i]'(by omega)).m - segWZ : ℤ) : ℝ) / SR ≤ g := by
    rw [Radial21.Window, w_eq, ctr_eq hi, abs_le] at hw
    rw [← hread]; push_cast [sub_div]; rw [hm_eq, hwz_eq]; linarith [hw.1]
  have hgr : g ≤ (((segs[i]'(by omega)).m + segWZ : ℤ) : ℝ) / SR := by
    rw [Radial21.Window, w_eq, ctr_eq hi, abs_le] at hw
    rw [← hread]; push_cast [add_div]; rw [hm_eq, hwz_eq]; linarith [hw.2]
  have ⟨_, hxl, hxh⟩ := DT.Lean21A.ideal_seg_x_bounds p.ideal i hi (segs[i]'(by omega)) hsc_some
    hgl hgr m.1 m.2
  have hu : (gIv.sub (Iv.ofIntScaled (readSeg i).m)).mem (g - ((readSeg i).m : ℝ) / SR) :=
    Iv.mem_sub hg (Iv.mem_ofIntScaled _)
  have hlo := mem_evalZIv (readSeg i).pLo _ hu
  have hhi := mem_evalZIv (readSeg i).pHi _ hu
  rw [hread] at hlo hhi
  change ((evalZIv (readSeg i).pLo (gIv.sub (Iv.ofIntScaled (readSeg i).m))).lo : ℝ) / SR ≤ p.s.x g ∧
    p.s.x g ≤ ((evalZIv (readSeg i).pHi (gIv.sub (Iv.ofIntScaled (readSeg i).m))).hi : ℝ) / SR
  rw [hread]
  exact ⟨hlo.1.trans hxl, hxh.trans hhi.2⟩

lemma nIvOfW_mem {p : Plan} {i : ℕ} {gIv : Iv} {wlo whi : ℕ} {g : ℝ}
    (hi : i < 16) (m : g ∈ times p.X) (hw : Radial21.Window i g) (hg : gIv.mem g)
    (hsw : checkSqrt (One.sub (xIvOf i gIv).sq) wlo whi = true) :
    (nIvOfW i gIv wlo whi).1.mem (p.s.normal (-1) g 0) ∧
    (nIvOfW i gIv wlo whi).2.mem (p.s.normal (-1) g 1) := by
  have hx := xIvOf_mem hi m hw hg
  have hc := checkSqrt_sound hsw (Iv.mem_sub mem_one (Iv.mem_sq hx))
  have hcg := Iv.mem_cosMac hg
  have hsg := Iv.mem_sinMacNeg (by linarith [m.2]) hg
  have hgm : g ∈ Icc p.s.lo p.s.hi := Ioo_subset_Icc_self (valid m)
  have hn0 : p.s.normal (-1) g 0 = cos g * p.s.c g + sin g * p.s.x g := by
    rw [StripData.normal, eVec_zero]
    unfold StripData.normalAngle
    rw [neg_one_mul, ← sub_eq_add_neg, cos_sub, p.s.cos_angle hgm, p.s.sin_angle hgm]
  have hn1 : p.s.normal (-1) g 1 = sin g * p.s.c g - cos g * p.s.x g := by
    rw [StripData.normal, eVec_one]
    unfold StripData.normalAngle
    rw [neg_one_mul, ← sub_eq_add_neg, sin_sub, p.s.cos_angle hgm, p.s.sin_angle hgm]
  rw [hn0, hn1]
  exact ⟨Iv.mem_add (Iv.mem_mul hcg hc) (Iv.mem_mul hsg hx),
    Iv.mem_sub (Iv.mem_mul hsg hc) (Iv.mem_mul hcg hx)⟩

lemma checkCurvBox_sound {p : Plan} {i : ℕ} {gIv : Iv} {wlo whi : ℕ} {kLoZ kHiZ : ℤ} {g : ℝ}
    (hk : checkCurvBox i gIv wlo whi kLoZ kHiZ = true)
    (m : g ∈ times p.X) (hg : gIv.mem g) :
    (kLoZ : ℝ) / SR ≤ -p.s.curvature (-1) g ∧ -p.s.curvature (-1) g ≤ (kHiZ : ℝ) / SR := by
  simp only [checkCurvBox, Bool.and_eq_true, decide_eq_true_eq] at hk
  obtain ⟨⟨⟨⟨⟨⟨⟨hin, hpan⟩, hsw⟩, hxpos⟩, hden⟩, hrcpos⟩, hklo⟩, hkhi⟩ := hk
  have ⟨hi_lt, hw⟩ := panel_ok hin hg
  rw [hpan] at hi_lt hw
  have hgm : g ∈ Icc p.s.lo p.s.hi := Ioo_subset_Icc_self (valid m)
  have hx := xIvOf_mem hi_lt m hw hg
  have hc := checkSqrt_sound hsw (Iv.mem_sub mem_one (Iv.mem_sq hx))
  have hf := frame_ok hi_lt m hw hg
  have hr_eq : p.s.r g = rho p g / p.s.x g := by
    unfold rho; field_simp [(p.s.x_pos hgm).ne']
  have hr : (rIvOf i gIv).mem (p.s.r g) := by
    rw [hr_eq]; exact Iv.mem_div_of_pos hxpos hf.1 hx
  have hcg := Iv.mem_cosMac hg
  have hsg := Iv.mem_sinMacNeg (by linarith [m.2]) hg
  have hU : UIv.mem p.U := p.pars.hU_iv
  have hx2 := Iv.mem_sq hx
  have homx2 := Iv.mem_sub mem_one hx2
  have hnum := Iv.mem_mul homx2 (Iv.mem_sub mem_one (Iv.mem_mul hU (Iv.mem_add (Iv.mem_mul hx hcg) hsg)))
  have h2 : (Iv.ofIntScaled (2 * S)).mem (2 : ℝ) := by norm_num [Iv.mem, Iv.ofIntScaled, SR, S]
  have h3 : (Iv.ofIntScaled (3 * S)).mem (3 : ℝ) := by norm_num [Iv.mem, Iv.ofIntScaled, SR, S]
  have hden_m := Iv.mem_sub (Iv.mem_add mem_one (Iv.mem_mul h2 hx2))
    (Iv.mem_mul hU (Iv.mem_add (Iv.mem_mul (Iv.mem_mul h3 hx) hcg) (Iv.mem_mul homx2 hsg)))
  have hxp_eq : p.s.x' g = (-((1 - p.s.x g ^ 2) * (1 - p.U * (p.s.x g * cos g + sin g)))) /
      (-(1 + 2 * p.s.x g ^ 2 - p.U * (3 * p.s.x g * cos g + (1 - p.s.x g ^ 2) * sin g))) := by
    rw [p.ideal.ode g hgm]; unfold odeR odeNum odeDen; rw [neg_div_neg_eq]
  have hxp := Iv.mem_div_of_pos hden (Iv.mem_neg hnum) (Iv.mem_neg hden_m)
  rw [← hxp_eq] at hxp
  have hkap_eq : -p.s.curvature (-1) g = (p.s.c g - p.s.x' g) / (p.s.r g * (1 + p.s.c g)) := by
    unfold StripData.curvature; ring
  have hkap := Iv.mem_div_of_pos hrcpos (Iv.mem_sub hc hxp) (Iv.mem_mul hr (Iv.mem_add mem_one hc))
  have hc_eq : √(1 - p.s.x g ^ 2) = p.s.c g := rfl
  rw [hc_eq, ← hkap_eq] at hkap
  exact ⟨(div_le_div_of_nonneg_right (by exact_mod_cast hklo) SR_pos.le).trans hkap.1,
    hkap.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hkhi) SR_pos.le)⟩

/-! ## 第 3 部分：初等三角不等式 -/

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x := by
  have hmono : MonotoneOn (fun t : ℝ => t - sin t) (Ici 0) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun u => u - sin u) (1 - cos t) t :=
      fun t => (hasDerivAt_id' t).sub (hasDerivAt_sin t)
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t _; rw [(hd t).deriv]; linarith [Real.cos_le_one t]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp at h; linarith

private lemma sin_ge_self_sub_cube {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  have hmono : MonotoneOn (fun t : ℝ => sin t - (t - t ^ 3 / 6)) (Ici 0) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun u => sin u - (u - u ^ 3 / 6)) (cos t - (1 - t ^ 2 / 2)) t :=
      fun t => HasDerivAt.congr_deriv ((hasDerivAt_sin t).sub ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6))) (by ring)
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t _; rw [(hd t).deriv]; linarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp at h; linarith

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have hmono : MonotoneOn (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t) (Ici 0) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun u => 1 - u ^ 2 / 2 + u ^ 4 / 24 - cos u) (sin t - (t - t ^ 3 / 6)) t :=
      fun t => HasDerivAt.congr_deriv ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (hasDerivAt_cos t)) (by ring)
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht; rw [(hd t).deriv]; linarith [sin_ge_self_sub_cube (interior_subset ht)]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp at h; linarith

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hmono : MonotoneOn (fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 120 - sin t) (Ici 0) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun u => u - u ^ 3 / 6 + u ^ 5 / 120 - sin u)
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t) t :=
      fun t => HasDerivAt.congr_deriv ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub (hasDerivAt_sin t)) (by ring)
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht; rw [(hd t).deriv]; linarith [cos_le_taylor4 (interior_subset ht)]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp at h; linarith

private lemma cos_ge_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  have hmono : MonotoneOn (fun t : ℝ => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) (Ici 0) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun u => cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720))
        (t - t ^ 3 / 6 + t ^ 5 / 120 - sin t) t :=
      fun t => HasDerivAt.congr_deriv ((hasDerivAt_cos t).sub ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720))) (by ring)
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht; rw [(hd t).deriv]; linarith [sin_le_taylor5 (interior_subset ht)]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp at h; linarith

private lemma sin_ge_taylor7 {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  have hmono : MonotoneOn (fun t : ℝ => sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) (Ici 0) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun u => sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040))
        (cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t :=
      fun t => HasDerivAt.congr_deriv ((hasDerivAt_sin t).sub ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040))) (by ring)
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht; rw [(hd t).deriv]; linarith [cos_ge_taylor6 (interior_subset ht)]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp at h; linarith

private lemma cos_le_taylor8 {x : ℝ} (hx : 0 ≤ x) :
    cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 := by
  have hmono : MonotoneOn (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - cos t) (Ici 0) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun u => 1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - cos u)
        (sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)) t :=
      fun t => HasDerivAt.congr_deriv ((((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)).add
        ((hasDerivAt_pow 8 t).div_const 40320)).sub (hasDerivAt_cos t)) (by ring)
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht; rw [(hd t).deriv]; linarith [sin_ge_taylor7 (interior_subset ht)]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp at h; linarith

private lemma sin_le_taylor9 {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have hmono : MonotoneOn (fun t : ℝ => t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - sin t) (Ici 0) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun u => u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 - sin u)
        (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - cos t) t :=
      fun t => HasDerivAt.congr_deriv ((((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)).add
        ((hasDerivAt_pow 9 t).div_const 362880)).sub (hasDerivAt_sin t)) (by ring)
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht; rw [(hd t).deriv]; linarith [cos_le_taylor8 (interior_subset ht)]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp at h; linarith

private lemma cos_ge_taylor10 {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 + x ^ 8 / 40320 - x ^ 10 / 3628800 ≤ cos x := by
  have hmono : MonotoneOn (fun t : ℝ => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 - t ^ 10 / 3628800)) (Ici 0) := by
    have hd : ∀ t : ℝ, HasDerivAt (fun u => cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 - u ^ 10 / 3628800))
        (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040 + t ^ 9 / 362880 - sin t) t :=
      fun t => HasDerivAt.congr_deriv ((hasDerivAt_cos t).sub ((((((hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_pow 2 t).div_const 2)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
        ((hasDerivAt_pow 6 t).div_const 720)).add ((hasDerivAt_pow 8 t).div_const 40320)).sub
        ((hasDerivAt_pow 10 t).div_const 3628800))) (by ring)
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · fun_prop
    · exact fun t _ => (hd t).differentiableAt.differentiableWithinAt
    · intro t ht; rw [(hd t).deriv]; linarith [sin_le_taylor9 (interior_subset ht)]
  have h := hmono (show (0 : ℝ) ∈ Ici 0 by simp) hx hx
  simp at h; linarith

private lemma trig_0938_tight :
    (0.59139 : ℝ) < cos (-0.938) ∧ cos (-0.938) < (0.59142 : ℝ) ∧
    (-0.80639 : ℝ) < sin (-0.938) ∧ sin (-0.938) < (-0.80636 : ℝ) := by
  have hnn : (0 : ℝ) ≤ 0.938 := by norm_num
  have hcl : (0.59139 : ℝ) < cos (0.938 : ℝ) := by linarith [cos_ge_taylor10 hnn]
  have hch : cos (0.938 : ℝ) < (0.59142 : ℝ) := by linarith [cos_le_taylor8 hnn]
  have hsl : (0.80636 : ℝ) < sin (0.938 : ℝ) := by linarith [sin_ge_taylor7 hnn]
  have hsh : sin (0.938 : ℝ) < (0.80639 : ℝ) := by
    have hsc := Real.sin_sq_add_cos_sq (0.938 : ℝ)
    nlinarith [sq_nonneg (sin (0.938 : ℝ) - 0.80639), hcl]
  rw [cos_neg, sin_neg]
  exact ⟨hcl, hch, by linarith, by linarith⟩

/-! ## 第 4 部分：下轨弧长、法向角与弦长/投影/法向-弦内积的纯 `HasDerivAt` 几何界 -/

lemma lower_normalAngle_hasDerivAt (S : StripData) {g : ℝ} (hg : g ∈ Icc S.lo S.hi) :
    HasDerivAt (S.normalAngle (-1)) ((-S.curvature (-1) g) * S.speed (-1) g) g := by
  have hd := S.hasDerivAt_normalAngle (σ := -1) hg
  have hc0 : S.c g ≠ 0 := (S.c_pos hg).ne'
  have hr0 : S.r g ≠ 0 := (S.hr_pos g hg).ne'
  have hc1 : 1 + S.c g ≠ 0 := by linarith [S.c_pos hg]
  refine hd.congr_deriv ?_
  unfold StripData.curvature StripData.speed
  field_simp [hc0, hr0, hc1]

lemma hasDerivAt_arcLen_sub (p : Plan) (b : ℝ) {g : ℝ} (hg : g ∈ Ioo p.s.lo p.s.hi) :
    HasDerivAt (fun u => p.v b - p.v u) (-p.s.speed (-1) g) g :=
  HasDerivAt.congr_deriv ((hasDerivAt_const g (p.v b)).sub (lower_unit_speed_and_label p hg).2) (by ring)

lemma hasDerivAt_inner_const {f : ℝ → P} {f' w : P} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t => ⟪f t, w⟫) ⟪f', w⟫ x := by
  have h0 : HasDerivAt (fun t => (f t) 0 * w 0) (f' 0 * w 0) x :=
    (((EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x hf)).mul_const (w 0)
  have h1 : HasDerivAt (fun t => (f t) 1 * w 1) (f' 1 * w 1) x :=
    (((EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x hf)).mul_const (w 1)
  convert h0.add h1 using 1
  · ext t; exact dot2_eq (f t) w
  · exact dot2_eq f' w

lemma lower_angle_diff_bounds (p : Plan) {a b κ_lo κ_hi : ℝ}
    (ha : a ∈ Ioo p.s.lo p.s.hi) (hb : b ∈ Ioo p.s.lo p.s.hi)
    (hκ : ∀ u ∈ Icc a b, κ_lo ≤ -p.s.curvature (-1) u ∧ -p.s.curvature (-1) u ≤ κ_hi)
    {g : ℝ} (hg : g ∈ Icc a b) :
    κ_lo * (p.v b - p.v g) ≤ p.s.normalAngle (-1) b - p.s.normalAngle (-1) g ∧
    p.s.normalAngle (-1) b - p.s.normalAngle (-1) g ≤ κ_hi * (p.v b - p.v g) := by
  have hsub_oo : ∀ u ∈ Icc a b, u ∈ Ioo p.s.lo p.s.hi :=
    fun u hu => ⟨ha.1.trans_le hu.1, hu.2.trans_lt hb.2⟩
  have hsub_cc : ∀ u ∈ Icc a b, u ∈ Icc p.s.lo p.s.hi :=
    fun u hu => Ioo_subset_Icc_self (hsub_oo u hu)
  have hsp : ∀ u ∈ Icc a b, 0 < p.s.speed (-1) u :=
    fun u hu => p.s.speed_pos (by norm_num) (hsub_cc u hu)
  have hlo : AntitoneOn (fun u => (p.s.normalAngle (-1) b - p.s.normalAngle (-1) u) - κ_lo * (p.v b - p.v u)) (Icc a b) := by
    have hd_all : ∀ u ∈ Icc a b,
        HasDerivAt (fun w => (p.s.normalAngle (-1) b - p.s.normalAngle (-1) w) - κ_lo * (p.v b - p.v w))
          ((κ_lo - (-p.s.curvature (-1) u)) * p.s.speed (-1) u) u := fun u hu =>
      HasDerivAt.congr_deriv
        (((hasDerivAt_const u (p.s.normalAngle (-1) b)).sub (lower_normalAngle_hasDerivAt p.s (hsub_cc u hu))).sub
          ((hasDerivAt_arcLen_sub p b (hsub_oo u hu)).const_mul κ_lo))
        (by ring)
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun u hu => (hd_all u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hd_all u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hm := interior_subset hu
      rw [(hd_all u hm).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hκ u hm).1]) (hsp u hm).le
  have hhi : AntitoneOn (fun u => κ_hi * (p.v b - p.v u) - (p.s.normalAngle (-1) b - p.s.normalAngle (-1) u)) (Icc a b) := by
    have hd_all : ∀ u ∈ Icc a b,
        HasDerivAt (fun w => κ_hi * (p.v b - p.v w) - (p.s.normalAngle (-1) b - p.s.normalAngle (-1) w))
          (((-p.s.curvature (-1) u) - κ_hi) * p.s.speed (-1) u) u := fun u hu =>
      HasDerivAt.congr_deriv
        (((hasDerivAt_arcLen_sub p b (hsub_oo u hu)).const_mul κ_hi).sub
          ((hasDerivAt_const u (p.s.normalAngle (-1) b)).sub (lower_normalAngle_hasDerivAt p.s (hsub_cc u hu))))
        (by ring)
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun u hu => (hd_all u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hd_all u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hm := interior_subset hu
      rw [(hd_all u hm).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [(hκ u hm).2]) (hsp u hm).le
  have hab : a ≤ b := hg.1.trans hg.2
  have h1 := hlo hg ⟨hab, le_rfl⟩ hg.2
  have h2 := hhi hg ⟨hab, le_rfl⟩ hg.2
  simp only [sub_self, mul_zero] at h1 h2
  exact ⟨by linarith, by linarith⟩

lemma lower_v_monoOn (p : Plan) {a b : ℝ} (ha : a ∈ Ioo p.s.lo p.s.hi) (hb : b ∈ Ioo p.s.lo p.s.hi) :
    MonotoneOn p.v (Icc a b) := by
  have hsub_oo : ∀ u ∈ Icc a b, u ∈ Ioo p.s.lo p.s.hi :=
    fun u hu => ⟨ha.1.trans_le hu.1, hu.2.trans_lt hb.2⟩
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · exact fun u hu => (lower_unit_speed_and_label p (hsub_oo u hu)).2.continuousAt.continuousWithinAt
  · exact fun u hu => (lower_unit_speed_and_label p (hsub_oo u (interior_subset hu))).2.differentiableAt.differentiableWithinAt
  · intro u hu
    have hm := interior_subset hu
    rw [(lower_unit_speed_and_label p (hsub_oo u hm)).2.deriv]
    exact (p.s.speed_pos (by norm_num) (Ioo_subset_Icc_self (hsub_oo u hm))).le

lemma lower_chord_proj_le_quad' (p : Plan) {a b ang_d κ_lo κ_hi : ℝ}
    (ha : a ∈ Ioo p.s.lo p.s.hi) (hb : b ∈ Ioo p.s.lo p.s.hi)
    (hκ : ∀ u ∈ Icc a b, κ_lo ≤ -p.s.curvature (-1) u ∧ -p.s.curvature (-1) u ≤ κ_hi)
    {g : ℝ} (hg : g ∈ Icc a b)
    (hpos : ∀ u ∈ Icc g b, 0 ≤ p.s.normalAngle (-1) u - ang_d) :
    let δ₀ := p.s.normalAngle (-1) b - ang_d
    let s := p.v b - p.v g
    ⟪p.s.rail (-1) g - p.s.rail (-1) b, unitVec ang_d⟫ ≤ δ₀ * s - (κ_lo / 2) * s ^ 2 := by
  intro δ₀ s
  have hsub_oo : ∀ u ∈ Icc a b, u ∈ Ioo p.s.lo p.s.hi :=
    fun u hu => ⟨ha.1.trans_le hu.1, hu.2.trans_lt hb.2⟩
  have hmono : MonotoneOn (fun u =>
      ⟪p.s.rail (-1) u - p.s.rail (-1) b, unitVec ang_d⟫
      - (δ₀ * (p.v b - p.v u) - (κ_lo / 2) * (p.v b - p.v u) ^ 2)) (Icc g b) := by
    have hd_all : ∀ u ∈ Icc g b,
        HasDerivAt (fun w =>
          ⟪p.s.rail (-1) w - p.s.rail (-1) b, unitVec ang_d⟫
          - (δ₀ * (p.v b - p.v w) - (κ_lo / 2) * (p.v b - p.v w) ^ 2))
          (p.s.speed (-1) u *
            (δ₀ - κ_lo * (p.v b - p.v u) - sin (p.s.normalAngle (-1) u - ang_d))) u := by
      intro u hu
      have hu_ab : u ∈ Icc a b := ⟨hg.1.trans hu.1, hu.2⟩
      have hu_oo := hsub_oo u hu_ab
      have ⟨hrail, _⟩ := lower_unit_speed_and_label p hu_oo
      have hdot : HasDerivAt (fun w => ⟪p.s.rail (-1) w - p.s.rail (-1) b, unitVec ang_d⟫)
          (-p.s.speed (-1) u * sin (p.s.normalAngle (-1) u - ang_d)) u := by
        refine HasDerivAt.congr_deriv (hasDerivAt_inner_const (hrail.sub_const (p.s.rail (-1) b))) ?_
        rw [real_inner_smul_left, ← neg_neg (p.s.tangent (-1) u), inner_neg_left,
          inner_neg_lower_tangent_unitVec]
        ring
      have hsu := hasDerivAt_arcLen_sub p b hu_oo
      have hq := (hsu.const_mul δ₀).sub ((hsu.pow 2).const_mul (κ_lo / 2))
      exact HasDerivAt.congr_deriv (hdot.sub hq) (by ring)
    apply monotoneOn_of_deriv_nonneg (convex_Icc g b)
    · exact fun u hu => (hd_all u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hd_all u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hm := interior_subset hu
      have hu_ab : u ∈ Icc a b := ⟨hg.1.trans hm.1, hm.2⟩
      rw [(hd_all u hm).deriv]
      have hsp := (p.s.speed_pos (σ := -1) (by norm_num) (Ioo_subset_Icc_self (hsub_oo u hu_ab))).le
      have hκ_step := (lower_angle_diff_bounds p ha hb hκ hu_ab).1
      have hs_le := sin_le_self_of_nonneg (hpos u hm)
      exact mul_nonneg hsp (by unfold δ₀; linarith)
  have h := hmono ⟨le_rfl, hg.2⟩ ⟨hg.2, le_rfl⟩ hg.2
  simp only [sub_self, inner_zero_left, mul_zero, zero_pow (by norm_num : 2 ≠ 0)] at h
  linarith

lemma lower_chord_dist_ge_cubic (p : Plan) {a b κ_hi : ℝ}
    (ha : a ∈ Ioo p.s.lo p.s.hi) (hb : b ∈ Ioo p.s.lo p.s.hi)
    (hκ : ∀ u ∈ Icc a b, 0 ≤ -p.s.curvature (-1) u ∧ -p.s.curvature (-1) u ≤ κ_hi)
    {g : ℝ} (hg : g ∈ Icc a b) :
    let s := p.v b - p.v g
    s - (κ_hi ^ 2 / 24) * s ^ 3 ≤ dist (p.s.rail (-1) g) (p.s.rail (-1) b) := by
  intro s
  have hsub_oo : ∀ u ∈ Icc a b, u ∈ Ioo p.s.lo p.s.hi :=
    fun u hu => ⟨ha.1.trans_le hu.1, hu.2.trans_lt hb.2⟩
  have hsub_cc : ∀ u ∈ Icc a b, u ∈ Icc p.s.lo p.s.hi :=
    fun u hu => Ioo_subset_Icc_self (hsub_oo u hu)
  have hsp : ∀ u ∈ Icc a b, 0 < p.s.speed (-1) u :=
    fun u hu => p.s.speed_pos (by norm_num) (hsub_cc u hu)
  have hv_mono := lower_v_monoOn p ha hb
  have hs_nn : 0 ≤ s := sub_nonneg.mpr (hv_mono hg ⟨hg.1.trans hg.2, le_rfl⟩ hg.2)
  have hcont_s : ContinuousOn (fun u => p.v b - p.v u) (Icc g b) :=
    fun u hu => (hasDerivAt_arcLen_sub p b (hsub_oo u ⟨hg.1.trans hu.1, hu.2⟩)).continuousAt.continuousWithinAt
  have hmid_mem : s / 2 ∈ Icc (p.v b - p.v b) (p.v b - p.v g) := by
    simp only [sub_self]; exact ⟨by linarith, by linarith⟩
  obtain ⟨m, hm, hsm⟩ := intermediate_value_Icc' hg.2 hcont_s hmid_mem
  have hm_ab : m ∈ Icc a b := ⟨hg.1.trans hm.1, hm.2⟩
  have hsm' : p.v b - p.v m = s / 2 := hsm
  let w : P := -p.s.tangent (-1) m
  have hw_norm : ‖w‖ = 1 := by
    change ‖-p.s.tangent (-1) m‖ = 1; rw [norm_neg]; exact norm_lower_tangent p.s m
  have hdot_tan : ∀ u : ℝ, ⟪-p.s.tangent (-1) u, w⟫ = cos (p.s.normalAngle (-1) u - p.s.normalAngle (-1) m) := by
    intro u
    have ht1 : p.s.tangent (-1) u = rot90 (p.s.normal (-1) u) := by
      unfold StripData.tangent railTangent StripData.normal StripData.normalAngle StripData.angle
      apply PiLp.ext; intro i; fin_cases i <;> simp [rot90, eVec]
    have ht2 : p.s.tangent (-1) m = rot90 (p.s.normal (-1) m) := by
      unfold StripData.tangent railTangent StripData.normal StripData.normalAngle StripData.angle
      apply PiLp.ext; intro i; fin_cases i <;> simp [rot90, eVec]
    change ⟪-p.s.tangent (-1) u, -p.s.tangent (-1) m⟫ = _
    rw [ht1, ht2, inner_neg_left, inner_neg_right, neg_neg, dot2_eq,
      rot90_zero, rot90_one, rot90_zero, rot90_one, StripData.normal, StripData.normal,
      eVec_zero, eVec_one, eVec_zero, eVec_one, cos_sub]; ring
  let Φ : ℝ → ℝ := fun u =>
    ⟪p.s.rail (-1) u - p.s.rail (-1) b, w⟫
    - ((p.v b - p.v u) - (κ_hi ^ 2 / 6) * (((p.v b - p.v u) - s / 2) ^ 3 + (s / 2) ^ 3))
  have hΦ_deriv : ∀ u ∈ Icc g b,
      HasDerivAt Φ (p.s.speed (-1) u *
        ((1 - (κ_hi ^ 2 / 2) * ((p.v b - p.v u) - s / 2) ^ 2) -
          cos (p.s.normalAngle (-1) u - p.s.normalAngle (-1) m))) u := by
    intro u hu
    have hu_ab : u ∈ Icc a b := ⟨hg.1.trans hu.1, hu.2⟩
    have hu_oo := hsub_oo u hu_ab
    have ⟨hrail, _⟩ := lower_unit_speed_and_label p hu_oo
    have hdot : HasDerivAt (fun t => ⟪p.s.rail (-1) t - p.s.rail (-1) b, w⟫)
        (-p.s.speed (-1) u * cos (p.s.normalAngle (-1) u - p.s.normalAngle (-1) m)) u := by
      refine HasDerivAt.congr_deriv (hasDerivAt_inner_const (hrail.sub_const (p.s.rail (-1) b))) ?_
      rw [real_inner_smul_left, ← neg_neg (p.s.tangent (-1) u), inner_neg_left, hdot_tan]; ring
    have hsu := hasDerivAt_arcLen_sub p b hu_oo
    have hpoly := hsu.sub ((((hsu.sub_const (s / 2)).pow 3).add_const ((s / 2) ^ 3)).const_mul (κ_hi ^ 2 / 6))
    exact HasDerivAt.congr_deriv (hdot.sub hpoly) (by ring)
  have hΦ_anti : AntitoneOn Φ (Icc g b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc g b)
    · exact fun u hu => (hΦ_deriv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hΦ_deriv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hm' := interior_subset hu
      have hu_ab : u ∈ Icc a b := ⟨hg.1.trans hm'.1, hm'.2⟩
      rw [(hΦ_deriv u hm').deriv]
      have hdiff_le : |p.s.normalAngle (-1) u - p.s.normalAngle (-1) m| ≤ κ_hi * |(p.v b - p.v u) - s / 2| := by
        rcases le_total u m with hum | hmu
        · have hbnd := lower_angle_diff_bounds p (hsub_oo a ⟨le_rfl, hg.1.trans hg.2⟩) (hsub_oo m hm_ab)
            (fun t ht => hκ t ⟨ht.1, ht.2.trans hm.2⟩) ⟨hu_ab.1, hum⟩
          have hsn : 0 ≤ p.v m - p.v u := sub_nonneg.mpr (hv_mono hu_ab hm_ab hum)
          have h1 : 0 ≤ p.s.normalAngle (-1) m - p.s.normalAngle (-1) u := by linarith [hbnd.1]
          have heq_s : p.v b - p.v u - s / 2 = p.v m - p.v u := by linarith [hsm']
          rw [heq_s, abs_of_nonpos (by linarith), abs_of_nonneg hsn]; linarith [hbnd.2]
        · have hbnd := lower_angle_diff_bounds p (hsub_oo m hm_ab) (hsub_oo u hu_ab)
            (fun t ht => hκ t ⟨hm_ab.1.trans ht.1, ht.2.trans hu_ab.2⟩) ⟨le_rfl, hmu⟩
          have hsn : 0 ≤ p.v u - p.v m := sub_nonneg.mpr (hv_mono hm_ab hu_ab hmu)
          have h1 : 0 ≤ p.s.normalAngle (-1) u - p.s.normalAngle (-1) m := by linarith [hbnd.1]
          have heq_s : p.v b - p.v u - s / 2 = -(p.v u - p.v m) := by linarith [hsm']
          rw [heq_s, abs_of_nonneg h1, abs_neg, abs_of_nonneg hsn]; linarith [hbnd.2]
      have hsq_le : (p.s.normalAngle (-1) u - p.s.normalAngle (-1) m) ^ 2 ≤
          κ_hi ^ 2 * ((p.v b - p.v u) - s / 2) ^ 2 := by
        have h := sq_le_sq' (by linarith [abs_nonneg (p.s.normalAngle (-1) u - p.s.normalAngle (-1) m), hdiff_le]) hdiff_le
        simpa [mul_pow, sq_abs] using h
      have hcos := Real.one_sub_sq_div_two_le_cos (x := p.s.normalAngle (-1) u - p.s.normalAngle (-1) m)
      exact mul_nonpos_of_nonneg_of_nonpos (hsp u hu_ab).le (by linarith)
  have hval := hΦ_anti ⟨le_rfl, hg.2⟩ ⟨hg.2, le_rfl⟩ hg.2
  have hΦb : Φ b = 0 := by dsimp only [Φ]; rw [sub_self, inner_zero_left, sub_self]; ring
  rw [hΦb] at hval
  have hproj : s - (κ_hi ^ 2 / 24) * s ^ 3 ≤ ⟪p.s.rail (-1) g - p.s.rail (-1) b, w⟫ := by
    have : (s - s / 2) ^ 3 + (s / 2) ^ 3 = s ^ 3 / 4 := by ring
    change 0 ≤ ⟪p.s.rail (-1) g - p.s.rail (-1) b, w⟫ -
      (s - (κ_hi ^ 2 / 6) * ((s - s / 2) ^ 3 + (s / 2) ^ 3)) at hval
    rw [this] at hval; linarith
  calc s - (κ_hi ^ 2 / 24) * s ^ 3
      ≤ ⟪p.s.rail (-1) g - p.s.rail (-1) b, w⟫ := hproj
    _ ≤ ‖p.s.rail (-1) g - p.s.rail (-1) b‖ * ‖w‖ := real_inner_le_norm _ _
    _ = dist (p.s.rail (-1) g) (p.s.rail (-1) b) := by rw [hw_norm, mul_one, dist_eq_norm]

lemma lower_normal_chord_bounds (p : Plan) {a b κ_lo κ_hi : ℝ}
    (ha : a ∈ Ioo p.s.lo p.s.hi) (hb : b ∈ Ioo p.s.lo p.s.hi)
    (hκ : ∀ u ∈ Icc a b, κ_lo ≤ -p.s.curvature (-1) u ∧ -p.s.curvature (-1) u ≤ κ_hi)
    (hκ_lo : 0 ≤ κ_lo)
    {g : ℝ} (hg : g ∈ Icc a b)
    (hΔ : p.s.normalAngle (-1) b - p.s.normalAngle (-1) g ≤ 0.25) :
    let s := p.v b - p.v g;
    -(κ_hi / 2) * s ^ 2 ≤ ⟪p.s.normal (-1) g, p.s.rail (-1) b - p.s.rail (-1) g⟫ ∧
    ⟪p.s.normal (-1) g, p.s.rail (-1) b - p.s.rail (-1) g⟫ ≤ -(0.985 * (κ_lo / 2)) * s ^ 2 := by
  intro s
  have hsub_oo : ∀ u ∈ Icc a b, u ∈ Ioo p.s.lo p.s.hi :=
    fun u hu => ⟨ha.1.trans_le hu.1, hu.2.trans_lt hb.2⟩
  have hsub_cc : ∀ u ∈ Icc a b, u ∈ Icc p.s.lo p.s.hi :=
    fun u hu => Ioo_subset_Icc_self (hsub_oo u hu)
  have hsp : ∀ u ∈ Icc a b, 0 < p.s.speed (-1) u :=
    fun u hu => p.s.speed_pos (by norm_num) (hsub_cc u hu)
  have hv_mono := lower_v_monoOn p ha hb
  have hdot_deriv : ∀ u ∈ Icc g b,
      HasDerivAt (fun w => ⟪p.s.rail (-1) w - p.s.rail (-1) g, p.s.normal (-1) g⟫)
        (-p.s.speed (-1) u * sin (p.s.normalAngle (-1) u - p.s.normalAngle (-1) g)) u := by
    intro u hu
    have hu_oo := hsub_oo u ⟨hg.1.trans hu.1, hu.2⟩
    have ⟨hrail, _⟩ := lower_unit_speed_and_label p hu_oo
    refine HasDerivAt.congr_deriv (hasDerivAt_inner_const (hrail.sub_const (p.s.rail (-1) g))) ?_
    rw [real_inner_smul_left]
    change p.s.speed (-1) u * ⟪p.s.tangent (-1) u, eVec (p.s.normalAngle (-1) g)⟫ = _
    rw [inner_lower_tangent_eVec]; ring
  have hsu_g : ∀ u ∈ Icc g b, HasDerivAt (fun w => p.v w - p.v g) (p.s.speed (-1) u) u := fun u hu =>
    (lower_unit_speed_and_label p (hsub_oo u ⟨hg.1.trans hu.1, hu.2⟩)).2.sub_const (p.v g)
  have hang_step : ∀ u ∈ Icc g b,
      κ_lo * (p.v u - p.v g) ≤ p.s.normalAngle (-1) u - p.s.normalAngle (-1) g ∧
      p.s.normalAngle (-1) u - p.s.normalAngle (-1) g ≤ κ_hi * (p.v u - p.v g) ∧
      0 ≤ p.s.normalAngle (-1) u - p.s.normalAngle (-1) g ∧
      p.s.normalAngle (-1) u - p.s.normalAngle (-1) g ≤ 0.25 := by
    intro u hu
    have hu_ab : u ∈ Icc a b := ⟨hg.1.trans hu.1, hu.2⟩
    have hb1 := lower_angle_diff_bounds p (hsub_oo g hg) (hsub_oo u hu_ab)
      (fun t ht => hκ t ⟨hg.1.trans ht.1, ht.2.trans hu.2⟩) ⟨le_rfl, hu.1⟩
    have hvu_nn : 0 ≤ p.v u - p.v g := sub_nonneg.mpr (hv_mono hg hu_ab hu.1)
    have hθ_ub : p.s.normalAngle (-1) u ≤ p.s.normalAngle (-1) b := by
      have hm : MonotoneOn (p.s.normalAngle (-1)) (Icc a b) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
        · exact fun t ht => (lower_normalAngle_hasDerivAt p.s (hsub_cc t ht)).continuousAt.continuousWithinAt
        · exact fun t ht => (lower_normalAngle_hasDerivAt p.s (hsub_cc t (interior_subset ht))).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' := interior_subset ht
          rw [(lower_normalAngle_hasDerivAt p.s (hsub_cc t ht')).deriv]
          exact mul_nonneg (hκ_lo.trans (hκ t ht').1) (hsp t ht').le
      exact hm hu_ab ⟨hg.1.trans hg.2, le_rfl⟩ hu.2
    exact ⟨hb1.1, hb1.2, by linarith [mul_nonneg hκ_lo hvu_nn, hb1.1], by linarith⟩
  have hlo : MonotoneOn (fun w =>
      ⟪p.s.rail (-1) w - p.s.rail (-1) g, p.s.normal (-1) g⟫ + (κ_hi / 2) * (p.v w - p.v g) ^ 2) (Icc g b) := by
    have hd_all : ∀ u ∈ Icc g b,
        HasDerivAt (fun w => ⟪p.s.rail (-1) w - p.s.rail (-1) g, p.s.normal (-1) g⟫ + (κ_hi / 2) * (p.v w - p.v g) ^ 2)
          (p.s.speed (-1) u * (κ_hi * (p.v u - p.v g) - sin (p.s.normalAngle (-1) u - p.s.normalAngle (-1) g))) u :=
      fun u hu => HasDerivAt.congr_deriv ((hdot_deriv u hu).add (((hsu_g u hu).pow 2).const_mul (κ_hi / 2))) (by ring)
    apply monotoneOn_of_deriv_nonneg (convex_Icc g b)
    · exact fun u hu => (hd_all u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hd_all u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hm := interior_subset hu
      rw [(hd_all u hm).deriv]
      have ha' := hang_step u hm
      exact mul_nonneg (hsp u ⟨hg.1.trans hm.1, hm.2⟩).le (by linarith [sin_le_self_of_nonneg ha'.2.2.1, ha'.2.1])
  have hhi : AntitoneOn (fun w =>
      ⟪p.s.rail (-1) w - p.s.rail (-1) g, p.s.normal (-1) g⟫ + (0.985 * (κ_lo / 2)) * (p.v w - p.v g) ^ 2) (Icc g b) := by
    have hd_all : ∀ u ∈ Icc g b,
        HasDerivAt (fun w => ⟪p.s.rail (-1) w - p.s.rail (-1) g, p.s.normal (-1) g⟫ + (0.985 * (κ_lo / 2)) * (p.v w - p.v g) ^ 2)
          (p.s.speed (-1) u * (0.985 * (κ_lo * (p.v u - p.v g)) - sin (p.s.normalAngle (-1) u - p.s.normalAngle (-1) g))) u :=
      fun u hu => HasDerivAt.congr_deriv ((hdot_deriv u hu).add (((hsu_g u hu).pow 2).const_mul (0.985 * (κ_lo / 2)))) (by ring)
    apply antitoneOn_of_deriv_nonpos (convex_Icc g b)
    · exact fun u hu => (hd_all u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hd_all u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      have hm := interior_subset hu
      rw [(hd_all u hm).deriv]
      have ha' := hang_step u hm
      have hsg := sin_ge_self_sub_cube ha'.2.2.1
      have hsq : (p.s.normalAngle (-1) u - p.s.normalAngle (-1) g) ^ 2 ≤ (0.25 : ℝ) ^ 2 := by nlinarith [ha'.2.2.1, ha'.2.2.2]
      have hsin_lb : 0.985 * (p.s.normalAngle (-1) u - p.s.normalAngle (-1) g) ≤ sin (p.s.normalAngle (-1) u - p.s.normalAngle (-1) g) := by
        nlinarith [ha'.2.2.1]
      exact mul_nonpos_of_nonneg_of_nonpos (hsp u ⟨hg.1.trans hm.1, hm.2⟩).le (by linarith [ha'.1])
  have h1 := hlo ⟨le_rfl, hg.2⟩ ⟨hg.2, le_rfl⟩ hg.2
  have h2 := hhi ⟨le_rfl, hg.2⟩ ⟨hg.2, le_rfl⟩ hg.2
  simp only [sub_self, inner_zero_left, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero] at h1 h2
  rw [real_inner_comm] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-! ## 第 5 部分：实际 `p : Plan` 在 `[p.H, p.G]` 上的曲率、法向角与弧长界 -/

lemma times_of_short {p : Plan} {g : ℝ} (hg : g ∈ Icc p.H p.G) : g ∈ times p.X :=
  ⟨p.pars.hXH.trans hg.1, hg.2.trans p.pars.hG_icc.2⟩

lemma short_ioo_strip {p : Plan} {g : ℝ} (hg : g ∈ Icc p.H p.G) : g ∈ Ioo p.s.lo p.s.hi :=
  valid (times_of_short hg)

lemma lower_dist_le_arcLen (p : Plan) {a b : ℝ}
    (ha : a ∈ Icc p.H p.G) (hb : b ∈ Icc p.H p.G) (hab : a ≤ b) :
    dist (p.s.rail (-1) a) (p.s.rail (-1) b) ≤ p.v b - p.v a :=
  bot_walk p a (times_of_short ha) b (times_of_short hb) hab

lemma checkCurv_from_list {p : Plan} {i : ℕ} {a b : ℤ} {wl wh : ℕ} {g : ℝ}
    (hmem : (i, a, b, wl, wh) ∈ curvSegList)
    (hgt : g ∈ times p.X) (hg : (segGIv a b).mem g) :
    (1 : ℝ) ≤ -p.s.curvature (-1) g ∧ -p.s.curvature (-1) g ≤ (1.225 : ℝ) := by
  have hall := List.all_eq_true.mp checkAllCurvSegs_ok (i, a, b, wl, wh) hmem
  have hb := checkCurvBox_sound hall hgt hg
  have e1 : (100000000000000000000 : ℝ) / SR = 1 := by norm_num [SR, S]
  have e2 : (122500000000000000000 : ℝ) / SR = 1.225 := by norm_num [SR, S]
  exact ⟨by linarith [hb.1, e1], by linarith [hb.2, e2]⟩

theorem short_lower_curv_bounds (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    (1 : ℝ) ≤ -p.s.curvature (-1) g ∧ -p.s.curvature (-1) g ≤ (1.225 : ℝ) := by
  have hgt := times_of_short hg
  have hg1 : (-0.3991 : ℝ) ≤ g := (intervalH_bounds p).1.trans hg.1
  have hg2 : g ≤ (-0.2839 : ℝ) := hg.2.trans (intervalG_bounds p).2
  by_cases h1 : g ≤ -0.39698
  · exact checkCurv_from_list (i := 11) (a := -39910000) (b := -39698000) (wl := 77225524402060130536) (wh := 77340682624923663391) (by decide) hgt (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
  by_cases h2 : g ≤ -0.382725
  · exact checkCurv_from_list (i := 12) (a := -39698000) (b := -38272500) (wl := 77340351848781831415) (wh := 78097272578228386793) (by decide) hgt (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
  by_cases h3 : g ≤ -0.36847
  · exact checkCurv_from_list (i := 12) (a := -38272500) (b := -36847000) (wl := 78097272577813183806) (wh := 78833772412596101629) (by decide) hgt (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
  by_cases h4 : g ≤ -0.354215
  · exact checkCurv_from_list (i := 13) (a := -36847000) (b := -35421500) (wl := 78831726685613708097) (wh := 79544589031471745903) (by decide) hgt (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
  by_cases h5 : g ≤ -0.33996
  · exact checkCurv_from_list (i := 13) (a := -35421500) (b := -33996000) (wl := 79544589030983988022) (wh := 80238563562753405549) (by decide) hgt (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
  by_cases h6 : g ≤ -0.325705
  · exact checkCurv_from_list (i := 14) (a := -33996000) (b := -32570500) (wl := 80236677983244569559) (wh := 80908760160364407393) (by decide) hgt (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
  by_cases h7 : g ≤ -0.3185775
  · exact checkCurv_from_list (i := 14) (a := -32570500) (b := -31857750) (wl := 80908760159791818770) (wh := 81237966979477739957) (by decide) hgt (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
  by_cases h8 : g ≤ -0.31145
  · exact checkCurv_from_list (i := 14) (a := -31857750) (b := -31145000) (wl := 81237083309736489406) (wh := 81562425666557441703) (by decide) hgt (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
  by_cases h9 : g ≤ -0.3045625
  · exact checkCurv_from_list (i := 15) (a := -31145000) (b := -30456250) (wl := 81561554582625256512) (wh := 81870252141685848820) (by decide) hgt (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
  by_cases h10 : g ≤ -0.297675
  · exact checkCurv_from_list (i := 15) (a := -30456250) (b := -29767500) (wl := 81870252140886487167) (wh := 82174677943337959143) (by decide) hgt (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
  by_cases h11 : g ≤ -0.2907875
  · exact checkCurv_from_list (i := 15) (a := -29767500) (b := -29078750) (wl := 82174677942667778213) (wh := 82475258622845774794) (by decide) hgt (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
  · exact checkCurv_from_list (i := 15) (a := -29078750) (b := -28390000) (wl := 82474546535293937895) (wh := 82771723278350488935) (by decide) hgt (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))

lemma checkNearG_from_list {p : Plan} {i : ℕ} {a b : ℤ} {wl wh : ℕ} {g : ℝ}
    (hmem : (i, a, b, wl, wh) ∈ nearGSegList)
    (hgt : g ∈ times p.X) (hg : (segGIv a b).mem g) :
    (1.118 : ℝ) ≤ -p.s.curvature (-1) g ∧ -p.s.curvature (-1) g ≤ (1.196 : ℝ) := by
  have hall := List.all_eq_true.mp checkNearGCurv_ok (i, a, b, wl, wh) hmem
  have hb := checkCurvBox_sound hall hgt hg
  have e1 : (111800000000000000000 : ℝ) / SR = 1.118 := by norm_num [SR, S]
  have e2 : (119600000000000000000 : ℝ) / SR = 1.196 := by norm_num [SR, S]
  exact ⟨by linarith [hb.1, e1], by linarith [hb.2, e2]⟩

theorem near_G_curv_bounds (p : Plan) {g : ℝ} (hg : g ∈ Icc (-0.292 : ℝ) p.G) :
    (1.118 : ℝ) ≤ -p.s.curvature (-1) g ∧ -p.s.curvature (-1) g ≤ (1.196 : ℝ) := by
  have hH_le : p.H ≤ -0.292 := by linarith [(intervalH_bounds p).2]
  have hgt := times_of_short ⟨hH_le.trans hg.1, hg.2⟩
  have hg2 : g ≤ (-0.2839 : ℝ) := hg.2.trans (intervalG_bounds p).2
  by_cases h1 : g ≤ -0.28795
  · exact checkNearG_from_list (i := 15) (a := -29200000) (b := -28795000) (wl := 82422181460790983394) (wh := 82597683098529527492) (by decide) hgt (segGIv_mem (by norm_num; linarith [hg.1]) (by norm_num; linarith))
  · exact checkNearG_from_list (i := 15) (a := -28795000) (b := -28390000) (wl := 82597082349871268884) (wh := 82771423050664285314) (by decide) hgt (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))

theorem delta0_bounds (p : Plan) :
    (0.0582 : ℝ) < p.s.normalAngle (-1) p.G - (-0.938) ∧
    p.s.normalAngle (-1) p.G - (-0.938) < (0.05836 : ℝ) ∧
    (0.998 : ℝ) < cos (p.s.normalAngle (-1) p.G - (-0.938)) := by
  have hbox := DT.Lean20D.ideal_trig_and_x_boxes p.ideal
  have hcg := hbox.1; unfold DT.Lean20D.cosGBox DT.Lean20D.QBox.mem at hcg; push_cast at hcg
  have hsg := hbox.2.1; unfold DT.Lean20D.sinGBox DT.Lean20D.QBox.mem at hsg; push_cast at hsg
  have hxg := hbox.2.2.2.2.2.2.2.2.1; unfold DT.Lean20D.xGBox DT.Lean20D.QBox.mem at hxg; push_cast at hxg
  have hcc := hbox.2.2.2.2.2.2.2.2.2.2.1; unfold DT.Lean20D.cGBox DT.Lean20D.QBox.mem at hcc; push_cast at hcc
  have ⟨hd0_lo, hd0_hi, hd1_lo, hd1_hi⟩ := trig_0938_tight
  have hgm := p.pars.hG_mem
  have hcos_ang : cos (p.s.normalAngle (-1) p.G) = cos p.G * p.s.c p.G + sin p.G * p.s.x p.G := by
    unfold StripData.normalAngle; rw [neg_one_mul, ← sub_eq_add_neg, cos_sub, p.s.cos_angle hgm, p.s.sin_angle hgm]
  have hsin_ang : sin (p.s.normalAngle (-1) p.G) = sin p.G * p.s.c p.G - cos p.G * p.s.x p.G := by
    unfold StripData.normalAngle; rw [neg_one_mul, ← sub_eq_add_neg, sin_sub, p.s.cos_angle hgm, p.s.sin_angle hgm]
  have hn0 : (0.63737 : ℝ) < cos (p.s.normalAngle (-1) p.G) ∧ cos (p.s.normalAngle (-1) p.G) < (0.63740 : ℝ) := by
    rw [hcos_ang]; have hc_eq : p.s.c p.G = sqrt (1 - p.s.x p.G ^ 2) := rfl; rw [hc_eq]; constructor <;> nlinarith
  have hn1 : (-0.77056 : ℝ) < sin (p.s.normalAngle (-1) p.G) ∧ sin (p.s.normalAngle (-1) p.G) < (-0.77053 : ℝ) := by
    rw [hsin_ang]; have hc_eq : p.s.c p.G = sqrt (1 - p.s.x p.G ^ 2) := rfl; rw [hc_eq]; constructor <;> nlinarith
  have hcos_d : (0.998 : ℝ) < cos (p.s.normalAngle (-1) p.G - (-0.938)) := by
    rw [cos_sub]; nlinarith
  have hsin_d_lo : (0.0582 : ℝ) < sin (p.s.normalAngle (-1) p.G - (-0.938)) := by
    rw [sin_sub]; nlinarith
  have hsin_d_hi : sin (p.s.normalAngle (-1) p.G - (-0.938)) < (0.05832 : ℝ) := by
    rw [sin_sub]
    have ha : sin (p.s.normalAngle (-1) p.G) * cos (-0.938) < (-0.77053 : ℝ) * 0.59139 := by
      have h1 : sin (p.s.normalAngle (-1) p.G) * cos (-0.938) < (-0.77053) * cos (-0.938) :=
        mul_lt_mul_of_pos_right hn1.2 (by linarith)
      have h2 : (-0.77053 : ℝ) * cos (-0.938) < (-0.77053) * 0.59139 :=
        mul_lt_mul_of_neg_left hd0_lo (by norm_num)
      linarith
    have hb : (-0.80639 : ℝ) * 0.63740 < sin (-0.938) * cos (p.s.normalAngle (-1) p.G) := by
      have h1 : (-0.80639 : ℝ) * cos (p.s.normalAngle (-1) p.G) < sin (-0.938) * cos (p.s.normalAngle (-1) p.G) :=
        mul_lt_mul_of_pos_right hd1_lo (by linarith)
      have h2 : (-0.80639 : ℝ) * 0.63740 < (-0.80639) * cos (p.s.normalAngle (-1) p.G) :=
        mul_lt_mul_of_neg_left hn0.2 (by norm_num)
      linarith
    linarith
  have hang_lo : (-0.90 : ℝ) < p.s.normalAngle (-1) p.G := by
    unfold StripData.normalAngle StripData.angle
    have has_le : arcsin (p.s.x p.G) ≤ 0.60 := by
      have : sin (0.60 : ℝ) ≥ 0.60 - (0.60 : ℝ) ^ 3 / 6 := sin_ge_self_sub_cube (by norm_num)
      have hx_le : p.s.x p.G ≤ sin (0.60 : ℝ) := by norm_num at this; linarith [hxg.2]
      rw [← Real.arcsin_sin (by linarith [pi_pos] : -(π / 2) ≤ (0.60 : ℝ)) (by linarith [pi_gt_three] : (0.60 : ℝ) ≤ π / 2)]
      exact Real.arcsin_le_arcsin hx_le
    linarith [p.pars.hG_icc.1]
  have hang_hi : p.s.normalAngle (-1) p.G < (-0.80 : ℝ) := by
    unfold StripData.normalAngle StripData.angle
    have has_ge : (0.55 : ℝ) ≤ arcsin (p.s.x p.G) := by
      have : sin (0.55 : ℝ) ≤ 0.55 := sin_le_self_of_nonneg (by norm_num)
      have hx_ge : sin (0.55 : ℝ) ≤ p.s.x p.G := by linarith [hxg.1]
      rw [← Real.arcsin_sin (by linarith [pi_pos] : -(π / 2) ≤ (0.55 : ℝ)) (by linarith [pi_gt_three] : (0.55 : ℝ) ≤ π / 2)]
      exact Real.arcsin_le_arcsin hx_ge
    linarith [p.pars.hG_icc.2]
  have hδ_pos : 0 < p.s.normalAngle (-1) p.G - (-0.938) := by
    by_contra hle; push Not at hle
    have hsin_np : sin (p.s.normalAngle (-1) p.G - (-0.938)) ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (by linarith [pi_gt_three])
    linarith
  have hδ_hi : p.s.normalAngle (-1) p.G - (-0.938) < 0.05836 := by
    by_contra hge; push Not at hge
    set δ := p.s.normalAngle (-1) p.G - (-0.938)
    have hsg := sin_ge_self_sub_cube hδ_pos.le
    have hδ_le_02 : δ ≤ 0.2 := by dsimp only [δ]; linarith only [hang_hi]
    have hfac : (δ - δ ^ 3 / 6) - (0.05836 - 0.05836 ^ 3 / 6) =
        (δ - 0.05836) * (1 - (δ ^ 2 + 0.05836 * δ + 0.05836 ^ 2) / 6) := by ring
    have hpos_f : 0 ≤ 1 - (δ ^ 2 + 0.05836 * δ + 0.05836 ^ 2) / 6 := by nlinarith only [hδ_pos, hδ_le_02]
    have hmono_lb : 0.05836 - 0.05836 ^ 3 / 6 ≤ δ - δ ^ 3 / 6 := by
      have hge' : 0 ≤ δ - 0.05836 := by linarith only [hge]
      nlinarith only [hfac, mul_nonneg hge' hpos_f]
    have hval : (0.05832 : ℝ) < 0.05836 - 0.05836 ^ 3 / 6 := by norm_num
    linarith only [hsg, hsin_d_hi, hmono_lb, hval]
  exact ⟨by linarith [sin_le_self_of_nonneg hδ_pos.le], by linarith, hcos_d⟩

theorem short_lower_angle_and_ndot (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    (-0.16 : ℝ) ≤ p.s.normalAngle (-1) g - (-0.938) ∧
    p.s.normalAngle (-1) g - (-0.938) ≤ (0.05836 : ℝ) ∧
    p.s.normalAngle (-1) p.G - p.s.normalAngle (-1) g ≤ (0.22 : ℝ) ∧
    (0.985 : ℝ) ≤ ⟪p.s.normal (-1) g, rayDir⟫ ∧
    ⟪p.s.normal (-1) g, rayDir⟫ ≤ 1 := by
  have hδ := delta0_bounds p
  have hcurv : ∀ u ∈ Icc p.H p.G, (1 : ℝ) ≤ -p.s.curvature (-1) u ∧ -p.s.curvature (-1) u ≤ 1.225 :=
    fun u hu => short_lower_curv_bounds p hu
  have hθ_mono : MonotoneOn (p.s.normalAngle (-1)) (Icc p.H p.G) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc p.H p.G)
    · exact fun u hu => (lower_normalAngle_hasDerivAt p.s (Ioo_subset_Icc_self (short_ioo_strip hu))).continuousAt.continuousWithinAt
    · exact fun u hu => (lower_normalAngle_hasDerivAt p.s (Ioo_subset_Icc_self (short_ioo_strip (interior_subset hu)))).differentiableAt.differentiableWithinAt
    · intro u hu
      have hm := interior_subset hu
      rw [(lower_normalAngle_hasDerivAt p.s (Ioo_subset_Icc_self (short_ioo_strip hm))).deriv]
      exact mul_nonneg (by linarith [(hcurv u hm).1]) (p.s.speed_pos (by norm_num) (Ioo_subset_Icc_self (short_ioo_strip hm))).le
  have hθ_hi : p.s.normalAngle (-1) g - (-0.938) ≤ 0.05836 := by
    linarith [hθ_mono hg ⟨hHG_le p, le_rfl⟩ hg.2, hδ.2.1]
  have hxH : p.s.x p.H ≤ 0.64 := by
    have hchk := checkXHIv_ok
    simp only [checkXHIv, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have hx := xIvOf_mem (by decide : 11 < 16) (goodH p).1 (goodH p).2.1 (goodH p).2.2
    have h2 : ((xIvOf 11 intervalH).hi : ℝ) / SR ≤ (64000000000000000000 : ℝ) / SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast hchk.2) SR_pos.le
    have e2 : (64000000000000000000 : ℝ) / SR = 0.64 := by norm_num [SR, S]
    linarith [hx.2, h2, e2]
  have hasH_le : arcsin (p.s.x p.H) ≤ 0.697 := by
    have : (0.64 : ℝ) ≤ sin (0.697 : ℝ) := by
      have := sin_ge_self_sub_cube (by norm_num : (0 : ℝ) ≤ 0.697)
      norm_num at this; linarith
    rw [← Real.arcsin_sin (by linarith [pi_pos] : -(π / 2) ≤ (0.697 : ℝ)) (by linarith [pi_gt_three] : (0.697 : ℝ) ≤ π / 2)]
    exact Real.arcsin_le_arcsin (hxH.trans this)
  have hθH_lo : (-0.16 : ℝ) ≤ p.s.normalAngle (-1) p.H - (-0.938) := by
    unfold StripData.normalAngle StripData.angle; linarith [(intervalH_bounds p).1]
  have hθ_lo : (-0.16 : ℝ) ≤ p.s.normalAngle (-1) g - (-0.938) := by
    linarith [hθ_mono ⟨le_rfl, hHG_le p⟩ hg hg.1]
  have hdot_eq : ⟪p.s.normal (-1) g, rayDir⟫ = cos (p.s.normalAngle (-1) g - (-0.938)) :=
    inner_eVec_unitVec _ _
  have hdot_lo : (0.985 : ℝ) ≤ ⟪p.s.normal (-1) g, rayDir⟫ := by
    rw [hdot_eq]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := p.s.normalAngle (-1) g - (-0.938))
    nlinarith
  exact ⟨hθ_lo, hθ_hi, by linarith, hdot_lo, by rw [hdot_eq]; exact Real.cos_le_one _⟩

theorem arc_at_m0292_ge (p : Plan) : (0.012 : ℝ) ≤ p.v p.G - p.v (-0.292 : ℝ) := by
  have hok := arc_bounds_check_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hm : (-0.292 : ℝ) ∈ times p.X := times_of_short ⟨by linarith [(intervalH_bounds p).2], by linarith [(intervalG_bounds p).1]⟩
  have hgm : (segGIv (-29200000) (-29200000)).mem (-0.292 : ℝ) := segGIv_mem (by norm_num) (by norm_num)
  have ⟨hi, hw⟩ := panel_ok hok.1.1.1 hgm
  rw [hok.1.1.2] at hi hw
  have hv := (lowerIv_mem hi hm hw hgm).2.2
  have hd := Iv.mem_sub (vG_mem p) hv
  have h1 : (1200000000000000000 : ℝ) / SR ≤ ((vGIv.sub (lowerIv 15 (segGIv (-29200000) (-29200000))).2.2).lo : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hok.1.2) SR_pos.le
  have e1 : (1200000000000000000 : ℝ) / SR = 0.012 := by norm_num [SR, S]
  linarith [hd.1, h1, e1]

theorem arc_at_H_le (p : Plan) : p.v p.G - p.v p.H ≤ (0.186 : ℝ) := by
  have hok := arc_bounds_check_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hvH := (lowerIv_mem (by decide : 11 < 16) (goodH p).1 (goodH p).2.1 (goodH p).2.2).2.2
  have hd := Iv.mem_sub (vG_mem p) hvH
  have h1 : ((vGIv.sub (lowerIv 11 intervalH).2.2).hi : ℝ) / SR ≤ (18600000000000000000 : ℝ) / SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast hok.2) SR_pos.le
  have e1 : (18600000000000000000 : ℝ) / SR = 0.186 := by norm_num [SR, S]
  linarith [hd.2, h1, e1]

/-! ## 第 6 部分：支撑系数 `0 ≤ c` 与一般阻挡定理 -/

lemma lower_support_eq_smul_normal (p : Plan) {W : Set P} {g : ℝ} {q v : P} {a : ℝ}
    (hg : g ∈ Ioo p.H p.G)
    (hlow : ∀ u ∈ Icc p.H p.G, p.s.rail (-1) u ∈ W)
    (hsup : Support W (p.s.rail (-1) g) q a v) :
    ∃ c : ℝ, v - a • p.s.rail (-1) g = c • p.s.normal (-1) g := by
  have hg_oo : g ∈ Ioo p.s.lo p.s.hi := short_ioo_strip (Ioo_subset_Icc_self hg)
  have hrail : HasDerivAt (p.s.rail (-1)) (p.s.speed (-1) g • p.s.tangent (-1) g) g :=
    (lower_unit_speed_and_label p hg_oo).1
  have hmem_nhd : ∀ᶠ u in 𝓝 g, p.s.rail (-1) u ∈ W := by
    filter_upwards [Icc_mem_nhds hg.1 hg.2] with u hu; exact hlow u hu
  have hperp := support_normal_perp_tangent hsup hrail hmem_nhd
  have hsp : p.s.speed (-1) g ≠ 0 := (p.s.speed_pos (by norm_num) (Ioo_subset_Icc_self hg_oo)).ne'
  have hperp_t : ⟪v - a • p.s.rail (-1) g, p.s.tangent (-1) g⟫ = 0 := by
    rw [real_inner_smul_right] at hperp
    exact (mul_eq_zero.mp hperp).resolve_left hsp
  have htn : ‖p.s.tangent (-1) g‖ = 1 := norm_lower_tangent p.s g
  have hnn : ‖p.s.normal (-1) g‖ = 1 := norm_eVec' _
  have horth : ⟪p.s.normal (-1) g, p.s.tangent (-1) g⟫ = 0 := by
    rw [real_inner_comm, StripData.normal, inner_lower_tangent_eVec, sub_self, sin_zero, neg_zero]
  exact ⟨⟪v - a • p.s.rail (-1) g, p.s.normal (-1) g⟫, eq_smul_of_perp_unit hnn htn horth hperp_t⟩

lemma lower_support_coeff_nonneg (p : Plan) {W : Set P} {g : ℝ} {q v : P} {a c : ℝ}
    (hg : g ∈ Icc p.H p.G)
    (hup : p.s.rail 1 g ∈ W)
    (hsup : Support W (p.s.rail (-1) g) q a v)
    (hn : v - a • p.s.rail (-1) g = c • p.s.normal (-1) g)
    (hq_out : p.s.r g ^ 2 < ‖q - p.s.O g‖ ^ 2) :
    0 ≤ c := by
  have hgm : g ∈ Icc p.s.lo p.s.hi := Ioo_subset_Icc_self (short_ioo_strip hg)
  let r := p.s.r g
  have hr_pos : 0 < r := p.s.hr_pos g hgm
  let pb := p.s.rail (-1) g
  let pt := p.s.rail 1 g
  let n := p.s.normal (-1) g
  let nt := p.s.normal 1 g
  have hpb_eq : pb - p.s.O g = r • n := by change p.s.O g + r • n - p.s.O g = r • n; module
  have hpt_eq : pt - p.s.O g = r • nt := by change p.s.O g + r • nt - p.s.O g = r • nt; module
  have hn_norm : ‖n‖ = 1 := norm_eVec' _
  have hnt_norm : ‖nt‖ = 1 := norm_eVec' _
  have hpt_id : 2 * r * ⟪n, pt - pb⟫ = -(dist pt pb ^ 2) := by
    have hdiff : pt - pb = r • nt - r • n := by
      rw [← hpt_eq, ← hpb_eq]; module
    have hd : dist pt pb ^ 2 = 2 * r ^ 2 - 2 * r ^ 2 * ⟪n, nt⟫ := by
      simp only [dist_eq_norm, hdiff, norm_sub_sq_real, norm_smul, Real.norm_eq_abs,
        hn_norm, hnt_norm, mul_one, sq_abs, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm nt n]; ring
    have hi : ⟪n, pt - pb⟫ = r * ⟪n, nt⟫ - r := by
      rw [hdiff, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hn_norm]; ring
    rw [hd, hi]; ring
  have hq_id : 2 * r * ⟪n, q - pb⟫ = (‖q - p.s.O g‖ ^ 2 - r ^ 2) - dist q pb ^ 2 := by
    have h1 : ‖q - p.s.O g‖ ^ 2 = ‖(q - pb) + r • n‖ ^ 2 := by
      rw [show q - p.s.O g = (q - pb) + (pb - p.s.O g) by module, hpb_eq]
    rw [h1, norm_add_sq_real, norm_smul, Real.norm_eq_abs, hn_norm, mul_one, sq_abs,
      real_inner_smul_right, real_inner_comm (q - pb) n, dist_eq_norm]; ring
  have hpt_ne : pt ≠ pb := by
    intro heq
    have h0 : 0 = 2 * r * p.s.x g := by
      have hsub : p.s.rail 1 g - p.s.rail (-1) g = 0 := sub_eq_zero.mpr heq
      have h1 := congrArg (fun z : P => ⟪z, eVec (g + π / 2)⟫) hsub
      simp only [inner_zero_left] at h1
      have hdiff : p.s.rail 1 g - p.s.rail (-1) g = r • (nt - n) := by
        change (p.s.O g + r • nt) - (p.s.O g + r • n) = r • (nt - n); module
      rw [hdiff, real_inner_smul_left, inner_sub_left] at h1
      change r * (⟪eVec (p.s.normalAngle 1 g), eVec (g + π / 2)⟫ -
        ⟪eVec (p.s.normalAngle (-1) g), eVec (g + π / 2)⟫) = 0 at h1
      rw [inner_eVec_eVec, inner_eVec_eVec] at h1
      have ha1 : p.s.normalAngle 1 g - (g + π / 2) = p.s.angle g - π / 2 := by unfold StripData.normalAngle; ring
      have ha2 : p.s.normalAngle (-1) g - (g + π / 2) = -(p.s.angle g + π / 2) := by unfold StripData.normalAngle; ring
      rw [ha1, ha2, cos_neg, cos_sub_pi_div_two, cos_add_pi_div_two, p.s.sin_angle hgm] at h1
      linarith
    nlinarith [p.s.x_pos hgm]
  have hd_pt : 0 < dist pt pb ^ 2 := sq_pos_of_pos (dist_pos.mpr hpt_ne)
  have hq_ne : q ≠ pb := by
    intro heq
    have : ‖q - p.s.O g‖ ^ 2 = r ^ 2 := by
      rw [heq, hpb_eq, norm_smul, Real.norm_eq_abs, hn_norm, mul_one, sq_abs]
    linarith
  have hd_q : 0 < dist q pb ^ 2 := sq_pos_of_pos (dist_pos.mpr hq_ne)
  have hpt_le : 2 * c * ⟪n, pt - pb⟫ ≤ a * dist pt pb ^ 2 := by
    have hsh := shifted a v pt pb; have hle := hsup.2.2.2 pt hup
    rw [hn, real_inner_smul_left] at hsh; linarith
  have hq_eq : a * dist q pb ^ 2 = 2 * c * ⟪n, q - pb⟫ := by
    have hsh := shifted a v q pb
    rw [hsup.2.2.1, sub_self, hn, real_inner_smul_left] at hsh; linarith
  have hac : 0 ≤ a * r + c := by
    have h1 : r * (2 * c * ⟪n, pt - pb⟫) ≤ r * (a * dist pt pb ^ 2) :=
      mul_le_mul_of_nonneg_left hpt_le hr_pos.le
    have h2 : r * (2 * c * ⟪n, pt - pb⟫) = -c * dist pt pb ^ 2 := by
      calc r * (2 * c * ⟪n, pt - pb⟫) = c * (2 * r * ⟪n, pt - pb⟫) := by ring
        _ = -c * dist pt pb ^ 2 := by rw [hpt_id]; ring
    nlinarith
  have hrel : (a * r + c) * dist q pb ^ 2 = c * (‖q - p.s.O g‖ ^ 2 - r ^ 2) := by
    calc (a * r + c) * dist q pb ^ 2 = r * (a * dist q pb ^ 2) + c * dist q pb ^ 2 := by ring
      _ = c * (2 * r * ⟪n, q - pb⟫) + c * dist q pb ^ 2 := by rw [hq_eq]; ring
      _ = c * (2 * r * ⟪n, q - pb⟫ + dist q pb ^ 2) := by ring
      _ = c * (‖q - p.s.O g‖ ^ 2 - r ^ 2) := by rw [hq_id]; ring
  nlinarith

lemma ray_pt_outside_center (p : Plan) {g t : ℝ} (hg : g ∈ Ioo p.H p.G) (ht : 0 ≤ t) :
    p.s.r g ^ 2 < ‖(p.bot + t • rayDir) - p.s.O g‖ ^ 2 := by
  have hg_cc : g ∈ Icc p.H p.G := Ioo_subset_Icc_self hg
  have hgm : g ∈ Icc p.s.lo p.s.hi := Ioo_subset_Icc_self (short_ioo_strip hg_cc)
  have hGm : p.G ∈ Icc p.s.lo p.s.hi := p.pars.hG_mem
  have hpow : p.s.r g ^ 2 < ‖p.bot - p.s.O g‖ ^ 2 := by
    have h := strip_center_power_pos p.s (σ := -1) (by norm_num) hgm hGm hg.2.ne'
    rwa [show ‖p.s.O g - p.s.rail (-1) p.G‖ = ‖p.bot - p.s.O g‖ by rw [norm_sub_rev]; rfl] at h
  have hr_lo : (0.68 : ℝ) < p.s.r g := by
    have hanti := DT.Lean21A.r_antitoneOn p.s hgm hGm hg.2.le
    have hrg := (realized p).rg
    norm_num [DT.Lean20D.QBox.mem, DT.Lean20D.rGBox] at hrg; linarith
  have hs_le : p.v p.G - p.v g ≤ 0.186 := by
    have hm := lower_v_monoOn p (short_ioo_strip ⟨le_rfl, hHG_le p⟩) (short_ioo_strip ⟨hHG_le p, le_rfl⟩)
    have hvg := hm ⟨le_rfl, hHG_le p⟩ hg_cc hg.1.le
    linarith [arc_at_H_le p]
  have hdist_le : dist p.bot (p.s.rail (-1) g) ≤ p.v p.G - p.v g := by
    rw [dist_comm]; exact lower_dist_le_arcLen p hg_cc ⟨hHG_le p, le_rfl⟩ hg.2.le
  have hndot := (short_lower_angle_and_ndot p hg_cc).2.2.2.1
  have hdot_bot : 0 < ⟪p.bot - p.s.O g, rayDir⟫ := by
    have heq : p.bot - p.s.O g = (p.bot - p.s.rail (-1) g) + p.s.r g • p.s.normal (-1) g := by
      change p.bot - p.s.O g = (p.bot - (p.s.O g + p.s.r g • p.s.normal (-1) g)) + p.s.r g • p.s.normal (-1) g; module
    rw [heq, inner_add_left, real_inner_smul_left]
    have hcs : -(dist p.bot (p.s.rail (-1) g)) ≤ ⟪p.bot - p.s.rail (-1) g, rayDir⟫ := by
      have h := real_inner_le_norm (-(p.bot - p.s.rail (-1) g)) rayDir
      rw [inner_neg_left, norm_neg, norm_rayDir, mul_one, ← dist_eq_norm] at h; linarith
    nlinarith
  have hexp : ‖(p.bot + t • rayDir) - p.s.O g‖ ^ 2 =
      ‖p.bot - p.s.O g‖ ^ 2 + 2 * t * ⟪p.bot - p.s.O g, rayDir⟫ + t ^ 2 := by
    rw [show (p.bot + t • rayDir) - p.s.O g = (p.bot - p.s.O g) + t • rayDir by module,
      norm_add_sq_real, norm_smul, Real.norm_eq_abs, norm_rayDir, mul_one, sq_abs, real_inner_smul_right]; ring
  rw [hexp]; nlinarith

lemma lower_no_support_of_blocker (p : Plan) {W : Set P} {g t : ℝ} {z : P}
    (hg : g ∈ Ioo p.H p.G) (ht : 0 ≤ t)
    (hlow : ∀ u ∈ Icc p.H p.G, p.s.rail (-1) u ∈ W)
    (hup : p.s.rail 1 g ∈ W)
    (hz : z ∈ W)
    (hne : p.s.rail (-1) g ≠ p.bot + t • rayDir)
    (hblock : ⟪p.s.normal (-1) g, (p.bot + t • rayDir) - p.s.rail (-1) g⟫ < 0 ∨
      blockDet (p.s.normal (-1) g) (p.s.rail (-1) g) (p.bot + t • rayDir) z < 0) :
    ∀ s v, ¬ Support W (p.s.rail (-1) g) (p.bot + t • rayDir) s v := by
  intro a v hsup
  let q := p.bot + t • rayDir
  obtain ⟨c, hn⟩ := lower_support_eq_smul_normal p hg hlow hsup
  have hq_out := ray_pt_outside_center p hg ht
  have hc : 0 ≤ c := lower_support_coeff_nonneg p (Ioo_subset_Icc_self hg) hup hsup hn hq_out
  rcases hblock with hneg | hdet
  · exact no_support_of_normal_neg hsup hne hn hc hneg
  · by_cases hi : ⟪p.s.normal (-1) g, q - p.s.rail (-1) g⟫ < 0
    · exact no_support_of_normal_neg hsup hne hn hc hi
    · push Not at hi
      rcases hi.eq_or_lt with h0 | hpos
      · have hsh := shifted a v q (p.s.rail (-1) g)
        rw [hsup.2.2.1, sub_self, hn, real_inner_smul_left, ← h0, mul_zero, mul_zero] at hsh
        have hdpos : 0 < dist q (p.s.rail (-1) g) ^ 2 := sq_pos_of_pos (dist_pos.mpr hne.symm)
        have ha0 : a = 0 := by nlinarith
        have hz_sh := shifted a v z (p.s.rail (-1) g)
        have hz_le := hsup.2.2.2 z hz
        rw [hn, real_inner_smul_left, ha0, zero_mul, zero_sub] at hz_sh
        rw [ha0] at hz_le
        have hc_pos : 0 < c := by
          rcases hc.eq_or_lt with hc0 | hcp
          · subst hc0
            have hv0 : v = 0 := by simpa [ha0] using hn
            have hs := hsup.2.1; rw [ha0, hv0, norm_zero] at hs; norm_num at hs
          · exact hcp
        have hiz : ⟪p.s.normal (-1) g, z - p.s.rail (-1) g⟫ ≤ 0 := by nlinarith
        unfold blockDet at hdet
        rw [← h0, mul_zero, zero_sub] at hdet
        nlinarith
      · exact no_support_of_blocker_det hsup hz hne hn hc hpos hdet

/-! ## 第 7 部分：统一 `l ≥ 1` 闭合（单条切换曲线覆盖全部无穷尾部） -/

/-- `g ≥ -0.292` 由 `s < 0.012` 推出。 -/
private lemma ge_m0292_of_s_lt (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G)
    (hs : p.v p.G - p.v g < 0.012) : (-0.292 : ℝ) ≤ g := by
  by_contra hlt; push Not at hlt
  have hH_le : p.H ≤ -0.292 := by linarith [(intervalH_bounds p).2]
  have hv := lower_v_monoOn p (short_ioo_strip ⟨le_rfl, hHG_le p⟩) (short_ioo_strip ⟨hHG_le p, le_rfl⟩)
    hg ⟨hH_le, by linarith [(intervalG_bounds p).1]⟩ hlt.le
  linarith [arc_at_m0292_ge p]

/-- 统一 `l ≥ 1` 无支撑前驱阻挡判据：对任意 `s ≥ (1.0863 - 0.58 * t) * t` 且 `0 < t ≤ 0.010` 成立。 -/
theorem lower_short_no_support_of_prev (p : Plan) {W : Set P} {g t : ℝ}
    (hg : g ∈ Ioo p.H p.G)
    (ht_pos : 0 < t) (ht_hi : t ≤ 0.010)
    (hlow : ∀ u ∈ Icc p.H p.G, p.s.rail (-1) u ∈ W)
    (hup : p.s.rail 1 g ∈ W)
    (hprev : p.bot + (1.18 * t) • rayDir ∈ W)
    (hs_lb : (1.0863 - 0.58 * t) * t ≤ p.v p.G - p.v g) :
    ∀ s v, ¬ Support W (p.s.rail (-1) g) (p.bot + t • rayDir) s v := by
  have hg_cc : g ∈ Icc p.H p.G := Ioo_subset_Icc_self hg
  have hcurv_all : ∀ u ∈ Icc p.H p.G, (1 : ℝ) ≤ -p.s.curvature (-1) u ∧ -p.s.curvature (-1) u ≤ 1.225 :=
    fun u hu => short_lower_curv_bounds p hu
  have hθ := short_lower_angle_and_ndot p hg_cc
  have hdist_ge : p.v p.G - p.v g - (1.225 ^ 2 / 24) * (p.v p.G - p.v g) ^ 3 ≤ dist (p.s.rail (-1) g) p.bot :=
    lower_chord_dist_ge_cubic p (short_ioo_strip ⟨le_rfl, hHG_le p⟩)
      (short_ioo_strip ⟨hHG_le p, le_rfl⟩)
      (fun u hu => ⟨by linarith [(hcurv_all u hu).1], (hcurv_all u hu).2⟩) hg_cc
  let s := p.v p.G - p.v g
  have hs_le : s ≤ 0.186 := by
    have hv := lower_v_monoOn p (short_ioo_strip ⟨le_rfl, hHG_le p⟩) (short_ioo_strip ⟨hHG_le p, le_rfl⟩)
      ⟨le_rfl, hHG_le p⟩ hg_cc hg.1.le
    linarith [arc_at_H_le p]
  have hs_nn : 0 ≤ s := by nlinarith
  have hne : p.s.rail (-1) g ≠ p.bot + t • rayDir := by
    intro heq
    have hq_out := ray_pt_outside_center p hg ht_pos.le
    rw [← heq] at hq_out
    have hnorm : ‖p.s.rail (-1) g - p.s.O g‖ = p.s.r g := by
      change ‖p.s.O g + p.s.r g • p.s.normal (-1) g - p.s.O g‖ = p.s.r g
      rw [show p.s.O g + p.s.r g • p.s.normal (-1) g - p.s.O g = p.s.r g • p.s.normal (-1) g by module,
        norm_smul, Real.norm_eq_abs, StripData.normal, norm_eVec', mul_one,
        abs_of_pos (p.s.hr_pos g (Ioo_subset_Icc_self (short_ioo_strip hg_cc)))]
    rw [hnorm] at hq_out; linarith
  apply lower_no_support_of_blocker p hg ht_pos.le hlow hup hprev hne
  by_cases hi : ⟪p.s.normal (-1) g, (p.bot + t • rayDir) - p.s.rail (-1) g⟫ < 0
  · exact Or.inl hi
  · right
    rw [blockDet_ray_eq (p.s.normal (-1) g) (p.s.rail (-1) g) p.bot rayDir norm_rayDir t 1.18]
    have hfac_pos : 0 < (1.18 - 1) * t := by linarith
    suffices hneg : 2 * ⟪p.bot - p.s.rail (-1) g, rayDir⟫ * ⟪p.s.normal (-1) g, p.bot - p.s.rail (-1) g⟫ -
        dist p.bot (p.s.rail (-1) g) ^ 2 * ⟪p.s.normal (-1) g, rayDir⟫ +
        (1.18 + 1) * t * ⟪p.s.normal (-1) g, p.bot - p.s.rail (-1) g⟫ +
        1.18 * t ^ 2 * ⟪p.s.normal (-1) g, rayDir⟫ < 0 by
      nlinarith
    have hnbp_bnd := lower_normal_chord_bounds p (short_ioo_strip ⟨le_rfl, hHG_le p⟩)
      (short_ioo_strip ⟨hHG_le p, le_rfl⟩) hcurv_all (by norm_num) hg_cc (by linarith [hθ.2.2.1])
    dsimp only at hnbp_bnd
    have hbp_d_ge : -(0.06 : ℝ) * s ≤ ⟪p.bot - p.s.rail (-1) g, rayDir⟫ := by
      have hproj : ⟪p.s.rail (-1) g - p.bot, rayDir⟫ ≤ 0.06 * s := by
        have hmono : MonotoneOn (fun u => ⟪p.s.rail (-1) u - p.bot, rayDir⟫ - 0.06 * (p.v p.G - p.v u)) (Icc g p.G) := by
          have hd_all : ∀ u ∈ Icc g p.G,
              HasDerivAt (fun w => ⟪p.s.rail (-1) w - p.bot, rayDir⟫ - 0.06 * (p.v p.G - p.v w))
                (p.s.speed (-1) u * (0.06 - sin (p.s.normalAngle (-1) u - (-0.938)))) u := fun u hu => by
            have hu_oo := short_ioo_strip ⟨hg.1.le.trans hu.1, hu.2⟩
            have hdot : HasDerivAt (fun w => ⟪p.s.rail (-1) w - p.bot, rayDir⟫)
                (-p.s.speed (-1) u * sin (p.s.normalAngle (-1) u - (-0.938))) u := by
              refine HasDerivAt.congr_deriv (hasDerivAt_inner_const ((lower_unit_speed_and_label p hu_oo).1.sub_const p.bot)) ?_
              rw [real_inner_smul_left, ← neg_neg (p.s.tangent (-1) u), inner_neg_left]
              change p.s.speed (-1) u * -⟪-p.s.tangent (-1) u, unitVec (-0.938)⟫ = _
              rw [inner_neg_lower_tangent_unitVec]; ring
            exact HasDerivAt.congr_deriv (hdot.sub ((hasDerivAt_arcLen_sub p p.G hu_oo).const_mul 0.06)) (by ring)
          apply monotoneOn_of_deriv_nonneg (convex_Icc g p.G)
          · exact fun u hu => (hd_all u hu).continuousAt.continuousWithinAt
          · exact fun u hu => (hd_all u (interior_subset hu)).differentiableAt.differentiableWithinAt
          · intro u hu
            have hm := interior_subset hu
            have hu_cc : u ∈ Icc p.H p.G := ⟨hg.1.le.trans hm.1, hm.2⟩
            rw [(hd_all u hm).deriv]
            have ha := short_lower_angle_and_ndot p hu_cc
            have hsin_le : sin (p.s.normalAngle (-1) u - (-0.938)) ≤ 0.06 := by
              by_cases hp : 0 ≤ p.s.normalAngle (-1) u - (-0.938)
              · linarith [sin_le_self_of_nonneg hp, ha.2.1]
              · push Not at hp
                linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hp.le (by linarith [ha.1, pi_gt_three])]
            exact mul_nonneg (p.s.speed_pos (by norm_num) (Ioo_subset_Icc_self (short_ioo_strip hu_cc))).le (by linarith)
        have h := hmono ⟨le_rfl, hg.2.le⟩ ⟨hg.2.le, le_rfl⟩ hg.2.le
        simp only [sub_self, mul_zero] at h
        have hbot_eq : p.s.rail (-1) p.G - p.bot = 0 := sub_self _
        rw [hbot_eq, inner_zero_left] at h; linarith
      rw [show p.bot - p.s.rail (-1) g = -(p.s.rail (-1) g - p.bot) by module, inner_neg_left]; linarith
    have ht1 : 2 * ⟪p.bot - p.s.rail (-1) g, rayDir⟫ * ⟪p.s.normal (-1) g, p.bot - p.s.rail (-1) g⟫ ≤
        2 * 0.06 * (1.225 / 2) * s ^ 3 := by
      have hnbp_np : ⟪p.s.normal (-1) g, p.bot - p.s.rail (-1) g⟫ ≤ 0 := by
        change ⟪p.s.normal (-1) g, p.s.rail (-1) p.G - p.s.rail (-1) g⟫ ≤ 0
        nlinarith only [hnbp_bnd.2, sq_nonneg s]
      have hnbp_lo : -(1.225 / 2) * s ^ 2 ≤ ⟪p.s.normal (-1) g, p.bot - p.s.rail (-1) g⟫ := hnbp_bnd.1
      nlinarith only [hbp_d_ge, hnbp_np, hnbp_lo, hs_nn]
    have hs2_pos : 0 < s ^ 2 := by
      have hs_pos : 0 < s := lt_of_lt_of_le (mul_pos (by linarith only [ht_hi]) ht_pos) hs_lb
      exact sq_pos_of_pos hs_pos
    have hcube_s : s ^ 2 ≤ 0.186 ^ 2 := by nlinarith only [hs_nn, hs_le]
    have hd2_lo : s ^ 2 - (1.225 ^ 2 / 12) * s ^ 4 ≤ dist p.bot (p.s.rail (-1) g) ^ 2 := by
      rw [dist_comm]
      have h1 : 0 ≤ s - (1.225 ^ 2 / 24) * s ^ 3 := by
        have : (1.225 ^ 2 / 24) * s ^ 2 ≤ 1 := by nlinarith only [hcube_s]
        nlinarith only [hs_nn, this]
      have h2 := sq_le_sq' (by linarith [dist_nonneg (x := p.s.rail (-1) g) (y := p.bot)]) hdist_ge
      have h3 : 0 ≤ (1.225 ^ 2 / 24) ^ 2 * s ^ 6 := by positivity
      linarith [h2, h3]
    have hnd_lo : (0.985 : ℝ) ≤ ⟪p.s.normal (-1) g, rayDir⟫ := hθ.2.2.2.1
    have hnd_hi : ⟪p.s.normal (-1) g, rayDir⟫ ≤ 1 := hθ.2.2.2.2
    by_cases hbig : s ≥ 0.012
    · have hd2_big : (0.995 : ℝ) * s ^ 2 ≤ dist p.bot (p.s.rail (-1) g) ^ 2 := by nlinarith only [hd2_lo, hcube_s, hs2_pos]
      have hnbp_np : ⟪p.s.normal (-1) g, p.bot - p.s.rail (-1) g⟫ ≤ 0 := by
        change ⟪p.s.normal (-1) g, p.s.rail (-1) p.G - p.s.rail (-1) g⟫ ≤ 0
        nlinarith only [hnbp_bnd.2, hs2_pos]
      have hts : 1.18 * t ^ 2 ≤ 0.85 * s ^ 2 := by nlinarith only [ht_pos, ht_hi, hbig]
      have hterm1 : 2 * 0.06 * (1.225 / 2) * s ^ 3 ≤ 0.02 * s ^ 2 := by nlinarith only [hs_nn, hs_le, hs2_pos]
      nlinarith only [ht1, hd2_big, hnbp_np, hts, hterm1, hnd_lo, hnd_hi, ht_pos, hs2_pos]
    · push Not at hbig
      have hg_near : -0.292 ≤ g := ge_m0292_of_s_lt p hg_cc hbig
      have hH_le : p.H ≤ -0.292 := by linarith [(intervalH_bounds p).2]
      have ha_oo := short_ioo_strip ⟨hH_le, by linarith [(intervalG_bounds p).1]⟩
      have hb_oo := short_ioo_strip ⟨hHG_le p, le_rfl⟩
      have hnbp_tight := lower_normal_chord_bounds p ha_oo hb_oo
        (fun u hu => near_G_curv_bounds p hu) (by norm_num) ⟨hg_near, hg.2.le⟩ (by linarith [hθ.2.2.1])
      dsimp only at hnbp_tight
      have hnbp_hi : ⟪p.s.normal (-1) g, p.bot - p.s.rail (-1) g⟫ ≤ -(0.55 : ℝ) * s ^ 2 := by
        change ⟪p.s.normal (-1) g, p.s.rail (-1) p.G - p.s.rail (-1) g⟫ ≤ -(0.55 : ℝ) * s ^ 2
        nlinarith only [hnbp_tight.2, hs2_pos]
      have hdist_near := lower_chord_dist_ge_cubic p ha_oo hb_oo
        (fun u hu => ⟨by linarith [(near_G_curv_bounds p hu).1], (near_G_curv_bounds p hu).2⟩) ⟨hg_near, hg.2.le⟩
      dsimp only at hdist_near
      have hd2_near : (0.99998 : ℝ) * s ^ 2 ≤ dist p.bot (p.s.rail (-1) g) ^ 2 := by
        have hs2_small : s ^ 2 ≤ 0.012 ^ 2 := by nlinarith only [hs_nn, hbig]
        have h1 : 0.99999 * s ≤ s - (1.196 ^ 2 / 24) * s ^ 3 := by nlinarith only [hs_nn, hs2_small]
        have h2 := sq_le_sq' (by linarith [dist_nonneg (x := p.s.rail (-1) g) (y := p.bot)]) (h1.trans hdist_near)
        change (0.99999 * s) ^ 2 ≤ dist (p.s.rail (-1) g) p.bot ^ 2 at h2
        rw [dist_comm] at h2
        nlinarith only [h2, hs2_pos]
      have hterm1 : 2 * 0.06 * (1.225 / 2) * s ^ 3 ≤ 0.0009 * s ^ 2 := by
        have h1 : 2 * 0.06 * (1.225 / 2) * s ≤ 0.0009 := by linarith only [hbig]
        have := mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
        linarith
      let r_sw := 1.0863 - 0.58 * t
      have hrsw_sq : r_sw ^ 2 = 1.18004769 - 1.260108 * t + 0.3364 * t ^ 2 := by dsimp only [r_sw]; ring
      have hs_lb' : r_sw * t ≤ s := hs_lb
      have hs2_lb : (1.18004769 - 1.260108 * t + 0.3364 * t ^ 2) * t ^ 2 ≤ s ^ 2 := by
        have h1 : 0 ≤ r_sw * t := mul_nonneg (by dsimp only [r_sw]; linarith only [ht_hi]) ht_pos.le
        have hsq := sq_le_sq' (by linarith only [h1, hs_lb']) hs_lb'
        rw [mul_pow, hrsw_sq] at hsq; exact hsq
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      have ht2_le : t ^ 2 ≤ 0.010 ^ 2 := by nlinarith only [ht_pos, ht_hi]
      by_cases hsm : s ≤ 1.12 * t
      · -- 紧域 `r_sw * t ≤ s ≤ 1.12 * t`: 用 `hterm1 ≤ 0.085 * t * s^2` 精确保留 `t = 0` 余量
        have hterm1' : 2 * ⟪p.bot - p.s.rail (-1) g, rayDir⟫ * ⟪p.s.normal (-1) g, p.bot - p.s.rail (-1) g⟫ ≤
            0.085 * t * s ^ 2 := by
          have h1 : 2 * 0.06 * (1.225 / 2) * s ≤ 0.085 * t := by linarith only [hsm, ht_pos]
          have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg s)
          linarith only [ht1, h2]
        have hs_coef : 0 < 0.985 * 0.99998 + 1.114 * t := by linarith only [ht_pos]
        have h1 : (1.18 * t ^ 2 - dist p.bot (p.s.rail (-1) g) ^ 2) * ⟪p.s.normal (-1) g, rayDir⟫ ≤
            (1.18 * t ^ 2 - 0.99998 * s ^ 2) * ⟪p.s.normal (-1) g, rayDir⟫ := by
          nlinarith only [hd2_near, hnd_lo]
        have h2 : 2.18 * t * ⟪p.s.normal (-1) g, p.bot - p.s.rail (-1) g⟫ ≤ -1.199 * t * s ^ 2 := by
          nlinarith only [hnbp_hi, ht_pos]
        by_cases hcmp : 1.18 * t ^ 2 ≤ 0.99998 * s ^ 2
        · have hnd_step : (1.18 * t ^ 2 - 0.99998 * s ^ 2) * ⟪p.s.normal (-1) g, rayDir⟫ ≤
              (1.18 * t ^ 2 - 0.99998 * s ^ 2) * 0.985 := by
            nlinarith only [hcmp, hnd_lo]
          have hneg_t : 2.18 * t * ⟪p.s.normal (-1) g, p.bot - p.s.rail (-1) g⟫ +
              2 * ⟪p.bot - p.s.rail (-1) g, rayDir⟫ * ⟪p.s.normal (-1) g, p.bot - p.s.rail (-1) g⟫ < 0 := by
            have := mul_pos ht_pos hs2_pos
            linarith only [h2, hterm1', this]
          nlinarith only [h1, hnd_step, hcmp, hneg_t]
        · push Not at hcmp
          have hnd_step : (1.18 * t ^ 2 - 0.99998 * s ^ 2) * ⟪p.s.normal (-1) g, rayDir⟫ ≤
              1.18 * t ^ 2 - 0.99998 * s ^ 2 := by
            nlinarith only [hcmp, hnd_hi]
          have hstep : 1.18 * t ^ 2 - (0.99998 + 1.114 * t) * s ^ 2 ≤
              (1.18 - (0.99998 + 1.114 * t) * (1.18004769 - 1.260108 * t + 0.3364 * t ^ 2)) * t ^ 2 := by
            have := mul_le_mul_of_nonneg_left hs2_lb (by linarith only [ht_pos] : 0 ≤ 0.99998 + 1.114 * t)
            linarith
          have hq : 1.18 - (0.99998 + 1.114 * t) * (1.18004769 - 1.260108 * t + 0.3364 * t ^ 2) < 0 := by
            nlinarith only [ht_pos, ht_hi, ht2_pos, ht2_le]
          have hq2 := mul_neg_of_neg_of_pos hq ht2_pos
          linarith only [h1, hnd_step, h2, hterm1', hstep, hq2]
      · -- 远域 `s > 1.12 * t`: `s^2 ≥ 1.2544 * t^2`，余量巨大
        push Not at hsm
        have hs2_far : (1.2544 : ℝ) * t ^ 2 ≤ s ^ 2 := by
          have hsq := sq_le_sq' (by linarith only [ht_pos, hsm]) hsm.le
          nlinarith only [hsq]
        have h1 : 1.18 * t ^ 2 ≤ 0.99998 * s ^ 2 := by linarith only [hs2_far, ht2_pos]
        have hnd_step : (1.18 * t ^ 2 - dist p.bot (p.s.rail (-1) g) ^ 2) * ⟪p.s.normal (-1) g, rayDir⟫ ≤
            (1.18 * t ^ 2 - 0.99998 * s ^ 2) * 0.985 := by
          nlinarith only [hd2_near, h1, hnd_lo]
        have h2 : 2.18 * t * ⟪p.s.normal (-1) g, p.bot - p.s.rail (-1) g⟫ ≤ 0 := by
          nlinarith only [hnbp_hi, ht_pos, hs2_pos]
        have hfar : (1.18 * t ^ 2 - 0.99998 * s ^ 2) * 0.985 + 0.0009 * s ^ 2 < 0 := by
          nlinarith only [hs2_far, ht2_pos]
        linarith only [hnd_step, h2, hterm1, ht1, hfar]

/-- 统一 `l ≥ 1` 闭合：任意 `0 ≤ σ ≤ 0.34618 + 0.65 * t` 与 `0 < t ≤ 0.010` 在整段 `Ioo p.H p.G` 上成立。 -/
theorem lower_short_ray_step_linear (p : Plan) {W : Set P} {g t σ : ℝ}
    (hg : g ∈ Ioo p.H p.G)
    (ht_pos : 0 < t) (ht_hi : t ≤ 0.010)
    (hσ_nn : 0 ≤ σ) (hσ_ub : σ ≤ 0.34618 + 0.65 * t)
    (hlow : ∀ u ∈ Icc p.H p.G, p.s.rail (-1) u ∈ W)
    (hup : p.s.rail 1 g ∈ W)
    (hprev : p.bot + (1.18 * t) • rayDir ∈ W) :
    |(p.v p.G + t * σ) - p.v g| ≤ dist (p.s.rail (-1) g) (p.bot + t • rayDir) ∨
    ∀ s v, ¬ Support W (p.s.rail (-1) g) (p.bot + t • rayDir) s v := by
  let s := p.v p.G - p.v g
  let r_sw := 1.0863 - 0.58 * t
  by_cases hs : s ≤ r_sw * t
  · left
    have hH_le : p.H ≤ -0.292 := by linarith [(intervalH_bounds p).2]
    have hs_lt : s < 0.012 := by
      have : r_sw * t ≤ 1.0863 * t := mul_le_mul_of_nonneg_right (by dsimp only [r_sw]; linarith only [ht_pos]) ht_pos.le
      linarith only [hs, this, ht_hi]
    have hg_near : -0.292 ≤ g := ge_m0292_of_s_lt p (Ioo_subset_Icc_self hg) hs_lt
    have ha_oo := short_ioo_strip ⟨hH_le, by linarith [(intervalG_bounds p).1]⟩
    have hb_oo := short_ioo_strip ⟨hHG_le p, le_rfl⟩
    have hκ : ∀ u ∈ Icc (-0.292 : ℝ) p.G, (1.118 : ℝ) ≤ -p.s.curvature (-1) u ∧ -p.s.curvature (-1) u ≤ (1.196 : ℝ) :=
      fun u hu => near_G_curv_bounds p hu
    have hδ := delta0_bounds p
    have hpos_ang : ∀ u ∈ Icc g p.G, 0 ≤ p.s.normalAngle (-1) u - (-0.938) := by
      intro u hu
      have hang := lower_angle_diff_bounds p ha_oo hb_oo hκ ⟨hg_near.trans hu.1, hu.2⟩
      have hu_s : p.v p.G - p.v u ≤ s := by
        have := lower_v_monoOn p ha_oo hb_oo ⟨hg_near, hg.2.le⟩ ⟨hg_near.trans hu.1, hu.2⟩ hu.1; linarith
      nlinarith [hδ.1, hang.2]
    have hproj := lower_chord_proj_le_quad' p ha_oo hb_oo hκ ⟨hg_near, hg.2.le⟩ hpos_ang
    have hdist := lower_chord_dist_ge_cubic p ha_oo hb_oo
      (fun u hu => ⟨by linarith [(hκ u hu).1], (hκ u hu).2⟩) ⟨hg_near, hg.2.le⟩
    have hs_nn : 0 ≤ s := sub_nonneg.mpr (lower_v_monoOn p ha_oo hb_oo ⟨hg_near, hg.2.le⟩ ⟨by linarith [hg.2], le_rfl⟩ hg.2.le)
    have hs2_small : s ^ 2 ≤ 0.012 ^ 2 := by nlinarith
    have hd2_lo : (0.99998 : ℝ) * s ^ 2 ≤ dist (p.s.rail (-1) g) p.bot ^ 2 := by
      dsimp only at hdist
      have h1 : 0.99999 * s ≤ s - (1.196 ^ 2 / 24) * s ^ 3 := by nlinarith only [hs_nn, hs2_small]
      have h2 := sq_le_sq' (by linarith [dist_nonneg (x := p.s.rail (-1) g) (y := p.bot)]) (h1.trans hdist)
      change (0.99999 * s) ^ 2 ≤ dist (p.s.rail (-1) g) p.bot ^ 2 at h2
      nlinarith only [h2, sq_nonneg s]
    have hproj_hi : ⟪p.s.rail (-1) g - p.bot, rayDir⟫ ≤ 0.05836 * s - (1.118 / 2) * s ^ 2 := by
      dsimp only at hproj
      change ⟪p.s.rail (-1) g - p.bot, rayDir⟫ ≤ (p.s.normalAngle (-1) p.G - (-0.938)) * s - (1.118 / 2) * s ^ 2 at hproj
      nlinarith only [hproj, hδ.2.1, hs_nn]
    have hdist_q : dist (p.s.rail (-1) g) (p.bot + t • rayDir) ^ 2 =
        dist (p.s.rail (-1) g) p.bot ^ 2 - 2 * t * ⟪p.s.rail (-1) g - p.bot, rayDir⟫ + t ^ 2 := by
      rw [dist_eq_norm, show p.s.rail (-1) g - (p.bot + t • rayDir) = (p.s.rail (-1) g - p.bot) - t • rayDir by module,
        norm_sub_sq_real, norm_smul, Real.norm_eq_abs, norm_rayDir, mul_one, sq_abs,
        real_inner_smul_right, dist_eq_norm]; ring
    have hgap_simp : (1.118 * t - 0.00002) * s ^ 2 - 2 * t * (0.05836 + σ) * s + (1 - σ ^ 2) * t ^ 2 ≥ 0 := by
      have hdec : (1.118 * t - 0.00002) * s ^ 2 - 2 * t * (0.05836 + σ) * s ≥
          (1.118 * t - 0.00002) * (r_sw * t) ^ 2 - 2 * t * (0.05836 + σ) * (r_sw * t) := by
        have hf : ((1.118 * t - 0.00002) * s ^ 2 - 2 * t * (0.05836 + σ) * s) -
            ((1.118 * t - 0.00002) * (r_sw * t) ^ 2 - 2 * t * (0.05836 + σ) * (r_sw * t)) =
            (r_sw * t - s) * (2 * t * (0.05836 + σ) - (1.118 * t - 0.00002) * (s + r_sw * t)) := by ring
        have hpos_d : 0 ≤ 2 * t * (0.05836 + σ) - (1.118 * t - 0.00002) * (s + r_sw * t) := by
          have : s + r_sw * t ≤ 2 * r_sw * t := by linarith only [hs]
          dsimp only [r_sw] at this ⊢
          nlinarith only [ht_pos, ht_hi, hσ_nn, hσ_ub, hs_nn, this]
        nlinarith only [hf, hs, hpos_d]
      have hσ_dec : (1.118 * t - 0.00002) * (r_sw * t) ^ 2 - 2 * t * (0.05836 + σ) * (r_sw * t) + (1 - σ ^ 2) * t ^ 2 ≥
          (1.118 * t - 0.00002) * (r_sw * t) ^ 2 - 2 * t * (0.05836 + (0.34618 + 0.65 * t)) * (r_sw * t) +
            (1 - (0.34618 + 0.65 * t) ^ 2) * t ^ 2 := by
        have hr_nn : 0 ≤ r_sw * t := mul_nonneg (by dsimp only [r_sw]; linarith only [ht_hi]) ht_pos.le
        have hσ_le1 : σ + (0.34618 + 0.65 * t) ≥ 0 := by linarith only [hσ_nn, ht_pos]
        have hf : ((1.118 * t - 0.00002) * (r_sw * t) ^ 2 - 2 * t * (0.05836 + σ) * (r_sw * t) + (1 - σ ^ 2) * t ^ 2) -
            ((1.118 * t - 0.00002) * (r_sw * t) ^ 2 - 2 * t * (0.05836 + (0.34618 + 0.65 * t)) * (r_sw * t) +
              (1 - (0.34618 + 0.65 * t) ^ 2) * t ^ 2) =
            (0.34618 + 0.65 * t - σ) * (2 * t * (r_sw * t) + (σ + (0.34618 + 0.65 * t)) * t ^ 2) := by ring
        have hp : 0 ≤ 2 * t * (r_sw * t) + (σ + (0.34618 + 0.65 * t)) * t ^ 2 := by positivity
        nlinarith only [hf, hσ_ub, hp]
      have hval_nn : 0 ≤ (1.118 * t - 0.00002) * r_sw ^ 2 -
          2 * (0.05836 + (0.34618 + 0.65 * t)) * r_sw + (1 - (0.34618 + 0.65 * t) ^ 2) := by
        have hr_eq : r_sw = 1.0863 - 0.58 * t := rfl
        rw [hr_eq]; nlinarith only [ht_pos, ht_hi, sq_nonneg t]
      have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
      have hm := mul_nonneg hval_nn ht2_nn
      linarith only [hdec, hσ_dec, hm]
    have hsq_goal : ((p.v p.G + t * σ) - p.v g) ^ 2 ≤ dist (p.s.rail (-1) g) (p.bot + t • rayDir) ^ 2 := by
      have heq_s : (p.v p.G + t * σ) - p.v g = s + t * σ := by dsimp only [s]; ring
      rw [heq_s, hdist_q]
      nlinarith only [hd2_lo, hproj_hi, ht_pos, hgap_simp]
    exact abs_le_of_sq_le_sq hsq_goal dist_nonneg
  · right
    push Not at hs
    exact lower_short_no_support_of_prev p hg ht_pos ht_hi hlow hup hprev hs.le

theorem lower_short_ray_step_small_sigma (p : Plan) {W : Set P} {g t σ : ℝ}
    (hg : g ∈ Ioo p.H p.G)
    (ht_pos : 0 < t) (ht_hi : t ≤ 0.010)
    (hσ_nn : 0 ≤ σ) (hσ_ub : σ ≤ 0.284)
    (hlow : ∀ u ∈ Icc p.H p.G, p.s.rail (-1) u ∈ W)
    (hup : p.s.rail 1 g ∈ W)
    (hprev : p.bot + (1.18 * t) • rayDir ∈ W) :
    |(p.v p.G + t * σ) - p.v g| ≤ dist (p.s.rail (-1) g) (p.bot + t • rayDir) ∨
    ∀ s v, ¬ Support W (p.s.rail (-1) g) (p.bot + t • rayDir) s v :=
  lower_short_ray_step_linear p hg ht_pos ht_hi hσ_nn (by linarith) hlow hup hprev

/-! ## 第 8 部分：端点 `g = p.G`、`g = p.H` 与 `l = 0`（`R0` 与 `U`） -/

theorem lower_short_anchor_G (p : Plan) {w : ℝ} {σ : ℕ → ℝ} (hw : 0 ≤ w) {l : ℕ} (hσ : |σ l| ≤ 1) :
    |(guard p.botSite (-0.938) w σ l).2 - p.v p.G| ≤
      dist p.bot (guard p.botSite (-0.938) w σ l).1 := by
  have ht : 0 ≤ w * ((1.18 : ℝ) ^ l)⁻¹ := by positivity
  have hd : dist p.bot (guardRayPt p.bot (-0.938) w 1.18 l) = w * ((1.18 : ℝ) ^ l)⁻¹ := by
    unfold guardRayPt
    rw [dist_eq_norm, show p.bot - (p.bot + (w * ((1.18 : ℝ) ^ l)⁻¹) • unitVec (-0.938)) =
      -(w * ((1.18 : ℝ) ^ l)⁻¹) • rayDir by unfold rayDir; module,
      norm_smul, Real.norm_eq_abs, norm_rayDir, mul_one, abs_neg, abs_of_nonneg ht]
  dsimp only [Layer20.guard, Plan.botSite, Plan.bot]
  change |(p.v p.G + w * ((1.18 : ℝ) ^ l)⁻¹ * σ l) - p.v p.G| ≤
    dist p.bot (guardRayPt p.bot (-0.938) w 1.18 l)
  rw [hd]
  rw [show p.v p.G + w * ((1.18 : ℝ) ^ l)⁻¹ * σ l - p.v p.G = w * ((1.18 : ℝ) ^ l)⁻¹ * σ l by ring,
    abs_mul, abs_of_nonneg ht]
  exact mul_le_of_le_one_right ht hσ

theorem lower_short_endpoint_H_no_support (p : Plan) {W : Set P} {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ w0 p)
    (huH : p.s.rail 1 p.H ∈ W)
    (hmid : p.s.rail (-1) (-0.353 : ℝ) ∈ W) :
    ∀ s v, ¬ Support W (p.s.rail (-1) p.H) (p.bot + t • rayDir) s v := by
  have hok := endpoint_H_clash_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have hH_le : p.H ≤ -0.353 := by linarith [(intervalH_bounds p).2]
  have hmid_g : (-0.353 : ℝ) ∈ times p.X := times_of_short ⟨hH_le, by linarith [(intervalG_bounds p).1]⟩
  have hmid_iv : (segGIv (-35300000) (-35300000)).mem (-0.353 : ℝ) := segGIv_mem (by norm_num) (by norm_num)
  have ⟨hi, hw⟩ := panel_ok hok.1.1 hmid_iv
  rw [hok.1.2] at hi hw
  have hpHB : (centerB (lowerIv 11 intervalH)).mem (offset p (p.s.rail (-1) p.H, p.v p.H)) := by
    have hm := lowerIv_mem (by decide : 11 < 16) (goodH p).1 (goodH p).2.1 (goodH p).2.2
    exact center_ok p ⟨hm.1, hm.2.1, hm.2.2⟩
  have huHB : (centerB (upperIv 11 intervalH)).mem (offset p (p.s.rail 1 p.H, p.u p.H)) := by
    have hm := upperIv_mem (by decide : 11 < 16) (goodH p).1 (goodH p).2.1 (goodH p).2.2
    exact center_ok p ⟨hm.1, hm.2.1, hm.2.2⟩
  have hmB : (centerB (lowerIv 13 (segGIv (-35300000) (-35300000)))).mem
      (offset p (p.s.rail (-1) (-0.353), p.v (-0.353))) := by
    have hm := lowerIv_mem hi hmid_g hw hmid_iv
    exact center_ok p ⟨hm.1, hm.2.1, hm.2.2⟩
  have hqB : raySegQBox.mem ((p.bot + t • rayDir) - p.E) := by
    have hbot := bot_ok p
    have hw_seg : (⟨0, w0Iv.hi⟩ : Iv).mem t := ⟨by norm_num; exact ht0, ht1.trans (w0Iv_mem p).2⟩
    have hc : dCosIv.mem (cos (-0.938)) := Beam.cos_mem .b
    have hs : dSinIv.mem (sin (-0.938)) := Beam.sin_mem .b
    have heq : (p.bot + t • rayDir) - p.E = (p.bot - p.E) + t • rayDir := by module
    rw [heq]
    exact ⟨Iv.mem_add hbot.1 (Iv.mem_mul hw_seg hc), Iv.mem_add hbot.2.1 (Iv.mem_mul hw_seg hs)⟩
  have hfour_off : Four ((fun x => x - p.E) '' W) (p.s.rail (-1) p.H - p.E) ((p.bot + t • rayDir) - p.E) :=
    clash_ok hok.2 ⟨hpHB.1, hpHB.2.1⟩ hqB ⟨huHB.1, huHB.2.1⟩ ⟨hmB.1, hmB.2.1⟩ ⟨_, huH, rfl⟩ ⟨_, hmid, rfl⟩
  have hfour : Four W (p.s.rail (-1) p.H) (p.bot + t • rayDir) := by
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, ht1, ht2, hi0⟩ := hfour_off
    have htr : ∀ x y z : P, turn (x - p.E) (y - p.E) (z - p.E) = turn x y z := by
      intro x y z; simp only [turn, PiLp.sub_apply]; ring
    have hcp : ∀ x y z : P, cp (x - p.E) (y - p.E) (z - p.E) = cp x y z := by
      intro x y z; simp only [cp, PiLp.sub_apply]; ring
    have hinc : ∀ x y z w : P, inc (x - p.E) (y - p.E) (z - p.E) (w - p.E) = inc x y z w := by
      intro x y z w; simp only [inc_by_dot, htr, hcp]
    rw [htr] at ht1 ht2; rw [hinc] at hi0
    exact ⟨a, ha, b, hb, ht1, ht2, hi0⟩
  intro s v hsup
  exact (DT.excludes_four hsup hfour).elim

lemma label_sub_le_dist_mono (p : Plan) {g0 g : ℝ} {q : Site}
    (hg0 : g0 ∈ Icc p.H p.G) (hg : g ∈ Icc g0 p.G)
    (h0 : q.2 - p.v g0 ≤ dist (p.s.rail (-1) g0) q.1) :
    q.2 - p.v g ≤ dist (p.s.rail (-1) g) q.1 := by
  have hstep := lower_dist_le_arcLen p hg0 ⟨hg0.1.trans hg.1, hg.2⟩ hg.1
  have htri := dist_triangle (p.s.rail (-1) g0) (p.s.rail (-1) g) q.1
  linarith

lemma checkPointGap_sound {p : Plan} {i : ℕ} {gIv : Iv} {qR : DT.Lean23N.Box} {g0 : ℝ} {q : Site}
    (hchk : checkPointGap i gIv qR = true)
    (hgt : g0 ∈ times p.X) (hg0 : gIv.mem g0) (hq : qR.mem (offset p q)) :
    q.2 - p.v g0 ≤ dist (p.s.rail (-1) g0) q.1 := by
  simp only [checkPointGap, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hin, hpan⟩, hdh_nn⟩, hsq⟩ := hchk
  have ⟨hi, hw⟩ := panel_ok hin hg0
  rw [hpan] at hi hw
  have hpB : (centerB (lowerIv i gIv)).mem (offset p (p.s.rail (-1) g0, p.v g0)) := by
    have hm := lowerIv_mem hi hgt hw hg0
    exact center_ok p ⟨hm.1, hm.2.1, hm.2.2⟩
  have hdx := (ZIv.mem_ofIv hpB.1).sub (ZIv.mem_ofIv hq.1)
  have hdy := (ZIv.mem_ofIv hpB.2.1).sub (ZIv.mem_ofIv hq.2.1)
  have hdh := (ZIv.mem_ofIv hq.2.2).sub (ZIv.mem_ofIv hpB.2.2)
  have hd2_m := hdx.sq.add hdy.sq
  have hdh2_m := hdh.sq
  have hdh_pos : 0 ≤ q.2 - p.v g0 := by
    have h0 : (0 : ℝ) ≤ (((ZIv.ofIv qR.2.2).sub (ZIv.ofIv (centerB (lowerIv i gIv)).2.2)).lo : ℝ) := by
      exact_mod_cast hdh_nn
    have h1 : (0 : ℝ) ≤ (offset p q).2 * SR - (offset p (p.s.rail (-1) g0, p.v g0)).2 * SR :=
      h0.trans hdh.1
    have h2 : (offset p q).2 - (offset p (p.s.rail (-1) g0, p.v g0)).2 = q.2 - p.v g0 := by
      dsimp only [offset]; ring
    nlinarith [SR_pos]
  have hreal_sq : (q.2 - p.v g0) ^ 2 ≤ dist (p.s.rail (-1) g0) q.1 ^ 2 := by
    have hmid : (((ZIv.ofIv qR.2.2).sub (ZIv.ofIv (centerB (lowerIv i gIv)).2.2)).sq.hi : ℝ) ≤
        ((((ZIv.ofIv (centerB (lowerIv i gIv)).1).sub (ZIv.ofIv qR.1)).sq.add
          (((ZIv.ofIv (centerB (lowerIv i gIv)).2.1).sub (ZIv.ofIv qR.2.1)).sq)).lo : ℝ) := by
      exact_mod_cast hsq
    have ha : SR ^ 2 * (q.2 - p.v g0) ^ 2 ≤
        (((ZIv.ofIv qR.2.2).sub (ZIv.ofIv (centerB (lowerIv i gIv)).2.2)).sq.hi : ℝ) := by
      have := hdh2_m.2
      convert this using 1; dsimp only [offset]; ring
    have hb : ((((ZIv.ofIv (centerB (lowerIv i gIv)).1).sub (ZIv.ofIv qR.1)).sq.add
        (((ZIv.ofIv (centerB (lowerIv i gIv)).2.1).sub (ZIv.ofIv qR.2.1)).sq)).lo : ℝ) ≤
        SR ^ 2 * dist (p.s.rail (-1) g0) q.1 ^ 2 := by
      have hd_eq : dist (p.s.rail (-1) g0) q.1 ^ 2 =
          ((p.s.rail (-1) g0 0 - p.E 0) - (q.1 0 - p.E 0)) ^ 2 +
          ((p.s.rail (-1) g0 1 - p.E 1) - (q.1 1 - p.E 1)) ^ 2 := by
        rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, dot2_eq]; simp only [PiLp.sub_apply]; ring
      have := hd2_m.1; rw [hd_eq]; convert this using 1; dsimp only [offset, PiLp.sub_apply]; ring
    exact le_of_mul_le_mul_left (by linarith) (sq_pos_of_pos SR_pos)
  nlinarith [dist_nonneg (x := p.s.rail (-1) g0) (y := q.1)]

lemma q0R0Room_mem (p : Plan) : q0R0Room.mem (offset p (Layer20.guard p.botSite (-0.938) (w0 p) coeffR0 0)) := by
  have hbot := bot_ok p
  have hw := w0Iv_mem p
  have hc : dCosIv.mem (cos (-0.938)) := Beam.cos_mem .b
  have hs : dSinIv.mem (sin (-0.938)) := Beam.sin_mem .b
  have hsig : (Iv.ofIntScaled (intscoeffR0.getD 0 0 * 100)).mem (coeffR0 0) := by
    rw [valR0 0, scaledReal]; norm_num [Iv.mem, Iv.ofIntScaled, SR, S]
    constructor <;> linarith
  have hq : Layer20.guard p.botSite (-0.938) (w0 p) coeffR0 0 =
      (p.bot + w0 p • unitVec (-0.938), p.v p.G + w0 p * coeffR0 0) := by
    dsimp only [Layer20.guard, guardRayPt, Plan.botSite, Plan.bot]
    rw [pow_zero, inv_one, mul_one]
  rw [hq]
  refine ⟨?_, ?_, ?_⟩
  · change (botCB.1.add (w0Iv.mul dCosIv)).mem ((p.bot + w0 p • unitVec (-0.938)) 0 - p.E 0)
    have he : (p.bot + w0 p • unitVec (-0.938)) 0 - p.E 0 = (p.bot 0 - p.E 0) + w0 p * cos (-0.938) := by
      simp [unitVec]; ring
    rw [he]; exact Iv.mem_add hbot.1 (Iv.mem_mul hw hc)
  · change (botCB.2.1.add (w0Iv.mul dSinIv)).mem ((p.bot + w0 p • unitVec (-0.938)) 1 - p.E 1)
    have he : (p.bot + w0 p • unitVec (-0.938)) 1 - p.E 1 = (p.bot 1 - p.E 1) + w0 p * sin (-0.938) := by
      simp [unitVec]; ring
    rw [he]; exact Iv.mem_add hbot.2.1 (Iv.mem_mul hw hs)
  · change (botCB.2.2.add (w0Iv.mul (Iv.ofIntScaled (intscoeffR0.getD 0 0 * 100)))).mem
      ((p.v p.G + w0 p * coeffR0 0) - p.L)
    have he : (p.v p.G + w0 p * coeffR0 0) - p.L = (p.v p.G - p.L) + w0 p * coeffR0 0 := by ring
    rw [he]; exact Iv.mem_add hbot.2.2 (Iv.mem_mul hw hsig)

lemma q0URoom_mem (p : Plan) : q0URoom.mem (offset p (Layer20.guard p.botSite (-0.938) (w0 p) coeffU 0)) := by
  have hbot := bot_ok p
  have hw := w0Iv_mem p
  have hc : dCosIv.mem (cos (-0.938)) := Beam.cos_mem .b
  have hs : dSinIv.mem (sin (-0.938)) := Beam.sin_mem .b
  have hsig : (Iv.ofIntScaled (intscoeffU.getD 0 0 * 100)).mem (coeffU 0) := by
    rw [valU 0, scaledReal]; norm_num [Iv.mem, Iv.ofIntScaled, SR, S]
    constructor <;> linarith
  have hq : Layer20.guard p.botSite (-0.938) (w0 p) coeffU 0 =
      (p.bot + w0 p • unitVec (-0.938), p.v p.G + w0 p * coeffU 0) := by
    dsimp only [Layer20.guard, guardRayPt, Plan.botSite, Plan.bot]
    rw [pow_zero, inv_one, mul_one]
  rw [hq]
  refine ⟨?_, ?_, ?_⟩
  · change (botCB.1.add (w0Iv.mul dCosIv)).mem ((p.bot + w0 p • unitVec (-0.938)) 0 - p.E 0)
    have he : (p.bot + w0 p • unitVec (-0.938)) 0 - p.E 0 = (p.bot 0 - p.E 0) + w0 p * cos (-0.938) := by
      simp [unitVec]; ring
    rw [he]; exact Iv.mem_add hbot.1 (Iv.mem_mul hw hc)
  · change (botCB.2.1.add (w0Iv.mul dSinIv)).mem ((p.bot + w0 p • unitVec (-0.938)) 1 - p.E 1)
    have he : (p.bot + w0 p • unitVec (-0.938)) 1 - p.E 1 = (p.bot 1 - p.E 1) + w0 p * sin (-0.938) := by
      simp [unitVec]; ring
    rw [he]; exact Iv.mem_add hbot.2.1 (Iv.mem_mul hw hs)
  · change (botCB.2.2.add (w0Iv.mul (Iv.ofIntScaled (intscoeffU.getD 0 0 * 100)))).mem
      ((p.v p.G + w0 p * coeffU 0) - p.L)
    have he : (p.v p.G + w0 p * coeffU 0) - p.L = (p.v p.G - p.L) + w0 p * coeffU 0 := by ring
    rw [he]; exact Iv.mem_add hbot.2.2 (Iv.mem_mul hw hsig)

theorem agrees_lower_short_R0_l0 (p : Plan) {g : ℝ} (hg : g ∈ Icc p.H p.G) :
    let q0 := guard p.botSite (-0.938) (w0 p) coeffR0 0
    |q0.2 - p.v g| ≤ dist (p.s.rail (-1) g) q0.1 := by
  intro q0
  have h1 : q0.2 - p.v g ≤ dist (p.s.rail (-1) g) q0.1 :=
    label_sub_le_dist_mono p ⟨le_rfl, hHG_le p⟩ hg
      (checkPointGap_sound r0_l0_gap_at_H_ok (goodH p).1 (goodH p).2.2 (q0R0Room_mem p))
  have h2 : -(q0.2 - p.v g) ≤ dist (p.s.rail (-1) g) q0.1 := by
    have hq_eq : q0.1 = p.bot + w0 p • rayDir := by
      dsimp only [q0, Layer20.guard, guardRayPt, rayDir, Plan.botSite, Plan.bot]
      rw [pow_zero, inv_one, mul_one]
    have hσ0 : (-0.08 : ℝ) < coeffR0 0 := by rw [valR0 0]; norm_num [intscoeffR0, intscoeffR0_0, scaledReal]
    have hw_nn : 0 ≤ w0 p := by linarith [(w0_bounds p).1]
    have hcs : ⟪q0.1 - p.s.rail (-1) g, rayDir⟫ ≤ dist (p.s.rail (-1) g) q0.1 := by
      calc ⟪q0.1 - p.s.rail (-1) g, rayDir⟫
          ≤ ‖q0.1 - p.s.rail (-1) g‖ * ‖rayDir‖ := real_inner_le_norm _ _
        _ = dist (p.s.rail (-1) g) q0.1 := by rw [norm_rayDir, mul_one, dist_eq_norm, norm_sub_rev]
    have hdot : w0 p - (p.v p.G - p.v g) ≤ ⟪q0.1 - p.s.rail (-1) g, rayDir⟫ := by
      rw [hq_eq, show p.bot + w0 p • rayDir - p.s.rail (-1) g = w0 p • rayDir + (p.bot - p.s.rail (-1) g) by module,
        inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_rayDir]
      have hbp : -(p.v p.G - p.v g) ≤ ⟪p.bot - p.s.rail (-1) g, rayDir⟫ := by
        have h := real_inner_le_norm (-(p.bot - p.s.rail (-1) g)) rayDir
        rw [inner_neg_left, norm_neg, norm_rayDir, mul_one, ← dist_eq_norm, dist_comm] at h
        have hdist : dist (p.s.rail (-1) g) p.bot ≤ p.v p.G - p.v g :=
          lower_dist_le_arcLen p hg ⟨hHG_le p, le_rfl⟩ hg.2
        linarith
      linarith
    have hlbl : -(q0.2 - p.v g) = -(coeffR0 0 * w0 p) - (p.v p.G - p.v g) := by
      have hq2 : q0.2 = p.v p.G + w0 p * coeffR0 0 := by
        dsimp only [q0, Layer20.guard, Plan.botSite]; rw [pow_zero, inv_one, mul_one]
      rw [hq2]; ring
    nlinarith
  exact abs_le.mpr ⟨by linarith, h1⟩

theorem agrees_lower_short_U_l0 (p : Plan) {W : Set P} {g : ℝ}
    (hg : g ∈ Ioo p.H p.G)
    (hlow : ∀ u ∈ Icc p.H p.G, p.s.rail (-1) u ∈ W)
    (hup : p.s.rail 1 g ∈ W)
    (hrt21 : p.pt 1 ⁻¹' p.built.K ⊆ W) :
    let q0 := guard p.botSite (-0.938) (w0 p) coeffU 0
    |q0.2 - p.v g| ≤ dist (p.s.rail (-1) g) q0.1 ∨
    ∀ s v, ¬ Support W (p.s.rail (-1) g) q0.1 s v := by
  intro q0
  have hq_eq : q0.1 = p.bot + w0 p • rayDir := by
    dsimp only [q0, Layer20.guard, guardRayPt, rayDir, Plan.botSite, Plan.bot]
    rw [pow_zero, inv_one, mul_one]
  have hw_pos : 0 < w0 p := by linarith [(w0_bounds p).1]
  have hσ0_nn : 0 ≤ coeffU 0 := by rw [valU 0]; norm_num [intscoeffU, intscoeffU_0, scaledReal]
  have hH_le : p.H ≤ -0.3726 := by linarith [(intervalH_bounds p).2]
  have hG_ge : (-0.3133 : ℝ) ≤ p.G := by linarith [(intervalG_bounds p).1]
  by_cases hright : (-0.3133 : ℝ) ≤ g
  · left
    have h1 := label_sub_le_dist_mono p ⟨hH_le.trans (by norm_num), hG_ge⟩ ⟨hright, hg.2.le⟩
      (checkPointGap_sound u0_gap_at_m03133_ok
        (times_of_short ⟨hH_le.trans (by norm_num), hG_ge⟩)
        (segGIv_mem (by norm_num) (by norm_num)) (q0URoom_mem p))
    have h2 : -(q0.2 - p.v g) ≤ dist (p.s.rail (-1) g) q0.1 := by
      have hv_le : p.v g ≤ p.v p.G := lower_v_monoOn p (short_ioo_strip ⟨le_rfl, hHG_le p⟩)
        (short_ioo_strip ⟨hHG_le p, le_rfl⟩) (Ioo_subset_Icc_self hg) ⟨hHG_le p, le_rfl⟩ hg.2.le
      have hq2 : q0.2 = p.v p.G + w0 p * coeffU 0 := by
        dsimp only [q0, Layer20.guard, Plan.botSite]; rw [pow_zero, inv_one, mul_one]
      have : p.v p.G ≤ q0.2 := by rw [hq2]; nlinarith
      linarith [dist_nonneg (x := p.s.rail (-1) g) (y := q0.1)]
    exact abs_le.mpr ⟨by linarith, h1⟩
  · right
    push Not at hright
    have hne : p.s.rail (-1) g ≠ q0.1 := by
      intro heq
      have hq_out := ray_pt_outside_center p hg hw_pos.le
      rw [← hq_eq, ← heq] at hq_out
      have hnorm : ‖p.s.rail (-1) g - p.s.O g‖ = p.s.r g := by
        change ‖p.s.O g + p.s.r g • p.s.normal (-1) g - p.s.O g‖ = p.s.r g
        rw [show p.s.O g + p.s.r g • p.s.normal (-1) g - p.s.O g = p.s.r g • p.s.normal (-1) g by module,
          norm_smul, Real.norm_eq_abs, StripData.normal, norm_eVec', mul_one,
          abs_of_pos (p.s.hr_pos g (Ioo_subset_Icc_self (short_ioo_strip (Ioo_subset_Icc_self hg))))]
      rw [hnorm] at hq_out; linarith
    obtain ⟨z, hz_eq0⟩ := simIter_surjective p.E p.pars.hk_pos.ne' 1 (Layer20.guard p.topSite 0.688 0.18 coeffT 21).1
    have hz_eq : simIter p.E p.k 1 z = (Layer20.guard p.topSite 0.688 0.18 coeffT 21).1 := hz_eq0
    have hz_mem : z ∈ W := by
      apply hrt21
      change p.pt 1 z ∈ p.built.K
      rw [show p.pt 1 z = simIter p.E p.k 1 z from rfl, hz_eq]
      have hrt21_K : (Layer20.guard p.topSite 0.688 0.18 coeffT 21).1 ∈ p.built.K :=
        Or.inl (Or.inl (Or.inl ⟨_, Or.inr (Or.inl (Or.inr (Or.inr ⟨21, rfl⟩))), rfl⟩))
      exact hrt21_K
    have hz_box : rt21PullBox.mem (z - p.E) := by
      have hb := Beam.single_ok p .t 21
      change (Beam.single .t 21).mem (offset p (guard p.topSite 0.688 0.18 coeffT 21)) at hb
      have hrel : simIter p.E p.k 1 z - p.E = p.k • conjY (z - p.E) := by
        change p.E + p.k • conjY (z - p.E) - p.E = p.k • conjY (z - p.E); module
      rw [hz_eq] at hrel
      have hk0 : p.k ≠ 0 := p.pars.hk_pos.ne'
      have hz0 : z 0 - p.E 0 = ((guard p.topSite 0.688 0.18 coeffT 21).1 0 - p.E 0) / p.k := by
        have := congrArg (fun u : P => u 0) hrel; simp [conjY] at this; field_simp [hk0]; linarith
      have hz1 : z 1 - p.E 1 = -(((guard p.topSite 0.688 0.18 coeffT 21).1 1 - p.E 1) / p.k) := by
        have := congrArg (fun u : P => u 1) hrel; simp [conjY] at this; field_simp [hk0]; linarith
      have hk_mem := DT.Lean20C.scale_mem_of_ideal p.ideal
      have hk_pos : 0 < DT.Lean20C.scaleIv.lo := by decide
      refine ⟨?_, ?_⟩
      · change ((Beam.single .t 21).1.div DT.Lean20C.scaleIv).mem (z 0 - p.E 0)
        rw [hz0]; exact Iv.mem_div_of_pos hk_pos hb.1 hk_mem
      · change (((Beam.single .t 21).2.1.div DT.Lean20C.scaleIv).neg).mem (z 1 - p.E 1)
        rw [hz1]; exact Iv.mem_neg (Iv.mem_div_of_pos hk_pos hb.2.1 hk_mem)
    rw [hq_eq] at hne ⊢
    apply lower_no_support_of_blocker p hg hw_pos.le hlow hup hz_mem hne
    by_cases hleft : g ≤ -0.3726
    · left
      have hmono : MonotoneOn (fun u => ⟪p.s.normal (-1) u, q0.1 - p.s.rail (-1) u⟫) (Icc p.H (-0.3726)) := by
        have hd_all : ∀ u ∈ Icc p.H (-0.3726),
            HasDerivAt (fun w => ⟪p.s.normal (-1) w, q0.1 - p.s.rail (-1) w⟫)
              ((-p.s.curvature (-1) u) * p.s.speed (-1) u * ⟪p.s.tangent (-1) u, q0.1 - p.s.rail (-1) u⟫) u := by
          intro u hu
          have hu_cc : u ∈ Icc p.H p.G := ⟨hu.1, hu.2.trans (by linarith)⟩
          have hu_oo := short_ioo_strip hu_cc
          have hn_d := p.s.hasDerivAt_normal (σ := -1) (Ioo_subset_Icc_self hu_oo)
          have hr_d := (lower_unit_speed_and_label p hu_oo).1
          have hd0 := (((EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u hn_d)).mul
            ((hasDerivAt_const u (q0.1 0)).sub ((EuclideanSpace.proj (0 : Fin 2) : P →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u hr_d))
          have hd1 := (((EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u hn_d)).mul
            ((hasDerivAt_const u (q0.1 1)).sub ((EuclideanSpace.proj (1 : Fin 2) : P →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt u hr_d))
          have hθ_eq : 1 + (-1 : ℝ) * (p.s.x' u / p.s.c u) = (-p.s.curvature (-1) u) * p.s.speed (-1) u := by
            unfold StripData.curvature StripData.speed
            have hc0 := (p.s.c_pos (Ioo_subset_Icc_self hu_oo)).ne'
            have hr0 := (p.s.hr_pos u (Ioo_subset_Icc_self hu_oo)).ne'
            have hc1 : 1 + p.s.c u ≠ 0 := by linarith [p.s.c_pos (Ioo_subset_Icc_self hu_oo)]
            field_simp [hc0, hr0, hc1]
          have horth : ⟪p.s.normal (-1) u, p.s.tangent (-1) u⟫ = 0 := by
            rw [real_inner_comm]
            have := inner_lower_tangent_eVec p.s u (p.s.normalAngle (-1) u)
            simpa [StripData.normal] using this
          convert hd0.add hd1 using 1
          · ext w; exact dot2_eq _ _
          · have ht_eq : p.s.tangent (-1) u = rot90 (p.s.normal (-1) u) := by
              unfold StripData.tangent railTangent StripData.normal StripData.normalAngle StripData.angle
              apply PiLp.ext; intro i; fin_cases i <;> simp [rot90, eVec]
            rw [ht_eq, hθ_eq, dot2_eq]
            simp only [EuclideanSpace.proj, PiLp.proj_apply, PiLp.smul_apply, smul_eq_mul,
              Pi.sub_apply, Function.comp_apply, rot90_zero, rot90_one, PiLp.sub_apply]
            ring
        apply monotoneOn_of_deriv_nonneg (convex_Icc p.H (-0.3726))
        · exact fun u hu => (hd_all u hu).continuousAt.continuousWithinAt
        · exact fun u hu => (hd_all u (interior_subset hu)).differentiableAt.differentiableWithinAt
        · intro u hu
          have hm := interior_subset hu
          rw [(hd_all u hm).deriv]
          have hu_cc : u ∈ Icc p.H p.G := ⟨hm.1, hm.2.trans (by linarith)⟩
          have hκ := (short_lower_curv_bounds p hu_cc).1
          have hsp := (p.s.speed_pos (σ := -1) (by norm_num) (Ioo_subset_Icc_self (short_ioo_strip hu_cc))).le
          have htd_pos : 0 < ⟪p.s.tangent (-1) u, q0.1 - p.s.rail (-1) u⟫ := by
            have hok := u0_pos_tdot_ok
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
            have hchk : ∀ {j : ℕ} {a b : ℤ} {wl wh : ℕ},
                checkPosTdot j (segGIv a b) wl wh (q0URoom.1, q0URoom.2.1) = true →
                (segGIv a b).mem u → 0 < ⟪p.s.tangent (-1) u, q0.1 - p.s.rail (-1) u⟫ := by
              intro j a b wl wh hc hgu
              simp only [checkPosTdot, Bool.and_eq_true, decide_eq_true_eq] at hc
              have ⟨hj, hw⟩ := panel_ok hc.1.1.1 hgu
              rw [hc.1.1.2] at hj hw
              have hpB : (centerB (lowerIv j (segGIv a b))).mem (offset p (p.s.rail (-1) u, p.v u)) := by
                have hm := lowerIv_mem hj (times_of_short hu_cc) hw hgu
                exact center_ok p ⟨hm.1, hm.2.1, hm.2.2⟩
              have hnI := nIvOfW_mem hj (times_of_short hu_cc) hw hgu hc.1.2
              have hqB := q0URoom_mem p
              have htd := Iv.mem_add (Iv.mem_mul (Iv.mem_neg hnI.2) (Iv.mem_sub hqB.1 hpB.1))
                (Iv.mem_mul hnI.1 (Iv.mem_sub hqB.2.1 hpB.2.1))
              have h0 : (0 : ℝ) < _ := (div_pos (by exact_mod_cast hc.2) SR_pos).trans_le htd.1
              have heq : ⟪p.s.tangent (-1) u, q0.1 - p.s.rail (-1) u⟫ =
                  (-p.s.normal (-1) u 1) * ((q0.1 0 - p.E 0) - (p.s.rail (-1) u 0 - p.E 0)) +
                  (p.s.normal (-1) u 0) * ((q0.1 1 - p.E 1) - (p.s.rail (-1) u 1 - p.E 1)) := by
                rw [dot2_eq]
                have ht : p.s.tangent (-1) u = rot90 (p.s.normal (-1) u) := by
                  unfold StripData.tangent railTangent StripData.normal StripData.normalAngle StripData.angle
                  apply PiLp.ext; intro i; fin_cases i <;> simp [rot90, eVec]
                rw [ht]; simp only [rot90_zero, rot90_one, PiLp.sub_apply]; ring
              rw [heq]; exact h0
            by_cases h1 : u ≤ -0.39698
            · exact hchk hok.1 (segGIv_mem (by norm_num; linarith [(intervalH_bounds p).1, hm.1]) (by norm_num; linarith))
            · exact hchk (j := 12) (a := -39698000) (b := -37260000) (wl := 77340351847909664907) (wh := 78623718839986047000) hok.2 (segGIv_mem (by norm_num; linarith) (by norm_num; linarith [hm.2]))
          exact mul_nonneg (mul_nonneg (by linarith) hsp) htd_pos.le
      have hneg_end : ⟪p.s.normal (-1) (-0.3726), q0.1 - p.s.rail (-1) (-0.3726)⟫ < 0 := by
        have hc := u0_neg_ndot_at_m03726_ok
        simp only [checkNegNdot, Bool.and_eq_true, decide_eq_true_eq] at hc
        have hgu : (segGIv (-37260000) (-37260000)).mem (-0.3726 : ℝ) := segGIv_mem (by norm_num) (by norm_num)
        have hgt := times_of_short ⟨hH_le, by linarith⟩
        have ⟨hj, hw⟩ := panel_ok hc.1.1.1 hgu
        rw [hc.1.1.2] at hj hw
        have hpB : (centerB (lowerIv 12 (segGIv (-37260000) (-37260000)))).mem (offset p (p.s.rail (-1) (-0.3726), p.v (-0.3726))) := by
          have hm := lowerIv_mem hj hgt hw hgu
          exact center_ok p ⟨hm.1, hm.2.1, hm.2.2⟩
        have hnI := nIvOfW_mem hj hgt hw hgu hc.1.2
        have hqB := q0URoom_mem p
        have hnd := Iv.mem_add (Iv.mem_mul hnI.1 (Iv.mem_sub hqB.1 hpB.1)) (Iv.mem_mul hnI.2 (Iv.mem_sub hqB.2.1 hpB.2.1))
        have h0 : _ < (0 : ℝ) := hnd.2.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast hc.2) SR_pos)
        dsimp only [offset, PiLp.sub_apply] at h0
        change (p.s.normal (-1) (-0.3726)).ofLp 0 * (q0.1.ofLp 0 - p.E.ofLp 0 - ((p.s.rail (-1) (-0.3726)).ofLp 0 - p.E.ofLp 0)) +
          (p.s.normal (-1) (-0.3726)).ofLp 1 * (q0.1.ofLp 1 - p.E.ofLp 1 - ((p.s.rail (-1) (-0.3726)).ofLp 1 - p.E.ofLp 1)) < 0 at h0
        rw [dot2_eq]; simp only [PiLp.sub_apply]; linarith
      rw [← hq_eq]
      exact (hmono ⟨hg.1.le, hleft⟩ ⟨hH_le, le_rfl⟩ hleft).trans_lt hneg_end
    · right
      push Not at hleft
      rw [← hq_eq]
      have hchk_one : ∀ {j : ℕ} {a b : ℤ} {wl wh : ℕ},
          (j, a, b, wl, wh) ∈ u0RT21Boxes → (segGIv a b).mem g →
          blockDet (p.s.normal (-1) g) (p.s.rail (-1) g) q0.1 z < 0 := by
        intro j a b wl wh hmem hgu
        have hc := List.all_eq_true.mp checkAllU0RT21Boxes_ok (j, a, b, wl, wh) hmem
        simp only [checkBlockDetBox, Bool.and_eq_true, decide_eq_true_eq] at hc
        have ⟨hj, hw⟩ := panel_ok hc.1.1.1 hgu
        rw [hc.1.1.2] at hj hw
        have hpB : (centerB (lowerIv j (segGIv a b))).mem (offset p (p.s.rail (-1) g, p.v g)) := by
          have hm := lowerIv_mem hj (times_of_short (Ioo_subset_Icc_self hg)) hw hgu
          exact center_ok p ⟨hm.1, hm.2.1, hm.2.2⟩
        have hnI := nIvOfW_mem hj (times_of_short (Ioo_subset_Icc_self hg)) hw hgu hc.1.2
        have hqB := q0URoom_mem p
        have hdqx := (ZIv.mem_ofIv hqB.1).sub (ZIv.mem_ofIv hpB.1)
        have hdqy := (ZIv.mem_ofIv hqB.2.1).sub (ZIv.mem_ofIv hpB.2.1)
        have hdzx := (ZIv.mem_ofIv hz_box.1).sub (ZIv.mem_ofIv hpB.1)
        have hdzy := (ZIv.mem_ofIv hz_box.2).sub (ZIv.mem_ofIv hpB.2.1)
        have hdet := ((hdzx.sq.add hdzy.sq).mul (((ZIv.mem_ofIv hnI.1).mul hdqx).add ((ZIv.mem_ofIv hnI.2).mul hdqy))).sub
          ((hdqx.sq.add hdqy.sq).mul (((ZIv.mem_ofIv hnI.1).mul hdzx).add ((ZIv.mem_ofIv hnI.2).mul hdzy)))
        have hneg : SR ^ 4 * blockDet (p.s.normal (-1) g) (p.s.rail (-1) g) q0.1 z < 0 := by
          have h0 : _ < (0 : ℝ) := hdet.2.trans_lt (by exact_mod_cast hc.2)
          have heq_det : (((z - p.E) 0 * SR - (offset p (p.s.rail (-1) g, p.v g)).1 0 * SR) ^ 2 +
              ((z - p.E) 1 * SR - (offset p (p.s.rail (-1) g, p.v g)).1 1 * SR) ^ 2) *
              (p.s.normal (-1) g 0 * SR * ((offset p q0).1 0 * SR - (offset p (p.s.rail (-1) g, p.v g)).1 0 * SR) +
               p.s.normal (-1) g 1 * SR * ((offset p q0).1 1 * SR - (offset p (p.s.rail (-1) g, p.v g)).1 1 * SR)) -
              (((offset p q0).1 0 * SR - (offset p (p.s.rail (-1) g, p.v g)).1 0 * SR) ^ 2 +
               ((offset p q0).1 1 * SR - (offset p (p.s.rail (-1) g, p.v g)).1 1 * SR) ^ 2) *
              (p.s.normal (-1) g 0 * SR * ((z - p.E) 0 * SR - (offset p (p.s.rail (-1) g, p.v g)).1 0 * SR) +
               p.s.normal (-1) g 1 * SR * ((z - p.E) 1 * SR - (offset p (p.s.rail (-1) g, p.v g)).1 1 * SR)) =
              SR ^ 4 * blockDet (p.s.normal (-1) g) (p.s.rail (-1) g) q0.1 z := by
            unfold blockDet; rw [dot2_eq, dot2_eq, dist_eq_norm, dist_eq_norm, ← real_inner_self_eq_norm_sq,
              ← real_inner_self_eq_norm_sq, dot2_eq, dot2_eq]
            dsimp only [offset]; simp only [PiLp.sub_apply]; ring
          change (((z - p.E) 0 * SR - (offset p (p.s.rail (-1) g, p.v g)).1 0 * SR) ^ 2 +
              ((z - p.E) 1 * SR - (offset p (p.s.rail (-1) g, p.v g)).1 1 * SR) ^ 2) *
              (p.s.normal (-1) g 0 * SR * ((offset p q0).1 0 * SR - (offset p (p.s.rail (-1) g, p.v g)).1 0 * SR) +
               p.s.normal (-1) g 1 * SR * ((offset p q0).1 1 * SR - (offset p (p.s.rail (-1) g, p.v g)).1 1 * SR)) -
              (((offset p q0).1 0 * SR - (offset p (p.s.rail (-1) g, p.v g)).1 0 * SR) ^ 2 +
               ((offset p q0).1 1 * SR - (offset p (p.s.rail (-1) g, p.v g)).1 1 * SR) ^ 2) *
              (p.s.normal (-1) g 0 * SR * ((z - p.E) 0 * SR - (offset p (p.s.rail (-1) g, p.v g)).1 0 * SR) +
               p.s.normal (-1) g 1 * SR * ((z - p.E) 1 * SR - (offset p (p.s.rail (-1) g, p.v g)).1 1 * SR)) < 0 at h0
          linarith [h0, heq_det]
        exact neg_of_mul_neg_right hneg (by positivity)
      by_cases b1 : g ≤ -0.36847
      · exact hchk_one (j := 12) (a := -37260000) (b := -36847000) (wl := 78620773035324648543) (wh := 78832319415771290224) (by decide) (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
      by_cases b2 : g ≤ -0.354215
      · exact hchk_one (j := 13) (a := -36847000) (b := -35421500) (wl := 78831726685613708097) (wh := 79544589031471745903) (by decide) (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
      by_cases b3 : g ≤ -0.33996
      · exact hchk_one (j := 13) (a := -35421500) (b := -33996000) (wl := 79544589030983988022) (wh := 80238563562753405549) (by decide) (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
      by_cases b4 : g ≤ -0.333295
      · exact hchk_one (j := 14) (a := -33996000) (b := -33329500) (wl := 80236677984207960872) (wh := 80553359000773330801) (by decide) (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
      by_cases b5 : g ≤ -0.32663
      · exact hchk_one (j := 14) (a := -33329500) (b := -32663000) (wl := 80553359000088657579) (wh := 80865741762538492259) (by decide) (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
      by_cases b6 : g ≤ -0.3232975
      · exact hchk_one (j := 14) (a := -32663000) (b := -32329750) (wl := 80865741761968830208) (wh := 81020414515042602856) (by decide) (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
      by_cases b7 : g ≤ -0.319965
      · exact hchk_one (j := 14) (a := -32329750) (b := -31996500) (wl := 81020273598767372783) (wh := 81174065626898359322) (by decide) (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
      by_cases b8 : g ≤ -0.31829875
      · exact hchk_one (j := 14) (a := -31996500) (b := -31829875) (wl := 81173815378674914892) (wh := 81250393351518691000) (by decide) (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
      by_cases b9 : g ≤ -0.3166325
      · exact hchk_one (j := 14) (a := -31829875) (b := -31663250) (wl := 81250178810014806308) (wh := 81326545714518431547) (by decide) (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
      by_cases b10 : g ≤ -0.31496625
      · exact hchk_one (j := 14) (a := -31663250) (b := -31496625) (wl := 81326283784719020223) (wh := 81402440374382598608) (by decide) (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
      by_cases b11 : g ≤ -0.31413313
      · exact hchk_one (j := 14) (a := -31496625) (b := -31413313) (wl := 81402208625437448488) (wh := 81440208068598976861) (by decide) (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
      by_cases b12 : g ≤ -0.31371657
      · exact hchk_one (j := 14) (a := -31413313) (b := -31371657) (wl := 81440083412844351467) (wh := 81459063518431277632) (by decide) (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
      by_cases b13 : g ≤ -0.31350829
      · exact hchk_one (j := 14) (a := -31371657) (b := -31350829) (wl := 81458999000398438106) (wh := 81468484154342737146) (by decide) (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
      by_cases b14 : g ≤ -0.31340415
      · exact hchk_one (j := 14) (a := -31350829) (b := -31340415) (wl := 81468451348244648473) (wh := 81473192701348434757) (by decide) (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))
      · exact hchk_one (j := 14) (a := -31340415) (b := -31330000) (wl := 81473170647202052045) (wh := 81477911639586461587) (by decide) (segGIv_mem (by norm_num; linarith) (by norm_num; linarith))

/-! ## 第 9 部分：主定理汇总与公理审计 -/

lemma coeffU_lin_bound (p : Plan) {l : ℕ} (hl : 2 ≤ l) :
    0 ≤ coeffU l ∧ coeffU l ≤ 0.34618 + 0.65 * (w0 p * ((1.18 : ℝ) ^ l)⁻¹) := by
  by_cases h46 : l < 46
  · have hm := List.all_eq_true.mp checkCoeffU_lin_ok (l - 2) (by simp [List.mem_range]; omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    have hl_eq : l - 2 + 2 = l := by omega
    rw [hl_eq] at hm
    constructor
    · rw [valU l, scaledReal]; exact div_nonneg (by exact_mod_cast hm.1) (by norm_num)
    · have hw : (0.011052 : ℝ) ≤ w0 p := (w0_bounds p).1.le
      have hr := ratio_ok l
      have hm11 : ((Beam.milli 11052).div (Iv.ofIntScaled (1000 * S))).mem (0.011052 : ℝ) := by
        have h1 : (Beam.milli 11052).mem (11.052 : ℝ) := by norm_num [Beam.milli, Iv.mem, Iv.ofIntScaled, SR, S]
        have h2 : (Iv.ofIntScaled (1000 * S)).mem (1000 : ℝ) := by norm_num [Iv.mem, Iv.ofIntScaled, SR, S]
        convert Iv.mem_div_of_pos (by decide) h1 h2 using 1; norm_num
      have htm := Iv.mem_mul hm11 hr
      have hub := Iv.mem_add (show (Iv.ofIntScaled 34618000000000000000).mem (0.34618 : ℝ) by
        norm_num [Iv.mem, Iv.ofIntScaled, SR, S])
        (Iv.mem_mul (show (Iv.ofIntScaled 65000000000000000000).mem (0.65 : ℝ) by
          norm_num [Iv.mem, Iv.ofIntScaled, SR, S]) htm)
      have hz : coeffU l ≤ 0.34618 + 0.65 * (0.011052 * ((1.18 : ℝ) ^ l)⁻¹) := by
        rw [valU l, scaledReal]
        have hcast : ((intscoeffU.getD (min l 45) 0 * 100 : ℤ) : ℝ) / SR ≤
            (((Iv.ofIntScaled 34618000000000000000).add
              ((Iv.ofIntScaled 65000000000000000000).mul
                (((Beam.milli 11052).div (Iv.ofIntScaled (1000 * S))).mul (ratioB l)))).lo : ℝ) / SR :=
          div_le_div_of_nonneg_right (by exact_mod_cast hm.2) SR_pos.le
        have heq : (intscoeffU.getD (min l 45) 0 : ℝ) / ((10 ^ 18 : ℤ) : ℝ) =
            ((intscoeffU.getD (min l 45) 0 * 100 : ℤ) : ℝ) / SR := by
          push_cast; norm_num [SR, S]; ring
        rw [heq]; exact hcast.trans hub.1
      nlinarith [show (0 : ℝ) ≤ ((1.18 : ℝ) ^ l)⁻¹ by positivity]
  · rw [valU l, min_eq_right (by omega : 45 ≤ l)]
    have hz : intscoeffU.getD 45 0 = 333023440261762000 := by decide
    have hval : scaledReal (intscoeffU.getD 45 0) = 0.333023440261762 := by
      rw [hz, scaledReal]; norm_num
    rw [hval]
    have ht_nn : 0 ≤ w0 p * ((1.18 : ℝ) ^ l)⁻¹ := by positivity [((w0_bounds p).1)]
    exact ⟨by norm_num, by linarith⟩

lemma coeffR0_lin_bound (p : Plan) {l : ℕ} (hl : 3 ≤ l) :
    0 ≤ coeffR0 l ∧ coeffR0 l ≤ 0.34618 + 0.65 * (w0 p * ((1.18 : ℝ) ^ l)⁻¹) := by
  by_cases h46 : l < 46
  · have hm := List.all_eq_true.mp checkCoeffR0_lin_ok (l - 3) (by simp [List.mem_range]; omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    have hl_eq : l - 3 + 3 = l := by omega
    rw [hl_eq] at hm
    constructor
    · rw [valR0 l, scaledReal]; exact div_nonneg (by exact_mod_cast hm.1) (by norm_num)
    · have hw : (0.011052 : ℝ) ≤ w0 p := (w0_bounds p).1.le
      have hr := ratio_ok l
      have hm11 : ((Beam.milli 11052).div (Iv.ofIntScaled (1000 * S))).mem (0.011052 : ℝ) := by
        have h1 : (Beam.milli 11052).mem (11.052 : ℝ) := by norm_num [Beam.milli, Iv.mem, Iv.ofIntScaled, SR, S]
        have h2 : (Iv.ofIntScaled (1000 * S)).mem (1000 : ℝ) := by norm_num [Iv.mem, Iv.ofIntScaled, SR, S]
        convert Iv.mem_div_of_pos (by decide) h1 h2 using 1; norm_num
      have htm := Iv.mem_mul hm11 hr
      have hub := Iv.mem_add (show (Iv.ofIntScaled 34618000000000000000).mem (0.34618 : ℝ) by
        norm_num [Iv.mem, Iv.ofIntScaled, SR, S])
        (Iv.mem_mul (show (Iv.ofIntScaled 65000000000000000000).mem (0.65 : ℝ) by
          norm_num [Iv.mem, Iv.ofIntScaled, SR, S]) htm)
      have hz : coeffR0 l ≤ 0.34618 + 0.65 * (0.011052 * ((1.18 : ℝ) ^ l)⁻¹) := by
        rw [valR0 l, scaledReal]
        have hcast : ((intscoeffR0.getD (min l 45) 0 * 100 : ℤ) : ℝ) / SR ≤
            (((Iv.ofIntScaled 34618000000000000000).add
              ((Iv.ofIntScaled 65000000000000000000).mul
                (((Beam.milli 11052).div (Iv.ofIntScaled (1000 * S))).mul (ratioB l)))).lo : ℝ) / SR :=
          div_le_div_of_nonneg_right (by exact_mod_cast hm.2) SR_pos.le
        have heq : (intscoeffR0.getD (min l 45) 0 : ℝ) / ((10 ^ 18 : ℤ) : ℝ) =
            ((intscoeffR0.getD (min l 45) 0 * 100 : ℤ) : ℝ) / SR := by
          push_cast; norm_num [SR, S]; ring
        rw [heq]; exact hcast.trans hub.1
      nlinarith [show (0 : ℝ) ≤ ((1.18 : ℝ) ^ l)⁻¹ by positivity]
  · rw [valR0 l, min_eq_right (by omega : 45 ≤ l)]
    have hz : intscoeffR0.getD 45 0 = 333023478122777770 := by decide
    have hval : scaledReal (intscoeffR0.getD 45 0) = 0.33302347812277777 := by
      rw [hz, scaledReal]; norm_num
    rw [hval]
    have ht_nn : 0 ≤ w0 p * ((1.18 : ℝ) ^ l)⁻¹ := by positivity [((w0_bounds p).1)]
    exact ⟨by norm_num, by linarith⟩

theorem tiles_lower_short_ray_tail (p : Plan) {W : Set P} {σ : ℕ → ℝ} {l₀ : ℕ}
    (hl0 : 1 ≤ l₀)
    (hlow : ∀ u ∈ Icc p.H p.G, p.s.rail (-1) u ∈ W)
    (hup : ∀ u ∈ Icc p.H p.G, p.s.rail 1 u ∈ W)
    (hray : ∀ l, guardRayPt p.bot (-0.938) (w0 p) 1.18 l ∈ W)
    (hσ : ∀ l, l₀ ≤ l → 0 ≤ σ l ∧ σ l ≤ 0.34618 + 0.65 * (w0 p * ((1.18 : ℝ) ^ l)⁻¹))
    (hmid : p.s.rail (-1) (-0.353 : ℝ) ∈ W) :
    ∀ x ∈ p.lower p.H, ∀ l, l₀ ≤ l →
      |((guard p.botSite (-0.938) (w0 p) σ l).2) - x.2| ≤
        dist x.1 (guard p.botSite (-0.938) (w0 p) σ l).1 ∨
      ∀ s v, ¬ Support W x.1 (guard p.botSite (-0.938) (w0 p) σ l).1 s v := by
  rintro _ ⟨g, hg, rfl⟩ l hl
  have hw := w0_bounds p
  let t := w0 p * ((1.18 : ℝ) ^ l)⁻¹
  have ht_pos : 0 < t := by positivity [hw.1]
  have ht_hi : t ≤ 0.010 := by
    have hpow : (1.18 : ℝ) ≤ (1.18 : ℝ) ^ l := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1.18) (show 1 ≤ l by omega)
    have h1 : t ≤ w0 p / 1.18 := by
      change w0 p * ((1.18 : ℝ) ^ l)⁻¹ ≤ w0 p / 1.18; rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hpow) (by linarith [hw.1])
    have h2 : w0 p / 1.18 ≤ 0.010 := by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1.18)]; linarith [hw.2]
    exact h1.trans h2
  have ht_le_w0 : t ≤ w0 p := mul_le_of_le_one_right (by linarith [hw.1])
    (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1.18)))
  rcases hg.1.eq_or_lt with rfl | hH_lt
  · right
    exact lower_short_endpoint_H_no_support p ht_pos.le ht_le_w0 (hup p.H ⟨le_rfl, hHG_le p⟩) hmid
  · rcases hg.2.eq_or_lt with rfl | hlt_G
    · left
      have hσ_abs : |σ l| ≤ 1 := by
        rw [abs_of_nonneg (hσ l hl).1]
        have := (hσ l hl).2
        linarith [show t = w0 p * ((1.18 : ℝ) ^ l)⁻¹ from rfl, ht_hi]
      exact lower_short_anchor_G p (by linarith [hw.1]) hσ_abs
    · have hprev_eq : p.bot + (1.18 * t) • rayDir = guardRayPt p.bot (-0.938) (w0 p) 1.18 (l - 1) := by
        unfold guardRayPt rayDir; congr 2
        have hl1 : l = (l - 1) + 1 := by omega
        change 1.18 * (w0 p * ((1.18 : ℝ) ^ l)⁻¹) = w0 p * ((1.18 : ℝ) ^ (l - 1))⁻¹
        conv_lhs => rw [hl1, pow_succ]
        field_simp
      exact lower_short_ray_step_linear p ⟨hH_lt, hlt_G⟩ ht_pos ht_hi (hσ l hl).1 (hσ l hl).2 hlow (hup g hg)
        (by rw [hprev_eq]; exact hray (l - 1))

/-- **主定理 1（Bonus 完全闭合）**：`Tiles p.built p.pool p.rr0 (p.rep 2 '' p.lower p.H)`！ -/
theorem tiles_rr0_rep2_lower_short_pool (p : Plan) :
    Tiles p.built p.pool p.rr0 (p.rep 2 '' p.lower p.H) := by
  let W : Set P := p.pt 2 ⁻¹' p.pool
  have hW_img : p.pt 2 '' W ⊆ p.pool := image_preimage_subset _ _
  have hlow : ∀ u ∈ Icc p.H p.G, p.s.rail (-1) u ∈ W := by
    intro u hu
    change p.pt 2 (p.s.rail (-1) u) ∈ p.pool
    exact Or.inl (mem_iUnion.mpr ⟨1, (p.rep 1 (p.s.rail (-1) u, p.v u)).1,
      ⟨p.rep 1 (p.s.rail (-1) u, p.v u), Or.inl (Or.inr ⟨(p.s.rail (-1) u, p.v u), Or.inr ⟨u, hu, rfl⟩, rfl⟩), rfl⟩, rfl⟩)
  have hup : ∀ u ∈ Icc p.H p.G, p.s.rail 1 u ∈ W := by
    intro u hu
    change p.pt 2 (p.s.rail 1 u) ∈ p.pool
    exact Or.inl (mem_iUnion.mpr ⟨1, (p.rep 1 (p.s.rail 1 u, p.u u)).1,
      ⟨p.rep 1 (p.s.rail 1 u, p.u u), Or.inl (Or.inr ⟨(p.s.rail 1 u, p.u u), Or.inl ⟨u, hu, rfl⟩, rfl⟩), rfl⟩, rfl⟩)
  have hray : ∀ l, guardRayPt p.bot (-0.938) (w0 p) 1.18 l ∈ W := by
    intro l
    have heq : p.pt 2 (guardRayPt p.bot (-0.938) (w0 p) 1.18 l) = (Layer20.guard (p.rep 2 p.botSite) (-0.938) (0.02 * p.m) coeffR0 l).1 := by
      unfold guardRayPt Layer20.guard
      change simIter p.E p.k 2 (p.bot + (w0 p * ((1.18 : ℝ) ^ l)⁻¹) • unitVec (-0.938)) =
        simIter p.E p.k 2 p.bot + (0.02 * p.m * ((1.18 : ℝ) ^ l)⁻¹) • unitVec (-0.938)
      rw [simIter2_add_smul]; congr 2; unfold w0
      have hk0 : p.k ≠ 0 := p.pars.hk_pos.ne'
      field_simp [hk0] <;> ring
    change p.pt 2 _ ∈ p.pool; rw [heq]
    have hrr : Layer20.guard (p.rep 2 p.botSite) (-0.938) (0.02 * p.m) coeffR0 l ∈ p.rr0 :=
      Or.inr ⟨l, rfl⟩
    exact Or.inl (mem_iUnion.mpr ⟨0, (Layer20.guard (p.rep 2 p.botSite) (-0.938) (0.02 * p.m) coeffR0 l).1,
      ⟨Layer20.guard (p.rep 2 p.botSite) (-0.938) (0.02 * p.m) coeffR0 l, Or.inr (Or.inl (Or.inr hrr)), rfl⟩, rfl⟩)
  have hmid : p.s.rail (-1) (-0.353 : ℝ) ∈ W :=
    hlow (-0.353) ⟨by linarith [(intervalH_bounds p).2], by linarith [(intervalG_bounds p).1]⟩
  rw [← rep2_image_ray_eq_rr0 p]
  rintro _ ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
  have hcore : |y.2 - x.2| ≤ dist x.1 y.1 ∨ ∀ s v, ¬ Support W x.1 y.1 s v := by
    rcases hx with ⟨g, hg, rfl⟩
    rcases hy with rfl | ⟨l, rfl⟩
    · rcases hg.1.eq_or_lt with rfl | hH_lt
      · right
        have hbot_eq : p.botSite.1 = p.bot + (0 : ℝ) • rayDir := by simp [Plan.botSite, Plan.bot]
        rw [hbot_eq]
        exact lower_short_endpoint_H_no_support p le_rfl (by linarith [(w0_bounds p).1]) (hup p.H ⟨le_rfl, hHG_le p⟩) hmid
      · rcases hg.2.eq_or_lt with rfl | hlt_G
        · left; dsimp only [Plan.botSite, Plan.bot]; simp
        · right
          intro s v hsup
          exact DT.Lean23H.no_support_lower_any_interior_on_Icc p p.pars.hXH le_rfl hlow
            (fun u hu => hup u (Ioo_subset_Icc_self hu)) hg ⟨hHG_le p, le_rfl⟩ hlt_G.ne
            (Or.inl ⟨hH_lt, hlt_G⟩) hsup
    · match l with
      | 0 => left; exact agrees_lower_short_R0_l0 p hg
      | 1 =>
        have hw := w0_bounds p
        let t := w0 p * ((1.18 : ℝ) ^ 1)⁻¹
        have ht_pos : 0 < t := by positivity [hw.1]
        have ht_hi : t ≤ 0.010 := by dsimp only [t]; rw [pow_one]; linarith [hw.2]
        have ht_le_w0 : t ≤ w0 p := by dsimp only [t]; rw [pow_one]; linarith [hw.1]
        rcases hg.1.eq_or_lt with rfl | hH_lt
        · right; exact lower_short_endpoint_H_no_support p ht_pos.le ht_le_w0 (hup p.H ⟨le_rfl, hHG_le p⟩) hmid
        · rcases hg.2.eq_or_lt with rfl | hlt_G
          · left
            have hsig : |coeffR0 1| ≤ 1 := by rw [valR0 1]; norm_num [intscoeffR0, intscoeffR0_0, scaledReal]
            exact lower_short_anchor_G p (by linarith [hw.1]) hsig
          · have hprev_eq : p.bot + (1.18 * t) • rayDir = guardRayPt p.bot (-0.938) (w0 p) 1.18 0 := by
              unfold guardRayPt rayDir; congr 2; dsimp only [t]; rw [pow_one, pow_zero, inv_one, mul_one]; field_simp
            have hsig : 0 ≤ coeffR0 1 ∧ coeffR0 1 ≤ 0.284 := by rw [valR0 1]; norm_num [intscoeffR0, intscoeffR0_0, scaledReal]
            exact lower_short_ray_step_small_sigma p ⟨hH_lt, hlt_G⟩ ht_pos ht_hi hsig.1 hsig.2 hlow (hup g hg) (by rw [hprev_eq]; exact hray 0)
      | 2 =>
        have hw := w0_bounds p
        let t := w0 p * ((1.18 : ℝ) ^ 2)⁻¹
        have ht_pos : 0 < t := by positivity [hw.1]
        have ht_hi : t ≤ 0.010 := by dsimp only [t]; norm_num; linarith [hw.2]
        have ht_le_w0 : t ≤ w0 p := by dsimp only [t]; norm_num; linarith [hw.1]
        rcases hg.1.eq_or_lt with rfl | hH_lt
        · right; exact lower_short_endpoint_H_no_support p ht_pos.le ht_le_w0 (hup p.H ⟨le_rfl, hHG_le p⟩) hmid
        · rcases hg.2.eq_or_lt with rfl | hlt_G
          · left
            have hsig : |coeffR0 2| ≤ 1 := by rw [valR0 2]; norm_num [intscoeffR0, intscoeffR0_0, scaledReal]
            exact lower_short_anchor_G p (by linarith [hw.1]) hsig
          · have hprev_eq : p.bot + (1.18 * t) • rayDir = guardRayPt p.bot (-0.938) (w0 p) 1.18 1 := by
              unfold guardRayPt rayDir; congr 2; dsimp only [t]; field_simp
            have hsig : 0 ≤ coeffR0 2 ∧ coeffR0 2 ≤ 0.284 := by rw [valR0 2]; norm_num [intscoeffR0, intscoeffR0_0, scaledReal]
            exact lower_short_ray_step_small_sigma p ⟨hH_lt, hlt_G⟩ ht_pos ht_hi hsig.1 hsig.2 hlow (hup g hg) (by rw [hprev_eq]; exact hray 1)
      | k + 3 =>
        have hw := w0_bounds p
        let l := k + 3
        let t := w0 p * ((1.18 : ℝ) ^ l)⁻¹
        have ht_pos : 0 < t := by positivity [hw.1]
        have hpow : (1.18 : ℝ) ≤ (1.18 : ℝ) ^ l := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1.18) (by omega : 1 ≤ l)
        have ht_hi : t ≤ 0.010 := by
          have h1 : t ≤ w0 p / 1.18 := by
            change w0 p * ((1.18 : ℝ) ^ l)⁻¹ ≤ w0 p / 1.18; rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hpow) (by linarith [hw.1])
          have h2 : w0 p / 1.18 ≤ 0.010 := by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1.18)]; linarith [hw.2]
          exact h1.trans h2
        have ht_le_w0 : t ≤ w0 p := mul_le_of_le_one_right (by linarith [hw.1])
          (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1.18)))
        rcases hg.1.eq_or_lt with rfl | hH_lt
        · right; exact lower_short_endpoint_H_no_support p ht_pos.le ht_le_w0 (hup p.H ⟨le_rfl, hHG_le p⟩) hmid
        · rcases hg.2.eq_or_lt with rfl | hlt_G
          · left
            have hsig := coeffR0_lin_bound p (l := l) (by omega)
            have habs : |coeffR0 l| ≤ 1 := by
              rw [abs_of_nonneg hsig.1]
              have := hsig.2
              linarith [show t = w0 p * ((1.18 : ℝ) ^ l)⁻¹ from rfl, ht_hi]
            exact lower_short_anchor_G p (by linarith [hw.1]) habs
          · have hprev_eq : p.bot + (1.18 * t) • rayDir = guardRayPt p.bot (-0.938) (w0 p) 1.18 (k + 2) := by
              unfold guardRayPt rayDir; congr 2
              dsimp only [t, l]
              rw [show k + 3 = (k + 2) + 1 by omega, pow_succ]; field_simp
            have hsig := coeffR0_lin_bound p (l := l) (by omega)
            exact lower_short_ray_step_linear p ⟨hH_lt, hlt_G⟩ ht_pos ht_hi hsig.1 hsig.2 hlow (hup g hg) (by rw [hprev_eq]; exact hray (k + 2))
  exact agrees_rep_of_label_or_no_support p 2 hW_img (by
    rcases hcore with hle | hno
    · exact Or.inl (by rwa [abs_sub_comm, dist_comm])
    · exact Or.inr (fun s v hsup => hno s v (support_swap hsup)))

/-- **主定理 2（任务 T 完全闭合）**：`Tiles p.built p.built.K p.ru (p.rep 1 '' p.lower p.H)`！ -/
theorem tiles_ru_rep1_lower_short_K (p : Plan) :
    Tiles p.built p.built.K p.ru (p.rep 1 '' p.lower p.H) := by
  let W : Set P := p.pt 1 ⁻¹' p.built.K
  have hW_img : p.pt 1 '' W ⊆ p.built.K := image_preimage_subset _ _
  have hlow : ∀ u ∈ Icc p.H p.G, p.s.rail (-1) u ∈ W := by
    intro u hu
    change p.pt 1 (p.s.rail (-1) u) ∈ p.built.K
    exact pool_subset_K p (Or.inl (mem_iUnion.mpr ⟨0, (p.rep 1 (p.s.rail (-1) u, p.v u)).1,
      ⟨p.rep 1 (p.s.rail (-1) u, p.v u), Or.inl (Or.inr ⟨(p.s.rail (-1) u, p.v u), Or.inr ⟨u, hu, rfl⟩, rfl⟩), rfl⟩, rfl⟩))
  have hup : ∀ u ∈ Icc p.H p.G, p.s.rail 1 u ∈ W := by
    intro u hu
    change p.pt 1 (p.s.rail 1 u) ∈ p.built.K
    exact pool_subset_K p (Or.inl (mem_iUnion.mpr ⟨0, (p.rep 1 (p.s.rail 1 u, p.u u)).1,
      ⟨p.rep 1 (p.s.rail 1 u, p.u u), Or.inl (Or.inr ⟨(p.s.rail 1 u, p.u u), Or.inl ⟨u, hu, rfl⟩, rfl⟩), rfl⟩, rfl⟩))
  have hray : ∀ l, guardRayPt p.bot (-0.938) (w0 p) 1.18 l ∈ W := by
    intro l
    have heq : p.pt 1 (guardRayPt p.bot (-0.938) (w0 p) 1.18 l) = (Layer20.guard (p.rep 1 p.botSite) 0.938 (0.02 * p.m / p.k) coeffU l).1 := by
      unfold guardRayPt Layer20.guard
      change simIter p.E p.k 1 (p.bot + (w0 p * ((1.18 : ℝ) ^ l)⁻¹) • unitVec (-0.938)) =
        simIter p.E p.k 1 p.bot + (0.02 * p.m / p.k * ((1.18 : ℝ) ^ l)⁻¹) • unitVec 0.938
      rw [simIter1_add_smul, conjY_unitVec, show -(-0.938 : ℝ) = 0.938 by norm_num]
      congr 2; unfold w0; field_simp [p.pars.hk_pos.ne']
    change p.pt 1 _ ∈ p.built.K; rw [heq]
    have hru : Layer20.guard (p.rep 1 p.botSite) 0.938 (0.02 * p.m / p.k) coeffU l ∈ p.ru :=
      Or.inr ⟨l, rfl⟩
    exact Or.inl (Or.inl (Or.inl ⟨_, Or.inr (Or.inr hru), rfl⟩))
  have hmid : p.s.rail (-1) (-0.353 : ℝ) ∈ W :=
    hlow (-0.353) ⟨by linarith [(intervalH_bounds p).2], by linarith [(intervalG_bounds p).1]⟩
  rw [← rep1_image_ray_eq_ru p]
  rintro _ ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
  have hcore : |y.2 - x.2| ≤ dist x.1 y.1 ∨ ∀ s v, ¬ Support W x.1 y.1 s v := by
    rcases hx with ⟨g, hg, rfl⟩
    rcases hy with rfl | ⟨l, rfl⟩
    · rcases hg.1.eq_or_lt with rfl | hH_lt
      · right
        have hbot_eq : p.botSite.1 = p.bot + (0 : ℝ) • rayDir := by simp [Plan.botSite, Plan.bot]
        rw [hbot_eq]
        exact lower_short_endpoint_H_no_support p le_rfl (by linarith [(w0_bounds p).1]) (hup p.H ⟨le_rfl, hHG_le p⟩) hmid
      · rcases hg.2.eq_or_lt with rfl | hlt_G
        · left; dsimp only [Plan.botSite, Plan.bot]; simp
        · right
          intro s v hsup
          exact DT.Lean23H.no_support_lower_any_interior_on_Icc p p.pars.hXH le_rfl hlow
            (fun u hu => hup u (Ioo_subset_Icc_self hu)) hg ⟨hHG_le p, le_rfl⟩ hlt_G.ne
            (Or.inl ⟨hH_lt, hlt_G⟩) hsup
    · match l with
      | 0 =>
        have hw := w0_bounds p
        rcases hg.1.eq_or_lt with rfl | hH_lt
        · right; exact lower_short_endpoint_H_no_support p (by linarith [hw.1]) (by linarith) (hup p.H ⟨le_rfl, hHG_le p⟩) hmid
        · rcases hg.2.eq_or_lt with rfl | hlt_G
          · left
            have hsig : |coeffU 0| ≤ 1 := by rw [valU 0]; norm_num [intscoeffU, intscoeffU_0, scaledReal]
            exact lower_short_anchor_G p (by linarith [hw.1]) hsig
          · exact agrees_lower_short_U_l0 p ⟨hH_lt, hlt_G⟩ hlow (hup g hg) (Subset.refl _)
      | 1 =>
        have hw := w0_bounds p
        let t := w0 p * ((1.18 : ℝ) ^ 1)⁻¹
        have ht_pos : 0 < t := by positivity [hw.1]
        have ht_hi : t ≤ 0.010 := by dsimp only [t]; rw [pow_one]; linarith [hw.2]
        have ht_le_w0 : t ≤ w0 p := by dsimp only [t]; rw [pow_one]; linarith [hw.1]
        rcases hg.1.eq_or_lt with rfl | hH_lt
        · right; exact lower_short_endpoint_H_no_support p ht_pos.le ht_le_w0 (hup p.H ⟨le_rfl, hHG_le p⟩) hmid
        · rcases hg.2.eq_or_lt with rfl | hlt_G
          · left
            have hsig : |coeffU 1| ≤ 1 := by rw [valU 1]; norm_num [intscoeffU, intscoeffU_0, scaledReal]
            exact lower_short_anchor_G p (by linarith [hw.1]) hsig
          · have hprev_eq : p.bot + (1.18 * t) • rayDir = guardRayPt p.bot (-0.938) (w0 p) 1.18 0 := by
              unfold guardRayPt rayDir; congr 2; dsimp only [t]; rw [pow_one, pow_zero, inv_one, mul_one]; field_simp
            have hsig : 0 ≤ coeffU 1 ∧ coeffU 1 ≤ 0.284 := by rw [valU 1]; norm_num [intscoeffU, intscoeffU_0, scaledReal]
            exact lower_short_ray_step_small_sigma p ⟨hH_lt, hlt_G⟩ ht_pos ht_hi hsig.1 hsig.2 hlow (hup g hg) (by rw [hprev_eq]; exact hray 0)
      | k + 2 =>
        have hw := w0_bounds p
        let l := k + 2
        let t := w0 p * ((1.18 : ℝ) ^ l)⁻¹
        have ht_pos : 0 < t := by positivity [hw.1]
        have hpow : (1.18 : ℝ) ≤ (1.18 : ℝ) ^ l := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 1.18) (by omega : 1 ≤ l)
        have ht_hi : t ≤ 0.010 := by
          have h1 : t ≤ w0 p / 1.18 := by
            change w0 p * ((1.18 : ℝ) ^ l)⁻¹ ≤ w0 p / 1.18; rw [div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hpow) (by linarith [hw.1])
          have h2 : w0 p / 1.18 ≤ 0.010 := by rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1.18)]; linarith [hw.2]
          exact h1.trans h2
        have ht_le_w0 : t ≤ w0 p := mul_le_of_le_one_right (by linarith [hw.1])
          (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 1.18)))
        rcases hg.1.eq_or_lt with rfl | hH_lt
        · right; exact lower_short_endpoint_H_no_support p ht_pos.le ht_le_w0 (hup p.H ⟨le_rfl, hHG_le p⟩) hmid
        · rcases hg.2.eq_or_lt with rfl | hlt_G
          · left
            have hsig := coeffU_lin_bound p (l := l) (by omega)
            have habs : |coeffU l| ≤ 1 := by
              rw [abs_of_nonneg hsig.1]
              have := hsig.2
              linarith [show t = w0 p * ((1.18 : ℝ) ^ l)⁻¹ from rfl, ht_hi]
            exact lower_short_anchor_G p (by linarith [hw.1]) habs
          · have hprev_eq : p.bot + (1.18 * t) • rayDir = guardRayPt p.bot (-0.938) (w0 p) 1.18 (k + 1) := by
              unfold guardRayPt rayDir; congr 2
              dsimp only [t, l]
              rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; field_simp
            have hsig := coeffU_lin_bound p (l := l) (by omega)
            exact lower_short_ray_step_linear p ⟨hH_lt, hlt_G⟩ ht_pos ht_hi hsig.1 hsig.2 hlow (hup g hg) (by rw [hprev_eq]; exact hray (k + 1))
  exact agrees_rep_of_label_or_no_support p 1 hW_img (by
    rcases hcore with hle | hno
    · exact Or.inl (by rwa [abs_sub_comm, dist_comm])
    · exact Or.inr (fun s v hsup => hno s v (support_swap hsup)))

/-! ## 公理审计 -/

#print axioms rep1_image_ray_eq_ru
#print axioms rep2_image_ray_eq_rr0
#print axioms w0_bounds
#print axioms short_lower_curv_bounds
#print axioms near_G_curv_bounds
#print axioms delta0_bounds
#print axioms short_lower_angle_and_ndot
#print axioms lower_short_endpoint_H_no_support
#print axioms agrees_lower_short_R0_l0
#print axioms agrees_lower_short_U_l0
#print axioms lower_short_ray_step_linear
#print axioms tiles_lower_short_ray_tail
#print axioms tiles_rr0_rep2_lower_short_pool
#print axioms tiles_ru_rep1_lower_short_K

end
end DT.SolvedT25
