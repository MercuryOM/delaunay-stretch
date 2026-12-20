import Angle21
open Real Set Filter Topology DT.Lean17J DT.Lean17J.Data DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Lean20E DT.Lean18J DT.Anchored19
namespace DT.Outer21
noncomputable section


variable {U X z : ℝ} {x : ℝ → ℝ}
set_option maxRecDepth 4096

lemma right_input (a : Central U X x) : x (-0.283) ≤ 0.57 := by
  let c := Radial21.readSeg 15
  have val : ((c.m : ℝ)/SR) = -0.297195 := by
    change Radial21.ctr 15 = _
    rw [Radial21.ctr_eq (by decide)];norm_num
  have m : -0.283 ∈ Icc (max (-X) (((c.m - segWZ : ℤ):ℝ)/SR))
      (min (-0.283:ℝ) (((c.m+segWZ:ℤ):ℝ)/SR)) := by
    rw [mem_Icc,max_le_iff,le_min_iff]
    push_cast
    rw [sub_div,add_div,val,show (segWZ:ℝ)/SR = 0.014255 from Radial21.w_eq]
    exact ⟨⟨by linarith [(DT.dottie_X_bounds a.hx a.eq).1],by norm_num⟩,le_rfl,by norm_num⟩
  have h := (ode_x_tight_enclosure a.u a.hx a.eq a.ix a.init rfl a.ode 15 c
    (Radial21.series (by decide)) _ m).2
  have j : (Iv.ofIntScaled 1419500000000000000).mem (-0.283-(c.m:ℝ)/SR) := by
    rw [val];norm_num [Iv.mem,Iv.ofIntScaled,SR,S]
  have r := mem_evalZIv c.pHi _ j
  have v : (evalZIv c.pHi (Iv.ofIntScaled 1419500000000000000)).hi ≤ 57000000000000000000 := by
    unfold c;decide
  refine h.trans (r.2.trans (le_trans (div_le_div_of_nonneg_right
    (show ((evalZIv c.pHi (Iv.ofIntScaled 1419500000000000000)).hi:ℝ) ≤ 57000000000000000000 by
      exact_mod_cast v) SR_pos.le) ?_))
  norm_num [SR,S]

lemma neg_side (b : Branch U X x) (m : z ∈ Icc (-0.283:ℝ) 0) :
    odeR U z 0.57 < 0 := by
  obtain ⟨l,u,s⟩ := small_band b m
  have c := mul_le_of_le_one_right (show 0 ≤ U by linarith [(limits b).1]) (cos_le_one z)
  have n : 0 < 1-U*(0.57*cos z+sin z) := by linarith [(limits b).2]
  have d : odeDen U z 0.57 < 0 := by unfold odeDen;linarith
  exact div_neg_of_pos_of_neg (mul_pos (by norm_num) n) d

lemma value0 (b : Branch U X x) : x 0 ≤ 0.57 := by
  have k (z : ℝ) (h : z ∈ Icc (-0.283:ℝ) 0) : z ∈ interior ZDom := by
    rw [ZDom,interior_Icc];exact ⟨by linarith [h.1],by linarith [h.2]⟩
  exact ode_upper_strict_Icc (f:=odeR U) (q:=fun _ => 0.57) (q':=fun _ => 0)
    (right_input b.a) (fun z h => b.tr.ode _ (k z h)) (fun _ _ => hasDerivAt_const _ _)
    (fun _ m => neg_side b m) 0 ⟨by norm_num,le_rfl⟩

lemma pos_side (b : Branch U X x) {y : ℝ} (m : z ∈ Icc (0:ℝ) 0.502)
    (yl : 0.57 ≤ y) (yh : y ≤ 0.75) : odeR U z y < 0.35 := by
  obtain ⟨c,s,t⟩ := final_band b m
  have p : 0 ≤ y := by linarith
  have q : 0 ≤ 1-y^2 := by nlinarith
  have d : odeDen U z y < 0 := by
    unfold odeDen
    linarith only [yl,mul_le_mul_of_nonneg_right c p,mul_nonneg s q,
      mul_le_mul_of_nonneg_right yh p]
  unfold odeR
  rw [div_lt_iff_of_neg d]
  have v := mul_le_mul_of_nonneg_right c (mul_nonneg
    (show 0 ≤ 0.05+y^2 by positivity) p)
  have w := mul_le_mul_of_nonneg_right t q
  have h : 0 < 0.13+0.069*y-1.18*y^2+1.38*y^3 := by
    have t := sub_nonneg.mpr yl
    linarith only [t,pow_nonneg t 2,pow_nonneg t 3]
  unfold odeDen odeNum
  linarith only [h,v,w]

lemma valueR (b : Branch U X x) : x 0.502 ≤ 0.75 := by
  let q : ℝ → ℝ := fun z => 0.57+0.35*z
  have k (z : ℝ) (h : z ∈ Icc (0:ℝ) 0.502) : z ∈ interior ZDom := by
    rw [ZDom,interior_Icc];exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have d (z : ℝ) : HasDerivAt q 0.35 z := by
    simpa [q] using (((hasDerivAt_id' z).const_mul (0.35:ℝ)).const_add 0.57)
  have h := ode_upper_strict_Icc (f:=odeR U) (q:=q) (q':=fun _ => 0.35)
    (by simpa [q] using value0 b) (fun z h => b.tr.ode _ (k z h)) (fun g _ => d g)
    (fun g m => pos_side b m (by unfold q;linarith [m.1]) (by unfold q;linarith [m.2]))
    _ (show (0.502:ℝ) ∈ Icc 0 0.502 from ⟨by norm_num,le_rfl⟩)
  exact h.trans (by norm_num [q])

#print axioms valueR
end
end DT.Outer21
