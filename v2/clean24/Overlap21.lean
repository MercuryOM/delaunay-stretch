import Branch21
import Tracked21
open Real Set Filter Topology DT.Lean17J DT.Lean17J.Data DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Lean20E DT.Lean18J DT.Anchored19
namespace DT.Outer21
noncomputable section

def overlap := Icc (-0.739086:ℝ) (-0.739085)
variable {U X z : ℝ} {x : ℝ → ℝ}
lemma overlap_inside (h : z ∈ overlap) : z ∈ interior ZDom := by
  rw [ZDom,interior_Icc]
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

set_option maxRecDepth 8192 in
lemma tail_left (a : Central U X x) : 0.876836 ≤ x (-0.739085) := by
  have lim := dottie_X_tight a.hx a.eq
  norm_num [Iv.mem,XIv,XLoZ,XHiZ,SR,S] at lim
  let c := Radial21.readSeg 0
  have val : ((c.m : ℝ)/SR) = -0.724845 := by
    change Radial21.ctr 0 = _
    rw [Radial21.ctr_eq (by decide)];norm_num
  have m : -0.739085 ∈ Icc (max (-X) (((c.m - segWZ : ℤ):ℝ)/SR))
      (min (-0.283:ℝ) (((c.m+segWZ:ℤ):ℝ)/SR)) := by
    rw [mem_Icc,max_le_iff,le_min_iff]
    push_cast
    rw [sub_div,add_div,val,show (segWZ:ℝ)/SR = 0.014255 from Radial21.w_eq]
    exact ⟨⟨by linarith [lim.1],by norm_num⟩,by norm_num,by norm_num⟩
  have h := (ode_x_tight_enclosure a.u a.hx a.eq a.ix a.init rfl a.ode 0 c
    (Radial21.series (by decide)) _ m).1
  have j : (Iv.ofIntScaled (-1424000000000000000)).mem (-0.739085-(c.m:ℝ)/SR) := by
    rw [val];norm_num [Iv.mem,Iv.ofIntScaled,SR,S]
  have r := mem_evalZIv c.pLo _ j
  have v : (87683600000000000000 : ℤ) ≤ (evalZIv c.pLo (Iv.ofIntScaled (-1424000000000000000))).lo := by
    unfold c;decide
  have b : (87683600000000000000 : ℝ)/SR ≤ _ :=
    (div_le_div_of_nonneg_right (show (87683600000000000000:ℝ) ≤
      ((evalZIv c.pLo (Iv.ofIntScaled (-1424000000000000000))).lo:ℝ) by exact_mod_cast v) SR_pos.le).trans r.1
  exact le_trans (by norm_num [SR,S]) (b.trans h)

lemma lower_x (b : Branch U X x) (h : z ∈ overlap) : 0.876836 ≤ x z := by
  have d (q : ℝ) (j : q ∈ overlap) := b.tr.ode q (overlap_inside j)
  have dec : AntitoneOn x overlap := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun q j => (d q j).continuousAt.continuousWithinAt
    · exact fun q j => (d q (interior_subset j)).differentiableAt.differentiableWithinAt
    intro q j
    have k : q ∈ overlap := interior_subset j
    have t := interior_subset (overlap_inside k)
    rw [(d q k).deriv]
    have w := is_wide b.a.u
    unfold UWideLo UWideHi at w
    have up : 0 < U := by linarith [w.1]
    obtain ⟨x0,x1⟩ := b.tr.range q t
    have sn : sin q < -0.6 := by
      have r := sin_gt_sub_cube (show 0 < -q by linarith [k.2])
      rw [sin_neg] at r
      have a := pow_le_pow_left₀ (show 0 ≤ -q by linarith [k.2]) (show -q ≤ 0.75 by linarith [k.1]) 3
      linarith [k.2]
    have c : x q*cos q + sin q ≤ 0.4 := by linarith [mul_le_of_le_one_right x0 (cos_le_one q)]
    exact div_nonpos_of_nonneg_of_nonpos (mul_nonneg (by nlinarith)
      (show 0 ≤ 1-U*(x q*cos q+sin q) by linarith [mul_le_mul_of_nonneg_left c up.le,w.2])) (b.tr.den q t).le
  exact (tail_left b.a).trans (dec h ⟨by norm_num,le_rfl⟩ h.2)

lemma klb_from_overlap (b : Branch U X x) (h : z ∈ overlap) {s : OdeSegCert}
    (m : z ∈ Icc (qToR s.g0) (qToR s.g1)) (k : SegSound s) (v : segPoly s z ≤ 0.876836) :
    segKlb s z ≤ profile U x z := by
  have w := is_wide b.a.u
  obtain ⟨_,p,_,q,_,l⟩ := k.2.2 w m
  have a := interior_subset (overlap_inside h)
  have pos : 0 < 2 + U*sin z := by
    unfold UWideLo UWideHi at w
    linarith [mul_le_mul_of_nonneg_left (neg_one_le_sin z) (show 0 ≤ U by linarith [w.1]),w.2]
  exact l.trans (odeK0_mono_of_den_neg pos p (v.trans (lower_x b h)) (b.tr.range _ a).2 q (b.tr.den _ a))
#print axioms lower_x
end
end DT.Outer21
