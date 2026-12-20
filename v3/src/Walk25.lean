import Span25
import Lean24M
import Lean23M
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

noncomputable section

def Walk (f : ℝ → Site) (I : Set ℝ) := ∀ a ∈ I, ∀ b ∈ I, a ≤ b → Step (f a) (f b)
lemma walk_of {f : ℝ → P} {h : ℝ → ℝ} {a b : ℝ}
    (m : ∀ u ∈ Icc a b, ∃ v, HasDerivAt f v u ∧ HasDerivAt h ‖v‖ u) :
    Walk (fun t => (f t,h t)) (Icc a b) := by
  intro l hl r hr w
  let z := f r - f l
  let g := fun t => ‖z‖ * h t - ⟪z,f t⟫
  have der (t : ℝ) (k : t ∈ Icc a b) : ∃ d, HasDerivAt g d t ∧ 0 ≤ d := by
    obtain ⟨v,hf,hh⟩ := m t k
    have fg := (hasDerivAt_const t z).inner ℝ hf
    simp only [inner_zero_left,add_zero] at fg
    exact ⟨_,(hh.const_mul ‖z‖).sub fg,sub_nonneg.mpr ((le_abs_self _).trans (abs_real_inner_le_norm _ _))⟩
  have mono : MonotoneOn g (Icc a b) := by
    have diff : DifferentiableOn ℝ g (Icc a b) := by
      intro t k
      obtain ⟨v,d,_⟩ := der t k
      exact d.differentiableAt.differentiableWithinAt
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) diff.continuousOn
        (diff.mono interior_subset) (fun t k => ?_)
    obtain ⟨d,hf,hd⟩ := der t (interior_subset k)
    rwa [hf.deriv]
  have k := mono hl hr w
  have id : ⟪z,f r⟫ - ⟪z,f l⟫ = ‖z‖^2 := by
    rw [← inner_sub_right]
    exact real_inner_self_eq_norm_sq _
  have hn : 0 ≤ h r-h l := by
    let hh : MonotoneOn h (Icc a b) := by
      have diff : DifferentiableOn ℝ h (Icc a b) := fun t k =>
        (m t k).choose_spec.2.differentiableAt.differentiableWithinAt
      refine monotoneOn_of_deriv_nonneg (convex_Icc a b) diff.continuousOn
        (diff.mono interior_subset) (fun t ht => ?_)
      rw [(m t (interior_subset ht)).choose_spec.2.deriv]
      exact norm_nonneg _
    exact sub_nonneg.mpr (hh hl hr w)
  change dist (f l) (f r) ≤ h r-h l
  rw [dist_comm,dist_eq_norm]
  change ‖z‖ ≤ _
  rcases eq_or_lt_of_le (norm_nonneg z) with e|p
  · exact e.symm.le.trans hn
  apply le_of_mul_le_mul_left _ p
  unfold g at k
  linarith only [k,id]

lemma step_rep (p : Plan) (n : ℕ) {x y : Site} (h : Step x y) :
    Step (p.rep n x) (p.rep n y) := by
  change dist (simIter p.E p.k n x.1) (simIter p.E p.k n y.1) ≤
    labelIter p.L p.k n y.2 - labelIter p.L p.k n x.2
  rw [simIter_dist (k:=p.k) p.ideal.k.1.le]
  have eq : labelIter p.L p.k n y.2 - labelIter p.L p.k n x.2 = p.k^n * (y.2-x.2) := by
    rw [← sub_sub_sub_cancel_right _ _ p.L, labelIter_sub_fix, labelIter_sub_fix]
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg p.ideal.k.1.le _)
lemma central_walk (p : Plan) :
    Walk (fun t => (centralArcPt p.X t,centralArcLabel p.X t)) (Icc 0 1) := by
  apply walk_of (f:=centralArcPt p.X) (h:=centralArcLabel p.X)
  intro u _
  refine ⟨_,Lean15G.hasDerivAt_centralArcPt _ _,?_⟩
  rw [Lean15G.norm_centralArcPt_deriv p.ideal.sel.a.hx.1]
  simpa [centralArcLabel] using! (hasDerivAt_id' u).const_mul (2*p.X)
lemma turn_walk (p : Plan) :
    Walk (fun t => (switchArcPt p.O p.R t,switchArcLabel (p.v p.G) p.R p.G p.B t))
      (Icc p.low p.high) := by
  apply walk_of (f:=switchArcPt p.O p.R) (h:=switchArcLabel (p.v p.G) p.R p.G p.B)
  intro u _
  refine ⟨_,Lean15G.hasDerivAt_switchArcPt _ p.rpos _,?_⟩
  rw [Lean15G.norm_switchArcPt_deriv p.rpos]
  simpa only [mul_one] using! (((hasDerivAt_id' u).sub_const (p.G-p.B)).const_mul p.R).const_add (p.v p.G)

lemma top_walk (p : Plan) :
    Walk (fun t => (p.s.rail 1 t,p.u t)) (times p.X) := by
  apply walk_of (f:=p.s.rail 1) (h:=p.u)
  intro u k
  have d := valid (p:=p) k
  have h := Ioo_subset_Icc_self d
  refine ⟨_,p.s.hasDerivAt_rail (by norm_num) h,?_⟩
  have v : 0 < p.s.speed 1 u := p.s.speed_pos (by norm_num) h
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos v,StripData.tangent,railTangent,norm_smul,
    Real.norm_eq_abs,norm_rot90,norm_eVec]
  simpa only [abs_neg,abs_one,mul_one] using!
    (p.s.hasDerivAt_arcLen (σ:=1) p.pars.hX_mem d).const_add (2*p.X)
lemma bot_walk (p : Plan) :
    Walk (fun t => (p.s.rail (-1) t,p.v t)) (times p.X) := by
  apply walk_of (f:=p.s.rail (-1)) (h:=p.v)
  intro u k
  have d := valid (p:=p) k
  have h := Ioo_subset_Icc_self d
  refine ⟨_,p.s.hasDerivAt_rail (by norm_num) h,?_⟩
  have v : 0 < p.s.speed (-1) u := p.s.speed_pos (by norm_num) h
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos v,StripData.tangent,railTangent,norm_smul,
    Real.norm_eq_abs,norm_rot90,norm_eVec]
  simpa [Plan.v,labelBot] using! p.s.hasDerivAt_arcLen (σ:=-1) p.pars.hX_mem d
#print axioms top_walk
#print axioms turn_walk
end

end DT.Tiles25

