import Noose25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean15G
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false
noncomputable section

def Speed (f : ℝ → Site) (t : ℝ) (d : P) : Prop :=
  ∃ v > (0:ℝ), HasDerivAt (fun x => (f x).1) (v • d) t ∧ HasDerivAt (fun x => (f x).2) v t
variable {f : ℝ → Site} {t l h : ℝ} {q : P} {v : ℝ → P}
lemma Speed.rep (m : Speed f t q) (p : Plan) (j : ℕ) :
    Speed (fun u => p.rep j (f u)) t (simIterDir j q) := by
  obtain ⟨s,r,d,e⟩ := m
  refine ⟨p.k^j*s,mul_pos (pow_pos p.ideal.k.1 j) r,?_,hasDerivAt_labelIter_comp p.L p.k j e⟩
  have a := hasDerivAt_simIter_comp p.E p.k j d
  rw [show simIterDir j (s • q) = s • simIterDir j q by
        unfold simIterDir;split <;> first |rfl|exact Lean13E.conjY_smul s q,← mul_smul] at a
  exact a

lemma speed_top (p : Plan) (m : t ∈ times p.X) : Speed (Road.atRaw p .top) t (p.s.tangent 1 t) := by
  have k := valid m
  have h := Ioo_subset_Icc_self k
  exact ⟨p.s.speed 1 t,p.s.speed_pos (by norm_num) h,p.s.hasDerivAt_rail (by norm_num) h,
    (p.s.hasDerivAt_arcLen (σ:=1) p.pars.hX_mem k).const_add (2*p.X)⟩
lemma speed_bot (p : Plan) (m : t ∈ times p.X) : Speed (Road.atRaw p .bot) t (p.s.tangent (-1) t) := by
  have k := valid m
  have h := Ioo_subset_Icc_self k
  exact ⟨p.s.speed (-1) t,p.s.speed_pos (by norm_num) h,p.s.hasDerivAt_rail (by norm_num) h,
    p.s.hasDerivAt_arcLen (σ:=-1) p.pars.hX_mem k⟩

lemma Road.speed (p : Plan) {r : Road} (e : r.has = true) (m : t ∈ Icc (lo p r) (hi p r)) :
    Speed (atRaw p r) t (dir p r t) := by
  cases r with
  | cent | apex => contradiction
  | top => exact speed_top p (times_main p m)
  | bot => exact speed_bot p (times_main p m)
  | shortT => exact (speed_top p (times_short p m)).rep p 1
  | shortB => exact (speed_bot p (times_short p m)).rep p 1
  | arc =>
    refine ⟨p.R,p.rpos,hasDerivAt_switchArcPt _ p.rpos _,?_⟩
    simpa only [mul_one] using! (((hasDerivAt_id' t).sub_const (p.G-p.B)).const_mul p.R).const_add (p.v p.G)

lemma slopes (m : ∀ u ∈ Icc l h, Speed f u (v u)) (n : l < h)
    (w : P) : ∃ t ∈ Ioo l h, (f h).2-(f l).2 > 0 ∧
      ⟪w,(f h).1-(f l).1⟫ = ((f h).2-(f l).2)*⟪w,v t⟫ := by
  let y := fun t => (f t).2
  let a := fun t => ⟪w,(f t).1⟫
  have d (t : ℝ) (k : t ∈ Icc l h) :
      0 < deriv y t ∧ HasDerivAt y (deriv y t) t ∧ HasDerivAt a (deriv y t * ⟪w,v t⟫) t := by
    obtain ⟨s,r,g,i⟩ := m t k
    rw [show deriv y t = s from i.deriv]
    refine ⟨r,i,?_⟩
    simpa only [inner_zero_left,add_zero,real_inner_smul_right] using! (hasDerivAt_const t w).inner ℝ g
  have yc : ContinuousOn y (Icc l h) := fun _ k => (d _ k).2.1.continuousAt.continuousWithinAt
  have ac : ContinuousOn a (Icc l h) := fun _ k => (d _ k).2.2.continuousAt.continuousWithinAt
  obtain ⟨x,k,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope a (fun t => deriv y t * ⟪w,v t⟫)
    n ac (fun t j => (d _ (Ioo_subset_Icc_self j)).2.2) y (deriv y) yc (fun t j => (d _ (Ioo_subset_Icc_self j)).2.1)
  have g : StrictMonoOn y (Icc l h) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) yc ?_
    exact fun t j => (d t (interior_subset j)).1
  refine ⟨x,k,sub_pos.mpr (g ⟨le_rfl,n.le⟩ ⟨n.le,le_rfl⟩ n),?_⟩
  rw [inner_sub_right]
  apply mul_right_cancel₀ (d _ (Ioo_subset_Icc_self k)).1.ne'
  dsimp only [a,y] at e ⊢
  linarith only [e]

lemma average (m : ∀ u ∈ Icc l h, Speed f u (v u)) (n : l < h) {A : PBox}
    (e : ∀ u ∈ Icc l h, A.mem (v u)) :
    ∃ s > (0:ℝ), ∃ q, A.mem q ∧ (f h).1-(f l).1 = s • q ∧ (f h).2-(f l).2 = s := by
  obtain ⟨x,k,r,i⟩ := slopes m n (vec2 1 0)
  obtain ⟨y,t,_,j⟩ := slopes m n (vec2 0 1)
  simp only [dot2,vec2,↓reduceIte,one_mul,zero_mul,add_zero,zero_add,show (1:Fin 2) ≠ 0 by decide] at i j
  refine ⟨_,r,vec2 (v x 0) (v y 1),?_,?_,rfl⟩
  · exact ⟨(e x (Ioo_subset_Icc_self k)).1,(e y (Ioo_subset_Icc_self t)).2⟩
  ext a
  fin_cases a
  · exact i
  exact j

#print axioms average
#print axioms Road.speed
end

end DT.Tiles25

