import Errors22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Mixed22
noncomputable section
variable {U X z w a b t P Q : ℝ} {x : ℝ → ℝ}

open DT.Half22 DT.Int22 DT.Path22

variable {h g v q : ℝ}
def cost (U : ℝ) (x : ℝ → ℝ) (g q : ℝ) :=
  Kbar (profile U x) (g-q)-cos q+U*(cos g*sin q-sin g)
def gain (U a h v q : ℝ) :=
  (1+v)*(1+U*(sin h+cos h*sin q)+(1-v)*P_prof a h v)

lemma dominated (b : Branch U X x) (m : g ∈ GDom) :
    enter U x (g-q) ≤ cost U x g q := by
  have u := is_wide b.a.u
  have p : 0 ≤ U := by unfold UWideLo at u; linarith [u.1]
  have r : U ≤ 1.6 := by unfold UWideHi at u; linarith [u.2]
  have y : sin g ≤ 0.55 := by
    unfold GDom gLo gHi at m
    rcases le_total 0 g with a|a
    · exact (sin_le a).trans (by linarith [m.2])
    have t := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_gt_three,m.1])
      (by linarith [pi_gt_three]) a
    rw [sin_zero] at t
    linarith
  have z : 0 ≤ 1-U*sin g := by linarith [mul_le_mul_of_nonneg_left y p]
  have v := mul_nonneg (sub_nonneg.mpr (cos_le_one q)) z
  unfold enter cost Kbar
  rw [sin_sub]
  linarith only [v]

lemma reduced (u : UIv.mem U) (m : h ∈ Ioo (-(π/2)) (π/2)) (s : v ∈ Icc (-1:ℝ) 1)
    (t : q ∈ QDom) (l : 0 < a) (r : a ≤ π/2) :
    gain U a h v q ≤ value h v q := by
  have e := outer_anti DT.Lean20H.derivativeBox U h m 0 a le_rfl l.le r v s
  unfold B_prof at e
  have y := (abs_le.mp (nominal_error m s)).2
  have z := common_error u m t
  have k := mul_le_mul_of_nonneg_left y (sub_nonneg.mpr (show v^2 ≤ 1 by nlinarith [s.1,s.2]))
  have j := mul_le_mul_of_nonneg_left z (show 0 ≤ 1+v by linarith [s.1])
  unfold gain value block
  linarith only [j,k,e,s.1,sq_nonneg (1+v)]

lemma from_zone {r : Zone} {V : ℝ} (branch : Branch U X x)
    (hb : b ≤ π/2) (ha : 0 < a) (ab : a < b) (root : a+sin a=b-sin b)
    (ang : z+w= -(b-a)) (m : z ∈ ZDom) (h : useful r w)
    (u : ∀ p ∈ inList, condition p r) (v : V ≤ evalZ r.v w) :
    sin a / sin b * V ≤ enter U x z := by
  have wo := d_mem hb ha ab root
  have R := rational_bound hb ha ab root (t:=-(z+w)/2) (by linarith)
  rw [neg_div,neg_sq] at R
  have sb : 0 < sin b := sin_pos_of_pos_of_lt_pi (ha.trans ab) (by linarith [pi_pos])
  have sa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have e := enter_pos branch m
  apply (mul_le_mul_of_nonneg_left v (div_pos sa sb).le).trans
  rcases le_total (evalZ r.v w) 0 with k|k
  · exact (mul_nonpos_of_nonneg_of_nonpos (div_pos sa sb).le k).trans e.le
  have t := left_side branch m (w:=w) ⟨by linarith,by linarith [wo.2]⟩ h u
  rw [div_mul_eq_mul_div,div_le_iff₀ sb]
  apply le_of_mul_le_mul_left _ R.1
  linear_combination evalZ r.v w * R.2 + sin b * t

theorem mix (branch : Branch U X x) : MixCheck U (profile U x) := by
  intro b a g h v q hb hB ha lt root angle sg sq sv floor hh _ bad
  have hi : h ≤ 0.46 := by
    unfold θLo at floor
    linarith [sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])]
  have m : h ∈ Ioo (-(π/2)) (π/2) := ⟨hh,by linarith [pi_gt_three]⟩
  have sb : 0 < sin b := sin_pos_of_pos_of_lt_pi hb (by linarith [pi_pos])
  have sa : 0 < sin a := sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos])
  have s := sub_mem_ZDom sg sq
  have a0 : (g-q)+(h+q)= -(b-a) := by linarith
  have p : 0 ≤ sin a/sin b := (div_pos sa sb).le
  have c : q ∈ Icc (-0.042:ℝ) 0.042 := by
    unfold QDom qMax at sq
    exact ⟨by linarith [sq.1],by linarith [sq.2]⟩
  rw [show mixedLHS U (profile U x) q b a g h v =
      cost U x g q - sin a/sin b*gain U a h v q by unfold mixedLHS cost gain;ring]
  apply sub_nonneg.mpr
  apply (mul_le_mul_of_nonneg_left (reduced branch.a.u m sv sq ha (lt.le.trans hB)) p).trans
  refine le_trans ?_ (dominated branch sg)
  by_cases far : h ≤ -0.84
  · have w := far_sign ⟨by linarith [pi_lt_d20],far⟩ sv
    have r : value h v q ≤ 0 := mul_nonpos_of_nonneg_of_nonpos
      (by linarith [sv.1]) (by linarith [c0_bound m sq])
    exact (mul_nonpos_of_nonneg_of_nonpos p r).trans (enter_pos branch s).le
  by_cases mid : h ≤ -0.46
  · refine from_zone branch hB ha lt root a0 s ?_ every_0 ?_
    · norm_num [useful,cover,middle,gridD]; constructor <;> linarith [c.1,c.2]
    rw [mid_eq]
    exact mid_sign ⟨by linarith,mid⟩ sv
  have vhi : v ≤ 0.24 := by
    by_contra! j
    apply bad
    refine ⟨?_,by linarith,?_⟩
    · linarith [sa]
    unfold yLo;linarith
  refine from_zone branch hB ha lt root a0 s ?_ every_1 ?_
  · norm_num [useful,cover,right,gridD];constructor <;>linarith [c.1,c.2]
  rw [lin_eq]
  exact lin_sign ⟨by linarith,hi⟩ ⟨sv.1,vhi⟩ sq

open DT.Layer20
theorem upper (c : CJ UOut) (s : BaseSwitch UOut fixed.X) : Universal fixed.U :=
  Outer21.upper fixed c s fun _ a => ⟨exterior a,Central22.central a,mix a⟩
theorem target {lag : ℕ} (m : 0 < lag) (lo : fixed.Compare lag) (c : CJ UOut)
    (s : BaseSwitch UOut fixed.X) : DT.Target :=
  Half22.target m lo c s (fun _ v => mix v)
#print axioms mix
#print axioms upper
#print axioms target
#check target
end
end DT.Mixed22
