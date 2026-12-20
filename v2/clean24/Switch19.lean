import Same19
import Lean19D
import Lean19E
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section

variable {b α g h y v U X : ℝ} {K0 : ℝ → ℝ}

def MixCheck (U : ℝ) (K0 : ℝ → ℝ) : Prop :=
  ∀ b α g h v q : ℝ, 0 < b → b ≤ π/2 → 0 < α → α < b →
    α+sin α = b-sin b → h = -g-(b-α) →
    g ∈ GDom → q ∈ QDom → v ∈ Icc (-1:ℝ) 1 →
    θLo ≤ g + sin b → -(π / 2) < h →
    (sin α / sin b) * (1 + v) * cos h ≤ (76 / 100 : ℝ) * cos g →
    ¬ BothCurveCond b g h v → 0 ≤ mixedLHS U K0 q b α g h v

lemma acute (t : Touching b α g h y v) (hb : b ≤ π/2)
    (hu : 0 ≤ U) (hi : U ≤ 16/10) (ct : Cts K0)
    (p2 : Prop2 U K0) (mix : MixCheck U K0)
    (base : F_K U (B_prof U) α h v ≤ F_K U (B_prof U) b g y) :
    F_K U (K_pw U K0) α h v ≤ F_K U (K_pw U K0) b g y := by
  have al := t.lt.le.trans hb
  have first : F_K U (K_pw U K0) α h v ≤ F_K U (B_prof U) b g y :=
    (F_K_pw_le_F_B_acute t.right.1.le al).trans base
  by_cases en : enableRegion b g y
  · have gd : g ∈ GDom := ⟨en.1,en.2.1⟩
    by_cases nine : BothCurveCond b g h v
    · obtain ⟨right,nq,_,_,comp⟩ := acute_both_curves_bundle t hb en nine hu hi p2
      obtain ⟨q,hq,eq⟩ := Dmin_attained (U:=U) (y:=y) (ct g gd)
      have d := (F_K_pw_le_F_Dq_of_enabled t.right.1.le al right ct (nq q hq)).trans (comp q hq)
      have e : K_pw U K0 b g y = min (B_prof U b g y) (D_q U K0 q g y) := by
        simp only [K_pw,hb,ite_true,en,eq]
      unfold F_K at first d ⊢
      rw [e]
      rcases le_total (B_prof U b g y) (D_q U K0 q g y) with a|a
      · rw [min_eq_left a];exact first
      · rw [min_eq_right a];exact d
    · refine acute_mixed_K_pw_le t hb en (ct g gd) base (fun q hq => ?_)
      exact mix b α g h v q t.left.1 hb t.right.1 t.lt t.root t.angle gd hq
        (abs_le.mp t.right.2.2.2.2.le) en.2.2.2 t.right.2.2.1
        (touching_ratio_le_76C_of_enabled t en) nine
  · have e : K_pw U K0 b g y = B_prof U b g y := by simp [K_pw,hb,en]
    unfold F_K; rw [e];exact first

lemma mirror_touch (t : Touching b α g h y v) :
    Touching (π-α) (π-b) h g (-v) (-y) := by
  obtain ⟨a,r,lt,eq,ph,inv⟩ := t
  refine ⟨⟨sub_pos.mpr r.2.1,sub_lt_self _ r.1,r.2.2.1,r.2.2.2.1,by rw [abs_neg];exact r.2.2.2.2⟩,
    ⟨sub_pos.mpr a.2.1,sub_lt_self _ a.1,a.2.2.1,a.2.2.2.1,by rw [abs_neg];exact a.2.2.2.2⟩,
    by linarith,?_,by linarith,?_⟩
  · rw [sin_pi_sub,sin_pi_sub];linarith
  · unfold Z_inv at *
    rw [cos_pi_sub,cos_pi_sub,sin_pi_sub,sin_pi_sub]
    linarith

lemma cutoff (t : Touching b α g h y v) (hx : 0<X) (hx' : X<1) (dot : cos X=X)
    (big : π/2+X < b) : π-α ≤ π/2+X := by
  have q := (steps big.le).2
  rw [show π/2+X=X+π/2 by ring,sin_add,sin_pi_div_two,cos_pi_div_two,dot] at q
  have hA : π/2-X ∈ Icc 0 π := ⟨by linarith [pi_gt_three],by linarith [pi_gt_three]⟩
  by_contra! lt
  have a := add_sin_strictMonoOn ⟨t.right.1.le,t.right.2.1.le⟩ hA (by linarith)
  change α + sin α < π/2-X+sin (π/2-X) at a
  rw [sin_pi_div_two_sub,dot] at a
  linarith [t.root]

def BaseSwitch (U X : ℝ) : Prop :=
  ∀ b α g h y v, Touching b α g h y v → b ≤ π/2+X →
    (b ≤ π/2 ∨ ¬ inCentralWindow X b α g h y) →
    F_K U (B_prof U) α h v ≤ F_K U (B_prof U) b g y
def WindowCheck (U X : ℝ) : Prop :=
  ∀ b α g h y v, Touching b α g h y v → π/2 ≤ b → b ≤ π/2+X →
    inCentralWindow X b α g h y → CentralCheckedReduced U X b α g h y v

theorem contact_main (hu : 0 ≤ U) (hi : U ≤ 16/10) (hx : 0<X) (hx' : X<1)
    (dot : cos X=X) (ct : Cts K0) (seam : Seam U K0) (p2 : Prop2 U K0)
    (p3 : Property3 U X K0) (mix : MixCheck U K0) (base : BaseSwitch U X)
    (win : WindowCheck U X) : Contact U (K_pw U K0) := by
  have small {b α g h y v} (t : Touching b α g h y v) (ub : b ≤ π/2+X) :
      F_K U (K_pw U K0) α h v ≤ F_K U (K_pw U K0) b g y := by
    rcases le_total b (π/2) with ac|ob
    · exact acute t ac hu hi ct p2 mix (base _ _ _ _ _ _ t ub (.inl ac))
    · exact obtuse_switch_FK t hx hx' dot ob ub seam ct p3
        (fun out => base _ _ _ _ _ _ t ub (.inr out)) (win _ _ _ _ _ _ t ob ub)
  intro b α g h y v t
  rcases le_or_gt b (π/2+X) with le|gt
  · exact small t le
  have u := small (mirror_touch t) (cutoff t hx hx' dot gt)
  rw [F_K_pw_reflect_full t.left.1.le t.left.2.1.le (abs_le.mp t.left.2.2.2.2.le) seam,
      F_K_pw_reflect_full t.right.1.le t.right.2.1.le (abs_le.mp t.right.2.2.2.2.le) seam] at u
  linarith
#print axioms contact_main

end
end DT.Path19

