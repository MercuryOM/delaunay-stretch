import Window19
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section

variable {X b α g h y v U : ℝ}

lemma small_direction (hx : 0<X) (hx' : X<1) (eq : cos X = X)
    (t : Touching b α g h y v) (ub : b ≤ π/2+X) (dhi : windowD X b ≤ 37/1000)
    (wr : |windowR b α g - 1/2| ≤ 125/10000) :
    |g+X| ≤ 23/1000 ∧ |g+sin b-16/100*windowD X b| ≤ qMax := by
  obtain ⟨dl,du,sl,su,_⟩ := window_arc hx hx' eq t ub dhi
  have dp : 0 ≤ windowD X b := by unfold windowD;linarith
  obtain ⟨xl,xu⟩ := DT.Lean17J.dottie_X_bounds hx hx' eq
  have pos : 0 < π-(b-α) := by linarith [t.left.2.1,t.right.1]
  have pd : π < 3.142 := by linarith [Real.pi_lt_d20]
  unfold windowR at wr
  rw [add_sub_cancel_left,abs_div,abs_of_pos pos,div_le_iff₀ pos] at wr
  obtain ⟨l,r⟩ := abs_le.mp wr
  unfold qMax
  constructor <;> rw [abs_le] <;> constructor <;> linarith

lemma trig_box (hx : 0<X) (hx' : X<1) (eq : cos X = X)
    (e : |g+X| ≤ 23/1000) :
    716/1000 ≤ cos g ∧ cos g ≤ 763/1000 ∧ sin g ≤ -(65/100) := by
  have c := abs_cos_sub_cos_le g (-X)
  have s := abs_sin_sub_sin_le g (-X)
  rw [cos_neg,eq,sub_neg_eq_add] at c
  rw [sin_neg,sub_neg_eq_add,sub_neg_eq_add] at s
  obtain ⟨a,b⟩ := abs_le.mp (c.trans e)
  have r := (abs_le.mp (s.trans e)).2
  obtain ⟨xl,xu⟩ := DT.Lean17J.dottie_X_bounds hx hx' eq
  exact ⟨by linarith,by linarith,by linarith [(sinX hx hx' eq).1]⟩

lemma height_enough {u v y : ℝ}
    (ul : 713/1000 * (716/1000) ≤ u) (vl : 0 < v)
    (vh : v ≤ 765/1000 * (763/1000))
    (h : -1 + 149/100 * min 1 (u/v) ≤ y) : yLo ≤ y := by
  have le : 85/100 ≤ min 1 (u/v) := le_min (by norm_num) ((le_div_iff₀ vl).mpr (by linarith))
  unfold yLo;linarith

theorem window_verified (hu : UWideLo ≤ U)
    (hx : 0<X) (hx' : X<1) (eq : cos X = X) : WindowCheck U X := by
  intro b α g h y v t _ ub win
  obtain ⟨d,wr,p⟩ := win
  obtain ⟨gl,qb⟩ := small_direction hx hx' eq t ub d wr
  have hw : |windowR b α h - 1/2| ≤ 125/10000 := by
    rw [windowR_symm t.angle,show 1-windowR b α g-1/2 = -(windowR b α g-1/2) by ring,abs_neg];exact wr
  have hl : |h+X| ≤ 23/1000 := by
    obtain ⟨dl,du,_⟩ := window_arc hx hx' eq t ub d
    obtain ⟨xl,_⟩ := DT.Lean17J.dottie_X_bounds hx hx' eq
    have pos : 0 < π-(b-α) := by linarith [t.left.2.1,t.right.1]
    unfold windowR at hw
    rw [add_sub_cancel_left,abs_div,abs_of_pos pos,div_le_iff₀ pos] at hw
    rw [abs_le] at hw ⊢
    constructor <;> linarith [hw.1,hw.2,Real.pi_lt_d20]
  obtain ⟨gc,gu,gs⟩ := trig_box hx hx' eq gl
  obtain ⟨hc,hh,hs⟩ := trig_box hx hx' eq hl
  obtain ⟨_,_,sbl,sbu,sal,sau⟩ := window_arc hx hx' eq t ub d
  obtain ⟨xl,xu⟩ := DT.Lean17J.dottie_X_bounds hx hx' eq
  have box {w c : ℝ} (l : 713/1000 ≤ w) (r : w ≤ 765/1000)
      (lc : 716/1000 ≤ c) (rc : c ≤ 763/1000) :
      713/1000 * (716/1000) ≤ w*c ∧ w*c ≤ 765/1000*(763/1000) :=
    ⟨mul_le_mul l lc (by norm_num) (by linarith),mul_le_mul r rc (by linarith) (by norm_num)⟩
  obtain ⟨L,R⟩ := box (by linarith : 713/1000 ≤ sin b) (by linarith) gc gu
  obtain ⟨P,Q⟩ := box (by linarith : 713/1000 ≤ sin α) (by linarith) hc hh
  obtain ⟨i,o⟩ := height_bounds_of_windowP t p
  obtain ⟨g1,g2⟩ := abs_le.mp gl
  obtain ⟨h1,h2⟩ := abs_le.mp hl
  have large : 1.59 < U := by unfold UWideLo at hu;linarith
  refine ⟨⟨?_,?_,height_enough P (by linarith) R i,?_⟩,
    ⟨?_,?_,height_enough L (by linarith) Q o,?_⟩,qb,?_,?_⟩
  · unfold gLo;linarith
  · unfold gHi;linarith
  · rw [sin_pi_sub];unfold θLo;linarith
  · unfold gLo;linarith
  · unfold gHi;linarith
  · unfold θLo;linarith
  · nlinarith [mul_le_mul_of_nonneg_left gs (show 0 ≤ U by linarith)]
  · nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ U by linarith)]
#print axioms window_verified

end
end DT.Path19

