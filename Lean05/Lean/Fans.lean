import Four
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
open Real Filter Topology
namespace DT
noncomputable section

structure CircleChart where
  atAngle : ℝ → P
  center : P
  r : ℝ
  pos : 0 < r
  x : ∀ t, atAngle t 0 = center 0 + r*cos t
  y : ∀ t, atAngle t 1 = center 1 + r*sin t

theorem order_turn (F : CircleChart) {a b c : ℝ}
    (ab : a < b) (bc : b < c) (ca : c < a+2*π) :
    0 < turn (F.atAngle a) (F.atAngle b) (F.atAngle c) := by
  have eq : turn (F.atAngle a) (F.atAngle b) (F.atAngle c) =
      4*F.r^2*sin ((b-a)/2)*sin ((c-a)/2)*sin ((c-b)/2) := by
    have s : sin ((c-b)/2) = sin ((c+a)/2)*cos ((b+a)/2) -
        cos ((c+a)/2)*sin ((b+a)/2) := by
      rw [← sin_sub]; congr 1; ring
    simp only [turn,F.x,F.y,add_sub_add_left_eq_sub,← mul_sub,cos_sub_cos,sin_sub_sin]
    rw [s]
    ring
  rw [eq]
  have sa : 0 < sin ((b-a)/2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sb : 0 < sin ((c-a)/2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have sc : 0 < sin ((c-b)/2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos F.pos 2)) sa) sb) sc

theorem fan_cross (F : CircleChart) {a b c d : ℝ}
    (ab : a < b) (bc : b < c) (cd : c < d) (da : d < a+2*π) :
    Cuts (F.atAngle a) (F.atAngle c) (F.atAngle d) (F.atAngle b) := by
  have rev (x y z : P) : turn x z y = -turn x y z := by unfold turn;ring
  have cyc (x y z : P) : turn z x y = turn x y z := by unfold turn;ring
  refine ⟨order_turn F (ab.trans bc) cd da,?_,?_,?_⟩
  · rw [rev]
    exact neg_neg_of_pos (order_turn F ab bc (cd.trans da))
  · rw [rev,cyc]
    exact neg_neg_of_pos (order_turn F ab (bc.trans cd) da)
  · rw [cyc]
    exact order_turn F bc cd (by linarith)

def Spokes (T : ℕ → Mesh) (F : CircleChart) (l r apex : ℝ) :=
  ∀ t ∈ Set.Ioo l r, ∃ w : ℕ → P, Tendsto w atTop (𝓝 (F.atAngle t)) ∧
    ∀ᶠ n in atTop, (T n).edge (F.atAngle apex) (w n)

theorem fan_barrier {T : ℕ → Mesh} {F : CircleChart} {l r d a c : ℝ}
    (fan : Spokes T F l r d) (rd : r < d) (dl : d < l+2*π)
    (la : l ≤ a) (ac : a < c) (cr : c ≤ r) :
    Barrier T (F.atAngle a) (F.atAngle c) := by
  let b := (a+c)/2
  have ab : a < b := by unfold b; linarith
  have bc : b < c := by unfold b; linarith
  obtain ⟨w,lim,ed⟩ := fan b ⟨la.trans_lt ab,bc.trans_le cr⟩
  exact ⟨_,_,fan_cross F ab bc (cr.trans_lt rd) (by linarith),
    fun _ => F.atAngle d,w,tendsto_const_nhds,lim,ed⟩
theorem barrier_reverse {T : ℕ → Mesh} {p q : P} (bar : Barrier T p q) : Barrier T q p := by
  obtain ⟨a,b,⟨h1,h2,h3,h4⟩,u,v,hu,hv,edges⟩ := bar
  have rev (x y z : P) : turn y x z = -turn x y z := by unfold turn;ring
  refine ⟨b,a,?_,v,u,hv,hu,?_⟩
  · exact ⟨by rw [rev];linarith,by rw [rev];linarith,
      by rw [rev];linarith,by rw [rev];linarith⟩
  · exact edges.mono fun n hn => (T n).symm hn

theorem fan_pair {T : ℕ → Mesh} {F : CircleChart} {l r d a c : ℝ}
    (fan : Spokes T F l r d) (rd : r < d) (dl : d < l+2*π)
    (ha : a ∈ Set.Icc l r) (hc : c ∈ Set.Icc l r) (ne : a ≠ c) :
    Barrier T (F.atAngle a) (F.atAngle c) := by
  rcases ne.lt_or_gt with lt|gt
  · exact fan_barrier fan rd dl ha.1 lt hc.2
  · exact barrier_reverse (fan_barrier fan rd dl hc.1 gt ha.2)
#print axioms fan_pair
#print axioms fan_barrier
end
end DT
