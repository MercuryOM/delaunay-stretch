import Stage24
import Prove22Y24
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

open DT.Lanes24
lemma tiny_mem {u x y : ℝ} (l : 0 ≤ u) (h : u ≤ 1/400) (gx : |x| ≤ 1) (y0 : |y| ≤ 1) :
    tinyBox.mem u x y := by
  refine ⟨?_,allDir_mem gx,allDir_mem y0⟩
  simpa [tinyBox,Seg.holds] using (And.intro l h)

set_option maxHeartbeats 1500000
theorem first_piece {b α g h y v : ℝ} (t : Touching b α g h y v) (sm : b/L0 ≤ 1/400) :
    verdict b α g h y v := by
  have bpos := t.left.1
  have apos := t.right.1
  have lo := div_nonneg bpos.le L0_pos.le
  have dl := div_nonneg (sub_pos.mpr t.lt).le L0_pos.le
  have dh : (b-α)/L0 ≤ 1/400 := (div_le_div_of_nonneg_right (sub_le_self _ apos.le) L0_pos.le).trans sm
  obtain ⟨gx,vy⟩ := norm_dir t.left
  obtain ⟨hx,vv⟩ := norm_dir t.right
  have small_box := byDsmall align22d r22d_ok
  have hP (z a : ℝ) (l : 0 ≤ z/L0) (u : z/L0 ≤ 1/400) (m : |a| ≤ 1) :
      -1/10 ≤ P_prof z g a := by
    have f := small_box _ _ _ (tiny_mem l u gx m)
    dsimp only at f
    rw [L0_cancel,L0_cancel] at f
    linarith only [f]
  refine (Lean23D.F_B_le_iff_switchM_nonneg t).mpr
    (Lean24C.tiny_switch t (by rw [show (25:ℝ)/10000=1/400 by norm_num];exact (div_le_iff₀ L0_pos).mp sm)
      (by rw [← neg_div];exact hP b y lo sm vy) ?_)
  have m := tiny_mem dl dh gx vv
  have hi := byVsmall align22v r22v_ok _ _ _ m
  have j := byYsmall align22y r22y_ok _ _ _ m
  unfold exprY at j
  have ge : 0 ≤ cos (L0*(g/L0)) := by rw [L0_cancel];exact t.cos_left_pos.le
  have lb : -1/10 ≤ P_prof (L0*((b-α)/L0)) (L0*(g/L0)) 1 := by
    rw [L0_cancel,L0_cancel]; exact hP _ _ dl dh (by norm_num)
  have wh : L0*(-(g/L0)-(b-α)/L0) = h := by rw [mul_sub,mul_neg,L0_cancel,L0_cancel,t.angle]
  have hq : |P_prof 0 (L0*(-(g/L0)-(b-α)/L0)) v| ≤ 2 := by
    rw [wh]
    have r := profile_bound (by norm_num : (0:ℝ) ≤ 0) (by norm_num) hx vv
    simpa only [mul_zero,L0_cancel] using r
  have res := small_sound dl dh gx vv ge lb (sub_nonneg.mp hi) hq j
  rw [L0_cancel,L0_cancel,wh,t.angle] at res
  exact res
#print axioms first_piece

end DT.Fast24

