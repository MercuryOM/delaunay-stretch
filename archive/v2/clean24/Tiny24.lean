import Near24
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

noncomputable section
set_option maxHeartbeats 1000000
variable {u x v p q : ℝ}
lemma small_diff (l : 0 ≤ u) (h : u ≤ 1/400) (hg : |x| ≤ 1) (hv : |v| ≤ 1)
    (hp : |p| ≤ 2) (hq : |q| ≤ 2) :
    |smallY u v p q ah (trig SX x) (trig CX x) -
      smallY u v p q L0 (sin (L0*x)) (cos (L0*x))| ≤ margin := by
  have k := Near.same (show |u| ≤ 1 by rw [abs_of_nonneg l];linarith)
  have d := half_near.mul k
  have b := (Near.two.mul (Near.same hp)).sub Near.unit
  have a := Near.unit.add ((Near.unit.sub (Near.same hv)).mul (Near.same hq))
  have c := (cx_near hg).add (Near.same (show |(1:ℝ)/1000| ≤ 1 by norm_num))
  have z := ((c.mul (b.sub a)).add (d.mul (Near.base.sub ((sx_near hg).mul b)))).sub
    ((Near.same (show |(26:ℝ)| ≤ 26 by norm_num)).mul (d.mul d))
  exact z.err.trans (by norm_num [eps,margin])

lemma small_shift {d : ℝ} (g : ℝ) (l : 0 ≤ d) (h : d ≤ 1) :
    |cos (g+d)-cos g+sin g*d| ≤ d^2 := by
  have cs : |cos d-1| ≤ d^2/2 := by
    rw [abs_le];constructor <;>linarith [Lean24C.one_sub_sq_div_two_le_cos l,cos_le_one d,sq_nonneg d]
  have sn : |d-sin d| ≤ d^2/2 := by
    have u := abs_sin_le_abs (x:=d)
    rw [abs_of_nonneg l,abs_le] at u
    have k := mul_le_mul_of_nonneg_left h (sq_nonneg d)
    rw [abs_le];constructor <;>nlinarith [Lean24C.sub_cube_div_six_le_sin l,u.2]
  rw [cos_add,show cos g*cos d-sin g*sin d-cos g+sin g*d =
      cos g*(cos d-1)+sin g*(d-sin d) by ring]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  exact (add_le_add (mul_le_mul (abs_cos_le_one g) cs (abs_nonneg _) (by norm_num))
    (mul_le_mul (abs_sin_le_one g) sn (abs_nonneg _) (by norm_num))).trans (by linarith)

lemma small_algebra {g d : ℝ} (l : 0 ≤ d) (h : d ≤ 4/1000) (c : 0 ≤ cos g)
    {A B : ℝ} (hA : |A| ≤ 13/10)
    (z : 0 ≤ (cos g+1/1000)*(A-B)+d*(UOut-sin g*A)-26*(d*d)) :
    0 ≤ cos (g+d)*A-cos g*B+UOut*d-24*d^2 := by
  have q0 : |sin g*A| ≤ 13/10 := by
    rw [abs_mul]
    exact (mul_le_mul (abs_sin_le_one _) hA (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have w : 0 ≤ UOut-sin g*A-26*d := by
    unfold UOut
    linarith [(abs_le.mp q0).2]
  have j : 0 ≤ cos g*(A-B)+d*(UOut-sin g*A-26*d) := by
    rcases le_total B A with m|m
    · exact add_nonneg (mul_nonneg c (sub_nonneg.mpr m)) (mul_nonneg l w)
    · linarith only [z,m]
  have m : |(cos (g+d)-cos g+sin g*d)*A| ≤ d^2*(13/10) := by
    rw [abs_mul]
    exact mul_le_mul (small_shift g l (by linarith)) hA (abs_nonneg _) (sq_nonneg _)
  linarith only [j,(abs_le.mp m).1,sq_nonneg d]
lemma small_sound (l : 0 ≤ u) (h : u ≤ 1/400) (hg : |x| ≤ 1) (hv : |v| ≤ 1)
    (c : 0 ≤ cos (L0*x)) (plo : -1/10 ≤ p) (phi : p ≤ 115/100)
    (hq : |q| ≤ 2) (z : 0 ≤ smallY u v p q ah (trig SX x) (trig CX x) - margin) :
    0 ≤ cos (L0*x+L0*u)*(2*p-1)-cos (L0*x)*(1+(1-v)*q)+UOut*(L0*u)-24*(L0*u)^2 := by
  have hp : |p| ≤ 2 := by rw [abs_le];constructor <;>linarith
  have k := (abs_le.mp (small_diff l h hg hv hp hq)).2
  have z' : 0 ≤ smallY u v p q L0 (sin (L0*x)) (cos (L0*x)) := by linarith only [z,k]
  have a := (mul_le_mul L0_bounds.2.le h l (by norm_num)).trans (show (16:ℝ)/10*(1/400) ≤ 4/1000 by norm_num)
  exact small_algebra (mul_nonneg L0_pos.le l) a c (by rw [abs_le];constructor <;>linarith) z'
#print axioms small_sound
end

end DT.Fast24

