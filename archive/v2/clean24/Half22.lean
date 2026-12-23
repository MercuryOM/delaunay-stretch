import Central22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Half22
noncomputable section
variable {U X z w a b t P Q : ℝ} {x : ℝ → ℝ}


def enter (U : ℝ) (x : ℝ → ℝ) (z : ℝ) : ℝ :=
  profile U x z - 1 - U*sin z + (38/10)*max 0 (-763/1000-z)
def land (U : ℝ) (x : ℝ → ℝ) (w : ℝ) : ℝ := profile U x w + 1 + U*sin w

lemma enter_pos (v : Branch U X x) (m : z ∈ ZDom) : 0 < enter U x z := by
  unfold enter
  linarith [Outer21.gap v z m,le_max_left (0:ℝ) (-763/1000-z)]

theorem split_angles (root : a+sin a=b-sin b) (s : z+w= -(b-a)) :
    F_0 U (profile U x) b z + (38/10)*sin b*max 0 (-763/1000-z) - F_0 U (profile U x) a w =
      sin b*enter U x z - sin a*land U x w := by
  have c : cos (b+z) = cos (a-w) := by congr 1; linarith
  rw [cos_add,cos_sub] at c
  unfold F_0 enter land
  linear_combination root - U * c

lemma d_mem (r : b ≤ π/2) (h : 0 < a) (k : a < b) (root : a+sin a=b-sin b) :
    0 < (b-a)/2 ∧ (b-a)/2 ≤ 0.645 := by
  constructor
  · linarith
  linarith [pi_lt_d20,sin_le_one b,sin_le h.le]

lemma trig_halves (root : a+sin a=b-sin b) (m : t = (b-a)/2) :
    ((sin b - sin a)/2)^2 * cos t ^ 2 =
      (1 - cos t ^ 2)*(cos t ^ 2-t^2) := by
  let s := (b+a)/2
  have p : sin b = sin s*cos t + cos s*sin t := by rw [← sin_add];unfold s;congr 1;linarith
  have q : sin a = sin s*cos t - cos s*sin t := by rw [← sin_sub];unfold s;congr 1;linarith
  have d : (sin b - sin a)/2 = cos s * sin t := by linarith
  have v : t = sin s * cos t := by linarith
  rw [d,mul_pow,show t^2 = (sin s)^2 * (cos t)^2 by rw [← mul_pow,← v],
    sin_sq t,sin_sq s]
  ring

theorem upper_ratio (r : b ≤ π/2) (h : 0 < a) (k : a < b) (root : a+sin a=b-sin b)
    (m : t = (b-a)/2) (pm : 0 ≤ P) (qm : 0 < Q)
    (safe : cos t^2*t^2*(Q-P)^2 ≤ (1-cos t^2)*(cos t^2-t^2)*(P+Q)^2) :
    sin a * Q ≤ sin b * P := by
  have c : 0 < cos t := cos_pos_of_mem_Ioo
    ⟨by linarith [pi_pos],by linarith⟩
  rw [← trig_halves root m] at safe
  have w : t^2*(Q-P)^2 ≤ ((sin b - sin a)/2)^2*(P+Q)^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos c)
    linarith only [safe]
  rw [← mul_pow, ← mul_pow] at w
  have e : sin a ≤ sin b := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) r k.le
  have j : 0 ≤ (sin b-sin a)/2 * (P+Q) := mul_nonneg (div_nonneg (sub_nonneg.mpr e)
    (by norm_num)) (by linarith)
  have v := le_of_sq_le_sq w j
  have zt : t = (sin b+sin a)/2 := by linarith
  rw [zt] at v
  linarith only [v]

theorem compare (r : b ≤ π/2) (h : 0 < a) (k : a < b)
    (m : 0 < enter U x z) (q : 0 < Q) (rat : sin a * Q ≤ sin b * P)
    (f : P*land U x w ≤ Q*enter U x z) :
    sin a*land U x w ≤ sin b*enter U x z := by
  have sb := sin_pos_of_pos_of_lt_pi (h.trans k) (by linarith [pi_pos])
  rcases le_total (land U x w) 0 with v|v
  · exact (mul_nonpos_of_nonneg_of_nonpos
      (sin_nonneg_of_nonneg_of_le_pi h.le (by linarith [pi_pos])) v).trans (mul_pos sb m).le
  apply le_of_mul_le_mul_left _ q
  linear_combination land U x w *rat + sin b * f
#print axioms upper_ratio
end
end DT.Half22
