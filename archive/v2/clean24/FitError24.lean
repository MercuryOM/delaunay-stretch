import FitLink24
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

open DT.Lean20J.Iv
noncomputable section
set_option maxHeartbeats 2200000
variable {x : ℝ}
lemma scaled {p : L} {y : ℝ}
    (m : |(((H / (R:ℤ)):ℤ):ℝ) * e x p - (H:ℝ)*y| ≤ (((19*H/10^25:ℤ)):ℝ)) :
    |trig p x - y| ≤ 19/10^25 := by
  norm_num [H,R,abs_le] at m
  norm_num [trig,R,abs_le]
  constructor <;>linarith only [m.1,m.2]
lemma scaled_square {p q : L}
    (m : |((R:ℤ):ℝ) * e x p - e x q ^ 2| ≤ (((3*(R:ℤ)^2/10^24:ℤ)):ℝ)) :
    |trig p x - (trig q x)^2| ≤ 3/10^24 := by
  norm_num [R,abs_le] at m
  norm_num [trig,R,abs_le]
  constructor <;>linarith only [m.1,m.2]
lemma fitted_sa (l : 0 ≤ x) (h : x ≤ 3/2) : |trig SA x - sin (L0*x)| ≤ 2/10^24 := by
  have m := band_bound band_sa (by decide) (by decide) (x:=x) (by push_cast;linarith) (by push_cast;linarith)
  rw [diff_sa,e_minus,e_scale,t37_eq] at m
  have k := sa_taylor (x:=x) (by rw [abs_le];constructor <;>linarith)
  rw [abs_sub_comm] at k
  exact (abs_sub_le _ (sinPS 18 (ah*x)) _).trans ((add_le_add (scaled m) k).trans (by norm_num))
lemma fitted_sx (a : |x| ≤ 1) : |trig SX x - sin (L0*x)| ≤ 2/10^24 := by
  have m := band_bound band_sx (by decide) (by decide) (x:=x)
    (by push_cast;linarith [(abs_le.mp a).1]) (by push_cast;linarith [(abs_le.mp a).2])
  rw [diff_sx,e_minus,e_scale,t37_eq] at m
  have k := sa_taylor (x:=x) (by linarith)
  rw [abs_sub_comm] at k
  exact (abs_sub_le _ (sinPS 18 (ah*x)) _).trans ((add_le_add (scaled m) k).trans (by norm_num))
lemma fitted_cx (a : |x| ≤ 1) : |trig CX x - cos (L0*x)| ≤ 2/10^24 := by
  have m := band_bound band_cx (by decide) (by decide) (x:=x)
    (by push_cast;linarith [(abs_le.mp a).1]) (by push_cast;linarith [(abs_le.mp a).2])
  rw [diff_cx,e_minus,e_scale,t36_eq] at m
  have k := ca_taylor (x:=x) (by linarith)
  rw [abs_sub_comm] at k
  exact (abs_sub_le _ (cosPS 18 (ah*x)) _).trans ((add_le_add (scaled m) k).trans (by norm_num))
lemma square_eps {a b c : ℝ} (u : |c-a^2| ≤ 3/10^24) (v : |a-b| ≤ 2/10^24)
    (s : |b| ≤ 1) : |c-b^2| ≤ eps := by
  have l : |a+b| ≤ 3 := by
    rw [abs_le]; constructor <;>linarith [(abs_le.mp v).1,(abs_le.mp v).2,(abs_le.mp s).1,(abs_le.mp s).2]
  have m := mul_le_mul l v (abs_nonneg _) (by norm_num)
  rw [← abs_mul,← sq_sub_sq] at m
  exact (abs_sub_le _ (a^2) _).trans ((add_le_add u m).trans (by norm_num [eps]))
lemma fitted_za (l : 0 ≤ x) (h : x ≤ 3/2) : |trig ZA x - (sin (L0*x))^2| ≤ eps := by
  have m := band_bound band_za (by decide) (by decide) (x:=x) (by push_cast;linarith) (by push_cast;linarith)
  rw [diff_za,e_minus,e_scale,e_square] at m
  exact square_eps (scaled_square m) (fitted_sa l h) (abs_sin_le_one _)
lemma fitted_zx (a : |x| ≤ 1) : |trig ZX x - (cos (L0*x))^2| ≤ eps := by
  have m := band_bound band_zx (by decide) (by decide) (x:=x)
    (by push_cast;linarith [(abs_le.mp a).1]) (by push_cast;linarith [(abs_le.mp a).2])
  rw [diff_zx,e_minus,e_scale,e_square] at m
  exact square_eps (scaled_square m) (fitted_cx a) (abs_cos_le_one _)
lemma to_eps {z : ℝ} (c : z ≤ 2/10^24) : z ≤ eps := c.trans (by norm_num [eps])
#print axioms fitted_za
#print axioms fitted_zx
end

end DT.Fast24

