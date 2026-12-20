import Residual21
import Coord21
open Real Set DT DT.Anchored19 DT.Layer20 DT.Path19 DT.Lean13E
open scoped Classical
namespace DT.Radial21
noncomputable section


lemma velocity_aux {x r p d v : ℝ} (lo : 0.55 < x) (hi : x < 0.89)
    (rp : p ∈ Icc (0.38:ℝ) 0.75) (vp : v ∈ Icc (0.75:ℝ) 1.8)
    (cl : |r-p| ≤ 0.00000000002) (pos : 0 < d)
    (eq : d^2 * (x*x*(1-x*x)) = r^2)
    (b : |v^2 * (x*x*(1-x*x)) - p^2| ≤ 0.00000000021) :
    |d-v| ≤ 0.0000000011 := by
  let q := x*x*(1-x*x)
  have a : 0.3 ≤ x*x := by nlinarith
  have c : x*x ≤ 0.8 := by nlinarith
  have g : 0.16 ≤ q := by
    unfold q
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c)]
  have u : q ≤ 0.25 := by unfold q;nlinarith [sq_nonneg (x*x-0.5)]
  have e := abs_le.mp cl
  have k : 0.37 ≤ r := by linarith [rp.1]
  have t : 0.74 ≤ d := by
    have t := mul_le_mul_of_nonneg_left u (sq_nonneg d)
    change d^2*q = _ at eq
    nlinarith
  have j : |r+p| ≤ 1.6 := abs_le.mpr (by constructor <;> linarith [rp.1,rp.2])
  have h : |r^2-p^2| ≤ 0.000000000032 := by
    rw [sq_sub_sq,abs_mul]
    nlinarith [mul_le_mul j cl (abs_nonneg _) (by norm_num)]
  have i : |(d-v)*((d+v)*q)| ≤ 0.000000000242 := by
    rw [← mul_assoc,mul_comm (d-v),← sq_sub_sq,sub_mul]
    change d^2*q = _ at eq
    rw [eq]
    have l := abs_sub_le (r^2) (p^2) (v^2*q)
    rw [abs_sub_comm (p^2)] at l
    change |v^2*q-p^2| ≤ _ at b
    linarith
  have low : 0.2384 ≤ (d+v)*q := by
    nlinarith only [mul_le_mul (show 1.49 ≤ d+v by linarith [vp.1]) g (by norm_num) (by linarith [vp.1])]
  rw [abs_mul,abs_of_pos (show 0 < (d+v)*q by linarith)] at i
  nlinarith only [i,mul_le_mul_of_nonneg_left low (abs_nonneg (d-v))]

lemma projections {x : ℝ} (lo : 0.55 < x) (hi : x < 0.89) (g : ℝ) :
    |x*cos g-(1-x*x)*sin g| ≤ 1 ∧ |x*sin g+(1-x*x)*cos g| ≤ 1 := by
  have h : (x*cos g-(1-x*x)*sin g)^2 + (x*sin g+(1-x*x)*cos g)^2 = x^2+(1-x*x)^2 := by
    linear_combination (x^2+(1-x*x)^2) * sin_sq_add_cos_sq g
  have w : x^2+(1-x*x)^2 ≤ 1 := by
    nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1-x*x by nlinarith)]
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith only [h,w,sq_nonneg (x*cos g-(1-x*x)*sin g),sq_nonneg (x*sin g+(1-x*x)*cos g)]

lemma mul_err {a b x y : ℝ} (m : |x| ≤ 1)
    (v : |a-b| ≤ 0.0000000011) (h : |y-b*x| ≤ 0.0000000001) :
    |a*x-y| ≤ 0.0000000012 := by
  have l := abs_sub_le (a*x) (b*x) y
  rw [abs_sub_comm (b*x),← sub_mul,abs_mul] at l
  linarith [(mul_le_of_le_one_right (abs_nonneg (a-b)) m).trans v]

lemma rates {c : Card} {u z : ℝ} {p : Plan} (m : z ∈ times p.X)
    (k : Residual c u (p.s.x z) z) (h : |rho p z-evalZ c.ρ u| ≤ 0.00000000002) :
    |vel p z - der c.l u| ≤ 0.0000000012 ∧ |va p z - der c.a u| ≤ 0.0000000012 ∧
    |vb p z - der c.b u| ≤ 0.0000000012 := by
  have w := Ioo_subset_Icc_self (valid m)
  have lo := p.s.hx_lo z w
  have hi := p.s.hx_hi z w
  have eq : (vel p z)^2 * (p.s.x z*p.s.x z*(1-p.s.x z*p.s.x z)) = (rho p z)^2 := by
    unfold vel rho
    have cp := p.s.c_pos w
    rw [← sq,← p.s.c_sq w]
    field_simp
  have t := velocity_aux lo hi k.rho k.v h (div_pos (p.s.hr_pos z w) (p.s.c_pos w)) eq k.speed
  have v := projections lo hi z
  exact ⟨t.trans (by norm_num),mul_err v.1 t k.e0,mul_err v.2 t k.e1⟩
#print axioms rates
end
end DT.Radial21
