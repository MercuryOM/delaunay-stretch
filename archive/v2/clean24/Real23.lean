import Link23
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper
open DT.Int22
namespace DT.Safe23
noncomputable section

def sz (u : ℝ) := e u sn / R
def cz (u : ℝ) := e u cs / R
def wz (u : ℝ) := e u sd / R
def zz (u : ℝ) := e u ss / R
def alpha := (invR:ℝ)/R
def halfPi := π/2
def T (p : Cube) (u z t : ℝ) := eval u z t p / E
def error (u z t : ℝ) := (2/10000000:ℝ)*(u^3+u*t+z*t^2+u^2*z)
def corr (u z t : ℝ) :=
  (90/10000:ℝ)*(1-u)^22*(16*z-6*z^2)*(1-t)^9*(u-5*t)^2
def form (s t X D W Z C d α p A G Y : ℝ) :=
  let v := outerV (1-2*t) p Y
  let n := outerN (1-2*t) p Y
  let l := UOut + s*d*(1-v)
  (W+2*t*(X-W))*l+C*(-Z+4*t^2*D*n+(Z+D-1)*v+
    4*t*(1-t)*α*(X*A+s*(X-W)*G))

def approx (s : ℝ) (u z t p A G Y : ℝ) :=
  form s t (sz u) (cz u) (wz u) (zz u) (sz z) (cz z) alpha p A G Y
def exactF (s : ℝ) (u z t p A G Y : ℝ) :=
  form s t (sin (halfPi*u)) (cos (halfPi*u)) (sin (halfPi*u)*(1-cos (halfPi*u)))
    (sin (halfPi*u)^2) (sin (halfPi*z)) (cos (halfPi*z)) (1/halfPi) p A G Y
def actual (s : ℤ) (u z t : ℝ) :=
  exactF s u z t (T (P s) u z t) (T (du (P s)) u z t) (T (dz (P s)) u z t)
    (-T (dt (P s)) u z t / 2)
def nom (s : ℤ) (u z t : ℝ) :=
  approx s u z t (T (P s) u z t) (T (du (P s)) u z t) (T (dz (P s)) u z t)
    (-T (dt (P s)) u z t / 2)
def tol : ℝ := 1/100000000000
def fit (u : ℝ) : Prop :=
  |sz u - sin (halfPi*u)| ≤ tol*u ∧
  |cz u - cos (halfPi*u)| ≤ tol*u^2 ∧
  |wz u - sin (halfPi*u)*(1-cos (halfPi*u))| ≤ tol*u^3 ∧
  |zz u - sin (halfPi*u)^2| ≤ tol*u^2
def Domain := Icc (0:ℝ) 1
def sign (s : ℤ) := s = 1 ∨ s = -1
lemma alpha_tol : |alpha - 1/halfPi| ≤ tol := by
  have h := inv_pi_div_two_mem_Icc
  unfold invLLo invLHi at h
  norm_num [alpha,invR,R,tol,halfPi,abs_le]
  constructor <;>linarith [h.1,h.2]

lemma half_bounds : 1.5 < halfPi ∧ halfPi < 1.6 := by
  unfold halfPi
  constructor <;>linarith [pi_gt_three,pi_lt_d20]

lemma p_val (s : ℤ) (u z t : ℝ) :
    T (P s) u z t = P_prof (halfPi*u) (s*halfPi*(1-z)) (1-2*t) := by
  unfold T
  rw [P_prof_eq_evalPow3,normalized]
  have p := (show 0 < π/2 by positivity).ne'
  have a : halfPi*u/(π/2)=u := by unfold halfPi;field_simp
  have b : (s:ℝ)*halfPi*(1-z)/(π/2) = s*(1-z) := by unfold halfPi;field_simp
  rw [a,b];rfl
end
end DT.Safe23
