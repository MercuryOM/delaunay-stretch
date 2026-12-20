import Int22
open Real Set
namespace DT.Int22
noncomputable section

def minus (p q : L) : L := plus p (scale (-1) q)
def prod (p q : L) : L := times p q
def square (p : L) : L := times p p
lemma e_plus (x : ℝ) (p q : L) : e x (plus p q) = e x p + e x q := ev_plus casts x p q
lemma e_scale (x : ℝ) (n : ℤ) (p : L) : e x (scale n p) = (n:ℝ)*e x p := ev_scale casts x n p
lemma e_minus (x : ℝ) (p q : L) : e x (minus p q) = e x p - e x q := by
  rw [minus,e_plus,e_scale];push_cast;ring
lemma e_prod (x : ℝ) (p q : L) : e x (prod p q) = e x p * e x q := ev_times casts x p q
lemma e_square (x : ℝ) (p : L) : e x (square p) = e x p ^2 := by
  rw [pow_two]; exact ev_times casts x p p
lemma e_c (x : ℝ) (n : ℤ) : e x [n] = (n:ℝ) := by simp [e,ev,ofZ]
lemma e_u (x : ℝ) (n : ℤ) : e x [0,n] = x*n := by simp [e,ev,ofZ]

def test (p : L) (l r s : ℤ) := ok (pull l r s p)
lemma nn {p : L} {l r s : ℤ} (hs : 0 < s) (c : test p l r s = true) {u : ℝ}
    (h : (l:ℝ) ≤ u*s) (j : u*s < (r:ℝ)) : 0 ≤ e u p :=
  positive_of_pull casts hs p h j (fun _ hx => ok_nn _ c hx)
end
end DT.Int22

open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Half22
noncomputable section
variable {U X z w a b t P Q : ℝ} {x : ℝ → ℝ}

open DT.Int22 DT.Anchored19.Iv
def num : L := [0,333338870622664691,-538516909908263251,54217939272183744]
def denom : L := [1000000000000000000,-2748550485081217469,1812251462463414537]
def top : ℤ := 4865804016353280000
def cl : L := [4865804016353280000, -4865804016353280000, 1621934672117760000, -216257956282368000,
 15446996877312000, -686533194547200, 20804036198400, -457231564800, 7620526080, -99614720]
def ch : L := [4865804016353280000, -4865804016353280000, 1621934672117760000, -216257956282368000,
 15446996877312000, -686533194547200, 20804036198400, -457231564800, 7620526080, -99614720, 1048576]
def score := minus
  (prod (prod (minus [top] ch) (minus cl [0,top])) (square (plus num denom)))
  (prod (prod ch [0,top]) (square (minus denom num)))
def enough (p : L) : Bool :=
  test p 0 116586357491 1000000000000 && test p 116586357491 313000000000 1000000000000 &&
  test p 313000000000 417000000000 1000000000000
def all_ok := enough score && enough num && enough (minus denom [1]) &&
  enough (minus [top] ch) && enough (minus cl [0,top])

set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem all_ok_true : all_ok = true := by rfl

lemma positivity_on {p : L} (c : enough p = true) {u : ℝ}
    (lo : 0 ≤ u) (hi : u < 0.417) : 0 ≤ e u p := by
  simp only [enough,Bool.and_eq_true] at c
  rcases lt_or_ge (u * 1000000000000) 116586357491 with k|k
  · exact nn (by decide) c.1.1 (by push_cast;linarith) (by push_cast;linarith)
  rcases lt_or_ge (u * 1000000000000) 313000000000 with w|w
  · exact nn (by decide) c.1.2 (by push_cast;linarith) (by push_cast;linarith)
  exact nn (by decide) c.2 (by push_cast;linarith) (by push_cast;linarith)

set_option maxHeartbeats 1000000 in
lemma lo_trig (y : ℝ) : e (y^2) cl ≤ cos y^2*top := by
  have d : e (y^2) cl = (1 + cosPS 9 (2*y))/2 * (top:ℝ) := by
    norm_num [cl,e,ev,ofZ,cosPS,Nat.factorial,top]
    ring
  rw [d]
  have m := cosPS9_le_cos (2*y)
  rw [cos_two_mul] at m
  exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num [top])
set_option maxHeartbeats 1000000 in
lemma hi_trig (y : ℝ) : cos y^2*top ≤ e (y^2) ch := by
  have d : e (y^2) ch = (1 + cosPS 10 (2*y))/2 * (top:ℝ) := by
    norm_num [ch,e,ev,ofZ,cosPS,Nat.factorial,top]
    ring
  rw [d]
  have m := cos_le_cosPS10 (2*y)
  rw [cos_two_mul] at m
  exact mul_le_mul_of_nonneg_right (by linarith) (by norm_num [top])

#print axioms all_ok_true

theorem rational_bound (r : b ≤ π/2) (h : 0 < a) (k : a < b) (root : a+sin a=b-sin b)
    (m : t = (b-a)/2) :
    0 < e (t^2) denom ∧ sin a * e (t^2) denom ≤ sin b * e (t^2) num := by
  have w := d_mem r h k root
  rw [← m] at w
  have hi : t^2 < 0.417 := by nlinarith [w.1,w.2]
  have y := all_ok_true
  simp only [all_ok,Bool.and_eq_true] at y
  have v := positivity_on y.1.1.1.1 (sq_nonneg t) hi
  have np := positivity_on y.1.1.1.2 (sq_nonneg t) hi
  have nq := positivity_on y.1.1.2 (sq_nonneg t) hi
  have nl := positivity_on y.1.2 (sq_nonneg t) hi
  have nr := positivity_on y.2 (sq_nonneg t) hi
  simp only [score,e_minus,e_prod,e_square,e_plus,e_c,e_u,Int.cast_one] at v nq nl nr
  have pos : 0 < e (t^2) denom := by linarith only [nq]
  refine ⟨pos,upper_ratio r h k root m np pos ?_⟩
  have T : (0:ℝ) < top := by norm_num [top]
  have a1 := hi_trig t
  have a2 := lo_trig t
  have u : (top:ℝ) - e (t^2) ch ≤ top - cos t^2*top := by linarith
  have u' : e (t^2) cl - t^2*top ≤ cos t^2*top - t^2*top := by linarith
  have l := mul_le_mul_of_nonneg_right (mul_le_mul u u' nr (nl.trans u))
    (sq_nonneg (e (t^2) num + e (t^2) denom))
  have j := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right a1
    (show 0 ≤ t^2 * top by positivity)) (sq_nonneg (e (t^2) denom - e (t^2) num))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos T)
  linarith only [j,l,v]
#print axioms rational_bound
end
end DT.Half22
