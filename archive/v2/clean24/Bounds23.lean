import Trigs23
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper
open DT.Int22
namespace DT.Safe23
noncomputable section

lemma divides {d : ℕ} {x : ℝ} (v : 0 < d) (l : 0 ≤ x) (r : x ≤ (d:ℝ)) :
    ∃ i < d, (i:ℝ) ≤ x ∧ x ≤ (i:ℝ)+1 := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases k : (d:ℝ) ≤ x
    · exact ⟨d,by omega,k,by push_cast at r;linarith⟩
    obtain ⟨i,a,b,c⟩ := ih (by by_contra! n;have z : d = 0 := (by omega);subst d;norm_num at k;linarith)
      (le_of_not_ge k)
    exact ⟨i,by omega,b,c⟩

lemma bound_ok {p r : L} {d : ℕ} (v : 0 < d) (c : bound p d r = true) {x : ℝ}
    (m : x ∈ Domain) : |e x p| ≤ e x r := by
  obtain ⟨i,h,l,u⟩ := divides v (mul_nonneg m.1 (Nat.cast_nonneg d))
    (mul_le_of_le_one_left (Nat.cast_nonneg d) m.2)
  have q := List.all_eq_true.mp c i (List.mem_range.mpr h)
  simp only [Bool.and_eq_true] at q
  have f : (0:ℤ) < 100*(d:ℤ) := by omega
  have lo : (((100*(i:ℤ):ℤ)):ℝ) ≤ x*((100*(d:ℤ):ℤ):ℝ) := by push_cast;linarith
  have hi : x*((100*(d:ℤ):ℤ):ℝ) < ((100*((i:ℤ)+1)+1:ℤ):ℝ) := by push_cast;linarith
  have a := nn f q.1 lo hi
  have b := nn f q.2 lo hi
  rw [e_plus] at a
  rw [e_minus] at b
  rw [abs_le];constructor <;>linarith
lemma eps_e (x : ℝ) (n : ℕ) (d : ℤ) : e x (eps n d) = d * x^n := by
  induction n with
  | zero => simp [eps,e,ev,ofZ]
  | succ n ih =>
    unfold eps at *
    rw [List.replicate_succ,List.cons_append]
    change ((0:ℤ):ℝ)+x*e x _ = _
    rw [ih,pow_succ];push_cast;ring

def midL : ℝ := 1570796326794896619/1000000000000000000
set_option maxHeartbeats 2000000
lemma si_eq (x : ℝ) :
    e x si19 = tight*DT.Lean20J.Iv.sinPS 9 (midL*x) := by
  norm_num [e,ev,ofZ,si19,tight,DT.Lean20J.Iv.sinPS,Nat.factorial,midL]
  ring
lemma co_eq (x : ℝ) :
    e x co18 = tight*DT.Lean20J.Iv.cosPS 9 (midL*x) := by
  norm_num [e,ev,ofZ,co18,tight,DT.Lean20J.Iv.cosPS,Nat.factorial,midL]
  ring
variable {x : ℝ}
lemma si_ok (m : x ∈ Domain) :
    |sz x - DT.Lean20J.Iv.sinPS 9 (midL*x)| ≤ 0.0000000000009*x := by
  have p := bound_ok (by decide) certifiedS m
  rw [eS,e_minus,e_scale,si_eq,eps_e,abs_le] at p
  norm_num [tight,R] at p
  norm_num [abs_le,sz,R]
  constructor <;>linarith only [p.1,p.2]
lemma co_ok (m : x ∈ Domain) :
    |cz x - DT.Lean20J.Iv.cosPS 9 (midL*x)| ≤ 0.0000000000009*x^2 := by
  have p := bound_ok (by decide) certifiedC m
  rw [eC,e_minus,e_scale,co_eq,eps_e,abs_le] at p
  norm_num [tight,R] at p
  norm_num [abs_le,cz,R]
  constructor <;>linarith only [p.1,p.2]
lemma w_ok (m : x ∈ Domain) :
    |wz x - sz x*(1-cz x)| ≤ 0.000000000002*x^3 := by
  have p := bound_ok (by decide) certifiedW m
  rw [eW,e_minus,e_scale,e_prod,e_minus,e_c,eps_e,abs_le] at p
  norm_num [sqd,R] at p
  norm_num [abs_le,cz,wz,sz,R]
  constructor <;>linarith only [p.1,p.2]
lemma z_ok (m : x ∈ Domain) :
    |zz x - (sz x)^2| ≤ 0.000000000001*x^2 := by
  have p := bound_ok (by decide) certifiedZ m
  rw [eZ,e_minus,e_scale,e_square,eps_e,abs_le] at p
  norm_num [sqd,R] at p
  norm_num [abs_le,zz,sz,R]
  constructor <;>linarith only [p.1,p.2]
#print axioms co_ok
end
end DT.Safe23
