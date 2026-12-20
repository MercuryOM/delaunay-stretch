import Net23
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper
open DT.Int22
namespace DT.Safe23
noncomputable section

variable {V : Type} [Lin V] {f : V → ℝ}
def bn (f : V → ℝ) (n : ℕ) (t : ℝ) (p : List V) : ℝ :=
  ∑ i : Fin (n+1), f (p.getD i.val Lin.z) * bernB n i.val t

lemma plus_get (m : Reads f) (p q : List V) (i : ℕ) :
    f ((plus p q).getD i Lin.z) = f (p.getD i Lin.z)+ f (q.getD i Lin.z) := by
  induction p generalizing q i with
  | nil => simp [plus,List.getD,m.zero]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,List.getD,m.zero]
    | cons b q =>
      cases i
      · exact m.plus _ _
      · exact ih _ _
lemma scale_get (m : Reads f) (r : ℤ) (p : List V) (i : ℕ) :
    f ((scale r p).getD i Lin.z) = (r:ℝ)*f (p.getD i Lin.z) := by
  induction p generalizing i with
  | nil => simp [DT.Int22.scale,List.getD,m.zero]
  | cons a p ih =>
    cases i
    · exact m.scale _ _
    · exact ih _
lemma bn_reads (m : Reads f) (n : ℕ) (t : ℝ) : Reads (bn f n t) := by
  constructor
  · change bn f n t [] = 0
    simp [bn,List.getD,m.zero]
  · intro p q
    change bn f n t (plus p q) = _
    simp only [bn,plus_get m,add_mul,Finset.sum_add_distrib]
  · intro r p
    change bn f n t (scale r p) = _
    simp only [bn,scale_get m,Finset.mul_sum,mul_assoc]

lemma coeff_close {n i : ℕ} (l : i ≤ n) (x : ℝ) :
    ∑ k : Fin (n+1), ((coeff n k.val i:ℤ):ℝ) * bernB n k.val x =
    (n.factorial:ℝ)*x^i := by
  have w := sum_choose_mul_bernB n i l x
  rw [Fin.sum_univ_eq_sum_range (fun k => ((coeff n k i:ℤ):ℝ) * bernB n k x) (n+1)]
  calc
    _ = (i.factorial:ℝ)*(n-i).factorial *
        ∑ j ∈ Finset.range (n+1), (j.choose i:ℝ) * bernB n j x := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      unfold coeff;push_cast;ring
    _ = _ := by
      rw [w,← Nat.choose_mul_factorial_mul_factorial l]
      push_cast;ring

lemma weighted_eq (m : Reads f) (n j : ℕ) (p : List V) (k : ℕ) :
    f (weighted n j p k) =
      ∑ i ∈ Finset.range p.length, f (p.getD i Lin.z) * (coeff n j (k+i):ℝ) := by
  induction p generalizing k with
  | nil => simp [weighted,m.zero]
  | cons a p ih =>
    rw [weighted]
    split
    · rename_i e
      rw [m.zero]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      simp [coeff,Nat.choose_eq_zero_of_lt (show j < k+i by omega)]
    rw [m.plus,m.scale,ih,List.length_cons,Finset.sum_range_succ']
    simp only [List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,add_zero]
    rw [add_comm (∑ _ ∈ _, _),mul_comm (f a)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show k+1+i=k+(i+1) by omega]

lemma trans_eval (m : Reads f) (n : ℕ) (t : ℝ) (p : List V) (h : p.length ≤ n+1) :
    bn f n t (transform n p) = n.factorial * ev f t p := by
  have k (i : Fin (n+1)) :
      (transform n p).getD i.val Lin.z = weighted n i.val p 0 := by
    have ht : i.val < (transform n p).length := by simpa [transform] using i.2
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ht,Option.getD_some]
    simp [transform]
  unfold bn
  simp only [k,weighted_eq m,Nat.zero_add,Finset.sum_mul]
  rw [Finset.sum_comm,ev_sum _ Lin.z,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ n := by rw [Finset.mem_range] at hi;omega
  simp only [mul_assoc,← Finset.mul_sum]
  rw [coeff_close hle]
  ring
#print axioms trans_eval
end
end DT.Safe23
