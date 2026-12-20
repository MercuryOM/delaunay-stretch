import Add24
import Checks24
import Lean24A
import Lean24B
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

open DT.Lanes24
def dims : Tr := (34,33,10)
def radix (w : ℕ) : Radix := ⟨dims,w⟩
def ex (j : Tri) : Tr := (j.1.val,j.2.1.val,j.2.2.val)
def place (j : Tri) : ℕ := idx j.1 j.2.1 j.2.2
def value (t : ℝ × ℝ × ℝ) (j : Tri) := wt t dims (ex j)
def delta (w : ℕ) (j : Tri) : ℤ := (2^w)^place j
def lift (k : Tr) (h : k ≤ dims) : Tri :=
  (⟨k.1,Nat.lt_succ_of_le h.1⟩,⟨k.2.1,Nat.lt_succ_of_le h.2.1⟩,⟨k.2.2,Nat.lt_succ_of_le h.2.2⟩)

lemma place_inj : Function.Injective place := by
  rintro ⟨i,j,k⟩ ⟨l,m,n⟩ h
  simp only [place,idx] at h
  ext <;> simp only <;> omega

lemma key_delta (w : ℕ) (j : Tri) : (radix w).signif (ex j) = delta w j := by
  unfold Radix.signif Radix.addr ex radix dims delta place idx
  rfl

section Groups
variable {α : Type} [Fintype α] (J : α → Tri) (v : α → ℤ)
def bucket (j : Tri) := ∑ i, if J i = j then v i else 0
lemma bucket_bound (j : Tri) : |bucket J v j| ≤ ∑ i, |v i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  split <;> simp
lemma sum_bucket_int (D : Tri → ℤ) :
    (∑ j, bucket J v j * D j) = ∑ i, v i * D (J i) := by
  simp only [bucket,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp
lemma sum_bucket_real (D : Tri → ℝ) :
    (∑ j, (bucket J v j : ℝ)*D j) = ∑ i, (v i:ℝ)*D (J i) := by
  simp only [bucket,Int.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp
end Groups

lemma to_coeff {p : Code} {a : ℝ} {t : ℝ × ℝ × ℝ} {w : ℕ}
    (f : Represents (radix w) t p a) (k : p.d = dims) :
    ∃ c : Tri → ℤ, (∀ j, |c j| ≤ p.mag) ∧
      (∑ j, c j * delta w j) = p.num ∧ (∑ j, (c j:ℝ)*value t j) = (p.den:ℝ)*a := by
  obtain ⟨-,α,z,e,v,hu,hm,hi,hf⟩ := f
  let J : α → Tri := fun i => lift (e i) ((hu i).trans_eq k)
  refine ⟨bucket J v,fun j => (bucket_bound J v j).trans hm,?_,?_⟩
  · rw [sum_bucket_int,← hi]
    exact Finset.sum_congr rfl fun i _ => by rw [← key_delta]; rfl
  · rw [sum_bucket_real,← hf,k]
    rfl

def raised (x : ℕ) (j : Tri) : ℤ := decode x j.1 j.2.1 j.2.2 *
   (Nat.choose 34 j.1.val:ℤ) * (Nat.choose 33 j.2.1.val:ℤ) * (Nat.choose 10 j.2.2.val:ℤ)
def wide (x w : ℕ) := Lean24B.liftPack 34 33 10 W w x BInt
lemma wide_eq (x w : ℕ) : wide x w = ∑ j, raised x j * delta w j := by
  rw [wide,Lean24B.liftPack_eq_sum]
  simp only [Fintype.sum_prod_type]
  rfl
lemma raised_real (x : ℕ) (t : ℝ × ℝ × ℝ) :
    (∑ j, (raised x j:ℝ) * value t j) = evalB3 (decode x) t.1 t.2.1 t.2.2 := by
  simp only [evalB3,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [raised,Int.cast_mul,Int.cast_natCast,value,wt,ex,dims,col,bernB]
  ring

lemma raised_bound (x : ℕ) (j : Tri) : |raised x j| ≤ 2^165 := by
  have m : |decode x j.1 j.2.1 j.2.2| ≤ 2^88 := by
    have u : getLane x (place j) < 2^88 := Nat.mod_lt _ (show 0 < 2^88 by positivity)
    unfold place at u
    unfold decode BInt B bBits
    rw [abs_le];omega
  have a : ((Nat.choose 34 j.1.val:ℕ):ℤ) ≤ 2^34 := by exact_mod_cast Nat.choose_le_two_pow _ _
  have b : ((Nat.choose 33 j.2.1.val:ℕ):ℤ) ≤ 2^33 := by exact_mod_cast Nat.choose_le_two_pow _ _
  have c : ((Nat.choose 10 j.2.2.val:ℕ):ℤ) ≤ 2^10 := by exact_mod_cast Nat.choose_le_two_pow _ _
  simp only [raised,abs_mul,Int.abs_natCast]
  exact (mul_le_mul (mul_le_mul (mul_le_mul m a (by positivity) (by positivity)) b
    (by positivity) (by positivity)) c (by positivity) (by positivity)).trans (by norm_num)
#print axioms raised_real

end DT.Fast24

