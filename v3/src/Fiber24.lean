import Lane24
open DT.Lean19J DT.Lean20H
namespace DT.Lanes24
variable {a : Fin 3} {r p x : ℕ}
def column (a : Fin 3) (x p : ℕ) (j : Fin (deg a+1)) : ℤ :=
  (getLane x (p+j.val*gap a) : ℤ) - BInt
def extend (a : Fin 3) (x p j : ℕ) : ℤ :=
  if h : j < deg a+1 then column a x p ⟨j,h⟩ else 0

lemma length_eq (a : Fin 3) : deg a + 1 = dim a := by unfold deg;have := dim_pos a;omega

lemma direct_lane (hx : fits x) (a : Fin 3) (p j : ℕ) (h : j+r < dim a) :
    (getLane (accumulate a x r) (p+j*gap a) : ℤ) =
      dcElem (extend a x p) r j + (2:ℤ)^r * BInt := by
  induction r generalizing j with
  | zero =>
    have k : j < deg a+1 := by rw [length_eq];omega
    simp [accumulate,dcElem,extend,k,column]
  | succ n ih =>
    rw [accum_add hx (by omega),Nat.cast_add,ih j (by omega),
        Nat.add_assoc p,show j * gap a + gap a = (j+1)*gap a by ring,
        ih (j+1) (by omega),dcElem,pow_succ]
    ring

lemma round_lower (v : ℕ) (r n : ℕ) (h : r ≤ n) (y : ℤ)
    (eq : (v:ℤ) = y + (2:ℤ)^r * BInt) :
    ((v/2^r:ℕ) - BInt : ℤ) * 2^n ≤ y * 2^(n-r) := by
  have u : ((v/2^r:ℕ):ℤ) * (2:ℤ)^r ≤ (v:ℤ) := by
    exact_mod_cast Nat.div_mul_le_self v (2^r)
  have k : ((v/2^r:ℕ) - BInt : ℤ) * 2^r ≤ y := by linarith
  have w := mul_le_mul_of_nonneg_right k (show 0 ≤ (2:ℤ)^(n-r) by positivity)
  rwa [mul_assoc,← pow_add,Nat.add_sub_of_le h] at w

def pos (a : Fin 3) (t : Tri) : Fin (deg a+1) := ⟨row a t, by rw [length_eq];exact row_lt a t⟩

lemma on_line (hx : fits x) (a : Fin 3) (t : Tri) (b : Bool) :
    ((getLane (half a x b) (addr t) : ℤ) - BInt)*2^(deg a) ≤
      subdiv1 b (column a x (first a t)) (pos a t) := by
  rw [half_val hx]
  have v := row_lt a t
  have m := length_eq a
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    have y := direct_lane (r:=row a t) hx a (first a t) 0 (by omega)
    rw [Nat.zero_mul,Nat.add_zero] at y
    have q := round_lower _ _ (deg a) (by omega) _ y
    exact q.trans_eq (dcElem_left_eq (column a x (first a t)) (pos a t))
  · simp only [ite_true]
    let f : Fin (deg a+1) := ⟨deg a - row a t,by omega⟩
    have w : deg a - f.val = row a t := by dsimp [f];omega
    have k : row a t + f.val < dim a := by omega
    have y := direct_lane hx a (first a t) (row a t) k
    rw [locate] at y
    have q := round_lower _ f.val (deg a) (by omega) _ y
    have t₁ := dcElem_right_eq (column a x (first a t)) f
    have eq : (⟨deg a-f.val,by omega⟩:Fin (deg a+1)) = pos a t := Fin.ext w
    rw [eq] at t₁
    conv_rhs at q => lhs; rw [← w]
    exact q.trans_eq t₁

lemma axis_sound (hx : fits x) (a : Fin 3) (b : Bool) (i : Fin 35) (j : Fin 34) (k : Fin 11) :
    decode (half a x b) i j k * (2:ℤ)^(deg a) ≤ subdivAxis a b (decode x) i j k := by
  have v := on_line hx a (i,j,k) b
  fin_cases a
  · have e : column 0 x (first 0 (i,j,k)) = (fun r : Fin 35 => decode x r j k) := by
      funext r
      unfold column first addr decode idx
      congr 3 <;> norm_num [row,gap,shape] <;> omega
    change _ ≤ subdiv1 b (column 0 x (first 0 (i,j,k))) i at v
    rw [e] at v
    cases b <;>exact v
  · have e : column 1 x (first 1 (i,j,k)) = (fun r : Fin 34 => decode x i r k) := by
      funext r
      unfold column first addr decode idx
      congr 3 <;> norm_num [row,gap,shape] <;> omega
    change _ ≤ subdiv1 b (column 1 x (first 1 (i,j,k))) j at v
    rw [e] at v
    cases b <;>exact v
  · have e : column 2 x (first 2 (i,j,k)) = (fun r : Fin 11 => decode x i j r) := by
      funext r
      unfold column first addr decode idx
      congr 3 <;> norm_num [row,gap,shape] <;> omega
    change _ ≤ subdiv1 b (column 2 x (first 2 (i,j,k))) k at v
    rw [e] at v
    cases b <;>exact v

#print axioms axis_sound
end DT.Lanes24
