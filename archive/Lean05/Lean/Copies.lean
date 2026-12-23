import RingGuard
open Filter Topology
open scoped RealInnerProductSpace
namespace DT
noncomputable section

-- The two signs permit reflection within a layer and between arms.
def flip (a b : ℝ) (x : P) : P :=
  WithLp.toLp 2 (fun i : Fin 2 => if i=0 then a*x 0 else b*x 1)

theorem flip_norm {a b : ℝ} (A : a^2=1) (B : b^2=1) (x : P) :
    ‖flip a b x‖ = ‖x‖ := by
  have eq : ‖flip a b x‖^2=‖x‖^2 := by
    rw [norm2,norm2]
    simp only [flip,PiLp.toLp_apply,↓reduceIte,one_ne_zero]
    nlinarith [congrArg (fun t : ℝ => t*(x 0)^2) A,
      congrArg (fun t : ℝ => t*(x 1)^2) B]
  nlinarith [norm_nonneg x,norm_nonneg (flip a b x)]

theorem flip_inner (a b : ℝ) (x y : P) :
    ⟪x,flip a b y⟫=⟪flip a b x,y⟫ := by
  rw [dot2,dot2]
  simp [flip]
  ring

def HasCopy (K S : Set P) (e : P) (m : ℝ) :=
  ∃ a b : ℝ, a^2=1 ∧ b^2=1 ∧ ∀ z ∈ S, e + m • flip a b z ∈ K

variable {S K : Set P} {e p q v : P} {m k s : ℝ}

theorem copy_encloses (h : FourGuards S 0 1) (hm : 0 < m) (c : HasCopy K S e m) :
    Encloses K e m := by
  obtain ⟨a,b,A,B,sub⟩ := c
  intro n nn
  obtain ⟨z,hz,r,dr,lt⟩ := guards_enclose zero_lt_one h (flip a b n)
    (by rw [flip_norm A B]; exact nn)
  refine ⟨_,sub z hz,r,?_,?_⟩
  · rw [dist_zero_right,mul_one] at dr
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hm,flip_norm A B]
    exact (mul_le_mul_of_nonneg_left dr hm.le).trans_eq (mul_comm _ _)
  · rw [flip_norm A B,sub_zero] at lt
    rw [add_sub_cancel_left,real_inner_smul_right,flip_inner]
    linarith [mul_lt_mul_of_pos_left lt hm]

structure Tail (K : Set P) (e : P) (m k : ℝ) : Prop where
  mpos : 0 < m
  lo : 0.036 < k
  hi : k < 0.038
  model : ∃ S, FourGuards S 0 1 ∧ ∀ n : ℕ, HasCopy K S e (m*k^n)

theorem Tail.encloses (r : Tail K e m k) (i : ℕ) : Encloses K e (m*k^i) := by
  obtain ⟨S,h,c⟩ := r.model
  exact copy_encloses h (mul_pos r.mpos (pow_pos (by linarith [r.lo]) i)) (c i)

theorem tail_bound (r : Tail K e m k) (h : Support K p q s v) (i : ℕ)
    (near : dist q e ≤ 0.02*(m*k^i)) :
    dist p e < 8.02*(m*k^i) := by
  have H := shield h (mul_pos r.mpos (pow_pos (show 0 < k by linarith [r.lo]) i))
    (r.encloses i) near
  linarith [dist_triangle p q e]

theorem no_terminal (r : Tail K e m k) (h : Support K p e s v) : p=e := by
  have c := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=k) (by linarith [r.lo]) (by linarith [r.hi])
  have lim : Tendsto (fun n : ℕ => 8.02*(m*k^n)) atTop (𝓝 0) := by
    simpa using ((c.const_mul m).const_mul 8.02)
  have H (n : ℕ) : dist p e ≤ 8.02*(m*k^n) := by
    apply le_of_lt
    apply tail_bound r h
    rw [dist_self]
    exact mul_nonneg (by norm_num) (mul_nonneg r.mpos.le (pow_nonneg (by linarith [r.lo]) _))
  exact dist_le_zero.mp (ge_of_tendsto lim (Eventually.of_forall H))

theorem ratio_bound (r : Tail K e m k) (h : Support K p q s v)
    (near : dist q e ≤ 0.02*m) : dist p e ≤ 11139*dist q e := by
  classical
  by_cases ne : q=e
  · subst q;rw [no_terminal r h,dist_self];norm_num
  have c := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=k) (by linarith [r.lo]) (by linarith [r.hi])
  have lim : Tendsto (fun n : ℕ => 0.02*(m*k^n)) atTop (𝓝 0) := by
    simpa using ((c.const_mul m).const_mul 0.02)
  have ex : ∃ n : ℕ, 0.02*(m*k^n) < dist q e :=
    (lim.eventually_lt_const (dist_pos.mpr ne)).exists
  have nz : Nat.find ex ≠ 0 := by
    intro hz;have gt := Nat.find_spec ex;rw [hz,pow_zero,mul_one] at gt;linarith
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have gt := Nat.find_spec ex
  rw [hi,pow_succ] at gt
  have le := le_of_not_gt (Nat.find_min ex (show i < Nat.find ex by omega))
  have pos := mul_pos r.mpos (pow_pos (show 0 < k by linarith [r.lo]) i)
  linarith [tail_bound r h i le,mul_lt_mul_of_pos_left r.lo pos]
#print axioms no_terminal
#print axioms ratio_bound
end
end DT
