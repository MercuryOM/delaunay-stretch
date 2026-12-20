import StripSweep21
open scoped RealInnerProductSpace
namespace DT
noncomputable section
variable {p q u w : P} {a b x y : ℝ}

theorem guard_gate (base : |b-a|=‖q-p‖)
    (lo : ⟪q-p,u⟫ ≤ (b-a)*x) (hi : (b-a)*y ≤ ⟪q-p,w⟫)
    (nz : 0 < ‖q-p‖) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (sg : 0 ≤ b-a) :
    (b+t*y)-(a+s*x) ≤ dist (p+s • u) (q+t • w) := by
  have eq : b-a=‖q-p‖ := by rwa [abs_of_nonneg sg] at base
  have z := real_inner_le_norm (q-p) ((q+t • w)-(p+s • u))
  rw [show q+t • w-(p+s • u) = (q-p)+t • w-s • u by module,inner_sub_right,
    inner_add_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at z
  rw [dist_comm,dist_eq_norm,show q+t • w-(p+s • u) = (q-p)+t • w-s • u by module]
  rw [eq] at lo hi
  apply le_of_mul_le_mul_left _ nz
  linarith only [z,mul_le_mul_of_nonneg_left lo hs,mul_le_mul_of_nonneg_left hi ht,
    congrArg (fun j => ‖q-p‖*j) eq]

-- No sign choice needed, even for the two slopes.
theorem gate_abs (base : |b-a|=‖q-p‖)
    (lo : ⟪q-p,u⟫ ≤ (b-a)*x) (hi : (b-a)*y ≤ ⟪q-p,w⟫)
    (nz : 0 < ‖q-p‖) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (small : |t*y-s*x| ≤ ‖q-p‖) :
    |(b+t*y)-(a+s*x)| ≤ dist (p+s • u) (q+t • w) := by
  rcases le_total a b with e|e
  · have g := sub_nonneg.mpr e
    have h := guard_gate base lo hi nz hs ht g
    rw [abs_of_nonneg g] at base
    rw [abs_of_nonneg (show 0 ≤ (b+t*y)-(a+s*x) by linarith [(abs_le.mp small).1])]
    exact h
  · have g := sub_nonneg.mpr e
    have h := guard_gate (a:= -a) (b:= -b) (x:= -x) (y:= -y) (u:=u) (w:=w)
      (by rw [neg_sub_neg,abs_sub_comm];exact base) (by linarith) (by linarith)
      nz hs ht (by linarith)
    rw [abs_of_nonpos (sub_nonpos.mpr e)] at base
    rw [abs_of_nonpos (show (b+t*y)-(a+s*x) ≤ 0 by linarith [(abs_le.mp small).2])]
    linarith

theorem ray_labels {r l : ℕ → ℝ}
    (step : ∀ i, |l i - l (i+1)| ≤ r i-r (i+1)) {i j : ℕ} (order : i ≤ j) :
    |l i - l j| ≤ r i - r j := by
  induction j,order using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have h := abs_sub_le (l i) (l j) (l (j+1))
    linarith [step j]
#print axioms gate_abs
#print axioms ray_labels
end
end DT
