import Arms
open Filter Topology
open scoped RealInnerProductSpace
namespace DT
noncomputable section
variable {K : Set P} {p q v e : P} {s m : ℝ}

theorem shifted (s : ℝ) (v z q : P) :
    val s v z - val s v q = s*dist z q^2 - 2*⟪v-s • q,z-q⟫ := by
  simp only [val,dist_eq_norm,norm_sub_sq_real,inner_sub_left,inner_sub_right,
    real_inner_smul_left,real_inner_self_eq_norm_sq]
  rw [real_inner_comm q z]
  ring

def Encloses (K : Set P) (e : P) (m : ℝ) :=
  ∀ n : P, 0 < ‖n‖ → ∃ z ∈ K, ∃ r : ℝ, dist z e ≤ r*m ∧
    (0.02+(r+0.02)^2/8)*m*‖n‖ < ⟪n,z-e⟫

theorem shield (h : Support K p q s v) (hm : 0 < m) (circle : Encloses K e m)
    (near : dist q e ≤ 0.02*m) : dist p q < 8*m := by
  by_contra! far
  let n := v-s • q
  have dp : 0 < dist p q := by linarith
  have eq : s*dist p q^2=2*⟪n,p-q⟫ := by
    have := shifted s v p q
    unfold n
    linarith [h.2.2.1]
  have radius : s*(8*m) ≤ 2*‖n‖ := by
    have H := (le_abs_self _).trans (abs_real_inner_le_norm n (p-q))
    rw [← dist_eq_norm p q] at H
    apply (mul_le_mul_of_nonneg_left far h.1).trans
    apply le_of_mul_le_mul_right _ dp
    nlinarith
  have hn : 0 < ‖n‖ := by
    rcases h.1.eq_or_lt with hs|hs
    · subst s
      have one := h.2.1
      simpa [n] using (show 0 < ‖v‖ by linarith)
    · linarith [mul_pos hs hm]
  obtain ⟨z,hz,r,zr,big⟩ := circle n hn
  have H : 2*⟪n,z-q⟫ ≤ s*dist z q^2 := by
    unfold n
    linarith [h.2.2.2 _ hz,h.2.2.1,shifted s v z q]
  have N := (le_abs_self _).trans (abs_real_inner_le_norm n (q-e))
  rw [← dist_eq_norm q e] at N
  have nbound := N.trans (mul_le_mul_of_nonneg_left near hn.le)
  have len : dist z q ≤ (r+0.02)*m := by
    linarith [dist_triangle z e q,dist_comm q e]
  have sub := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg len 2) h.1
  have up := mul_le_mul_of_nonneg_right radius (mul_nonneg (sq_nonneg (r+0.02)) hm.le)
  rw [inner_sub_right] at H big nbound
  linarith

def Box (K : Set P) (e : P) (m x y r : ℝ) :=
  ∃ z ∈ K, dist z e ≤ r*m ∧ |(z-e) 0-x*m| ≤ 0.0001*m ∧ |(z-e) 1-y*m| ≤ 0.0001*m

structure FourGuards (K : Set P) (e : P) (m : ℝ) : Prop where
  north : Box K e m (-0.0226) 0.0907 0.094
  east : Box K e m 0.1856 0.0855 0.205
  south : Box K e m (-0.4057) (-1.3041) 1.366
  extra : Box K e m 1.6018 (-1.6767) 2.32

theorem from_box {x y r : ℝ} {n : P} (hm : 0 < m) (b : Box K e m x y r)
    (good : (0.0201+(r+0.02)^2/8)*(|n 0| + |n 1|) < x*n 0+y*n 1) :
    ∃ z ∈ K, ∃ r : ℝ, dist z e ≤ r*m ∧
      (0.02+(r+0.02)^2/8)*m*‖n‖ < ⟪n,z-e⟫ := by
  obtain ⟨z,hz,le,ex,ey⟩ := b
  refine ⟨z,hz,r,le,?_⟩
  have M : ‖n‖ ≤ |n 0| + |n 1| := by
    nlinarith [norm2 n, sq_abs (n 0),sq_abs (n 1),abs_nonneg (n 0),abs_nonneg (n 1),
      mul_nonneg (abs_nonneg (n 0)) (abs_nonneg (n 1))]
  have X := mul_le_mul_of_nonneg_left ex (abs_nonneg (n 0))
  have Y := mul_le_mul_of_nonneg_left ey (abs_nonneg (n 1))
  rw [← abs_mul] at X Y
  have Z := mul_le_mul_of_nonneg_left M
    (show 0 ≤ (0.02+(r+0.02)^2/8)*m by exact mul_nonneg (by nlinarith [sq_nonneg (r+0.02)]) hm.le)
  rw [dot2]
  linarith [(abs_le.mp X).1,(abs_le.mp Y).1,mul_lt_mul_of_pos_left good hm]

theorem guards_enclose (hm : 0 < m) (g : FourGuards K e m) : Encloses K e m := by
  intro n hn
  have M : 0 < |n 0| + |n 1| := by
    by_contra! neg
    have a : |n 0|=0 := by linarith [abs_nonneg (n 0),abs_nonneg (n 1)]
    have b : |n 1|=0 := by linarith [abs_nonneg (n 0),abs_nonneg (n 1)]
    have := norm2 n
    rw [abs_eq_zero.mp a,abs_eq_zero.mp b] at this
    nlinarith
  by_contra bad
  have f : ∀ x y r, Box K e m x y r →
      x*n 0+y*n 1 ≤ (0.0201+(r+0.02)^2/8)*(|n 0| + |n 1|) :=
    fun _ _ _ h => le_of_not_gt fun a => bad (from_box hm h a)
  have a := f _ _ _ g.north
  have b := f _ _ _ g.east
  have c := f _ _ _ g.south
  have d := f _ _ _ g.extra
  rcases le_total 0 (n 0) with x|x <;> rcases le_total 0 (n 1) with y|y
  · rw [abs_of_nonneg x,abs_of_nonneg y] at *;linarith
  · rw [abs_of_nonneg x,abs_of_nonpos y] at *;linarith
  · rw [abs_of_nonpos x,abs_of_nonneg y] at *;linarith
  · rw [abs_of_nonpos x,abs_of_nonpos y] at *;linarith

#print axioms shield
#print axioms guards_enclose
end
end DT
