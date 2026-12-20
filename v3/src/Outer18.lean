import Structure18
open Real Set DT.Lean17J DelaunayLean.ExactUpper
namespace DT.Turn
noncomputable section

def dT : ℕ → ℝ → ℝ
  | 0,_ => 0
  | 1,_ => 1
  | n+2,x => 2*chebT (n+1) x + 2*x*dT (n+1) x - dT n x

lemma deriv_t (n : ℕ) (x : ℝ) : HasDerivAt (chebT n) (dT n x) x := by
  induction n using Nat.twoStepInduction with
  | zero => simp only [show chebT 0 = fun _ => 1 by funext y;rfl,dT];exact hasDerivAt_const _ _
  | one => simp only [show chebT 1 = fun y => y by funext y;rfl,dT];exact hasDerivAt_id' _
  | more n a b =>
    have u := ((((hasDerivAt_id' x).const_mul 2).fun_mul b).sub a)
    simp only [dT]
    simpa only [mul_one] using! u

def tensor (T : ℕ → ℝ → ℝ) (x g y : ℝ) :=
  ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, ∑ k ∈ Finset.range 10,
    ((profCoefAt i j k : ℝ) / (Data.profDen : ℝ)) *
      T i x * chebT j g * chebT k y

theorem deriv_tensor (x g y : ℝ) :
    HasDerivAt (fun t => tensor chebT t g y) (tensor dT x g y) x := by
  unfold tensor
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  apply HasDerivAt.fun_sum
  intro k _
  exact (((deriv_t i x).const_mul _).mul_const _).mul_const _

def DerivativeBox : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (-1:ℝ) 1, 0 ≤ tensor dT x z y

theorem outer_anti (box : DerivativeBox) (U : ℝ) (g : ℝ) (hg : g ∈ Ioo (-(π/2)) (π/2))
    (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ π/2) (y : ℝ) (hy : y ∈ Icc (-1:ℝ) 1) :
    B_prof U v g y ≤ B_prof U u g y := by
  have l : 0 < π/2 := by positivity
  have z : g/(π/2) ∈ Icc (-1:ℝ) 1 :=
    ⟨(le_div_iff₀ l).mpr (by linarith [hg.1]),(div_le_iff₀ l).mpr (by linarith [hg.2])⟩
  have mono : MonotoneOn (fun t => tensor chebT t (g/(π/2)) y) (Icc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun x _ => (deriv_tensor _ _ _).continuousAt.continuousWithinAt
    · exact fun x _ => (deriv_tensor _ _ _).differentiableAt.differentiableWithinAt
    intro x hx
    rw [(deriv_tensor _ _ _).deriv]
    exact box x (interior_subset hx) _ z _ hy
  have dom (w : ℝ) (a : 0 ≤ w) (b : w ≤ π/2) : 1-w/(π/2) ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one l).mpr b),sub_le_self _ (div_nonneg a l.le)⟩
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left
  · exact mono (dom v (hu.trans huv) hv) (dom u hu (huv.trans hv))
      (sub_le_sub_left (div_le_div_of_nonneg_right huv l.le) _)
  · nlinarith [hy.1,hy.2]

theorem upper_of_boxes {U : ℝ} {K0 : ℝ → ℝ} (hu : π/2 ≤ U)
    (seam : ∀ g ∈ GDom, ∀ y ∈ YDom, ∀ q ∈ QDom, B_prof U (π/2) g y ≤ D_q U K0 q g y)
    (box : DerivativeBox) (disk : DiskTests U (K_pw U K0)) : Universal U :=
  piecewise_bound hu seam (outer_anti box U) disk

#print axioms upper_of_boxes
end
end DT.Turn
