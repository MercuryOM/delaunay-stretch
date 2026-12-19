import Shortcut
open Filter
open scoped RealInnerProductSpace
namespace DT
noncomputable section
variable {p q a b v : P} {K : Set P} {s : ℝ}

def inc (p q a b : P) : ℝ :=
  turn p q a * (‖b‖^2 - ‖p‖^2) - turn p q b * (‖a‖^2 - ‖p‖^2)
    + turn p a b * (‖q‖^2 - ‖p‖^2)

def Four (K : Set P) (p q : P) : Prop :=
  ∃ a ∈ K, ∃ b ∈ K, 0 < turn p q a ∧ turn p q b < 0 ∧ inc p q a b < 0

theorem dot2 (v x : P) : ⟪v,x⟫ = v 0*x 0 + v 1*x 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two,mul_comm]

theorem four_identity (p q a b v : P) (s : ℝ) :
    turn p q a * (val s v b - val s v p) -
    turn p q b * (val s v a - val s v p) +
    turn p a b * (val s v q - val s v p) = s * inc p q a b := by
  simp only [inc,turn,val,dot2]
  ring

theorem unique_normal (ta : 0 < turn p q a) (eq : ⟪v,q⟫ = ⟪v,p⟫)
    (ea : ⟪v,a⟫ = ⟪v,p⟫) : v = 0 := by
  simp only [dot2] at eq ea
  have u : v 0 * turn p q a = 0 := by
    unfold turn
    linarith [congrArg (fun t : ℝ => t*(a 1-p 1)) eq,
      congrArg (fun t : ℝ => t*(q 1-p 1)) ea]
  have w : v 1 * turn p q a = 0 := by
    unfold turn
    linarith [congrArg (fun t : ℝ => t*(a 0-p 0)) eq,
      congrArg (fun t : ℝ => t*(q 0-p 0)) ea]
  apply PiLp.ext
  intro i
  fin_cases i
  · exact (mul_eq_zero.mp u).resolve_right ta.ne'
  · exact (mul_eq_zero.mp w).resolve_right ta.ne'

theorem excludes_four (h : Support K p q s v) (bad : Four K p q) : False := by
  obtain ⟨a,ha,b,hb,ta,tb,det⟩ := bad
  have A := sub_nonneg.mpr (h.2.2.2 _ ha)
  have B := sub_nonneg.mpr (h.2.2.2 _ hb)
  have pos := mul_nonneg ta.le B
  have neg := mul_nonpos_of_nonpos_of_nonneg tb.le A
  have eq := four_identity p q a b v s
  rw [← h.2.2.1,sub_self,mul_zero,add_zero] at eq
  rcases h.1.eq_or_lt with z|gt
  · subst s
    have tie : val 0 v a = val 0 v p := by
      by_contra ne
      have strict := mul_neg_of_neg_of_pos tb (lt_of_le_of_ne A
        (Ne.symm (sub_ne_zero.mpr ne)))
      linarith
    have zero : v = 0 := by
      have qp := h.2.2.1
      unfold val at qp tie
      exact unique_normal ta (by linarith) (by linarith)
    have norm := h.2.1
    simp [zero] at norm
  · linarith [mul_neg_of_pos_of_neg gt det]

def LocalTests (T : ℕ → Mesh) (K : Set P) (h : P → ℝ) :=
  ∀ p ∈ K, ∀ q ∈ K, dist p q < h q - h p → Four K p q ∨ Barrier T p q

theorem long_of_local {T : ℕ → Mesh} (comp : IsCompact K)
    (sub : ∀ n, ∀ x ∈ (T n).sites, x ∈ K) (dense : Sample T K)
    (h : P → ℝ) (test : LocalTests T K h) : Long T h := by
  intro j hj x y p q edge xp yq _
  have pk := comp.isClosed.mem_of_tendsto xp (Eventually.of_forall
    (fun n => sub _ _ ((T (j n)).ends (edge n)).1))
  have qk := comp.isClosed.mem_of_tendsto yq (Eventually.of_forall
    (fun n => sub _ _ ((T (j n)).ends (edge n)).2.1))
  by_contra! gap
  rcases test p pk q qk gap with bad|bar
  · obtain ⟨s,v,supp⟩ := limit_support dense hj edge xp yq
    exact excludes_four supp bad
  · exact barrier_excludes hj edge xp yq bar

theorem sharp_from_local {T : ℕ → Mesh} {U : ℝ} (hu : 1 ≤ U) (up : Core U)
    (ends : ∀ n, a ∈ (T n).sites ∧ b ∈ (T n).sites) (ne : a ≠ b)
    {A : Set P} (compact : IsCompact K) (sub : ∀ n, ∀ x ∈ (T n).sites, x ∈ K)
    (dense : Sample T K) (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ K)
    (h : P → ℝ) (cont : ContinuousOn h K) (cal : h b - h a = U * dist a b)
    (test : LocalTests T K h) (reg : Regular K A h) : Sharp U :=
  sharp_from_geometry hu up T a b ends ne K A compact sub exc count incl h cont cal
    (long_of_local compact sub dense h test) reg
#print axioms sharp_from_local
#print axioms excludes_four
#print axioms long_of_local
end
end DT
