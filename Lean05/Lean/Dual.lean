import Main
namespace DT
variable {T : Mesh} {x y : P} {w : ℝ}
def Labels (T : Mesh) (h : P → ℝ) : Prop :=
  ∀ a b, T.edge a b → h b - h a ≤ dist a b

theorem Labels.path {h : P → ℝ} (hh : Labels T h) (p : Route T x y w) :
    h y - h x ≤ w := by
  induction p with
  | nil => simp
  | @cons a b c r e _ ih => linarith [hh a b e]

-- A cap gives a finite label even at unreachable vertices.
def Costs (T : Mesh) (x : P) (B : ℝ) (a : P) : Set ℝ :=
  {w | w = B ∨ Route T x a w}
noncomputable def label (T : Mesh) (x : P) (B : ℝ) (a : P) := sInf (Costs T x B a)

variable {B : ℝ}
theorem cost_bdd (hb : 0 ≤ B) (a : P) : BddBelow (Costs T x B a) := by
  refine ⟨0,?_⟩
  rintro w (rfl|route)
  · exact hb
  · exact dist_nonneg.trans route.direct

theorem cap_le (hb : 0 ≤ B) (a : P) : label T x B a ≤ B :=
  csInf_le (cost_bdd hb a) (Or.inl rfl)

theorem label_start (hb : 0 ≤ B) : label T x B x = 0 := by
  apply le_antisymm
  · exact csInf_le (cost_bdd hb x) (Or.inr (.nil x))
  · apply le_csInf (show (Costs T x B x).Nonempty from ⟨B,Or.inl rfl⟩)
    rintro w (rfl|route)
    · exact hb
    · exact dist_nonneg.trans route.direct

theorem label_valid (hb : 0 ≤ B) : Labels T (label T x B) := by
  intro a b e
  suffices label T x B b - dist a b ≤ label T x B a by linarith
  apply le_csInf (show (Costs T x B a).Nonempty from ⟨B,Or.inl rfl⟩)
  rintro w (rfl|route)
  · exact (sub_le_self _ dist_nonneg).trans (cap_le hb b)
  · have step : Route T a b (dist a b + 0) := .cons e (.nil b)
    have hi : label T x B b ≤ w + (dist a b + 0) :=
      csInf_le (cost_bdd hb b) (Or.inr (route.append step))
    linarith

def Witnesses (U : ℝ) : Prop :=
  ∀ u : ℝ, u < U → ∃ T : Mesh, ∃ x ∈ T.sites, ∃ y ∈ T.sites, x ≠ y ∧
    ∃ h : P → ℝ, Labels T h ∧ u * dist x y < h y - h x

theorem witnesses_iff (U : ℝ) : Witnesses U ↔ ∀ u, Universal u → U ≤ u := by
  constructor
  · intro h u hu
    by_contra! lt
    obtain ⟨T,a,ha,b,hb,ne,f,hf,gap⟩ := h u lt
    obtain ⟨w,p,bound⟩ := hu T a ha b hb ne
    exact gap.not_ge ((hf.path p).trans bound)
  · intro least u lt
    obtain ⟨v,hv,vu⟩ := exists_between lt
    have bad : ¬ Universal v := fun ok => vu.not_ge (least v ok)
    unfold Universal at bad
    push Not at bad
    obtain ⟨T,a,ha,b,hb,ne,fail⟩ := bad
    let B := max 0 (v * dist a b)
    have pos : 0 ≤ B := le_max_left _ _
    refine ⟨T,a,ha,b,hb,ne,label T a B,label_valid pos,?_⟩
    rw [label_start pos,sub_zero]
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right hv (dist_pos.mpr ne))
    apply le_csInf (show (Costs T a B b).Nonempty from ⟨B,Or.inl rfl⟩)
    rintro w (eq|p)
    · rw [eq]; exact le_max_right _ _
    · by_contra! below
      exact fail ⟨w,p,below.le⟩

theorem sharp_iff {U : ℝ} (hu : 1 ≤ U) :
    Sharp U ↔ Core U ∧ Witnesses U := by
  rw [core_iff hu, witnesses_iff]
  exact ⟨fun h => ⟨h.1,fun _ hu' => h.2 hu'⟩,
    fun h => ⟨h.1,fun {u} hu' => h.2 u hu'⟩⟩

-- Arbitrarily small additive losses measured relative to the query length.
theorem from_approx {U : ℝ} (hu : 1 ≤ U)
    (approx : ∀ e : ℝ, 0 < e → ∃ T : Mesh, ∃ a ∈ T.sites, ∃ b ∈ T.sites, a ≠ b ∧
      ∃ h : P → ℝ, (∀ x y, T.edge x y → h y - h x ≤ (1+e)*dist x y) ∧
        (U-e)*dist a b ≤ h b - h a) : Witnesses U := by
  intro u lt
  let v := max 0 u
  have hv : 0 ≤ v := le_max_left _ _
  have hlt : v < U := max_lt (by linarith) lt
  let e := (U-v)/(2*(1+v))
  have he : 0 < e := div_pos (by linarith) (by linarith)
  have id : e * (2*(1+v)) = U-v := div_mul_cancel₀ _ (by linarith)
  obtain ⟨M,a,ha,b,hb,ne,h,edge,gap⟩ := approx e he
  have one : 0 < 1+e := by linarith
  refine ⟨M,a,ha,b,hb,ne,fun p => h p / (1+e),?_,?_⟩
  · intro x y xy
    rw [← sub_div,div_le_iff₀ one,mul_comm]
    exact edge x y xy
  · rw [← sub_div,lt_div_iff₀ one,mul_right_comm]
    apply lt_of_lt_of_le _ gap
    apply mul_lt_mul_of_pos_right _ (dist_pos.mpr ne)
    have := mul_le_mul_of_nonneg_right (show u ≤ v from le_max_right _ _) one.le
    nlinarith

theorem target_iff : Target ↔
    ∃ U : ℝ, 1.59349860184618149760 < U ∧ U < 1.59349860184618149764 ∧
      Core U ∧ Witnesses U := by
  unfold Target
  apply exists_congr
  intro U
  exact and_congr_right fun h => and_congr_right fun _ => sharp_iff (by linarith)
#print axioms from_approx
#print axioms target_iff
#print axioms sharp_iff
end DT
