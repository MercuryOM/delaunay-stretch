import Levels20
import Mathlib.Topology.Algebra.Module.Cardinality
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section

variable {a b : ℝ} {F : ℝ → ℝ}
lemma first_level (inc : ∀ t ∈ Ioc a b, F t ≤ t)
    (up : ∀ y ∈ Ioc a b, ∀ z ∈ Ioc a b, y < z → F z - F y ≤ z-y)
    (ab : a < b) {r : ℝ} (hr : r ∈ Ioo a (F b)) :
    ∃ y ∈ Ioc a b, F y = r ∧ ∀ z ∈ Ioc a b, F z ≥ r → y ≤ z := by
  let A := {t ∈ Ioc a b | F t ≥ r}
  have n : A.Nonempty := ⟨b,⟨ab,le_rfl⟩,hr.2.le⟩
  have low : r ∈ lowerBounds A := fun z m => le_trans m.2 (inc z m.1)
  let y := sInf A
  have k : ∀ z ∈ A, y ≤ z := fun _ m => csInf_le ⟨r,low⟩ m
  have m : y ∈ Ioc a b := ⟨hr.1.trans_le (le_csInf n low),k _ ⟨⟨ab,le_rfl⟩,hr.2.le⟩⟩
  refine ⟨y,m,le_antisymm ?_ ?_,fun z p h => k z ⟨p,h⟩⟩
  · by_contra! h
    obtain ⟨z,l,u⟩ := exists_between (max_lt m.1 (show y-(F y-r) < y by linarith))
    have zmem : z ∈ Ioc a b := ⟨(le_max_left _ _).trans_lt l,u.le.trans m.2⟩
    exact (k z ⟨zmem, by linarith [up z zmem y m u,(max_lt_iff.mp l).2]⟩).not_gt u
  · by_contra! h
    obtain ⟨z,hz,u⟩ := exists_lt_of_csInf_lt n (show y < y+(r-F y) by linarith)
    rcases (k z hz).eq_or_lt with e|e
    · rw [e] at h;exact hz.2.not_gt h
    linarith [up y m z hz.1 e,show r ≤ F z from hz.2]

theorem countable_slope {ι : Type} [Countable ι] (C : ι → Set ℝ)
    (cover : ∀ y ∈ Ioc a b, ∃ i, y ∈ C i)
    (ab : a < b) (inc : ∀ t ∈ Ioc a b, F t ≤ t)
    (up : ∀ y ∈ Ioc a b, ∀ z ∈ Ioc a b, y < z → F z - F y ≤ z-y)
    (piece : ∀ i, ∀ y ∈ C i, ∀ z ∈ C i, y < z → F z ≤ F y) : F b ≤ a := by
  by_contra! ha
  have pick : ∀ r : Ioo a (F b), ∃ y ∈ Ioc a b, F y = r ∧ ∀ z ∈ Ioc a b, F z ≥ r → y ≤ z :=
    fun r => first_level inc up ab r.property
  choose y m e w using pick
  choose c hc using (fun r => cover (y r) (m r))
  have check : ∀ r s, c r = c s → (r:ℝ) ≤ (s:ℝ) := by
    intro r s same
    by_contra! lt
    have le := w s (y r) (m r) (by rw [e];exact lt.le)
    rcases le.eq_or_lt with h|h
    · have z := e s;rw [h,e] at z; exact lt.ne z.symm
    · have z := piece (c r) _ (by rw [same]; exact hc s) _ (hc r) h
      rw [e,e] at z;exact z.not_gt lt
  have inj : Function.Injective c :=
    fun r s h => Subtype.ext (le_antisymm (check r s h) (check s r h.symm))
  obtain ⟨enc,hen⟩ := (countable_iff_exists_injective ι).mp inferInstance
  have small : (Ioo a (F b)).Countable := Set.countable_iff_exists_injective.mpr ⟨enc ∘ c,hen.comp inj⟩
  have no := interior_eq_empty_iff_dense_compl.mpr (small.dense_compl ℝ)
  rw [isOpen_Ioo.interior_eq] at no
  exact (nonempty_Ioo.mpr ha).ne_empty no
#print axioms countable_slope
end
end DT.Layer20
