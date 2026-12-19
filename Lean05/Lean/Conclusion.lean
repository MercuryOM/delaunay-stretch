import Compact
open Filter Topology
namespace DT
noncomputable section
def budget (δ : ℝ) : ℕ → ℝ
| 0 => δ
| n+1 => budget δ n / 2

def strips (v : ℕ → ℝ) (δ : ℝ) : ℕ → Windows
| 0 => []
| n+1 => (v n-budget δ n/4,v n+budget δ n/4) :: strips v δ n

theorem budget_pos {δ : ℝ} (pos : 0 < δ) (n : ℕ) : 0 < budget δ n := by
  induction n with
  | zero => exact pos
  | succ n ih => exact half_pos ih

theorem account (v : ℕ → ℝ) {δ : ℝ} (pos : 0 < δ) (n : ℕ) :
    Ordered (strips v δ n) ∧ cost (strips v δ n) + budget δ n = δ := by
  induction n with
  | zero => simp [strips,Ordered,cost,budget]
  | succ n ih =>
    constructor
    · intro p mem
      rcases List.mem_cons.mp mem with eq|tail
      · rw [eq]
        simp only
        linarith [budget_pos pos n]
      · exact ih.1 p tail
    · simp only [strips,cost,budget]
      linarith [ih.2]

theorem included (v : ℕ → ℝ) (δ : ℝ) (i n : ℕ) (lt : i < n) :
    (v i-budget δ i/4,v i+budget δ i/4) ∈ strips v δ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : i = n
    · subst i; simp [strips]
    · exact List.mem_cons_of_mem _ (ih (by omega))

theorem countable_cover {A : Set P} {h : P → ℝ} (compact : IsCompact A)
    (count : A.Countable) (cont : ContinuousOn h A) : Cover A h := by
  classical
  intro δ pos
  have k := compact.image_of_continuousOn cont
  by_cases nonempty : (h '' A).Nonempty
  · obtain ⟨v,range⟩ := (count.image h).exists_eq_range nonempty
    by_contra fail
    have bad : ∀ n, ∃ p ∈ A, ∀ q ∈ strips v δ n, h p ∉ Set.Ioo q.1 q.2 := by
      intro n
      by_contra! good
      obtain ⟨ord,eq⟩ := account v pos n
      exact fail ⟨strips v δ n,ord,by linarith [budget_pos pos n],good⟩
    choose p hp miss using bad
    obtain ⟨z,hz,j,hj,conv⟩ := k.tendsto_subseq
      (x := fun i => h (p i)) (fun i => ⟨p i,hp i,rfl⟩)
    rw [range] at hz
    obtain ⟨i,rfl⟩ := hz
    have mid : v i ∈ Set.Ioo (v i-budget δ i/4) (v i+budget δ i/4) := by
      constructor <;> linarith [budget_pos pos i]
    obtain ⟨m,hit,big⟩ := ((conv.eventually (isOpen_Ioo.mem_nhds mid)).and
      (eventually_gt_atTop i)).exists
    have le : m ≤ j m := hj.id_le m
    exact miss (j m) _ (included v δ i (j m) (by omega)) hit
  · refine ⟨[],by simp [Ordered],by simpa [cost] using pos.le,?_⟩
    exact fun p hp => (nonempty ⟨h p,p,hp,rfl⟩).elim

theorem sharp_from_geometry {U : ℝ} (hu : 1 ≤ U) (up : Core U)
    (T : ℕ → Mesh) (a b : P)
    (ends : ∀ n, a ∈ (T n).sites ∧ b ∈ (T n).sites) (ne : a ≠ b)
    (K A : Set P) (compact : IsCompact K) (sub : ∀ n, ∀ x ∈ (T n).sites, x ∈ K)
    (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ K)
    (h : P → ℝ) (cont : ContinuousOn h K) (cal : h b - h a = U * dist a b)
    (long : Long T h) (reg : Regular K A h) : Sharp U :=
  (sharp_iff hu).mpr ⟨up,compact_lower hu T a b ends ne K A compact sub h cont cal long reg
    (countable_cover exc count (cont.mono incl))⟩
#print axioms countable_cover
#print axioms sharp_from_geometry
end
end DT
