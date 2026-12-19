import Reductions
namespace DT.Ladder
open Filter Topology
noncomputable section

def exitGate : List Step → ℝ → ℝ
| [], g => g
| s::ss, _ => exitGate ss s.gate

theorem exit_ok {xs : List Step} {a b : Pair} {g : ℝ} (r : Run xs a b) (entry : Gate a g) :
    Gate b (exitGate xs g) := by
  induction r generalizing g with
  | nil => exact entry
  | cons h _ ih => exact ih h.1

-- Legal describes the (possibly padded) rail data of a genuine shorter chain.
-- It is an input relation. No stretch bound is included in the definition.
abbrev Legal := List Step → Pair → Pair → ℝ → Prop
inductive Pieces (L : Legal) (N : ℕ) :
    ℝ → List Step → Bool → Bool → ℝ → Prop
| free {g xs i} (hz : SameRail xs i) : Pieces L N g xs i i 0
| cross {g xs i} (nn : 0 ≤ g) (hz : SameRail xs (!i)) : Pieces L N g xs i (!i) g
| block {g xs ys i j u v D} (er : Erase xs ys)
    (a : Pad i g u) (b : Pad j (exitGate xs g) v)
    (smaller : ys.length < N) (legal : L ys u v D) :
    Pieces L N g xs i j D
| glue {g xs ys i j k D E} : Pieces L N g xs i j D →
    Pieces L N (exitGate xs g) ys j k E → Pieces L N g (xs++ys) i k (D+E)

def SmallerBound (L : Legal) (N : ℕ) (U : ℝ) :=
  ∀ ys u v D, ys.length < N → L ys u v D → padded ys u v ≤ U*D

variable {L : Legal} {N : ℕ} {U g D : ℝ} {xs : List Step} {i j : Bool}

theorem concatenate (parts : Pieces L N g xs i j D) (hu : 1 ≤ U)
    (small : SmallerBound L N U) {a b : Pair} (entry : Gate a g)
    (r : Run xs a b) : b j-a i ≤ U*D := by
  induction parts generalizing a b with
  | free hz => simpa using sub_nonpos.mpr (zero_cost r hz)
  | @cross g xs i nn hz =>
    have := zero_cost r hz
    linarith [entry i,mul_le_mul_of_nonneg_right hu nn]
  | block er pa pb lt legal =>
    exact (pad_transfer (erase_run er r) entry (exit_ok r entry) pa pb).trans
      (small _ _ _ _ lt legal)
  | @glue g xs ys i j k D E _ _ ih jh =>
    obtain ⟨m,h1,h2⟩ := run_split (xs:=xs) r
    rw [mul_add]
    linarith [ih entry h1,jh (exit_ok h1 entry) h2]

theorem decomposed_bound (parts : Pieces L N 0 xs i j D) (hu : 1 ≤ U)
    (small : SmallerBound L N U) (nn : ∀ s ∈ xs, 0 ≤ s.gate) :
    price xs ≤ U*D := by
  have entry : Gate (flat 0) 0 := by intro; simp [flat]
  have le := concatenate parts hu small entry (exact_run xs _ nn)
  simp only [flat,sub_zero] at le
  unfold price
  cases j
  · exact (min_le_right _ _).trans le
  · exact (min_le_left _ _).trans le

-- If a convergent sequence retains a strict margin, a decomposition
-- produces an actual smaller violating chain, not merely a limiting bound.
theorem descend {seq : ℕ → List Step} {dist : ℕ → ℝ} {gap : ℝ}
    (shape : Tracks seq xs) (len : Tendsto dist atTop (𝓝 D)) (hg : 0 < gap)
    (fail : ∀ᶠ n in atTop, U*dist n+gap ≤ price (seq n))
    (parts : Pieces L N 0 xs i j D) (hu : 1 ≤ U)
    (nn : ∀ s ∈ xs, 0 ≤ s.gate) :
    ∃ ys u v d, ys.length < N ∧ L ys u v d ∧ U*d < padded ys u v := by
  have keep := le_of_tendsto_of_tendsto ((len.const_mul U).add_const gap) (price_limit shape) fail
  by_contra! no
  have sm : SmallerBound L N U := no
  linarith [decomposed_bound parts hu sm nn]
#print axioms concatenate
#print axioms descend
end
end DT.Ladder
