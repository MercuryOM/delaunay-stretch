import Collapse
import Walk
namespace DT.Ladder
noncomputable section

-- Attach the omitted initial and final arcs directly to the first and last disks.
def extend : List Step → Pair → Pair → List Step
| [], _, _ => []
| [s], u, v => [⟨fun i => u i + s.rail i + v i, 0⟩]
| s::t::ss, u, v => ⟨fun i => u i + s.rail i,s.gate⟩ :: extend (t::ss) (flat 0) v

theorem extend_length (ss : List Step) (u v : Pair) :
    (extend ss u v).length=ss.length := by
  induction ss generalizing u with
  | nil => rfl
  | cons a ss ih =>
    cases ss with
    | nil => rfl
    | cons b rest => simp only [extend,List.length_cons,ih]

theorem bridge_run {ss : List Step} {p q : Pair} {v : Pair} {z : ℝ}
    (r : Run ss p q) (ne : ss ≠ []) (out : ∀ i, z ≤ q i+v i)
    (a u : Pair) (entry : ∀ i, p i ≤ a i+u i) : Run (extend ss u v) a (flat z) := by
  induction r generalizing a u with
  | nil => contradiction
  | @cons s ss p m q first tail ih =>
    cases ss with
    | nil =>
      cases tail
      rw [extend]
      refine .cons ⟨?_,?_⟩ (.nil _)
      · intro; simp [flat]
      · intro i
        change z ≤ a i+(u i+s.rail i+v i)
        linarith [out i,entry i,first.2 i]
    | cons t rest =>
      rw [extend]
      refine .cons ⟨first.1,?_⟩ (ih (by simp) out m (flat 0) (by intro; simp [flat]))
      intro i
      change m i ≤ a i+(u i+s.rail i)
      linarith [first.2 i,entry i]

theorem padded_bound (ss : List Step) (u v : Pair)
    (ne : ss ≠ []) (nn : ∀ s ∈ ss, 0 ≤ s.gate) :
    padded ss u v ≤ price (extend ss u v) := by
  have out (i : Bool) : padded ss u v ≤ finish ss u i+v i := by
    cases i
    · exact min_le_right _ _
    · exact min_le_left _ _
  have path := bridge_run (exact_run ss u nn) ne out (flat 0) u (by intro; simp [flat])
  simpa using price_lower path

-- Only unpadded chains are supplied to the smaller-chain bound.
def AsChain (Realizes : List Step → ℝ → Prop) : Legal :=
  fun ss u v d => ss ≠ [] ∧ (∀ s ∈ ss, 0 ≤ s.gate) ∧ Realizes (extend ss u v) d

theorem from_shorter {R : List Step → ℝ → Prop} {N : ℕ} {U : ℝ}
    (sm : ∀ (ys : List Step) d, ys.length < N → R ys d → price ys ≤ U*d) :
    SmallerBound (AsChain R) N U := by
  rintro ss u v d len ⟨ne,nn,real⟩
  exact (padded_bound ss u v ne nn).trans (sm _ d (by rwa [extend_length]) real)

theorem attained_walk {F : Set (List Step)} {R : List Step → ℝ → Prop} {N : ℕ} {U B : ℝ}
    (hu : 1 ≤ U) (sm : ∀ (ys : List Step) d, ys.length < N → R ys d → price ys ≤ U*d)
    (fixed : ∀ xs ∈ F, xs.length = N)
    (sane : ∀ xs ∈ F, Sane xs)
    (box : ∀ xs ∈ F, ∀ s ∈ xs, Boxed B s)
    (classify : Boundary F (AsChain R) N)
    (bad : ∃ xs ∈ F, U < price xs) :
    ∃ xs ∈ F, U < price xs ∧ (∀ ys ∈ F, price ys ≤ price xs) ∧
        IsLeast {w : ℝ | ∃ i j, Walk xs ([],i) (xs,j) w} (price xs) := by
  obtain ⟨xs,hx,gt,maximal⟩ := extremum hu (from_shorter sm) fixed box classify bad
  exact ⟨xs,hx,gt,maximal,shortest (sane xs hx)⟩
#print axioms padded_bound
#print axioms attained_walk
end
end DT.Ladder
