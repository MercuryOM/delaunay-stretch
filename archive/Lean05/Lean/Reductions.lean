import Ladder
namespace DT.Ladder
open Filter Topology
noncomputable section

-- Order is pointwise. Weak labels do not have to be shortest prefixes.
theorem run_append {xs ys : List Step} {a b c : Pair}
    (x : Run xs a b) (y : Run ys b c) : Run (xs ++ ys) a c := by
  induction x with
  | nil => exact y
  | cons h _ ih => exact .cons h (ih y)

theorem run_split {xs ys : List Step} {a c : Pair} (r : Run (xs ++ ys) a c) :
    ∃ b, Run xs a b ∧ Run ys b c := by
  induction xs generalizing a with
  | nil => exact ⟨a,.nil _,r⟩
  | cons s xs ih =>
    cases r with
    | cons h t =>
      obtain ⟨b,h1,h2⟩ := ih t
      exact ⟨b,.cons h h1,h2⟩

-- Removing a gate adds successive rail lengths and keeps the later exit gate.
-- Zero-length rails need no special branch.
def merge (s t : Step) : Step := ⟨fun i => s.rail i + t.rail i,t.gate⟩
inductive Erase : List Step → List Step → Prop
| same (ss) : Erase ss ss
| one (xs : List Step) (s t : Step) (ys : List Step) :
    Erase (xs ++ s::t::ys) (xs ++ merge s t::ys)
| trans {xs ys zs} : Erase xs ys → Erase ys zs → Erase xs zs

theorem erase_run {xs ys : List Step} (h : Erase xs ys) {a b : Pair}
    (r : Run xs a b) : Run ys a b := by
  induction h with
  | same => exact r
  | trans _ _ ih jh => exact jh (ih r)
  | one xs s t ys =>
    obtain ⟨q,before,tail⟩ := run_split (xs:=xs) r
    cases tail with
    | cons F next =>
      cases next with
      | cons G left =>
        apply run_append before
        refine .cons ⟨G.1,?_⟩ left
        intro i
        simp only [merge]
        linarith [F.2 i,G.2 i]

theorem erase_count {xs ys : List Step} (h : Erase xs ys) :
    xs = ys ∨ ys.length < xs.length := by
  induction h with
  | same => exact .inl rfl
  | one => right; simp
  | trans _ _ ih jh =>
    rcases ih with rfl|lt
    · exact jh
    rcases jh with rfl|lt'
    · exact .inr lt
    exact .inr (lt_trans lt' lt)

-- For an exterior arc replacement, charge zero at the cut endpoint
-- and at most the opposite missing arc at the other endpoint.
def Pad (i : Bool) (g : ℝ) (u : Pair) :=
  0 ≤ u i ∧ g ≤ u (!i)

theorem pad_le {i : Bool} {g : ℝ} {u p : Pair} (h : Pad i g u)
    (gp : Gate p g) (k : Bool) : p k ≤ u k + p i ∧ p i ≤ p k + u k := by
  by_cases e : k = i
  · subst k; constructor <;> linarith [h.1]
  have ek : k = !i := by cases i <;> cases k <;> simp_all
  rw [ek]
  have j := gp (!i)
  simp only [Bool.not_not] at j
  constructor <;> linarith [h.2,gp i]

def padded (ss : List Step) (u v : Pair) : ℝ :=
  min (finish ss u true + v true) (finish ss u false + v false)

theorem run_mono {ss : List Step} {a b : Pair} (r : Run ss a b)
    {p : Pair} (h : ∀ i, a i ≤ p i) (i : Bool) : b i ≤ finish ss p i := by
  induction r generalizing p with
  | nil => exact h i
  | cons h1 _ ih => exact ih (propagate h1 h)

theorem pad_transfer {ss : List Step} {a b u v : Pair} {g k : ℝ} {i j : Bool}
    (r : Run ss a b) (ga : Gate a g) (gb : Gate b k) (inpad : Pad i g u)
    (outpad : Pad j k v) : b j-a i ≤ padded ss u v := by
  have part (s : Bool) : b j-a i ≤ finish ss u s + v s := by
    have le := run_mono r (p := fun z => u z+a i) (fun z => (pad_le inpad ga z).1) s
    rw [shift] at le
    linarith [(pad_le outpad gb s).2]
  exact le_min (part true) (part false)

-- Guarded by the left gate. A horizontal passage buys at most one chord.
def SameRail (xs : List Step) (i : Bool) := ∀ s ∈ xs, s.rail i = 0

theorem zero_cost {xs : List Step} {a b : Pair} {i : Bool}
    (r : Run xs a b) (zero : SameRail xs i) : b i ≤ a i := by
  induction r with
  | nil => exact le_rfl
  | @cons s ss p q r h _ ih =>
    have e := zero s (by simp)
    have u := ih (fun t h => zero t (List.mem_cons_of_mem _ h))
    linarith [h.2 i]

#print axioms erase_run
#print axioms erase_count
#print axioms pad_transfer
#print axioms zero_cost
end
end DT.Ladder
