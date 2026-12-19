import Pieces
import Power
namespace DT.Ladder
noncomputable section

-- A station is indexed by the list of disks already passed.
abbrev Node := List Step × Bool
def label (x : Node) := finish x.1 (flat 0) x.2
def ok (g : ℝ) (s : Step) :=
  0 ≤ s.gate ∧ (∀ i, 0 ≤ s.rail i) ∧ g ≤ s.rail true + s.gate + s.rail false

theorem chord_ok (a b c d : P) (x y : ℝ) (u : dist a c ≤ x) (v : dist b d ≤ y) :
    ok (dist a b) ⟨fun i => if i then x else y,dist c d⟩ := by
  refine ⟨dist_nonneg,?_,?_⟩
  · intro i; cases i
    · exact dist_nonneg.trans v
    · exact dist_nonneg.trans u
  · change dist a b ≤ x + dist c d + y
    linarith [dist_triangle a c b,dist_triangle c d b,dist_comm d b]

theorem go_back {s : Step} {g : ℝ} {p : Pair} (h : Gate p g) (k : ok g s) (i : Bool) :
    p i ≤ advance s p i + s.rail i := by
  have u := h (!i)
  simp only [Bool.not_not] at u
  have sum : g ≤ s.rail (!i) + s.gate + s.rail i := by
    cases i <;> simp only [Bool.not_false,Bool.not_true] <;> linarith [k.2.2]
  unfold advance
  rw [min_def]
  split <;> linarith [k.2.1 i]

-- Prefix of xs. Every step in the graph comes from the fixed list xs.
def Sane (xs : List Step) :=
  ∀ pre s post, xs = pre ++ s :: post → ok (exitGate pre 0) s
inductive Edge (xs : List Step) : Node → Node → ℝ → Prop
| forward (pre post : List Step) (s : Step) (i : Bool) : xs = pre ++ s :: post →
    Edge xs (pre,i) (pre++[s],i) (s.rail i)
| reverse (pre post : List Step) (s : Step) (i : Bool) : xs = pre ++ s :: post →
    Edge xs (pre++[s],i) (pre,i) (s.rail i)
| gate (pre post : List Step) (i : Bool) : xs = pre ++ post →
    Edge xs (pre,i) (pre,!i) (exitGate pre 0)

inductive Walk (xs : List Step) : Node → Node → ℝ → Prop
| stop (x) : Walk xs x x 0
| last {x y z w v} : Walk xs x y w → Edge xs y z v → Walk xs x z (w+v)

variable {xs : List Step}
theorem sane_prefix (h : Sane xs) {pre post : List Step} (e : xs=pre++post) :
    Gate (finish pre (flat 0)) (exitGate pre 0) := by
  have nn : ∀ s ∈ pre, 0 ≤ s.gate := by
    intro s mem
    obtain ⟨l,r,eq⟩ := List.append_of_mem mem
    exact (h l s (r++post) (by rw [e,eq];simp)).1
  exact exit_ok (exact_run pre _ nn) (by intro i;simp [flat])

theorem edge_bound (h : Sane xs) {x y : Node} {w : ℝ} (e : Edge xs x y w) :
    label y ≤ label x + w := by
  cases e with
  | forward pre post s i eq =>
    simp only [label,append_finish]
    exact min_le_left _ _
  | reverse pre post s i eq =>
    simp only [label,append_finish]
    exact go_back (sane_prefix h eq) (h _ _ _ eq) i
  | gate pre post i eq => exact sane_prefix h eq i

theorem lower_walk (h : Sane xs) {x y : Node} {w : ℝ} (r : Walk xs x y w) :
    label y ≤ label x + w := by
  induction r with
  | stop => simp
  | last _ e ih => linarith [edge_bound h e]

theorem realize {pre : List Step} {i : Bool} {w : ℝ} (t : Travel pre (flat 0) i w)
    (post : List Step) (eq : xs = pre ++ post) :
    ∃ j, Walk xs ([],j) (pre,i) w := by
  generalize hp : flat 0 = p at t
  induction t generalizing post with
  | nil p i => subst p; exact ⟨i,.stop _⟩
  | @stay pre p i w s _ ih =>
    have er : xs = pre ++ s :: post := by simpa using eq
    obtain ⟨j,r⟩ := ih _ er hp
    exact ⟨j,.last r (.forward _ _ _ _ er)⟩
  | @swap pre p i w s _ ih =>
    have er : xs = pre ++ s :: post := by simpa using eq
    obtain ⟨j,r⟩ := ih _ er hp
    have exit : exitGate (pre++[s]) 0 = s.gate := by
      suffices ∀ g, exitGate (pre++[s]) g = s.gate from this 0
      clear * - pre s
      induction pre with
      | nil => intro; rfl
      | cons => intro; simp [exitGate, *]
    have cross := Edge.gate (xs:=xs) (pre++[s]) post (!i) eq
    rw [exit,Bool.not_not] at cross
    exact ⟨j,.last (.last r (.forward _ _ _ _ er)) cross⟩

theorem shortest (h : Sane xs) :
    IsLeast {w : ℝ | ∃ i j, Walk xs ([],i) (xs,j) w} (price xs) := by
  constructor
  · have atEnd (i) := realize (xs:=xs) (attainable xs (flat 0) i) [] (by simp)
    unfold price
    rw [min_def]
    split
    · obtain ⟨j,r⟩ := atEnd true;exact ⟨j,true,r⟩
    · obtain ⟨j,r⟩ := atEnd false;exact ⟨j,false,r⟩
  · rintro w ⟨i,j,r⟩
    have le : finish xs (flat 0) j ≤ 0+w := lower_walk h r
    rw [zero_add] at le
    unfold price
    cases j
    · exact (min_le_right _ _).trans le
    · exact (min_le_left _ _).trans le
#print axioms shortest
#print axioms chord_ok
end
end DT.Ladder
