import Main

namespace DT.Ladder
noncomputable section
abbrev Pair := Bool → ℝ
def flat (z : ℝ) : Pair := fun _ => z
structure Step where
  rail : Pair
  gate : ℝ

def Gate (p : Pair) (g : ℝ) := ∀ i, p (!i) ≤ p i + g
def Across (s : Step) (p q : Pair) := Gate q s.gate ∧ ∀ i, q i ≤ p i + s.rail i
inductive Run : List Step → Pair → Pair → Prop
| nil (p) : Run [] p p
| cons {s ss p q r} : Across s p q → Run ss q r → Run (s::ss) p r

def advance (s : Step) (p : Pair) : Pair := fun i =>
  min (p i+s.rail i) (p (!i)+s.rail (!i)+s.gate)
def finish : List Step → Pair → Pair
| [], p => p
| s::ss, p => finish ss (advance s p)

theorem propagate {p q r : Pair} {s : Step} (a : Across s p q) (le : ∀ i, p i ≤ r i) :
    ∀ i, q i ≤ advance s r i := by
  intro i
  apply le_min
  · linarith [a.2 i,le i]
  · have h := a.1 (!i)
    simp only [Bool.not_not] at h
    linarith [a.2 (!i),le (!i)]

theorem dominated {ss : List Step} {p q : Pair} (r : Run ss p q) :
    ∀ i, q i ≤ finish ss p i := by
  suffices ∀ u : Pair, (∀ i, p i ≤ u i) → ∀ i, q i ≤ finish ss u i from this p (fun _ => le_rfl)
  induction r with
  | nil => exact fun _ h => h
  | cons a _ ih => exact fun _ h => ih _ (propagate a h)

theorem tight (p : Pair) (s : Step) (nn : 0 ≤ s.gate) : Across s p (advance s p) := by
  constructor
  · intro i
    unfold advance
    simp only [Bool.not_not]
    rcases le_total (p i+s.rail i) (p (!i)+s.rail (!i)+s.gate) with h|h
    · rw [min_eq_left h];exact min_le_right _ _
    · rw [min_eq_right h]
      exact (min_le_left _ _).trans (by linarith)
  · exact fun i => min_le_left _ _

theorem exact_run (ss : List Step) (p : Pair) (nn : ∀ s ∈ ss, 0 ≤ s.gate) :
    Run ss p (finish ss p) := by
  induction ss generalizing p with
  | nil => exact .nil _
  | cons s ss ih =>
    exact .cons (tight p s (nn s (by simp)))
      (ih _ (fun t h => nn t (List.mem_cons_of_mem _ h)))

-- A route selects one rail on each disk, then optionally crosses its exit.
inductive Travel : List Step → Pair → Bool → ℝ → Prop
| nil (p : Pair) (i : Bool) : Travel [] p i (p i)
| stay {ss p i w} (s : Step) : Travel ss p i w →
    Travel (ss ++ [s]) p i (w+s.rail i)
| swap {ss p i w} (s : Step) : Travel ss p (!i) w →
    Travel (ss ++ [s]) p i (w+s.rail (!i)+s.gate)

theorem append_finish (s : Step) (ss : List Step) (p : Pair) :
    finish (ss ++ [s]) p = advance s (finish ss p) := by
  induction ss generalizing p <;> simp [finish, *]

theorem attainable (ss : List Step) (p : Pair) (i : Bool) :
    Travel ss p i (finish ss p i) := by
  induction ss using List.reverseRecOn generalizing i with
  | nil => exact .nil _ _
  | append_singleton ss s ih =>
    rw [append_finish]
    unfold advance
    rcases le_total (finish ss p i+s.rail i)
      (finish ss p (!i)+s.rail (!i)+s.gate) with h|h
    · rw [min_eq_left h];exact .stay _ (ih _)
    · rw [min_eq_right h];exact .swap _ (ih _)

theorem optimal {ss : List Step} {p : Pair} {i : Bool} {w : ℝ} (r : Travel ss p i w) :
    finish ss p i ≤ w := by
  induction r with
  | nil => exact le_rfl
  | stay s _ ih =>
    rw [append_finish]
    exact (min_le_left _ _).trans (by linarith)
  | swap s _ ih =>
    rw [append_finish]
    exact (min_le_right _ _).trans (by linarith)

def price (ss : List Step) := min (finish ss (flat 0) true) (finish ss (flat 0) false)
theorem shift (ss : List Step) (p : Pair) (x : ℝ) (i : Bool) :
    finish ss (fun j => p j + x) i = finish ss p i + x := by
  induction ss generalizing p with
  | nil => rfl
  | cons a as ih =>
    have e : advance a (fun j => p j+x) = fun j => advance a p j+x := by
      funext j
      simp only [advance]
      rw [show p j+x+a.rail j = p j + a.rail j + x by ring,
        show p (!j)+x+a.rail (!j)+a.gate = p (!j)+a.rail (!j)+a.gate+x by ring]
      simp [min_def]; split <;> rfl
    simp only [finish,e,ih]

theorem price_lower {ss : List Step} {a b : ℝ} (h : Run ss (flat a) (flat b)) :
    b-a ≤ price ss := by
  have aux (i : Bool) : b-a ≤ finish ss (flat 0) i := by
    have eq := shift ss (flat 0) a i
    simp only [flat,zero_add] at eq
    have le : b ≤ finish ss (fun _ => a) i := dominated h i
    linarith
  exact le_min (aux true) (aux false)

open Filter Topology
def Converges (s : ℕ → Step) (z : Step) :=
  Tendsto (fun n => (s n).gate) atTop (𝓝 z.gate) ∧
    ∀ i, Tendsto (fun n => (s n).rail i) atTop (𝓝 (z.rail i))

inductive Tracks : (ℕ → List Step) → List Step → Prop
| nil : Tracks (fun _ => []) []
| cons {s z ss zs} : Converges s z → Tracks ss zs →
    Tracks (fun n => s n :: ss n) (z::zs)

theorem continuous_finish {ss : ℕ → List Step} {zs : List Step}
    (shape : Tracks ss zs) (p : ℕ → Pair) (q : Pair)
    (conv : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 (q i))) (i : Bool) :
    Tendsto (fun n => finish (ss n) (p n) i) atTop (𝓝 (finish zs q i)) := by
  induction shape generalizing p q with
  | nil => exact conv i
  | @cons s z tail lim hz _ ih =>
    apply ih (fun n => advance (s n) (p n)) (advance z q)
    intro j
    exact ((conv j).add (hz.2 j)).min (((conv (!j)).add (hz.2 (!j))).add hz.1)

theorem price_limit {ss : ℕ → List Step} {zs : List Step}
    (h : Tracks ss zs) : Tendsto (fun n => price (ss n)) atTop (𝓝 (price zs)) := by
  have t := continuous_finish h (fun _ => flat 0) (flat 0) (fun _ => tendsto_const_nhds)
  exact (t true).min (t false)
#print axioms price_limit
#print axioms price_lower
#print axioms attainable
#print axioms optimal
#print axioms dominated
#print axioms exact_run
end
end DT.Ladder
