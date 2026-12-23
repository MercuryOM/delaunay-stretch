import Pivot
open DT.Ladder
namespace DT.Penalty

theorem finish_mono (zs : List Step) {p q : Pair} (le : ∀ i, p i ≤ q i) :
    ∀ i, finish zs p i ≤ finish zs q i := by
  induction zs generalizing p q with
  | nil => exact le
  | cons s ss ih =>
    apply ih
    exact fun i => min_le_min (add_le_add_left (le i) _)
      (add_le_add_left (add_le_add_left (le (!i)) _) _)

theorem paste (xs ys : List Step) (p : Pair) :
    finish (xs ++ ys) p = finish ys (finish xs p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons s ss ih => exact ih (advance s p)

theorem edit_price (xs ys : List Step) (s t : Step) (δ : ℝ)
    (g : 0 ≤ s.gate) (gate : s.gate = t.gate)
    (budget : ∀ i, advance s (finish xs (flat 0)) i + δ ≤
      finish xs (flat 0) i + t.rail i) :
    price (xs ++ s::ys) + δ ≤ price (xs ++ t::ys) := by
  let p := finish xs (flat 0)
  have le : ∀ i, advance s p i + δ ≤ advance t p i := by
    intro i
    apply le_min (budget i)
    have h := budget (!i)
    change advance s p (!i) + δ ≤ p (!i) + t.rail (!i) at h

    · have a := (tight p s g).1 (!i)
      simp only [Bool.not_not] at a
      linarith

  have aux (i : Bool) := finish_mono ys (p := fun j => advance s p j + δ)
    (q := advance t p) le i
  have b (i : Bool) : finish ys (advance s p) i + δ ≤ finish ys (advance t p) i := by
    rw [← shift]; exact aux i
  unfold price
  rw [paste,paste, ← min_add_add_right]
  exact min_le_min (b true) (b false)
end DT.Penalty
open DT.Ladder
namespace DT.Penalty

theorem flat_end_tail {x v : ℝ} {p : Sites} {xs : List Step} (h : StrictTail x p xs v)
    (a : Pair) : finish xs a true = finish xs a false := by
  induction h generalizing a with
  | last d _ _ =>
    simp [finish,advance,DiskData.cost,toll,pole,min_comm]
  | next d _ _ _ _ ih => exact ih (advance d.cost a)

theorem flat_end {x v : ℝ} {xs : List Step} (h : StrictRun x xs v) :
    finish xs (flat 0) true = finish xs (flat 0) false := by
  cases h with
  | first d _ _ ht => exact flat_end_tail ht (advance d.resetLeft.cost (flat 0))

theorem exact_sum (zs : List Step) (a : Pair)
    (tightAll : ∀ xs s ys, zs = xs ++ s::ys → ∀ i,
      finish xs a i + s.rail i ≤ advance s (finish xs a) i) :
    finish zs a true + finish zs a false = a true + a false + 2 * total zs := by
  induction zs generalizing a with
  | nil => simp [finish,total]
  | cons s ss ih =>
    have t (i : Bool) : advance s a i = a i + s.rail i :=
      le_antisymm (min_le_left _ _) (tightAll [] s ss rfl i)
    have b := ih (advance s a) (fun xs z ys e i =>
      tightAll (s::xs) z ys (by simp [e]) i)
    rw [t,t] at b
    change finish ss (advance s a) true + finish ss (advance s a) false =
      a true + a false + 2 * ((s.rail true+s.rail false)/2 + total ss)
    linarith

theorem unbalanced_slack {x v : ℝ} {zs : List Step} (h : StrictRun x zs v)
    (ne : price zs ≠ total zs) :
    ∃ xs s ys, zs = xs ++ s::ys ∧ ∃ i, advance s (finish xs (flat 0)) i <
      finish xs (flat 0) i + s.rail i := by
  by_contra! bad
  have eq := exact_sum zs (flat 0) bad
  have f := flat_end h
  apply ne
  unfold price
  rw [f,min_self]
  simp only [flat] at eq
  change finish zs (flat 0) true + finish zs (flat 0) false = 0 + 0 + 2 * total zs at eq
  linarith

theorem slack_edit (xs ys : List Step) (s t : Step) (i : Bool) (δ : ℝ)
    (g : 0 ≤ s.gate) (gate : s.gate = t.gate)
    (room : advance s (finish xs (flat 0)) i + 2*δ ≤ finish xs (flat 0) i + s.rail i)
    (a : t.rail i = s.rail i - δ) (b : t.rail (!i) = s.rail (!i) + δ) :
    price (xs ++ s::ys) + δ ≤ price (xs ++ t::ys) := by
  apply edit_price xs ys s t δ g gate
  intro j
  rcases (show j = i ∨ j = (!i) by cases i <;> cases j <;> simp) with rfl|rfl
  · linarith
  · linarith [(tight (finish xs (flat 0)) s g).2 (!i)]

#print axioms unbalanced_slack
#print axioms slack_edit
end DT.Penalty
