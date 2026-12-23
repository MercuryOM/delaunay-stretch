import LiveRail
open DT.Ladder
namespace DT.Penalty
noncomputable section
def mulStep (d : ℝ) (s : Step) : Step := ⟨fun i => d*s.rail i,d*s.gate⟩

theorem scaled_finish (zs : List Step) {d : ℝ} (hd : 0 ≤ d) (a : Pair) (i : Bool) :
    finish (zs.map (mulStep d)) (fun j => d*a j) i = d * finish zs a i := by
  induction zs generalizing a with
  | nil => rfl
  | cons s ss ih =>
    have eq : advance (mulStep d s) (fun j => d*a j) = fun j => d * advance s a j := by
      funext j
      simp only [advance,mulStep,mul_min_of_nonneg _ _ hd,mul_add]
    simp only [List.map_cons,finish,eq,ih]

theorem scaled_score (zs : List Step) {d : ℝ} (hd : 0 ≤ d) (e : ℝ) :
    score e (zs.map (mulStep d)) = d * score e zs := by
  have p (i : Bool) : finish (zs.map (mulStep d)) (flat 0) i = d * finish zs (flat 0) i := by
    have aux := scaled_finish zs hd (flat 0) i
    rw [show (fun j => d * flat 0 j) = flat 0 by funext j;simp [flat]] at aux
    exact aux
  have t : total (zs.map (mulStep d)) = d * total zs := by
    clear p
    induction zs with
    | nil => simp [total]
    | cons s ss ih =>
      change (d*s.rail true+d*s.rail false)/2 + total (ss.map (mulStep d)) =
        d * ((s.rail true+s.rail false)/2 + total ss)
      rw [ih];ring
  unfold score price
  rw [p,p,t,← mul_min_of_nonneg _ _ hd]
  ring

def Fits (zs : List Step) (d : ℝ) : Prop :=
  0 < d ∧ ∃ us, StrictRun 0 us 1 ∧ us.map (mulStep d) = zs

theorem compare_fit {xs ys : List Step} {s t : Step} {e d : ℝ}
    (mx : ∀ us, StrictRun 0 us 1 → us.length = (xs ++ s::ys).length →
      score e us ≤ score e (xs ++ s::ys))
    (fit : Fits (xs ++ t::ys) d) :
    score e (xs ++ t::ys) ≤ d * score e (xs ++ s::ys) := by
  obtain ⟨hd,us,hu,eq⟩ := fit
  have len := congrArg List.length eq
  rw [← eq,scaled_score us hd.le]
  exact mul_le_mul_of_nonneg_left (mx us hu (by simpa using len)) hd.le

def swapArc (s : Step) (i : Bool) (δ : ℝ) : Step :=
  ⟨fun j => if j = i then s.rail j - δ else s.rail j + δ,s.gate⟩

theorem swap_gain (xs ys : List Step) (s : Step) (i : Bool) (δ e : ℝ)
    (g : 0 ≤ s.gate)
    (room : advance s (finish xs (flat 0)) i + 2*δ ≤ finish xs (flat 0) i + s.rail i) :
    score e (xs ++ s::ys) + δ ≤ score e (xs ++ swapArc s i δ::ys) := by
  have p := slack_edit xs ys s (swapArc s i δ) i δ g rfl room
    (by simp [swapArc]) (by cases i <;> simp [swapArc])
  have t : total (xs ++ swapArc s i δ::ys) = total (xs ++ s::ys) := by
    cases i <;> simp [total,swapArc]
  unfold score
  rw [t]
  linarith

theorem no_pair {xs ys : List Step} {s : Step} {i : Bool} {δ e dp dm : ℝ}
    (mx : ∀ us, StrictRun 0 us 1 → us.length = (xs ++ s::ys).length →
      score e us ≤ score e (xs ++ s::ys))
    (hq : 0 < score e (xs ++ s::ys)) (g : 0 ≤ s.gate)
    (room : advance s (finish xs (flat 0)) i + 2*|δ| ≤ finish xs (flat 0) i + s.rail i)
    (plus : Fits (xs ++ swapArc s i δ::ys) dp)
    (minus : Fits (xs ++ swapArc s i (-δ)::ys) dm) :
    2 ≤ dp+dm := by
  have a := (swap_gain xs ys s i δ e g (by linarith [le_abs_self δ])).trans (compare_fit mx plus)
  have b := (swap_gain xs ys s i (-δ) e g (by linarith [neg_le_abs δ])).trans (compare_fit mx minus)
  exact le_of_mul_le_mul_right (by linarith : 2 * score e (xs ++ s::ys) ≤
    (dp+dm)*score e (xs ++ s::ys)) hq
def trimArc (s : Step) (i : Bool) (δ : ℝ) : Step :=
  ⟨fun j => if j = i then s.rail j - δ else s.rail j,s.gate⟩

theorem no_trim {xs ys : List Step} {s : Step} {i : Bool} {δ e d : ℝ}
    (mx : ∀ us, StrictRun 0 us 1 → us.length = (xs ++ s::ys).length →
      score e us ≤ score e (xs ++ s::ys))
    (hq : 0 < score e (xs ++ s::ys)) (g : 0 ≤ s.gate) (he : 0 < e) (hδ : 0 < δ)
    (room : advance s (finish xs (flat 0)) i + δ ≤ finish xs (flat 0) i + s.rail i)
    (fit : Fits (xs ++ trimArc s i δ::ys) d) : 1 < d := by
  have u := compare_fit mx fit
  have h := edit_price xs ys s (trimArc s i δ) 0 g rfl (by
    intro j
    by_cases hj : j = i
    · subst j
      simp only [trimArc,if_true];linarith
    · simp only [trimArc,if_neg hj,add_zero]
      exact (tight _ s g).2 j)
  have t : total (xs ++ trimArc s i δ::ys) = total (xs ++ s::ys) - δ/2 := by
    cases i <;> simp [total,trimArc] <;> ring
  apply lt_of_mul_lt_mul_right _ hq.le
  rw [one_mul]
  apply lt_of_lt_of_le _ u
  unfold score
  rw [t]
  linarith [mul_pos he hδ]
#print axioms no_pair
#print axioms no_trim
end
end DT.Penalty
