import LocalEdit
open DT.Ladder DT.Lean16B
namespace DT.Penalty

theorem slack_positive {p q : Sites} (d : DiskData p q) (a : Pair)
    (ga : Gate a (toll p)) (i : Bool)
    (sl : advance d.cost a i < a i + d.cost.rail i) : 0 < d.cost.rail i := by
  have h := ga (!i)
  simp only [Bool.not_not] at h
  have bound : toll p ≤ d.cost.rail i + d.cost.rail (!i) + d.cost.gate := by
    have u := dist_triangle (p true) (q true) (p false)
    have v := dist_triangle (q true) (q false) (p false)
    rw [dist_comm (q false)] at v
    have b : toll p ≤ d.cost.rail true + d.cost.rail false + toll q := by
      unfold toll
      linarith [dist_le_rail d true,dist_le_rail d false]
    cases i
    · rw [add_comm (d.cost.rail false)]; exact b
    · exact b
  unfold advance at sl
  rcases min_lt_iff.mp sl with z|z
  · exact (lt_irrefl _ z).elim
  linarith

theorem tail_gate {x v : ℝ} {p : Sites} {zs : List Step}
    (h : StrictTail x p zs v) (a : Pair) (ga : Gate a (toll p))
    (xs ys : List Step) (s : Step) (eq : zs = xs ++ s::ys) :
    ∃ p' q' : Sites, ∃ d : DiskData p' q', s = d.cost ∧ Gate (finish xs a) (toll p') := by
  induction h generalizing a xs with
  | last d _ _ =>
    cases xs with
    | nil =>
      simp at eq
      exact ⟨_,_,d.resetRight,eq.1.symm,ga⟩
    | cons => simp at eq
  | next d _ _ _ _ ih =>
    cases xs with
    | nil =>
      simp at eq
      exact ⟨_,_,d,eq.1.symm,ga⟩
    | cons z zs =>
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨ez,et⟩ := eq
      subst z
      exact ih (advance d.cost a) (tight a d.cost dist_nonneg).1 zs et

theorem live_rail {x v : ℝ} {zs : List Step} (h : StrictRun x zs v)
    (ne : price zs ≠ total zs) :
    ∃ xs s ys i, zs = xs ++ s::ys ∧ 0 ≤ s.gate ∧ 0 < s.rail i ∧
      advance s (finish xs (flat 0)) i < finish xs (flat 0) i + s.rail i := by
  obtain ⟨xs,s,ys,eq,i,sl⟩ := unbalanced_slack h ne
  refine ⟨xs,s,ys,i,eq,?_,?_,sl⟩ <;> cases h with
  | first d _ _ ht =>
    cases xs with
    | nil =>
      simp at eq
      rw [← eq.1] at sl ⊢
      first | exact dist_nonneg | exact slack_positive d.resetLeft (flat 0) (by intro j; simp [flat,toll,pole]) i sl
    | cons z zs =>
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨ez,tail⟩ := eq
      subst z
      obtain ⟨p,q,b,rfl,gb⟩ := tail_gate ht _ (tight (flat 0) d.resetLeft.cost dist_nonneg).1 zs ys s tail
      first | exact dist_nonneg | exact slack_positive b _ gb i sl
#print axioms live_rail
end DT.Penalty


