import First20
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section

structure Entry where
  time : ℝ
  x : P
  y : P
namespace Entry
def len (e : Entry) := dist e.x e.y
def finish (e : Entry) := e.time + e.len
def shift (e : Entry) (d : ℝ) : Entry := ⟨d+e.time,e.x,e.y⟩
def before (e e' : Entry) := e = e' ∨ e.finish + dist e.y e'.x ≤ e'.time
structure Straddles (h : P → ℝ) (t L : ℝ) (e : Entry) : Prop where
  start : 0 ≤ e.time
  stop : e.finish ≤ L
  low : h e.x ≤ t
  high : t ≤ h e.y
structure Meets (h : P → ℝ) (T : Mesh) (a : P) (t w : ℝ) (e : Entry) : Prop where
  spans : Straddles h t w e
  adj : T.edge e.x e.y
  lead : dist a e.x ≤ e.time

variable {a b c : P} {w t d : ℝ} {e e' : Entry} {h : P → ℝ} {T : Mesh}
lemma move (m : Meets h T c t w e) (a : P) : Meets h T a t (dist a c+w) (e.shift (dist a c)) := by
  refine ⟨⟨add_nonneg dist_nonneg m.spans.start,?_,m.spans.low,m.spans.high⟩,m.adj,?_⟩
  · change dist a c + e.time + e.len ≤ _
    rw [add_assoc]
    exact add_le_add le_rfl m.spans.stop
  · exact (dist_triangle _ c _).trans (add_le_add le_rfl m.lead)

lemma move_order (m : before e e') (d : ℝ) : before (e.shift d) (e'.shift d) := by
  rcases m with rfl|k
  · exact .inl rfl
  right
  change d + e.time + e.len + dist e.y e'.x ≤ d + e'.time
  unfold finish at k
  linarith

theorem entries (h : P → ℝ) (r : Route T a b w) :
    ∃ E : ℝ → Entry, (∀ t ∈ Ioc (h a) (h b), Meets h T a t w (E t)) ∧
      ∀ t ∈ Ioc (h a) (h b), ∀ u ∈ Ioc (h a) (h b), t < u → before (E t) (E u) := by
  induction r with
  | nil x => exact ⟨fun _ => ⟨0,x,x⟩,by simp,by simp⟩
  | @cons a c b w ac cb ih =>
    obtain ⟨E,m,q⟩ := ih
    have hw := dist_nonneg.trans cb.direct
    refine ⟨fun t => if t ≤ h c then ⟨0,a,c⟩ else (E t).shift (dist a c),?_,?_⟩
    · intro t u
      dsimp
      split
      next k =>
        exact ⟨⟨le_rfl,by change 0+dist a c ≤ _; linarith,u.1.le,k⟩,ac,(dist_self _).le⟩
      next k => exact move (m _ ⟨lt_of_not_ge k,u.2⟩) a
    intro t u r v l
    dsimp
    by_cases ht : t ≤ h c
    · rw [if_pos ht]
      split
      · exact .inl rfl
      next k =>
        right
        change 0 + dist a c + dist c (E r).x ≤ dist a c + (E r).time
        rw [zero_add]
        exact add_le_add le_rfl (m _ ⟨lt_of_not_ge k,v.2⟩).lead
    · have z := lt_of_not_ge ht
      rw [if_neg ht,if_neg (z.trans l).not_ge]
      exact move_order (q _ ⟨z,u.2⟩ _ ⟨z.trans l,v.2⟩ l) _
#print axioms entries
end Entry
end
end DT.Layer20
