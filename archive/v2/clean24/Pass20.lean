import Entry20
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section

def Patches (K : Set P) (h : P → ℝ) (c : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (V : ι → Set P),
    (∀ p ∈ K, ∃ i, p ∈ V i) ∧
    (∀ i, ∀ x ∈ V i, ∀ y ∈ V i, h y - h x ≤ c * dist x y)
def Charted (K : Set P) (h : P → ℝ) := ∀ c : ℝ, 1 < c → Patches K h c

namespace Entry
variable {K : Set P} {h : P → ℝ} {L t u c : ℝ} {e f : Entry}
structure Valid (K : Set P) (h : P → ℝ) (t L : ℝ) (e : Entry) : Prop extends Straddles h t L e where
  xK : e.x ∈ K
  yK : e.y ∈ K
  bound : h e.y - h e.x ≤ e.len

def tick (h : P → ℝ) (e : Entry) (t : ℝ) := e.time + (t - h e.x)
lemma in_span (a : Valid K h t L e) : tick h e t ∈ Icc e.time e.finish := by
  unfold tick finish
  exact ⟨le_add_of_nonneg_right (sub_nonneg.mpr a.low),add_le_add le_rfl (by linarith [a.high,a.bound])⟩
lemma flat (a : Valid K h t L e) (d : e.len = 0) :
    t = h e.x ∧ e.y = e.x ∧ tick h e t = e.time := by
  have eq : e.x = e.y := dist_eq_zero.mp d
  have z : t = h e.x := le_antisymm (by rw [eq];exact a.high) a.low
  exact ⟨z,eq.symm,by simp [tick,z]⟩

lemma ticks (a : Valid K h t L e) (b : Valid K h u L f) (k : t < u) (w : before e f) :
    tick h e t ≤ tick h f u := by
  rcases w with rfl|d
  · unfold tick;linarith
  exact (in_span a).2.trans ((le_trans (le_add_of_nonneg_right dist_nonneg) d).trans (in_span b).1)

theorem traversal {l r : ℝ} (lr : l < r) (ec : 1 < c) (patch : Patches K h c)
    (E : ℝ → Entry)
    (ok : ∀ t ∈ Ioc l r, Valid K h t L (E t))
    (ord : ∀ t ∈ Ioc l r, ∀ u ∈ Ioc l r, t < u → before (E t) (E u)) :
    r-l ≤ c*L := by
  obtain ⟨ι,ci,V,cover,lip⟩ := patch
  letI := ci
  let F := fun t => t - c * tick h (E t) t
  let C : (ι ⊕ ℚ) → Set ℝ
    | .inl i => {t ∈ Ioc l r | (E t).len = 0 ∧ (E t).x ∈ V i}
    | .inr q => {t ∈ Ioc l r | (q:ℝ) ∈ Ioo (E t).time (E t).finish}
  have pc : 0 ≤ c := by linarith
  have h1 : ∀ t ∈ Ioc l r, ∃ i, t ∈ C i := by
    intro t m
    rcases (show 0 ≤ (E t).len from dist_nonneg).eq_or_lt with d|d
    · obtain ⟨i,k⟩ := cover _ (ok t m).xK
      exact ⟨.inl i,m,d.symm,k⟩
    obtain ⟨q,a,b⟩ := exists_rat_btwn (show (E t).time < (E t).finish by unfold finish;linarith)
    exact ⟨.inr q,m,a,b⟩
  have h2 : ∀ t ∈ Ioc l r, F t ≤ t := by
    intro t m
    exact sub_le_self _ (mul_nonneg pc ((ok t m).start.trans (in_span (ok t m)).1))
  have h3 : ∀ t ∈ Ioc l r, ∀ u ∈ Ioc l r, t < u → F u - F t ≤ u-t := by
    intro t a u b k
    have w := mul_le_mul_of_nonneg_left (ticks (ok t a) (ok u b) k (ord _ a _ b k)) pc
    unfold F
    linarith
  have h4 : ∀ i, ∀ t ∈ C i, ∀ u ∈ C i, t < u → F u ≤ F t := by
    rintro (i|q) t ⟨a,d,da⟩ u ⟨b,z,zb⟩ k
    · obtain ⟨v,e,x⟩ := flat (ok t a) d
      obtain ⟨w,_,y⟩ := flat (ok u b) z
      have m := lip i _ da _ zb
      have bound : dist (E t).x (E u).x ≤ (E u).time - (E t).time := by
        rcases ord _ a _ b k with eq|gap
        · rw [eq,dist_self,sub_self]
        · unfold finish at gap
          rw [d,e] at gap
          linarith
      unfold F
      rw [x,y]
      linarith [mul_le_mul_of_nonneg_left bound pc]
    · have eq : E t = E u := by
        rcases ord _ a _ b k with eq|gap
        · exact eq
        linarith [dist_nonneg (x:=(E t).y) (y:=(E u).x)]
      unfold F tick
      rw [eq]
      nlinarith [mul_pos (sub_pos.mpr k) (sub_pos.mpr ec)]
  have y := countable_slope C h1 lr h2 h3 h4
  have last := ok r ⟨lr,le_rfl⟩
  unfold F at y
  linarith [mul_le_mul_of_nonneg_left ((in_span last).2.trans last.stop) pc]
#print axioms traversal
end Entry
end
end DT.Layer20
