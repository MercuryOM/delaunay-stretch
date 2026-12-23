import Pull
open Filter
namespace DT
noncomputable section
variable {K A : Set P} {p q v : P} {s : ℝ}

theorem shrink_support (h : Support K p q s v) (sub : A ⊆ K) : Support A p q s v :=
  ⟨h.1,h.2.1,h.2.2.1,fun z hz => h.2.2.2 z (sub hz)⟩

-- 'sites' can include witnesses outside the tested layers. A tag marks
-- two distinct points on the same circular fan, not arbitrary edges.
def Check (sites : Set P) (tag : P → P → Prop) (h : P → ℝ)
    (L : ℕ → Set P) (i j : ℕ) :=
  ∀ p ∈ L i, ∀ q ∈ L j, ∀ s v, Support sites p q s v →
    dist p q < |h q-h p| → tag p q

structure Window (K : Set P) (B : Set P) (e : P) (m k : ℝ) (T : ℕ → Mesh)
    (h : P → ℝ) where
  tail : Tail K e m k
  level : ℕ → Set P
  cover : ∀ x ∈ B, x=e ∨ ∃ i, x ∈ level i
  band : ∀ i, ∀ x ∈ level i, Band e m k x i
  S : Similar
  pool : Set P
  sub : pool ⊆ K
  copies : ∀ x ∈ pool, S.f x ∈ pool
  inner : ∀ i, 1 ≤ i → level i ⊆ pool
  prev : ∀ i, 1 ≤ i → ∀ x ∈ level (i+1), ∃ z ∈ level i, S.f z=x
  labels : ∀ x ∈ pool, ∀ y ∈ pool, |h (S.f y)-h (S.f x)|=S.k*|h y-h x|
  tag : P → P → Prop
  keep : ∀ x ∈ pool, ∀ y ∈ pool, tag x y → tag (S.f x) (S.f y)
  fan : ∀ x y, tag x y → Barrier T x y
  frontSet : Set P
  first : frontSet ⊆ K
  bodySet : Set P
  later : bodySet ⊆ pool

namespace Window
variable {T : ℕ → Mesh} {B : Set P} {m k : ℝ} {e : P} {h : P → ℝ}
variable (W : Window K B e m k T h)

def Six : Prop :=
  (∀ d : ℕ, d ≤ 2 → Check W.frontSet W.tag h W.level 0 d) ∧
  (∀ d : ℕ, d ≤ 2 → Check W.bodySet W.tag h W.level 1 (1+d))

theorem periodic (tests : W.Six) (i d : ℕ) (hd : d ≤ 2) :
    Check W.pool W.tag h W.level (i+1) ((i+1)+d) := by
  induction i with
  | zero =>
    intro x hx y hy a u hsup gap
    exact tests.2 d hd x hx y hy a u (shrink_support hsup W.later) gap
  | succ i ih =>
    intro x hx y hy a u hsup gap
    obtain ⟨z,hz,rfl⟩ := W.prev (i+1) (by omega) _ hx
    rw [show i+1+1+d = i+1+d+1 by omega] at hy
    obtain ⟨w,hw,rfl⟩ := W.prev (i+1+d) (by omega) _ hy
    obtain ⟨b,v,supp⟩ := pull W.S W.copies hsup
    have Z := W.inner (i+1) (by omega) hz
    have Y := W.inner (i+1+d) (by omega) hw
    rw [W.labels z Z w Y,W.S.scale] at gap
    exact W.keep z Z w Y (ih z hz w hw b v supp (lt_of_mul_lt_mul_left gap W.S.pos.le))

theorem forward (tests : W.Six) {i j : ℕ} (le : i ≤ j)
    (pi : p ∈ W.level i) (qj : q ∈ W.level j) (h0 : Support K p q s v)
    (gap : dist p q < |h q-h p|) : Barrier T p q := by
  have close := no_skip W.tail h0 (W.band _ _ pi) (W.band _ _ qj)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  apply W.fan
  cases i with
  | zero =>
    rw [zero_add] at qj
    exact tests.1 d (by omega) p pi q qj _ _ (shrink_support h0 W.first) gap
  | succ i =>
    exact W.periodic tests i d (by omega) p pi q qj _ _ (shrink_support h0 W.sub) gap

theorem covered (tests : W.Six) (hp : p ∈ B) (hq : q ∈ B) (ne : p ≠ q)
    (h0 : Support K p q s v) (gap : dist p q < h q-h p) : Barrier T p q := by
  rcases W.cover p hp with rfl|⟨i,hi⟩
  · exact (ne (no_terminal W.tail (support_swap h0)).symm).elim
  rcases W.cover q hq with rfl|⟨j,hj⟩
  · exact (ne (no_terminal W.tail h0)).elim
  have g := gap.trans_le (le_abs_self _)
  rcases le_total i j with le|le
  · exact W.forward tests le hi hj h0 g
  · rw [dist_comm,abs_sub_comm] at g
    exact barrier_reverse (W.forward tests le hj hi (support_swap h0) g)
end Window

theorem six_long {T : ℕ → Mesh} {h : P → ℝ} {l r : P} {m k : ℝ}
    (center : Center T K) (comp : IsCompact K)
    (sub : ∀ n, ∀ z ∈ (T n).sites, z ∈ K) (dense : Sample T K)
    (L : Window K (left K) l m k T h) (R : Window K (right K) r m k T h)
    (testsL : L.Six) (testsR : R.Six) : Long T h := by
  intro j hj x y p q edge xp yq ne
  have pk := comp.isClosed.mem_of_tendsto xp (Eventually.of_forall
    (fun n => sub _ _ ((T (j n)).ends (edge n)).1))
  have qk := comp.isClosed.mem_of_tendsto yq (Eventually.of_forall
    (fun n => sub _ _ ((T (j n)).ends (edge n)).2.1))
  obtain ⟨s,v,supp⟩ := limit_support dense hj edge xp yq
  by_contra! gap
  have same := common_side center dense hj edge xp yq pk qk
  apply barrier_excludes hj edge xp yq
  rcases mul_nonneg_iff.mp same with ⟨a,b⟩|⟨a,b⟩
  · exact R.covered testsR ⟨pk,a⟩ ⟨qk,b⟩ ne supp gap
  · exact L.covered testsL ⟨pk,a⟩ ⟨qk,b⟩ ne supp gap
#print axioms Window.periodic
#print axioms six_long
end
end DT
