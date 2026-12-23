import Copies
open Filter Topology
namespace DT
noncomputable section
variable {K : Set P} {p q v e : P} {s m k : ℝ} {i j : ℕ}

theorem support_swap (h : Support K p q s v) : Support K q p s v :=
  ⟨h.1,h.2.1,h.2.2.1.symm,fun z hz => h.2.2.1.symm.le.trans (h.2.2.2 z hz)⟩

-- The exceptional nonrepeated core is placed in layer zero.
def Band (e : P) (m k : ℝ) (p : P) (i : ℕ) :=
  0.45*(m*k^i) ≤ dist p e ∧ (i=0 ∨ dist p e ≤ 13*(m*k^i))

theorem no_skip (r : Tail K e m k) (h : Support K p q s v)
    (a : Band e m k p i) (b : Band e m k q j) : j ≤ i+2 := by
  by_contra! big
  have kp : 0 < k := by linarith [r.lo]
  have small : k ≤ 1 := by linarith [r.hi]
  have pos := mul_pos r.mpos (pow_pos kp i)
  have pos' := mul_pos r.mpos (pow_pos kp (i+1))
  have strict : k^2 < (0.038:ℝ)^2 := pow_lt_pow_left₀ r.hi kp.le (by decide)
  have bd : k^j ≤ k^(i+1)*k^2 := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one kp.le small (by omega)
  have ub := b.2.resolve_left (by omega)
  have near : dist q e ≤ 0.02*(m*k^(i+1)) := by
    have T := mul_le_mul_of_nonneg_left bd r.mpos.le
    have U := mul_lt_mul_of_pos_left strict pos'
    linarith
  have H := tail_bound r h (i+1) near
  rw [pow_succ] at H
  linarith [a.1,mul_lt_mul_of_pos_left r.hi pos]

structure ArmBands (K : Set P) (B : Set P) (e : P) (m k : ℝ) : Prop where
  tail : Tail K e m k
  cover : ∀ z ∈ B, z=e ∨ ∃ i, Band e m k z i

def Nearby (T : ℕ → Mesh) (K B : Set P) (e : P) (m k : ℝ) (h : P → ℝ) :=
  ∀ p ∈ B, ∀ q ∈ B, ∀ i j, Band e m k p i → Band e m k q j →
    i ≤ j+2 → j ≤ i+2 → dist p q < h q-h p → Obstruction T K p q

variable {B : Set P} {T : ℕ → Mesh} {h : P → ℝ}
theorem restrict_band (arm : ArmBands K B e m k) (test : Nearby T K B e m k h)
    (hp : p ∈ B) (hq : q ∈ B) (ne : p ≠ q) (supp : Support K p q s v)
    (gap : dist p q < h q-h p) : Obstruction T K p q := by
  rcases arm.cover p hp with rfl|⟨a,ha⟩
  · exact (ne (no_terminal arm.tail (support_swap supp)).symm).elim
  rcases arm.cover q hq with rfl|⟨b,hb⟩
  · exact (ne (no_terminal arm.tail supp)).elim
  exact test p hp q hq a b ha hb (no_skip arm.tail (support_swap supp) hb ha)
    (no_skip arm.tail supp ha hb) gap

def left (K : Set P) := {x ∈ K | x 0 ≤ 0}
def right (K : Set P) := {x ∈ K | 0 ≤ x 0}

theorem band_long {l r : P} (center : Center T K) (comp : IsCompact K)
    (sub : ∀ n, ∀ z ∈ (T n).sites, z ∈ K) (dense : Sample T K)
    (L : ArmBands K (left K) l m k) (R : ArmBands K (right K) r m k)
    (testL : Nearby T K (left K) l m k h) (testR : Nearby T K (right K) r m k h) :
    Long T h := by
  intro j hj x y p q edge xp yq ne
  have pk := comp.isClosed.mem_of_tendsto xp (Eventually.of_forall
    (fun n => sub _ _ ((T (j n)).ends (edge n)).1))
  have qk := comp.isClosed.mem_of_tendsto yq (Eventually.of_forall
    (fun n => sub _ _ ((T (j n)).ends (edge n)).2.1))
  obtain ⟨s,v,supp⟩ := limit_support dense hj edge xp yq
  by_contra! gap
  have same := common_side center dense hj edge xp yq pk qk
  have obs : Obstruction T K p q := by
    rcases mul_nonneg_iff.mp same with ⟨a,b⟩|⟨a,b⟩
    · exact restrict_band R testR ⟨pk,a⟩ ⟨qk,b⟩ ne supp gap
    · exact restrict_band L testL ⟨pk,a⟩ ⟨qk,b⟩ ne supp gap
  rcases obs with bad|bar|⟨save,fill⟩|⟨u,w,tu,tw,det⟩
  · exact excludes_four supp bad
  · exact barrier_excludes hj edge xp yq bar
  · exact blocked supp save fill
  · exact det (support_singular supp tu tw)

theorem sharp_near {l r : P} {U : ℝ} (hu : 1 ≤ U) (up : Core U)
    (center : Center T K) (ends : ∀ n, l ∈ (T n).sites ∧ r ∈ (T n).sites) (ne : l ≠ r)
    {A : Set P} (compact : IsCompact K) (sub : ∀ n, ∀ z ∈ (T n).sites, z ∈ K)
    (dense : Sample T K) (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ K)
    (cont : ContinuousOn h K) (cal : h r - h l = U * dist l r)
    (L : ArmBands K (left K) l m k) (R : ArmBands K (right K) r m k)
    (testL : Nearby T K (left K) l m k h) (testR : Nearby T K (right K) r m k h)
    (reg : Regular K A h) : Sharp U :=
  sharp_from_geometry hu up T l r ends ne K A compact sub exc count incl h cont cal
    (band_long center compact sub dense L R testL testR) reg
#print axioms no_skip
#print axioms sharp_near
end
end DT
