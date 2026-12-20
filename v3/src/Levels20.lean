import Joint19
import Lean16H_RightArm
import Integrated
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section


def layer (D : RealConfigJointData) (i : ℕ) := simIter D.E D.k i '' D.T0
def selfScale (D : RealConfigJointData) (h : P → ℝ) :=
  ∀ x ∈ rightPool D, ∀ y ∈ rightPool D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|
structure FiniteBands (D : RealConfigJointData) (h : P → ℝ) : Prop where
  guards : FourGuards (rightPool D) D.E D.m
  base : CellOK D.K (rightTag D) h D.Core D.Core
  start : ∀ i < 4, CellOK D.K (rightTag D) h D.Core (layer D i)
  cycles : ∀ i < 5, CellOK (rightPool D) (rightTag D) h D.T0 (layer D i)

variable {D : RealConfigJointData} {h : P → ℝ} {p q v : P} {s : ℝ} {i j : ℕ}
lemma inside (D : RealConfigJointData) (j : ℕ) : layer D j ⊆ rightPool D :=
  fun _ hz => Or.inl (mem_iUnion.mpr ⟨j,hz⟩)

lemma zero (D : RealConfigJointData) : layer D 0 = D.T0 := simIter_zero_image _ _ _
lemma step (D : RealConfigJointData) (i : ℕ) : layer D (i+1) = D.g.f '' layer D i := by
  unfold layer
  rw [image_image]
  congr 1
  funext x
  rw [simIter_succ]
  exact (realSim_f _ _ _).symm

lemma deep (z : q ∈ layer D j) (m : i+4 ≤ j) :
    dist q D.E ≤ 0.02*(D.m*D.k^i) := by
  obtain ⟨x,hx,rfl⟩ := z
  rw [dist_comm,simIter_dist_fix D.hk0.le]
  have h1 : D.k^j ≤ D.k^i * 0.038^4 := by
    exact (pow_le_pow_of_le_one D.hk0.le D.hk1.le m).trans (by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ D.hk0.le D.hk_hi.le _) (pow_nonneg D.hk0.le _))
  have h2 := mul_le_mul h1 (D.hT0_max x hx) dist_nonneg (by have := D.hk0; positivity)
  have h3 := mul_pos D.hm0 (pow_pos D.hk0 i)
  linarith

lemma core_far (fg : FourGuards (rightPool D) D.E D.m) (a : p ∈ D.Core) (b : q ∈ layer D j)
    (supp : Support D.K p q s v) : j < 4 := by
  by_contra! n
  have u : Tail D.K D.E D.m D.k := tail_right_of_guards D fg
  have z := tail_bound u supp 0 (deep b n)
  rw [pow_zero,mul_one,dist_comm] at z
  linarith [D.hCore_min _ a,D.hm0]

lemma pool_far (fg : FourGuards (rightPool D) D.E D.m) (a : p ∈ D.T0) (b : q ∈ layer D j)
    (supp : Support (rightPool D) p q s v) : j < 5 := by
  by_contra! n
  have u : Tail (rightPool D) D.E D.m D.k :=
    Lean12J.tail_of_pool_guards D.hm0 D.hk_lo D.hk_hi (Subset.refl _) (gRight_fixed D) (rightPool_copies D) fg
  have z := tail_bound u supp 1 (deep b n)
  rw [pow_one,dist_comm] at z
  linarith [D.hT0_min _ a,D.hm0,mul_lt_mul_of_pos_left D.hk_hi D.hm0]

lemma repeat_bound (f : FiniteBands D h) (k : selfScale D h) (i d : ℕ) :
    CellOK (rightPool D) (rightTag D) h (layer D i) (layer D (i+d)) := by
  induction i with
  | zero =>
    rw [zero_add,zero D]
    exact fun p a q b s v t => f.cycles d (pool_far f.guards a b t) p a q b s v t
  | succ i ih =>
    rw [Nat.succ_add,step,step D (i+d)]
    exact cellOK_rightPool_map_g D k (inside D i) (inside D (i+d)) ih

lemma inv {A B : Set P} (c : CellOK D.K (rightTag D) h A B) :
    CellOK D.K (rightTag D) h B A := by
  intro p a q b s v t e
  exact rightTag_symm D q p (c q b p a s v (support_swap t) (by rwa [dist_comm,abs_sub_comm]))

lemma layer_pairs (f : FiniteBands D h) (k : selfScale D h) (i j : ℕ) :
    CellOK D.K (rightTag D) h (layer D i) (layer D j) := by
  rcases le_total i j with q|q
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le q
    exact cellOK_K_of_rightPool D (repeat_bound f k i d)
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le q
    exact inv (cellOK_K_of_rightPool D (repeat_bound f k j d))

lemma right_check (f : FiniteBands D h) (k : selfScale D h) :
    CellOK D.K (rightTag D) h (right D.K) (right D.K) := by
  have t := tail_right_of_guards D f.guards
  rw [right_fullConfig_eq]
  intro p a q b s v c e
  have ne : p ≠ q := by rintro rfl; simp at e
  rcases a with (a|a)
  case inr => rw [mem_singleton_iff] at a;subst p; exact (ne (no_terminal t (support_swap c)).symm).elim
  rcases b with (b|b)
  case inr => rw [mem_singleton_iff] at b;subst q;exact (ne (no_terminal t c)).elim
  rcases a with a|a <;> rcases b with b|b
  · exact f.base p a q b s v c e
  · obtain ⟨j,jb⟩ := mem_iUnion.mp b
    exact f.start j (core_far f.guards a (j:=j) jb c) p a q jb s v c e
  · obtain ⟨j,ja⟩ := mem_iUnion.mp a
    exact inv (f.start j (core_far f.guards b (j:=j) ja (support_swap c))) p ja q b s v c e
  · obtain ⟨i,ia⟩ := mem_iUnion.mp a
    obtain ⟨j,jb⟩ := mem_iUnion.mp b
    exact layer_pairs f k i j p ia q jb s v c e
#print axioms right_check
end
end DT.Layer20
