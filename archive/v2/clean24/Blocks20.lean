import Charts20
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section


structure Blocks (D : RealConfigJointData) (h : P → ℝ) (lag : ℕ) : Prop where
  guards : FourGuards (rightPool D) D.E D.m
  base : CellOK D.K (rightTag D) h D.Core D.Core
  start : ∀ i < 4, CellOK D.K (rightTag D) h D.Core (layer D i)
  early : ∀ i < lag, ∀ d < 5, CellOK D.K (rightTag D) h (layer D i) (layer D (i+d))
  periodic : ∀ d < 5, CellOK (rightPool D) (rightTag D) h (layer D lag) (layer D (lag+d))

namespace Blocks
variable {D : RealConfigJointData} {h : P → ℝ} {lag i d : ℕ}

lemma narrow (f : Blocks D h lag) {p q v : P} {s : ℝ}
    (p0 : p ∈ layer D i) (q0 : q ∈ layer D (i+d)) (hs : Support D.K p q s v) : d < 5 := by
  by_contra! m
  have u : Tail D.K D.E D.m D.k := tail_right_of_guards D f.guards
  have w := tail_bound u hs (i+1) (deep q0 (by omega))
  obtain ⟨x,hx,rfl⟩ := p0
  rw [dist_comm,simIter_dist_fix D.hk0.le,pow_succ] at w
  have c := mul_le_mul_of_nonneg_left (D.hT0_min x hx) (pow_pos D.hk0 i).le
  have p := mul_pos D.hm0 (pow_pos D.hk0 i)
  linarith [mul_lt_mul_of_pos_left D.hk_hi p]

lemma push (f : Blocks D h lag) (k : selfScale D h) (hd : d < 5) (n : ℕ) :
    CellOK (rightPool D) (rightTag D) h (layer D (lag+n)) (layer D (lag+n+d)) := by
  induction n with
  | zero =>
    rw [Nat.add_zero]
    exact f.periodic _ hd
  | succ n ih =>
    rw [Nat.add_succ,Nat.succ_add,step,step D (lag+n+d)]
    exact cellOK_rightPool_map_g D k (inside D _) (inside D _) ih

lemma ahead (f : Blocks D h lag) (k : selfScale D h) (i d : ℕ) :
    CellOK D.K (rightTag D) h (layer D i) (layer D (i+d)) := by
  intro p x q y s v hs
  have hd := f.narrow x y hs
  rcases lt_or_ge i lag with a|a
  · exact f.early _ a d hd _ x _ y s v hs
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le a
  exact cellOK_K_of_rightPool D (f.push k hd n) _ x _ y s v hs

lemma layer_pairs (f : Blocks D h lag) (k : selfScale D h) (i j : ℕ) :
    CellOK D.K (rightTag D) h (layer D i) (layer D j) := by
  rcases le_total i j with q|q
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le q
    exact ahead f k i d
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le q
    exact inv (ahead f k j d)

lemma right_check (f : Blocks D h lag) (k : selfScale D h) :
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
lemma left_check (f : Blocks D h lag) (k : selfScale D h) (m : MirrorLabels D h) :
    CellOK D.K (leftTag D) h (left D.K) (left D.K) := by
  rw [← mirrorX_image_right]
  rintro _ ⟨p,a,rfl⟩ _ ⟨q,b,rfl⟩ s v c e
  rw [mirrorX_dist, m p a.1 q b.1] at e
  rw [← WindowMirror.mirror_f_eq_mirrorX p,← WindowMirror.mirror_f_eq_mirrorX q] at c
  obtain ⟨l,w,cc⟩ := support_pull_preimage WindowMirror.mirror c
  have sub : D.K ⊆ WindowMirror.mirror.f ⁻¹' D.K := by
    intro z hz
    change WindowMirror.mirror.f z ∈ D.K
    rw [WindowMirror.mirror_f_eq_mirrorX]
    exact mirrorX_mem_K D hz
  exact rightTag_mirror D p q (right_check f k p a q b l w (shrink_support cc sub) e)

theorem all_long {T : ℕ → Mesh} (f : Blocks D h lag) (k : selfScale D h) (m : MirrorLabels D h)
    (center : Center T D.K) (comp : IsCompact D.K)
    (sub : ∀ n, ∀ z ∈ (T n).sites, z ∈ D.K) (dense : Sample T D.K)
    (sp : ∀ idx : RealConfigIdx, Spokes T (D.F idx) (D.l idx) (D.r idx) (D.apex idx)) :
    Long T h := by
  intro j hj x y p q edge xp yq ne
  have pk := comp.isClosed.mem_of_tendsto xp (Eventually.of_forall
    (fun n => sub _ _ ((T (j n)).ends (edge n)).1))
  have qk := comp.isClosed.mem_of_tendsto yq (Eventually.of_forall
    (fun n => sub _ _ ((T (j n)).ends (edge n)).2.1))
  obtain ⟨s,v,supp⟩ := limit_support dense hj edge xp yq
  by_contra! gap
  have same := common_side center dense hj edge xp yq pk qk
  apply barrier_excludes hj edge xp yq
  have e := gap.trans_le (le_abs_self _)
  rcases mul_nonneg_iff.mp same with ⟨a,b⟩|⟨a,b⟩
  · exact rightTag_fan_of_spokes D sp p q (right_check f k p ⟨pk,a⟩ q ⟨qk,b⟩ s v supp e)
  · exact leftTag_fan_of_spokes D sp p q (left_check f k m p ⟨pk,a⟩ q ⟨qk,b⟩ s v supp e)

#print axioms all_long
end Blocks
end
end DT.Layer20
