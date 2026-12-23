import Wall
open Real Filter Topology
namespace DT
noncomputable section

structure Center (T : ℕ → Mesh) (K : Set P) where
  top : Axial K 1
  base : Axial K (-1)
  guards : ∀ n, Axial K (Zheight n)
  wings : ∀ p ∈ K, p 0 ≠ 0 → Wing p
  F : CircleChart
  X : ℝ
  width : 2*X < π
  arc : ∀ p ∈ K, p 0 ≠ 0 → ‖p‖^2 = 1 →
    ∃ t ∈ Set.Icc (π/2-2*X) (π/2+2*X), F.atAngle t = p
  spokes : Spokes T F (π/2-2*X) (π/2+2*X) (3*π/2)

variable {T : ℕ → Mesh} {K : Set P} {x y : ℕ → P} {p q : P} {j : ℕ → ℕ}

theorem no_opposite (center : Center T K) (dense : Sample T K)
    (hj : StrictMono j) (edge : ∀ n, (T (j n)).edge (x n) (y n))
    (xp : Tendsto x atTop (𝓝 p)) (yq : Tendsto y atTop (𝓝 q))
    (pk : p ∈ K) (qk : q ∈ K) (px : p 0 < 0) (qx : 0 < q 0) : False := by
  obtain ⟨s,v,h⟩ := limit_support dense hj edge xp yq
  have wall := spine_of_sites center.top center.base center.guards
  obtain ⟨hp,hq⟩ := wing_tie wall (center.wings p pk px.ne) (center.wings q qk qx.ne') px qx h
  obtain ⟨a,ha,ap⟩ := center.arc p pk px.ne hp
  obtain ⟨b,hb,bq⟩ := center.arc q qk qx.ne' hq
  have ne : a ≠ b := by
    intro eq
    have same : p=q := ap.symm.trans ((congrArg _ eq).trans bq)
    rw [same] at px
    linarith
  have X := center.width
  have bar := fan_pair center.spokes (by linarith) (by linarith) ha hb ne
  rw [ap,bq] at bar
  exact barrier_excludes hj edge xp yq bar

-- The only remaining pairs lie in a common CLOSED half-plane.
theorem common_side (center : Center T K) (dense : Sample T K)
    (hj : StrictMono j) (edge : ∀ n, (T (j n)).edge (x n) (y n))
    (xp : Tendsto x atTop (𝓝 p)) (yq : Tendsto y atTop (𝓝 q))
    (pk : p ∈ K) (qk : q ∈ K) : 0 ≤ p 0 * q 0 := by
  by_contra! neg
  rcases mul_neg_iff.mp neg with ⟨a,b⟩|⟨a,b⟩
  · exact no_opposite center dense hj (x:=y) (y:=x)
      (fun n => (T (j n)).symm (edge n)) yq xp qk pk b a
  · exact no_opposite center dense hj edge xp yq pk qk a b

-- Alternative local tests for the remaining pairs.
def Obstruction (T : ℕ → Mesh) (K : Set P) (p q : P) :=
  Four K p q ∨ Barrier T p q ∨ (Saving K p q ∧ Filled K p q) ∨
    ∃ u w, Tangent K p u ∧ Tangent K q w ∧ tangentDet p q u w ≠ 0

def SideTests (T : ℕ → Mesh) (K : Set P) (h : P → ℝ) :=
  ∀ p ∈ K, ∀ q ∈ K, 0 ≤ p 0*q 0 → dist p q < h q-h p → Obstruction T K p q

theorem sides_long (center : Center T K) (comp : IsCompact K)
    (sub : ∀ n, ∀ z ∈ (T n).sites, z ∈ K) (dense : Sample T K)
    (h : P → ℝ) (test : SideTests T K h) : Long T h := by
  intro j hj x y p q edge xp yq _
  have pk := comp.isClosed.mem_of_tendsto xp (Eventually.of_forall
    (fun n => sub _ _ ((T (j n)).ends (edge n)).1))
  have qk := comp.isClosed.mem_of_tendsto yq (Eventually.of_forall
    (fun n => sub _ _ ((T (j n)).ends (edge n)).2.1))
  obtain ⟨s,v,supp⟩ := limit_support dense hj edge xp yq
  by_contra! gap
  have same := common_side center dense hj edge xp yq pk qk
  rcases test p pk q qk same gap with bad|bar|⟨save,fill⟩|⟨u,w,tu,tw,det⟩
  · exact excludes_four supp bad
  · exact barrier_excludes hj edge xp yq bar
  · exact blocked supp save fill
  · exact det (support_singular supp tu tw)

theorem sharp_by_sides {a b : P} {U : ℝ} (hu : 1 ≤ U) (up : Core U)
    (center : Center T K) (ends : ∀ n, a ∈ (T n).sites ∧ b ∈ (T n).sites) (ne : a ≠ b)
    {A : Set P} (compact : IsCompact K) (sub : ∀ n, ∀ z ∈ (T n).sites, z ∈ K)
    (dense : Sample T K) (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ K)
    (h : P → ℝ) (cont : ContinuousOn h K) (cal : h b - h a = U * dist a b)
    (test : SideTests T K h) (reg : Regular K A h) : Sharp U :=
  sharp_from_geometry hu up T a b ends ne K A compact sub exc count incl h cont cal
    (sides_long center compact sub dense h test) reg
#print axioms no_opposite
#print axioms common_side
#print axioms sharp_by_sides
end
end DT
