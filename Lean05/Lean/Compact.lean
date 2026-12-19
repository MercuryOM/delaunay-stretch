import Bridge
open Filter Topology
namespace DT
-- Long edges and ordinary local arcs are geometric obligations.
def Long (T : ℕ → Mesh) (h : P → ℝ) : Prop :=
  ∀ (j : ℕ → ℕ), StrictMono j → ∀ (x y : ℕ → P) (p q : P),
    (∀ i, (T (j i)).edge (x i) (y i)) →
    Tendsto x atTop (𝓝 p) → Tendsto y atTop (𝓝 q) → p ≠ q →
    h q - h p ≤ dist p q

def Regular (K A : Set P) (h : P → ℝ) : Prop :=
  ∀ p ∈ K, p ∉ A → ∀ e : ℝ, 0 < e →
    ∃ V ∈ 𝓝 p, ∀ x ∈ K, ∀ y ∈ K, x ∈ V → y ∈ V →
      h y-h x ≤ (1+e)*dist x y

def Cover (A : Set P) (h : P → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ xs : Windows, Ordered xs ∧ cost xs ≤ δ ∧
    ∀ p ∈ A, ∃ q ∈ xs, h p ∈ Set.Ioo q.1 q.2

theorem compact_lower {U : ℝ} (hu : 1 ≤ U) (T : ℕ → Mesh) (a b : P)
    (ends : ∀ n, a ∈ (T n).sites ∧ b ∈ (T n).sites) (ne : a ≠ b)
    (K A : Set P) (compact : IsCompact K) (sub : ∀ n, ∀ x ∈ (T n).sites, x ∈ K)
    (h : P → ℝ) (cont : ContinuousOn h K) (cal : h b - h a = U * dist a b)
    (long : Long T h) (reg : Regular K A h) (cov : Cover A h) :
    Witnesses U := by
  apply limit_witness hu T a b ends ne h cal
  intro e he
  obtain ⟨xs,ord,small,cover⟩ := cov _ (mul_pos he (dist_pos.mpr ne))
  refine ⟨xs,ord,small,?_⟩
  intro x y edge
  have mx := fun n => sub n _ ((T n).ends (edge n)).1
  have my := fun n => sub n _ ((T n).ends (edge n)).2.1
  obtain ⟨⟨p,q⟩,⟨hp,hq⟩,j,hj,conv⟩ := (compact.prod compact).tendsto_subseq
    (x := fun n => (x n,y n)) (fun n => ⟨mx n,my n⟩)
  have xp : Tendsto (x ∘ j) atTop (𝓝 p) := (continuous_fst.tendsto (p,q)).comp conv
  have yq : Tendsto (y ∘ j) atTop (𝓝 q) := (continuous_snd.tendsto (p,q)).comp conv
  have X : Tendsto (fun i => h (x (j i))) atTop (𝓝 (h p)) :=
    (cont p hp).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨xp,Eventually.of_forall fun i => mx (j i)⟩)
  have Y : Tendsto (fun i => h (y (j i))) atTop (𝓝 (h q)) :=
    (cont q hq).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨yq,Eventually.of_forall fun i => my (j i)⟩)
  by_cases diff : p ≠ q
  · have limit := long j hj _ _ _ _ (fun i => edge (j i)) xp yq diff
    have lt : h q-h p < (1+e)*dist p q := by
      linarith [mul_pos he (dist_pos.mpr diff)]
    obtain ⟨i,good⟩ := ((Y.sub X).eventually_lt
      ((xp.dist yq).const_mul (1+e)) lt).exists
    exact ⟨j i,Or.inl good.le⟩
  push Not at diff
  subst q
  by_cases special : p ∈ A
  · obtain ⟨r,mem,inside⟩ := cover p special
    have nb := isOpen_Ioo.mem_nhds inside
    obtain ⟨i,u,v⟩ := ((X.eventually nb).and (Y.eventually nb)).exists
    exact ⟨j i,Or.inr ⟨r,mem,u.1.le,u.2.le,v.1.le,v.2.le⟩⟩
  · obtain ⟨V,nb,good⟩ := reg p hp special e he
    obtain ⟨i,u,v⟩ := ((xp.eventually nb).and (yq.eventually nb)).exists
    exact ⟨j i,Or.inl (good _ (mx (j i)) _ (my (j i)) u v)⟩
#print axioms compact_lower
end DT
