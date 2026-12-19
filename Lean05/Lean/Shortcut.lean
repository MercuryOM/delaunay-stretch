import Blend
import Crossing
open Filter Topology
namespace DT
noncomputable section
variable {T : ℕ → Mesh} {K : Set P} {p q a b : P}

theorem turn_lim {x y z : ℕ → P} {u v w : P} (X : Tendsto x atTop (𝓝 u))
    (Y : Tendsto y atTop (𝓝 v)) (Z : Tendsto z atTop (𝓝 w)) :
    Tendsto (fun n => turn (x n) (y n) (z n)) atTop (𝓝 (turn u v w)) := by
  have co (i : Fin 2) : Continuous (fun r : P => r i) :=
    PiLp.continuous_apply 2 (fun _ => ℝ) i
  have e {s : ℕ → P} {r : P} (h : Tendsto s atTop (𝓝 r)) (i : Fin 2) :
      Tendsto (fun n => s n i) atTop (𝓝 (r i)) := ((co i).tendsto r).comp h
  exact (((e Y 0).sub (e X 0)).mul ((e Z 1).sub (e X 1))).sub
    (((e Y 1).sub (e X 1)).mul ((e Z 0).sub (e X 0)))

def Barrier (T : ℕ → Mesh) (p q : P) : Prop :=
  ∃ a b : P, Cuts p q a b ∧ ∃ u v : ℕ → P,
    Tendsto u atTop (𝓝 a) ∧ Tendsto v atTop (𝓝 b) ∧
    ∀ᶠ n in atTop, (T n).edge (u n) (v n)

theorem barrier_excludes {j : ℕ → ℕ} (hj : StrictMono j) {x y : ℕ → P}
    (edge : ∀ n, (T (j n)).edge (x n) (y n))
    (xp : Tendsto x atTop (𝓝 p)) (yq : Tendsto y atTop (𝓝 q))
    (bar : Barrier T p q) : False := by
  obtain ⟨a,b,⟨t,r,s,w⟩,u,v,ua,vb,e⟩ := bar
  have A := ua.comp hj.tendsto_atTop
  have B := vb.comp hj.tendsto_atTop
  have H : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [hj.tendsto_atTop.eventually e,
      (turn_lim xp yq A).eventually_const_lt t,
      (turn_lim xp yq B).eventually_lt_const r,
      (turn_lim A B xp).eventually_lt_const s,
      (turn_lim A B yq).eventually_const_lt w] with n en h1 h2 h3 h4
    exact cuts_forbid (edge n) en ⟨h1,h2,h3,h4⟩
  exact H.exists.elim fun _ h => h

def Guards (T : ℕ → Mesh) (K : Set P) (h : P → ℝ) :=
  ∀ p ∈ K, ∀ q ∈ K, dist p q < h q-h p →
    (Saving K p q ∧ Filled K p q) ∨ Barrier T p q

theorem long_of_guards (comp : IsCompact K) (sub : ∀ n, ∀ x ∈ (T n).sites, x ∈ K)
    (dense : Sample T K) (h : P → ℝ) (guard : Guards T K h) : Long T h := by
  intro j hj x y p q edge xp yq _
  have pk := comp.isClosed.mem_of_tendsto xp (Eventually.of_forall
    (fun n => sub _ _ ((T (j n)).ends (edge n)).1))
  have qk := comp.isClosed.mem_of_tendsto yq (Eventually.of_forall
    (fun n => sub _ _ ((T (j n)).ends (edge n)).2.1))
  by_contra! gap
  rcases guard p pk q qk gap with ⟨save,fill⟩|bar
  · obtain ⟨s,v,supp⟩ := limit_support dense hj edge xp yq
    exact blocked supp save fill
  · exact barrier_excludes hj edge xp yq bar

theorem sharp_from_guards {U : ℝ} (hu : 1 ≤ U) (up : Core U)
    (ends : ∀ n, a ∈ (T n).sites ∧ b ∈ (T n).sites) (ne : a ≠ b)
    {A : Set P} (compact : IsCompact K) (sub : ∀ n, ∀ x ∈ (T n).sites, x ∈ K)
    (dense : Sample T K) (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ K)
    (h : P → ℝ) (cont : ContinuousOn h K) (cal : h b - h a = U * dist a b)
    (guard : Guards T K h) (reg : Regular K A h) : Sharp U :=
  sharp_from_geometry hu up T a b ends ne K A compact sub exc count incl h cont cal
    (long_of_guards compact sub dense h guard) reg
#print axioms sharp_from_guards
end
end DT
