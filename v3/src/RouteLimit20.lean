import Arrival20
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section

open Entry
theorem route_limit (T : ℕ → Mesh) (a b : P) (K : Set P) (h : P → ℝ)
    (compact : IsCompact K) (sub : ∀ n, ∀ x ∈ (T n).sites, x ∈ K)
    (cts : ContinuousOn h K) (long : Long T h) (charts : Charted K h)
    {L : ℝ} (routes : ∀ n, ∃ w, Route (T n) a b w ∧ w ≤ L) :
    h b - h a ≤ L := by
  choose w r l using routes
  have pos := dist_nonneg.trans ((r 0).direct.trans (l 0))
  by_cases lt : h a < h b
  case neg => linarith
  choose E e order using fun i => entries h (r i)
  have pick : ∀ t ∈ Ioc (h a) (h b),
      ∃ A, Entry.Converges (fun i => E i t) A ∧ Valid K h t L A :=
    fun t m => limit_segment compact sub cts long l (fun i => e i t m)
  have : Nonempty Entry := ⟨⟨0,a,b⟩⟩
  choose! A u v using pick
  have beforeA : ∀ t ∈ Ioc (h a) (h b), ∀ z ∈ Ioc (h a) (h b), t < z → before (A t) (A z) :=
    fun t m z n k => before_lim (u _ m) (u _ n) (fun i => order i t m z n k)
  have p : ∀ᶠ c : ℝ in 𝓝[>] 1, h b - h a ≤ c*L :=
    (show ∀ᶠ c : ℝ in 𝓝[>] 1, 1 < c from self_mem_nhdsWithin).mono
      (fun c hc => traversal lt hc (charts _ hc) A v beforeA)
  have lim : Tendsto (fun c : ℝ => c*L) (𝓝[>] 1) (𝓝 L) := by
    simpa only [one_mul] using (show Tendsto (fun z : ℝ => z) (𝓝[>] 1) (𝓝 1) from nhdsWithin_le_nhds).mul_const L
  exact ge_of_tendsto lim p

theorem chart_lower {U : ℝ} (T : ℕ → Mesh) (a b : P)
    (ends : ∀ n, a ∈ (T n).sites ∧ b ∈ (T n).sites) (ne : a ≠ b)
    (K : Set P) (compact : IsCompact K) (sub : ∀ n, ∀ x ∈ (T n).sites, x ∈ K)
    (h : P → ℝ) (cont : ContinuousOn h K) (cal : h b - h a = U * dist a b)
    (long : Long T h) (charts : Charted K h) :
    Witnesses U ∧ (∀ u : ℝ, Universal u → U ≤ u) := by
  have low : ∀ u : ℝ, Universal u → U ≤ u := by
    intro u hu
    have v := route_limit T a b K h compact sub cont long charts
      (L:=u*dist a b) (fun n => hu (T n) _ (ends n).1 _ (ends n).2 ne)
    exact le_of_mul_le_mul_right (cal.symm.trans_le v) (dist_pos.mpr ne)
  exact ⟨(witnesses_iff U).mpr low,low⟩
#print axioms route_limit
#print axioms chart_lower
end
end DT.Layer20
