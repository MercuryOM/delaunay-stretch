import Saturation
open Real DT.Ladder DT.Ladder.Lean15A DT.Lean15D DT.Lean16D DT.UpperRedTeam DelaunayLean.ExactUpper DT.Penalty
namespace DT.Turn
noncomputable section

theorem strict_witness {U : ℝ} (hu : π/2 ≤ U) {L R : ℝ} {ys : List Step}
    (run : StrictRun L ys R) (gt : U*(R-L) < price ys) :
    ∃ ss, Worst U ss ∧ Saturated ss ∧ ss.length ≤ ys.length := by
  classical
  let E (n : ℕ) := ∃ L R ss, StrictRun L ss R ∧ ss.length = n ∧ U*(R-L) < price ss
  have ex : E ys.length := ⟨L,R,ys,run,rfl,gt⟩
  have exists_bad : ∃ n, E n := ⟨_,ex⟩
  let N := Nat.find exists_bad
  have mn : Minimal N U := by
    refine ⟨hu,?_⟩
    intro L R ys hy len
    by_contra! fail
    exact Nat.find_min exists_bad len ⟨L,R,ys,hy,rfl,fail⟩
  obtain ⟨L,R,ss,g,len,b⟩ := Nat.find_spec exists_bad
  obtain ⟨xs,h,l,p⟩ := normalized g
  have viol : U < price xs := by
    rw [p,mul_comm U] at b
    exact lt_of_mul_lt_mul_left b (sub_nonneg.mpr (endpoint_lt g).le)
  obtain ⟨zs,a,size,gt,bal,top⟩ := maximal_chain mn ⟨xs,h,l.trans len,viol⟩
  have w : Worst U zs := ⟨a,by rw [size];exact mn,gt,bal,by rw [size];exact top⟩
  exact ⟨zs,w,worst_saturated w,size.le.trans (Nat.find_min' exists_bad ex)⟩

theorem all_gates {U : ℝ} {xs : List Step} (w : Worst U xs)
    {bs : List BoundDisk} (hs : StrictRunSync 0 xs 1 bs) (j : ℕ) (hj : 0 < j) (l : j < bs.length) :
    ∃ b, Lean18P.SaturatedAt hs b j := by
  rcases Lean18P.gate_saturated_or_unsaturated hs j l.le with done|lo
  · exact done
  cases j with
  | zero => omega
  | succ j =>
    obtain ⟨a,s,t,b,rfl,lt,_⟩ := expose hs w j l lo
    exact (no_loose w lt).elim

def LocalTests (U : ℝ) (K : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ {xs : List Step} {bs : List BoundDisk} (hs : StrictRunSync 0 xs 1 bs),
    ∀ (σ : ℕ → Bool),
      σ 0 = σ 1 →
      σ (bs.length - 1) = σ bs.length →
      (∀ j (hj : j < bs.length), diskBalanceResidual (σ j) (σ (j + 1)) bs[j].d = 0) →
      (∀ i (hi : i + 1 < (buildSatDisks σ hs).length),
        let d₁ := (buildSatDisks σ hs)[i]'(Nat.lt_of_succ_lt hi)
        let d₂ := (buildSatDisks σ hs)[i + 1]'hi
        K d₂.b d₂.g_in d₂.y_in ≤ K d₁.a d₁.g_out d₁.y_out) ∧
      (∀ j (hj : j < bs.length),
        σ j = σ (j + 1) →
        let d := (buildSatDisks σ hs)[j]'(by rw [buildSatDisks_length]; exact hj)
        let θ := d.g_in + sin d.b
        let β := signVal (σ j) * (bs[j].a - π / 2)
        θ = d.g_out + sin d.a →
        (∀ t, d.a < t → t < d.b →
          -(π / 2) < θ - sin t ∧ θ - sin t < π / 2 ∧
          |(-sin β - cos t * sin (θ - sin t)) / (sin t * cos (θ - sin t))| < 1) →
        Z_inv d.b d.g_in d.y_in = signVal (σ j) * cos bs[j].a →
        Z_inv d.a d.g_out d.y_out = signVal (σ j) * cos bs[j].a →
        F_K U K d.a d.g_out d.y_out ≤ F_K U K d.b d.g_in d.y_in) ∧
      (∀ j (_hj0 : 0 < j) (hj1 : j + 1 < bs.length),
        σ j ≠ σ (j + 1) →
        let d := (buildSatDisks σ hs)[j]'(by rw [buildSatDisks_length]; omega)
        d.g_out = -d.g_in - (sin d.b + sin d.a) →
        (∃ α : ℝ, 0 < α ∧ α < d.b ∧ d.a ≤ α ∧
          α + sin α = d.b - sin d.b ∧
          d.g_out + sin d.a = (-d.g_in - (d.b - α)) + sin α) →
        Z_inv d.b d.g_in d.y_in = signVal (σ j) * cos bs[j].a →
        Z_inv d.a d.g_out d.y_out = signVal (σ (j + 1)) * cos bs[j].a →
        F_K U K d.a d.g_out d.y_out ≤ F_K U K d.b d.g_in d.y_in)

theorem universal_of_local {U : ℝ} (hu : π/2 ≤ U) {K : ℝ → ℝ → ℝ → ℝ}
    (tests : LocalTests U K) : Universal U := by
  apply universal_of_no_worst hu
  intro ss w
  obtain ⟨bs,hs⟩ := strictRunSync_of_strictRun w.1
  exact (not_le_of_gt w.2.2.1)
    (Lean18P.balanced_saturated_upper_bound hs w.2.2.2.1 (all_gates w hs) (tests hs)).2
#print axioms strict_witness
#print axioms all_gates
#print axioms universal_of_local
end
end DT.Turn
