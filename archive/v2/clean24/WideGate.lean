import Lean17J
import UpperBridge
open Set DT.Lean17J
open Real DT.Ladder DT.Ladder.Lean15A DT.Lean15D DT.Lean16D DT.UpperRedTeam DelaunayLean.ExactUpper DT.Penalty
namespace DT.Turn
noncomputable section


-- Outside the narrow switching strip the reflection rule only uses B.
theorem outside {U a g y : ℝ} {K0 : ℝ → ℝ} (h : g ∉ GDom) :
    K_pw U K0 a g y = B_prof U a g y := by
  have off (x z : ℝ) : ¬ enableRegion x g z := fun e => h ⟨e.1,e.2.1⟩
  unfold K_pw
  simp only [off,ite_false,B_prof_reflect,neg_neg,ite_self]

theorem reflect_full {U a g y : ℝ} {K0 : ℝ → ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ π) (hy : y ∈ Icc (-1 : ℝ) 1)
    (hjob0 : ∀ g' ∈ GDom, ∀ y' ∈ YDom, ∀ q ∈ QDom,
      B_prof U (π / 2) g' y' ≤ D_q U K0 q g' y') :
    K_pw U K0 (π - a) g (-y) = -K_pw U K0 a g y := by
  by_cases hg : g ∈ GDom
  · exact K_pw_reflect_all ha0 ha1 hg hy hjob0
  rw [outside hg,outside hg,B_prof_reflect]

theorem anti_full {U a₁ a₂ g y : ℝ} {K0 : ℝ → ℝ}
    (ha₁0 : 0 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂ : a₂ ≤ π)
    (hy : y ∈ Icc (-1 : ℝ) 1)
    (hjob0 : ∀ g' ∈ GDom, ∀ y' ∈ YDom, ∀ q ∈ QDom,
      B_prof U (π / 2) g' y' ≤ D_q U K0 q g' y')
    (hB_anti : ∀ u₁ u₂, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ π / 2 →
      ∀ y' ∈ Icc (-1 : ℝ) 1, B_prof U u₂ g y' ≤ B_prof U u₁ g y') :
    K_pw U K0 a₂ g y ≤ K_pw U K0 a₁ g y := by
  have h_acute : ∀ u₁ u₂, 0 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ π / 2 → ∀ y' ∈ Icc (-1 : ℝ) 1,
      K_pw U K0 u₂ g y' ≤ K_pw U K0 u₁ g y' := fun u₁ u₂ hu₁ hu₁₂ hu₂ y' hy' =>
    K_pw_theta_jump_nonpos hu₁ hu₁₂ hu₂ (hB_anti u₁ u₂ hu₁ hu₁₂ hu₂ y' hy')
  by_cases h1 : a₁ ≤ π / 2
  · by_cases h2 : a₂ ≤ π / 2
    · exact h_acute a₁ a₂ ha₁0 ha₁₂ h2 y hy
    · have ha₂_gt : π / 2 < a₂ := not_le.mp h2
      have hmid1 : K_pw U K0 (π / 2) g y ≤ K_pw U K0 a₁ g y :=
        h_acute a₁ (π / 2) ha₁0 h1 le_rfl y hy
      have hmid2 : K_pw U K0 a₂ g y ≤ K_pw U K0 (π / 2) g y := by
        have hny : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
        have hrefl2 := reflect_full (U := U) (a := π - a₂) (g := g) (y := -y) (K0 := K0)
          (by linarith) (by linarith) hny hjob0
        have hrefl_m := reflect_full (U := U) (a := π / 2) (g := g) (y := -y) (K0 := K0)
          (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hny hjob0
        have heq2 : K_pw U K0 a₂ g y = -K_pw U K0 (π - a₂) g (-y) := by
          simpa [show π - (π - a₂) = a₂ by ring, neg_neg] using hrefl2
        have heqm : K_pw U K0 (π / 2) g y = -K_pw U K0 (π / 2) g (-y) := by
          simpa [show π - π / 2 = π / 2 by ring, neg_neg] using hrefl_m
        rw [heq2, heqm]
        have := h_acute (π - a₂) (π / 2) (by linarith) (by linarith) le_rfl (-y) hny
        linarith
      exact hmid2.trans hmid1
  · have h1gt : π / 2 < a₁ := not_le.mp h1
    have hny : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hrefl1 := reflect_full (U := U) (a := π - a₁) (g := g) (y := -y) (K0 := K0)
      (by linarith) (by linarith) hny hjob0
    have hrefl2 := reflect_full (U := U) (a := π - a₂) (g := g) (y := -y) (K0 := K0)
      (by linarith) (by linarith) hny hjob0
    have heq1 : K_pw U K0 a₁ g y = -K_pw U K0 (π - a₁) g (-y) := by
      simpa [show π - (π - a₁) = a₁ by ring, neg_neg] using hrefl1
    have heq2 : K_pw U K0 a₂ g y = -K_pw U K0 (π - a₂) g (-y) := by
      simpa [show π - (π - a₂) = a₂ by ring, neg_neg] using hrefl2
    rw [heq1, heq2]
    have := h_acute (π - a₂) (π - a₁) (by linarith) (by linarith) (by linarith) (-y) hny
    linarith

def DiskTests (U : ℝ) (K : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ {xs : List Step} {bs : List BoundDisk} (hs : StrictRunSync 0 xs 1 bs),
    ∀ (σ : ℕ → Bool),
      σ 0 = σ 1 →
      σ (bs.length - 1) = σ bs.length →
      (∀ j (hj : j < bs.length), diskBalanceResidual (σ j) (σ (j + 1)) bs[j].d = 0) →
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


theorem piecewise_bound {U : ℝ} {K0 : ℝ → ℝ} (hu : π/2 ≤ U)
    (seam : ∀ g ∈ GDom, ∀ y ∈ YDom, ∀ q ∈ QDom, B_prof U (π/2) g y ≤ D_q U K0 q g y)
    (anti : ∀ g ∈ Ioo (-(π/2)) (π/2), ∀ u v, 0 ≤ u → u ≤ v → v ≤ π/2 →
      ∀ y ∈ Icc (-1 : ℝ) 1, B_prof U v g y ≤ B_prof U u g y)
    (disk : DiskTests U (K_pw U K0)) : Universal U := by
  apply universal_of_local hu (K:=K_pw U K0)
  intro xs bs hs σ l r eq
  refine ⟨?_,disk hs σ l r eq⟩
  intro i hi
  have seam' := buildSatDisks_gate_seam σ hs i hi
  dsimp only at seam' ⊢
  rw [← seam'.2.2.1,← seam'.2.2.2.1]
  have h : i+1 < bs.length := by simpa using hi
  have adj := hs.geom_props.2.2.2.2.2.2.2.2.1 i h
  obtain ⟨_,_,_,_,_,_,_,_,_,a,b,_,y⟩ := split_stop_angle_bounds bs[i].d adj.2.1 (σ (i+1))
  have lft := (halfOut_mem_Icc bs[i].d).1
  have rgt := (halfIn_mem_Icc bs[i+1].d).2
  have ne : i+1 ≠ bs.length := h.ne
  refine anti_full ?_ seam'.2.2.2.2.2.le ?_ ?_ seam ?_
  · simp only [buildSatDisks_getElem,buildSatDiskAt];exact lft
  · simp only [buildSatDisks_getElem,buildSatDiskAt];exact rgt
  · simp only [buildSatDisks_getElem,buildSatDiskAt,ne,ite_false]
    exact ⟨(abs_lt.mp y).1.le,(abs_lt.mp y).2.le⟩
  · simp only [buildSatDisks_getElem,buildSatDiskAt];exact anti _ ⟨a,b⟩
#print axioms piecewise_bound
end
end DT.Turn
