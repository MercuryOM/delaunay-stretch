import Valley19
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section
open DT.Anchored19
open DT.Transfer19

def left_sign (X : ℝ) := ∀ x, Central ULoR X x → M ULoR x GGR BBR < 0
def right_sign (X : ℝ) := ∀ x, Central UHiR X x →
    1000 * ((mgFn UHiR x GGR BBR)^2 + (mbFn UHiR x GGR BBR)^2) < M UHiR x GGR BBR

lemma center_bound {U X G B : ℝ} {x : ℝ → ℝ} (h : Central U X x) (r : rootTableCore U x G B) :
    M U x GGR BBR - 1000*((mgFn U x GGR BBR)^2+(mbFn U x GGR BBR)^2) ≤ M U x G B := by
  have k := valley_taylor h.jet r (G:=GGR) (B:=BBR) q_mid.1 q_mid.2 r.1 r.2.1
  unfold MD at k
  linear_combination k + 0.00025 * sq_nonneg (G-GGR+2000*mgFn U x GGR BBR) +
    0.00025 * sq_nonneg (B-BBR+2000*mbFn U x GGR BBR)

structure Selected (U X : ℝ) (x : ℝ → ℝ) (G B : ℝ) : Prop where
  a : Central U X x
  stat : rootTableCore U x G B
  zero : M U x G B = 0

theorem select_parameter {X : ℝ} (hx : X ∈ Ioo (0:ℝ) 1) (eq : cos X = X)
    (lo : left_sign X) (hi : right_sign X) :
    ∃ (U : ℝ) (x : ℝ → ℝ) (G B : ℝ), U ∈ Ioo ULoR UHiR ∧ Selected U X x G B := by
  obtain ⟨f,hf⟩ := family_exists hx eq
  have points : ∀ u ∈ us, ∃ r : ℝ × ℝ, rootTableCore u (f u) r.1 r.2 := by
    intro u m
    obtain ⟨G,B,k⟩ := (hf u m).root
    exact ⟨(G,B),k⟩
  choose! r hr using points
  let v := fun u => cost f u (r u)
  have ct : ContinuousOn v us := value_cts hf r hr
  have l : ULoR ∈ us := ⟨le_rfl,us_nonempty⟩
  have h : UHiR ∈ us := ⟨us_nonempty,le_rfl⟩
  have neg : v ULoR < 0 := by
    have a := valley_lower (hf _ l).jet (hr _ l) (g:=GGR) (b:=BBR) q_mid.1 q_mid.2
    exact lt_of_le_of_lt (le_trans (le_add_of_nonneg_right (by positivity)) a) (lo _ (hf _ l))
  have pos : 0 < v UHiR := lt_of_lt_of_le (sub_pos.mpr (hi _ (hf _ h))) (center_bound (hf _ h) (hr _ h))
  obtain ⟨u,m,k⟩ := intermediate_value_Icc us_nonempty ct (show (0:ℝ) ∈ Icc (v ULoR) (v UHiR) from ⟨neg.le,pos.le⟩)
  refine ⟨u,f u,(r u).1,(r u).2,⟨m.1.lt_of_ne ?_,m.2.lt_of_ne ?_⟩,hf _ m,hr _ m,k⟩
  · rintro rfl
    exact neg.ne k
  · rintro rfl
    exact pos.ne' k

lemma Selected.unique_min {U X G B : ℝ} {x : ℝ → ℝ} (a : Selected U X x G B)
    {g b : ℝ} (m : gBIv.mem g) (n : bBIv.mem b) :
    0 ≤ M U x g b ∧ (M U x g b = 0 ↔ g = G ∧ b = B) := by
  have h := valley_lower a.a.jet a.stat m n
  rw [a.zero,zero_add] at h
  refine ⟨le_trans (by positivity) h,?_,?_⟩
  · intro k
    constructor <;> nlinarith [sq_nonneg (g-G),sq_nonneg (b-B)]
  · rintro ⟨rfl,rfl⟩
    exact a.zero
#print axioms select_parameter
#print axioms Selected.unique_min

end
end DT.Path19

