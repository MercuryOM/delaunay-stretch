import Coord21
open Real Set DT DT.Anchored19 DT.Layer20 DT.Path19 DT.Lean13E
open scoped Classical
namespace DT.Radial21
noncomputable section


variable {a b m δ : ℝ} {p : Plan}
lemma shift (cs : List ℤ) (z m : ℝ) :
    HasDerivAt (fun t => evalZ cs (t-m)) (evalZ (derivZ cs) (z-m)) z := by
  simpa using! (hasDerivAt_evalZ cs (z-m)).comp z ((hasDerivAt_id' z).sub_const m)

lemma track_r {cs : List ℤ}
    (ok : Icc a b ⊆ times p.X)
    (e : 0.000000000015 < δ)
    (start : |rho p a-evalZ cs (a-m)| ≤ δ)
    (rs : ∀ t ∈ Icc a b, |evalZ (derivZ cs) (t-m) * p.s.x t + evalZ cs (t-m)| ≤ 0.000000000015)
    {t : ℝ} (ht : t ∈ Icc a b) :
    |rho p t-evalZ cs (t-m)| ≤ δ := by
  have k := abs_le.mp start
  let f := fun z y => -y / p.s.x z
  have d : ∀ g ∈ Icc a b, HasDerivAt (rho p) (f g (rho p g)) g := fun _ h => rho_d (ok h)
  have l : ∀ g ∈ Icc a b, evalZ (derivZ cs) (g-m) < f g (evalZ cs (g-m)-δ) := by
    intro g h
    unfold f;rw [lt_div_iff₀ (p.s.x_pos (Ioo_subset_Icc_self (valid (ok h))))]
    linarith [(abs_le.mp (rs g h)).2]
  have u : ∀ g ∈ Icc a b, f g (evalZ cs (g-m)+δ) < evalZ (derivZ cs) (g-m) := by
    intro g h
    unfold f;rw [div_lt_iff₀ (p.s.x_pos (Ioo_subset_Icc_self (valid (ok h))))]
    linarith [(abs_le.mp (rs g h)).1]
  have lo := ode_lower_strict_Icc (p:=fun g => evalZ cs (g-m)-δ) (p':=fun g => evalZ (derivZ cs) (g-m))
    (by linarith) d (fun g _ => (shift cs g m).sub_const δ) l t ht
  have hi := ode_upper_strict_Icc (q:=fun g => evalZ cs (g-m)+δ) (q':=fun g => evalZ (derivZ cs) (g-m))
    (by linarith) d (fun g _ => (shift cs g m).add_const δ) u t ht
  rw [abs_le];constructor <;>linarith

lemma track_s {cs : List ℤ} {f f' : ℝ → ℝ}
    (ol : b-a ≤ 0.029)
    (d : ∀ g ∈ Icc a b, HasDerivAt f (f' g) g)
    (start : |f a-evalZ cs (a-m)| ≤ δ)
    (rs : ∀ t ∈ Icc a b, |f' t - evalZ (derivZ cs) (t-m)| ≤ 0.0000000012)
    {t : ℝ} (ht : t ∈ Icc a b) :
    |f t-evalZ cs (t-m)| ≤ δ+0.000000000038 := by
  let P := fun g => f g-evalZ cs (g-m)
  let F := fun g (_ : ℝ) => f' g-evalZ (derivZ cs) (g-m)
  have der : ∀ g ∈ Icc a b, HasDerivAt P (F g (P g)) g := fun g h => (d g h).sub (shift cs g m)
  let E := fun g => δ+0.0000000013*(g-a)
  have ed (g : ℝ) : HasDerivAt E 0.0000000013 g := by
    simpa [E] using ((((hasDerivAt_id' g).sub_const a).const_mul (0.0000000013:ℝ)).const_add δ)
  have k := abs_le.mp start
  have lo := ode_lower_strict_Icc (p:=fun g => -E g) (p':=fun _ => -0.0000000013)
    (by simp only [E,P];linarith) der (fun g _ => (ed g).neg)
    (fun g h => by unfold F;linarith [(abs_le.mp (rs g h)).1]) t ht
  have hi := ode_upper_strict_Icc (q:=E) (q':=fun _ => 0.0000000013)
    (by simp only [E,P];linarith) der (fun g _ => ed g)
    (fun g h => by unfold F;linarith [(abs_le.mp (rs g h)).2]) t ht
  exact (abs_le.mpr ⟨lo,hi⟩).trans (by unfold E;linarith [ht.2])
end
end DT.Radial21
