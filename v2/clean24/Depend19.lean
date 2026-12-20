import Initial19
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section
open DT.Anchored19
open DT.Transfer19

open scoped NNReal
variable {X u v t : ℝ} {f : ℝ → ℝ → ℝ}
def lipK : ℝ≥0 := ⟨202 / (0.08 : ℝ) ^ 2,by positivity⟩
lemma dep_bound (hf : ∀ w ∈ us, Central w X (f w)) (hu : u ∈ us) (hv : v ∈ us) (ht : t ∈ times X) :
    dist (f v t) (f u t) ≤ gronwallBound (dist (f v (-X)) (f u (-X))) lipK (1000 * dist v u + 0) (t - -X) := by
  have a := hf u hu
  have b := hf v hv
  have r := UIv_subset_tube a.u
  have h := in_tube_time a.hx a.eq
  have lip : ∀ z ∈ Ico (-X) (-0.283:ℝ), LipschitzOnWith lipK (DT.odeR u z) (DT.admissibleSlice z) := by
    intro z m
    refine DT.odeR_lipschitzOnWith_Icc (by linarith [r.1]) (by linarith [r.2])
      (le_max_of_le_left (by norm_num)) (by norm_num) (by norm_num : (0:ℝ) < 0.08) ?_
    exact fun y k => DT.odeDen_le_neg_on_admissibleTube r (h (Ico_subset_Icc_self m)) k
  exact dist_le_of_approx_trajectories_ODE_of_mem (f:=f v) (g:=f u)
    (f':=fun z => DT.odeR v z (f v z)) (g':=fun z => DT.odeR u z (f u z))
    (εf:=1000 * dist v u) (εg:=0) lip
    (fun z k => (b.ode z k).continuousAt.continuousWithinAt)
    (fun z k => (b.ode z (Ico_subset_Icc_self k)).hasDerivWithinAt)
    (fun z k => ode_param a.u b.u (h (Ico_subset_Icc_self k)) (b.tube (Ico_subset_Icc_self k)))
    (fun _ k => b.tube (Ico_subset_Icc_self k))
    (fun z k => (a.ode z k).continuousAt.continuousWithinAt)
    (fun z k => (a.ode z (Ico_subset_Icc_self k)).hasDerivWithinAt)
    (fun z _ => (dist_self _).le)
    (fun _ k => a.tube (Ico_subset_Icc_self k)) le_rfl t ht

lemma path_joint (hf : ∀ w ∈ us, Central w X (f w)) :
    ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (us ×ˢ coreI) := by
  rintro ⟨u,t⟩ ⟨hu,ht⟩
  let L := 𝓝[us ×ˢ coreI] (u,t)
  have a := hf u hu
  have p : Tendsto Prod.fst L (𝓝[us] u) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ h => h.1)
  have q : Tendsto Prod.snd L (𝓝 t) := continuous_snd.continuousWithinAt
  have h₀ : Tendsto (fun v : ℝ × ℝ => f v.1 (-X)) L (𝓝 (f u (-X))) :=
    (init_cts hf u hu).tendsto.comp p
  have h₁ : Tendsto (fun v : ℝ × ℝ => f u v.2) L (𝓝 (f u t)) :=
    (a.ode _ (in_time a.hx a.eq ht)).continuousAt.tendsto.comp q
  have h₂ : Tendsto (fun v : ℝ × ℝ => gronwallBound (dist (f v.1 (-X)) (f u (-X)))
      lipK (1000 * dist v.1 u + 0) (v.2 - -X)) L (𝓝 0) := by
    have k : (lipK : ℝ) ≠ 0 := by change (202 / (0.08:ℝ)^2) ≠ 0; norm_num
    have b := (tendsto_nhdsWithin_iff.mp p).1
    have c := (Real.continuous_exp.tendsto _).comp ((q.sub_const (-X)).const_mul (lipK:ℝ))
    have e := ((h₀.dist (tendsto_const_nhds (x:=f u (-X)))).mul c).add
        (((((b.dist (tendsto_const_nhds (x:=u))).const_mul 1000).add_const 0).div_const (lipK:ℝ)).mul (c.sub_const 1))
    simpa only [Function.comp_def,gronwallBound_of_K_ne_0 k,dist_self,mul_zero,zero_mul,zero_add,zero_div] using e
  change Tendsto (fun v : ℝ × ℝ => f v.1 v.2) L (𝓝 (f u t))
  rw [tendsto_iff_dist_tendsto_zero]
  have h₃ := h₂.add (h₁.dist (tendsto_const_nhds (x:=f u t)))
  simp only [dist_self,add_zero] at h₃
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₃
    (Eventually.of_forall (fun _ => dist_nonneg)) ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  have k := dep_bound hf hu hv.1 (in_time a.hx a.eq hv.2)
  rw [add_zero] at k
  exact (dist_triangle _ (f u v.2) _).trans (add_le_add_left k _)

end
end DT.Path19

