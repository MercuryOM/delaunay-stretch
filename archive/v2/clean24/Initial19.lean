import Family19
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section
open DT.Anchored19
open DT.Transfer19

open scoped NNReal
def initI := Icc (0.876:ℝ) 0.877
variable {X : ℝ} {f : ℝ → ℝ → ℝ}
lemma init_cts (hf : ∀ u ∈ us, Central u X (f u)) :
    ContinuousOn (fun u => f u (-X)) us := by
  have valid {u} (m : u ∈ us) : f u (-X) ∈ initI := by
    have a := hf u m
    have q := central_x0_tight a.u a.hx a.eq a.ix a.init
    norm_num [Iv.mem,x0LoZ,x0HiZ,SR,S] at q
    exact ⟨by linarith [q.1],by linarith [q.2]⟩
  let A : Set (ℝ × ℝ) := us ×ˢ initI
  have ca : IsCompact A := isCompact_Icc.prod isCompact_Icc
  have ct : ContinuousOn (fun p : ℝ × ℝ => DT.odeK0 p.1 (-X) p.2) A := by
    unfold DT.odeK0
    refine ContinuousOn.div
      (f:= fun p : ℝ × ℝ => 1-2*p.2^2+p.1*(p.2^3*cos (-X)+(1-p.2^2)*sin (-X)))
      (g:= fun p : ℝ × ℝ => (√(1-p.2^2))^3) (by fun_prop)
      (((continuous_sqrt.comp (continuous_const.sub (continuous_snd.pow 2))).pow 3).continuousOn) ?_
    intro p m
    obtain ⟨l,r⟩ := m.2
    exact pow_ne_zero 3 (sqrt_pos.mpr (by nlinarith : 0 < 1-p.2^2)).ne'
  let graph := {p : ℝ × ℝ | p ∈ A ∧ DT.odeK0 p.1 (-X) p.2 = p.1 * sin X - 1}
  have cg : IsCompact graph :=
    ca.of_isClosed_subset (ca.isClosed.isClosed_eq (g:=fun p : ℝ × ℝ => p.1*sin X-1) ct (by fun_prop)) (fun _ h => h.1)
  apply continuousOn_iff_isClosed.mpr
  intro t closed
  refine ⟨Prod.fst '' (graph ∩ Prod.snd ⁻¹' t),
    ((cg.inter_right (closed.preimage continuous_snd)).image continuous_fst).isClosed,?_⟩
  ext u
  constructor
  · rintro ⟨k,m⟩
    exact ⟨⟨(u,f u (-X)),⟨⟨⟨m,valid m⟩,(hf u m).init⟩,k⟩,rfl⟩,m⟩
  · rintro ⟨⟨⟨u,y⟩,⟨⟨⟨_,v⟩,e⟩,k⟩,rfl⟩,m⟩
    have a := hf u m
    have iv : y ∈ Ioo (0.875:ℝ) 0.879 := ⟨by linarith [v.1],by linarith [v.2]⟩
    have eq := (DT.existsUnique_central_x0 (UIv_subset_wide a.u) a.hx a.eq).unique
      ⟨a.ix,a.init⟩ ⟨iv,e⟩
    exact ⟨show f u (-X) ∈ t by rw [eq]; exact k,m⟩

lemma ode_param {u v g x : ℝ} (hu : UIv.mem u) (hv : UIv.mem v)
    (hg : g ∈ Icc (-0.75:ℝ) (-0.28)) (hx : x ∈ DT.admissibleSlice g) :
    dist (DT.odeR v g x) (DT.odeR u g x) ≤ 1000 * dist v u := by
  have a := DT.odeDen_le_neg_on_admissibleTube (UIv_subset_tube hu) hg hx
  have b := DT.odeDen_le_neg_on_admissibleTube (UIv_subset_tube hv) hg hx
  have au : DT.odeDen u g x ≠ 0 := by linarith
  have av : DT.odeDen v g x ≠ 0 := by linarith
  have pos : 0.0064 ≤ DT.odeDen v g x * DT.odeDen u g x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  have e : DT.odeR v g x - DT.odeR u g x =
      (v-u) * ((1-x^2)*x*(2*(1-x^2)*cos g-3*x*sin g)) / (DT.odeDen v g x * DT.odeDen u g x) := by
    unfold DT.odeR
    field_simp
    unfold DT.odeDen DT.odeNum
    ring
  have h := tube_range hx
  have hy : |1-x^2| ≤ 1 := abs_le.mpr ⟨by nlinarith [h.1,h.2],by nlinarith⟩
  have hz : |x| ≤ 1 := abs_le.mpr ⟨by linarith [h.1],h.2.le⟩
  have num : |(1-x^2)*x*(2*(1-x^2)*cos g-3*x*sin g)| ≤ 5 := by
    rw [abs_mul,abs_mul]
    apply le_trans (mul_le_mul (mul_le_mul hy hz (abs_nonneg _) zero_le_one)
      (abs_sub _ _) (abs_nonneg _) (by norm_num))
    rw [abs_mul,abs_mul,abs_mul,abs_mul]
    have s := mul_le_mul (mul_le_mul_of_nonneg_left hy (abs_nonneg 2)) (abs_cos_le_one g)
      (abs_nonneg _) (by positivity)
    have t := mul_le_mul (mul_le_mul_of_nonneg_left hz (abs_nonneg 3)) (abs_sin_le_one g)
      (abs_nonneg _) (by positivity)
    norm_num at s t ⊢
    linarith
  rw [Real.dist_eq,Real.dist_eq,e,abs_div,abs_mul,abs_of_pos (show 0 < DT.odeDen v g x * DT.odeDen u g x by linarith)]
  apply (div_le_iff₀ (by linarith : 0 < DT.odeDen v g x * DT.odeDen u g x)).mpr
  linarith [mul_le_mul_of_nonneg_left num (abs_nonneg (v-u)),
    mul_le_mul_of_nonneg_left pos (abs_nonneg (v-u)),abs_nonneg (v-u)]

end
end DT.Path19

