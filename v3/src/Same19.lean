import Join19
import Lean19I
import Lean19F
import Lean19C
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section

def CJ (U : ℝ) : Prop := ∀ t ∈ Icc (0 : ℝ) (π / 2), ∀ g ∈ Icc (-(π / 2)) (π / 2), ∀ y ∈ Icc (-1 : ℝ) 1,
      0 ≤ outerCJ U t g y (P_prof t g y) (P_prof_a t g y) (P_prof_g t g y) (P_prof_y t g y)

variable {U θ Z a b : ℝ} {K0 : ℝ → ℝ}
lemma phase_open (arc : goodArc θ Z a b) {t : ℝ} (m : t ∈ Icc a b) :
    phase θ t ∈ Ioo (-(π/2)) (π/2) := by
  obtain ⟨l,r⟩ := (closed_arc arc m).1
  have c := cos_pos_ends arc m
  refine ⟨l.lt_of_ne ?_,r.lt_of_ne ?_⟩
  · intro e; rw [← e,cos_neg,cos_pi_div_two] at c;exact lt_irrefl _ c
  · intro e; rw [e,cos_pi_div_two] at c;exact lt_irrefl _ c

lemma B_on (arc : goodArc θ Z a b) (ha : 0<a) (hb : b ≤ π/2) (cj : CJ U)
    {x y : ℝ} (l : a ≤ x) (r : y ≤ b) (m : x ≤ y) :
    pathF U (B_prof U) θ Z x ≤ pathF U (B_prof U) θ Z y := by
  apply pathF_B_mono_of_CJ_on_Ioo (ha.trans_le l) m (r.trans hb)
  · exact fun _ h => phase_open arc ⟨l.trans h.1,h.2.trans r⟩
  intro t h
  have sub : t ∈ Icc a b := ⟨l.trans h.1.le,h.2.le.trans r⟩
  exact cj t ⟨arc.1.trans sub.1,sub.2.trans hb⟩ _ (closed_arc arc sub).1 _
    (abs_le.mp (inv arc sub).2)

lemma positive_acute (arc : goodArc θ Z a b) (ha : 0<a) (hb : b ≤ π/2)
    (hu : 0 ≤ U) (hi : U ≤ 16/10) (box : DerivativeBox) (cj : CJ U)
    (cts : Cts K0) (edges : Edges U K0) (p1 : P1 U K0) :
    pathF U (K_pw U K0) θ Z a ≤ pathF U (K_pw U K0) θ Z b := by
  have le := arc.2.1.le
  have bb := B_on arc ha hb cj le_rfl le_rfl le
  by_cases en : enableRegion b (phase θ b) (ht θ Z b)
  · have active {x : ℝ} (m : x ∈ Icc a b)
        (ex : enableRegion x (phase θ x) (ht θ Z x)) :
        pathF U (K_pw U K0) θ Z x ≤ pathF U (K_pw U K0) θ Z b :=
      K_pw_enabled_mono (θ:=θ) hu hi cts p1 (B_on arc ha hb cj m.1 le_rfl m.2)
        (arc.1.trans m.1) m.2 hb rfl rfl
        ((inv arc m).1.trans (inv arc ⟨le,le_rfl⟩).1.symm) ex en
    by_cases u : enableRegion a (phase θ a) (ht θ Z a)
    · exact active ⟨le_rfl,le⟩ u
    obtain ⟨t,m,y,hy,ety,bd,_,e⟩ := seam_cross arc hb u en
    have et : ht θ Z t = y := e.resolve_left (ha.trans_le m.1).ne'
    have eq := edge_eq edges box ⟨arc.1.trans m.1,m.2.trans hb⟩ ⟨ety.1,ety.2.1⟩ hy bd
    have eq' : pathF U (K_pw U K0) θ Z t = pathF U (B_prof U) θ Z t := by
      unfold pathF F_K
      rw [et,eq]
    refine le_trans ?_ (active m (by rw [et];exact ety))
    rw [eq']
    exact (F_K_pw_le_F_B_acute arc.1 (le.trans hb)).trans (B_on arc ha hb cj le_rfl m.2 m.1)
  · have eq : pathF U (K_pw U K0) θ Z b = pathF U (B_prof U) θ Z b := by
      simp only [pathF,F_K,K_pw,hb,ite_true,en,ite_false]
    rw [eq]
    exact (F_K_pw_le_F_B_acute arc.1 (le.trans hb)).trans bb

lemma start_limit (arc : goodArc θ Z 0 b) (cts : Cts K0) :
    Tendsto (pathF U (K_pw U K0) θ Z) (𝓝[>] 0) (𝓝 (pathF U (K_pw U K0) θ Z 0)) := by
  obtain ⟨M,hM,bnd⟩ := bounded_pw (U:=U) cts
  have nz : Tendsto (fun t : ℝ => |sin t| * M) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_sin.continuousAt (x:=(0:ℝ))).abs.tendsto.mono_left nhdsWithin_le_nhds |>.mul_const M
  have u : Tendsto (fun t => sin t*K_pw U K0 t (phase θ t) (ht θ Z t)) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ nz
    filter_upwards [Ioo_mem_nhdsGT arc.2.1] with t h
    have m := Ioo_subset_Icc_self h
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (bnd t ⟨m.1,m.2.trans arc.2.2.1⟩ _ (closed_arc arc m).1 _
      (abs_le.mp (inv arc m).2)) (abs_nonneg _)
  have v : ContinuousAt (fun t : ℝ => -t-U*cos t*cos (phase θ t)) 0 := by unfold phase; fun_prop
  simpa [pathF,F_K] using! (v.tendsto.mono_left nhdsWithin_le_nhds).add u

theorem same_main (hu : 0 ≤ U) (hi : U ≤ 16/10) (box : DerivativeBox) (cj : CJ U)
    (cts : Cts K0) (seam : Seam U K0) (edges : Edges U K0) (p1 : P1 U K0) :
    Same U (K_pw U K0) := by
  apply same_of_acute seam
  intro θ Z a b arc hb
  rcases arc.1.eq_or_lt with e|gt
  · subst a
    apply le_of_tendsto (start_limit arc cts)
    filter_upwards [Ioo_mem_nhdsGT arc.2.1] with t ht
    have seg : goodArc θ Z t b :=
      ⟨ht.1.le,ht.2,arc.2.2.1,fun x m => arc.2.2.2 x ⟨ht.1.trans m.1,m.2⟩⟩
    exact positive_acute seg ht.1 hb hu hi box cj cts edges p1
  exact positive_acute arc gt hb hu hi box cj cts edges p1
#print axioms same_main

end
end DT.Path19

