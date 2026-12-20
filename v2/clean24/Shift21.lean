import RoundCore19
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section

def P1Z (U : ℝ) (K0 : ℝ → ℝ) :=
  ∀ a b z w : ℝ, 0 ≤ a → a ≤ b → b ≤ π/2 → z ∈ ZDom → w ∈ ZDom →
    z+sin a = w+sin b → F_0 U K0 a z ≤ F_0 U K0 b w
theorem F_Dq_monoZ {U : ℝ} {K0 : ℝ → ℝ} {θ a b g h y v q : ℝ}
    (hU0 : 0 ≤ U) (hU1 : U ≤ 16 / 10)
    (hprop1 : ∀ t₁ t₂ z₁ z₂ : ℝ,
      0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ π / 2 →
      z₁ ∈ ZDom →
      z₂ ∈ ZDom →
      z₁ + sin t₁ = z₂ + sin t₂ →
      F_0 U K0 t₁ z₁ ≤ F_0 U K0 t₂ z₂)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2)
    (hg : g = phase θ a) (hh : h = phase θ b)
    (hZ : Z_inv a g y = Z_inv b h v)
    (hg_dom : g ∈ GDom) (hh_dom : h ∈ GDom) (hq : q ∈ QDom) :
    F_K U (fun _ g' y' => D_q U K0 q g' y') a g y ≤
      F_K U (fun _ g' y' => D_q U K0 q g' y') b h v := by
  rw [F_Dq_eq, F_Dq_eq]
  have hz1 : g - q ∈ ZDom := sub_mem_ZDom hg_dom hq
  have hz2 : h - q ∈ ZDom := sub_mem_ZDom hh_dom hq
  have hconst : (g - q) + sin a = (h - q) + sin b := by
    rw [hg, hh]; unfold phase; ring
  have hterm1 : F_0 U K0 a (g - q) ≤ F_0 U K0 b (h - q) :=
    hprop1 a b (g - q) (h - q) ha0 hab hb hz1 hz2 hconst
  have hterm2 : U * Z_inv a g y * sin q = U * Z_inv b h v * sin q := by rw [hZ]
  have hθ_lo : -(π / 2) ≤ θ - sin b := by
    have := (GDom_bounds hh_dom).1
    rw [hh] at this; exact this
  have hθ_hi : θ - sin a ≤ 55 / 100 := by
    have := (GDom_bounds hg_dom).2
    rw [hg] at this; exact this
  have hterm3 : (sin a - U * cos a * cos g) * (1 - cos q) ≤
      (sin b - U * cos b * cos h) * (1 - cos q) := by
    have hdrift := same_sign_drift_mono (U := U) (θ := θ) (q := q)
      ha0 hab hb hθ_lo hθ_hi hU0 hU1
    simpa [hg, hh, phase] using hdrift
  have hgh : h ≤ g := by
    rw [hg, hh]
    exact phase_le_of_le_acute ha0 hab hb
  have hterm4 : (38 / 10 : ℝ) * sin a * max 0 (-763 / 1000 - (g - q)) ≤
      (38 / 10 : ℝ) * sin b * max 0 (-763 / 1000 - (h - q)) :=
    kink_term_mono ha0 hab hb hgh
  linarith

/-- 同号曲线分支主定理：`Dmin` 对应的 `F_K` 在启用急角同号移动下非减。 -/
theorem enabled_monoZ {U : ℝ} {K0 : ℝ → ℝ} {θ a b g h y v : ℝ}
    (hU0 : 0 ≤ U) (hU1 : U ≤ 16 / 10)
    (cts : Cts K0)
    (hprop1 : ∀ t₁ t₂ z₁ z₂ : ℝ,
      0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ π / 2 →
      z₁ ∈ ZDom →
      z₂ ∈ ZDom →
      z₁ + sin t₁ = z₂ + sin t₂ →
      F_0 U K0 t₁ z₁ ≤ F_0 U K0 t₂ z₂)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2)
    (hg : g = phase θ a) (hh : h = phase θ b)
    (hZ : Z_inv a g y = Z_inv b h v)
    (he_a : enableRegion a g y) (he_b : enableRegion b h v) :
    F_K U (fun _ g' y' => Dmin U K0 g' y') a g y ≤
      F_K U (fun _ g' y' => Dmin U K0 g' y') b h v := by
  have hg_dom : g ∈ GDom := ⟨he_a.1, he_a.2.1⟩
  have hh_dom : h ∈ GDom := ⟨he_b.1, he_b.2.1⟩
  obtain ⟨q, hq, hq_eq⟩ := Dmin_attained (U := U) (g := h) (y := v) (cts h hh_dom)
  have hleft : F_K U (fun _ g' y' => Dmin U K0 g' y') a g y ≤
      F_K U (fun _ g' y' => D_q U K0 q g' y') a g y := by
    unfold F_K
    have hDmin_le : Dmin U K0 g y ≤ D_q U K0 q g y :=
      Dmin_le_Dq (cts g hg_dom) hq
    have hsin_nn : 0 ≤ sin a :=
      sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [Real.pi_pos])
    have := mul_le_mul_of_nonneg_left hDmin_le hsin_nn
    linarith
  have hmid : F_K U (fun _ g' y' => D_q U K0 q g' y') a g y ≤
      F_K U (fun _ g' y' => D_q U K0 q g' y') b h v :=
    F_Dq_monoZ hU0 hU1 hprop1 ha0 hab hb hg hh hZ hg_dom hh_dom hq
  have hright : F_K U (fun _ g' y' => D_q U K0 q g' y') b h v =
      F_K U (fun _ g' y' => Dmin U K0 g' y') b h v := by
    unfold F_K
    dsimp only
    rw [hq_eq]
  exact (hleft.trans hmid).trans_eq hright

/-- 推论：若外层 `B_prof` 也在该对端点上满足 `F_K` 非减，则 `K_pw` 在启用急角区满足 `F_K` 非减。 -/
theorem K_pw_enabled_monoZ {U : ℝ} {K0 : ℝ → ℝ} {θ a b g h y v : ℝ}
    (hU0 : 0 ≤ U) (hU1 : U ≤ 16 / 10)
    (cts : Cts K0)
    (hprop1 : ∀ t₁ t₂ z₁ z₂ : ℝ,
      0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ π / 2 →
      z₁ ∈ ZDom →
      z₂ ∈ ZDom →
      z₁ + sin t₁ = z₂ + sin t₂ →
      F_0 U K0 t₁ z₁ ≤ F_0 U K0 t₂ z₂)
    (hB : F_K U (B_prof U) a g y ≤ F_K U (B_prof U) b h v)
    (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ π / 2)
    (hg : g = phase θ a) (hh : h = phase θ b)
    (hZ : Z_inv a g y = Z_inv b h v)
    (he_a : enableRegion a g y) (he_b : enableRegion b h v) :
    F_K U (K_pw U K0) a g y ≤ F_K U (K_pw U K0) b h v := by
  have hD := enabled_monoZ hU0 hU1 cts hprop1 ha0 hab hb hg hh hZ he_a he_b
  have ha_le : a ≤ π / 2 := hab.trans hb
  have hsin_a : 0 ≤ sin a :=
    sin_nonneg_of_nonneg_of_le_pi ha0 (by linarith [Real.pi_pos])
  have hsin_b : 0 ≤ sin b :=
    sin_nonneg_of_nonneg_of_le_pi (ha0.trans hab) (by linarith [Real.pi_pos])
  have hKa : K_pw U K0 a g y = min (B_prof U a g y) (Dmin U K0 g y) := by
    unfold K_pw; simp [ha_le, he_a]
  have hKb : K_pw U K0 b h v = min (B_prof U b h v) (Dmin U K0 h v) := by
    unfold K_pw; simp [hb, he_b]
  have hFa : F_K U (K_pw U K0) a g y =
      min (F_K U (B_prof U) a g y) (F_K U (fun _ g' y' => Dmin U K0 g' y') a g y) := by
    unfold F_K; rw [hKa, mul_min_of_nonneg _ _ hsin_a, add_min]
  have hFb : F_K U (K_pw U K0) b h v =
      min (F_K U (B_prof U) b h v) (F_K U (fun _ g' y' => Dmin U K0 g' y') b h v) := by
    unfold F_K; rw [hKb, mul_min_of_nonneg _ _ hsin_b, add_min]
  rw [hFa, hFb]
  exact min_le_min hB hD

variable {U θ Z a b : ℝ} {K0 : ℝ → ℝ}
lemma positive_acuteZ (arc : goodArc θ Z a b) (ha : 0<a) (hb : b ≤ π/2)
    (hu : 0 ≤ U) (hi : U ≤ 16/10) (box : DerivativeBox) (cj : CJ U)
    (cts : Cts K0) (edges : Edges U K0) (p1 : P1Z U K0) :
    pathF U (K_pw U K0) θ Z a ≤ pathF U (K_pw U K0) θ Z b := by
  have le := arc.2.1.le
  have bb := B_on arc ha hb cj le_rfl le_rfl le
  by_cases en : enableRegion b (phase θ b) (ht θ Z b)
  · have active {x : ℝ} (m : x ∈ Icc a b)
        (ex : enableRegion x (phase θ x) (ht θ Z x)) :
        pathF U (K_pw U K0) θ Z x ≤ pathF U (K_pw U K0) θ Z b :=
      K_pw_enabled_monoZ (θ:=θ) hu hi cts p1 (B_on arc ha hb cj m.1 le_rfl m.2)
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

theorem same_mainZ (hu : 0 ≤ U) (hi : U ≤ 16/10) (box : DerivativeBox) (cj : CJ U)
    (cts : Cts K0) (seam : Seam U K0) (edges : Edges U K0) (p1 : P1Z U K0) :
    Same U (K_pw U K0) := by
  apply same_of_acute seam
  intro θ Z a b arc hb
  rcases arc.1.eq_or_lt with e|gt
  · subst a
    apply le_of_tendsto (start_limit arc cts)
    filter_upwards [Ioo_mem_nhdsGT arc.2.1] with t ht
    have seg : goodArc θ Z t b :=
      ⟨ht.1.le,ht.2,arc.2.2.1,fun x m => arc.2.2.2 x ⟨ht.1.trans m.1,m.2⟩⟩
    exact positive_acuteZ seg ht.1 hb hu hi box cj cts edges p1
  exact positive_acuteZ arc gt hb hu hi box cj cts edges p1

#print axioms same_mainZ
end
end DT.Path19
