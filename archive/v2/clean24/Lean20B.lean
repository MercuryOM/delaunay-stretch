import Joint19

open Real Set Filter Topology DT.Lean16J DT.Lean18N DT.Path19 DT.Anchored19 DT.Transfer19 DT DT.Lean13E

namespace DT.Lean20B
noncomputable section

/-- 固定截止点 `Gcut = -0.28390762`，位于 `Lean18N.tight_strip_enclosure_R` 的允许上界内。 -/
def Gcut : ℝ := (-28390762 : ℝ) / 10 ^ 8
/-- 覆盖 `gTIv` 全部点的稍宽有理区间 `[gLo, gHi]`（`gHi < bR = -0.28390760`）。 -/
def gLo : ℝ := (-28390764 : ℝ) / 10 ^ 8
def gHi : ℝ := (-28390761 : ℝ) / 10 ^ 8
/-- 覆盖 `hTIv` 全部点的稍宽有理区间 `[hLo, hHi]`（均位于 `[aR, Gcut]` 内）。 -/
def hLo : ℝ := (-39898730 : ℝ) / 10 ^ 8
def hHi : ℝ := (-39898723 : ℝ) / 10 ^ 8

/-! ## 1. 从 `Ideal` 提取 `Lean18N` 所需参数范围与全段 `R` 多项式包络 -/

section FromIdeal
variable {U X G B : ℝ} {s : StripData}

theorem U_mem_18N (hI : Ideal U X G B s) :
    U ∈ Icc ((15934986018 : ℝ) / 10 ^ 10) ((15934986019 : ℝ) / 10 ^ 10) := by
  have hu := hI.sel.a.u
  constructor
  · exact le_trans (by unfold ULoZ SR S; norm_num : (15934986018 : ℝ) / 10 ^ 10 ≤ (ULoZ : ℝ) / SR) hu.1
  · exact le_trans hu.2 (by unfold UHiZ SR S; norm_num : (UHiZ : ℝ) / SR ≤ (15934986019 : ℝ) / 10 ^ 10)

theorem G_mem_box (hI : Ideal U X G B s) : G ∈ Icc gLo gHi := by
  have hdist : |G - GGR| ≤ RTIGHTR := hI.sel.stat.2.2.2.2.2.1
  have habs := abs_le.mp hdist
  unfold GGR GGZ RTIGHTR RTIGHTZ SR S at habs
  unfold gLo gHi
  constructor <;> norm_num at habs ⊢ <;> linarith

theorem H_mem_box (hI : Ideal U X G B s) : hOf G B ∈ Icc hLo hHi := by
  have hh := hI.sel.stat.2.2.2.2.2.2.2.2.2.1
  unfold Iv.mem hTIv SR S at hh
  unfold hLo hHi
  constructor
  · exact le_trans (by norm_num : (-39898730 : ℝ) / 10 ^ 8 ≤ (-39898729137099706624 : ℝ) / 100000000000000000000) hh.1
  · exact le_trans hh.2 (by norm_num : (-39898723833148295000 : ℝ) / 100000000000000000000 ≤ (-39898723 : ℝ) / 10 ^ 8)

/-- 由 `Ideal U X G B s` 直接调用 `DT.Lean18N.tight_strip_enclosure_R`（取固定截止 `Gcut`），
    得到 `[aR, Gcut]` 上 `x, r, O 0, O 1` 的紧有理多项式上下界。 -/
theorem tight_enclosure_on_R_of_ideal (hI : Ideal U X G B s) :
    ∀ g ∈ Icc aR Gcut,
      qEval xLo_R ((g - aR) / hR) ≤ s.x g ∧ s.x g ≤ qEval xHi_R ((g - aR) / hR) ∧
      qEval rLo_R ((g - aR) / hR) ≤ s.r g ∧ s.r g ≤ qEval rHi_R ((g - aR) / hR) ∧
      qEval oxLo_R ((g - aR) / hR) ≤ s.O g 0 ∧ s.O g 0 ≤ qEval oxHi_R ((g - aR) / hR) ∧
      qEval oyLo_R ((g - aR) / hR) ≤ s.O g 1 ∧ s.O g 1 ≤ qEval oyHi_R ((g - aR) / hR) := by
  have hU := U_mem_18N hI
  have hGcut : Gcut ∈ Icc ((-28390763 : ℝ) / 10 ^ 8) ((-28390762 : ℝ) / 10 ^ 8) := by
    unfold Gcut; norm_num
  have hlo : s.lo ≤ -X := by linarith [hI.lo]
  have hhi : bR ≤ s.hi := by rw [hI.hi]; unfold bR; norm_num
  exact tight_strip_enclosure_R s hU hI.sel.a.hx hI.sel.a.eq hI.sel.a.ix hI.sel.a.init
    hGcut hlo hhi rfl hI.ode hI.top hI.bot

end FromIdeal

/-! ## 2. 极窄区间上的初等多项式单调性（无需 Bernstein 证书） -/

/-- 非负区间 `[slo, shi]` 上多项式逐项下界（按幂次 `k` 累乘）。 -/
def ivLoAux : ℕ → List ℤ → ℚ → ℚ → ℚ
  | _, [], _, _ => 0
  | k, a :: as, slo, shi =>
      let t1 : ℚ := (a : ℚ) * slo ^ k
      let t2 : ℚ := (a : ℚ) * shi ^ k
      min t1 t2 + ivLoAux (k + 1) as slo shi

/-- 非负区间 `[slo, shi]` 上多项式逐项上界（按幂次 `k` 累乘）。 -/
def ivHiAux : ℕ → List ℤ → ℚ → ℚ → ℚ
  | _, [], _, _ => 0
  | k, a :: as, slo, shi =>
      let t1 : ℚ := (a : ℚ) * slo ^ k
      let t2 : ℚ := (a : ℚ) * shi ^ k
      max t1 t2 + ivHiAux (k + 1) as slo shi

private lemma polyEval_mul_pow_bounds (k : ℕ) (p : List ℤ) {slo shi : ℚ} {s : ℝ}
    (hslo : 0 ≤ slo) (h1 : (slo : ℝ) ≤ s) (h2 : s ≤ (shi : ℝ)) :
    (ivLoAux k p slo shi : ℝ) ≤ s ^ k * polyEval p s ∧
    s ^ k * polyEval p s ≤ (ivHiAux k p slo shi : ℝ) := by
  induction p generalizing k with
  | nil => simp [ivLoAux, ivHiAux, polyEval]
  | cons a as ih =>
    simp only [ivLoAux, ivHiAux, polyEval, Rat.cast_add, Rat.cast_min, Rat.cast_max,
      Rat.cast_mul, Rat.cast_intCast, Rat.cast_pow]
    have hslo_r : (0 : ℝ) ≤ (slo : ℝ) := by exact_mod_cast hslo
    have hpow_lo : (slo : ℝ) ^ k ≤ s ^ k := pow_le_pow_left₀ hslo_r h1 k
    have hpow_hi : s ^ k ≤ (shi : ℝ) ^ k := pow_le_pow_left₀ (hslo_r.trans h1) h2 k
    have hterm : min ((a : ℝ) * (slo : ℝ) ^ k) ((a : ℝ) * (shi : ℝ) ^ k) ≤ (a : ℝ) * s ^ k ∧
        (a : ℝ) * s ^ k ≤ max ((a : ℝ) * (slo : ℝ) ^ k) ((a : ℝ) * (shi : ℝ) ^ k) := by
      by_cases ha : (0 : ℝ) ≤ (a : ℝ)
      · constructor
        · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hpow_lo ha)
        · exact (mul_le_mul_of_nonneg_left hpow_hi ha).trans (le_max_right _ _)
      · push Not at ha
        constructor
        · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hpow_hi ha.le)
        · exact (mul_le_mul_of_nonpos_left hpow_lo ha.le).trans (le_max_left _ _)
    have hrest := ih (k + 1)
    have heq : s ^ k * ((a : ℝ) + s * polyEval as s) = (a : ℝ) * s ^ k + s ^ (k + 1) * polyEval as s := by
      ring
    rw [heq]
    exact ⟨by linarith [hterm.1, hrest.1], by linarith [hterm.2, hrest.2]⟩

private abbrev aRq : ℚ := -511 / 1000
private abbrev bRq : ℚ := -2839076 / 10000000
private abbrev hRq : ℚ := bRq - aRq
private abbrev gLoq : ℚ := -28390764 / 10 ^ 8
private abbrev Gcutq : ℚ := -28390762 / 10 ^ 8
private abbrev hLoq : ℚ := -39898730 / 10 ^ 8
private abbrev hHiq : ℚ := -39898723 / 10 ^ 8

private lemma qComp_mono_of_iv (q : QPoly) {u v : ℚ}
    (hden : 0 < q.den)
    (hslo : 0 ≤ (u - aRq) / hRq)
    (hpos : 0 ≤ ivLoAux 0 (polyDerivList q.num) ((u - aRq) / hRq) ((v - aRq) / hRq)) :
    MonotoneOn (fun t => qEval q ((t - aR) / hR)) (Icc (u : ℝ) (v : ℝ)) := by
  have hh : 0 < hR := by unfold hR bR aR; norm_num
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun t _ => (hasDerivAt_qComp q aR hR hh.ne' t).continuousAt.continuousWithinAt
  · exact fun t _ => (hasDerivAt_qComp q aR hR hh.ne' t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hasDerivAt_qComp q aR hR hh.ne' t).deriv]
    have htm := interior_subset ht
    have hs1 : (((u - aRq) / hRq : ℚ) : ℝ) ≤ (t - aR) / hR := by
      have : (((u - aRq) / hRq : ℚ) : ℝ) = ((u : ℝ) - aR) / hR := by
        unfold hRq hR; norm_num [aRq, bRq, bR, aR]
      rw [this]; exact div_le_div_of_nonneg_right (by linarith [htm.1]) hh.le
    have hs2 : (t - aR) / hR ≤ (((v - aRq) / hRq : ℚ) : ℝ) := by
      have : (((v - aRq) / hRq : ℚ) : ℝ) = ((v : ℝ) - aR) / hR := by
        unfold hRq hR; norm_num [aRq, bRq, bR, aR]
      rw [this]; exact div_le_div_of_nonneg_right (by linarith [htm.2]) hh.le
    have hb := (polyEval_mul_pow_bounds 0 (polyDerivList q.num) hslo hs1 hs2).1
    simp only [pow_zero, one_mul] at hb
    have hnum_nn : 0 ≤ polyEval (polyDerivList q.num) ((t - aR) / hR) :=
      le_trans (by exact_mod_cast hpos) hb
    have hden_pos : 0 < (q.den : ℝ) * hR := mul_pos (by exact_mod_cast hden) hh
    exact div_nonneg hnum_nn hden_pos.le

private lemma qComp_anti_of_iv (q : QPoly) {u v : ℚ}
    (hden : 0 < q.den)
    (hslo : 0 ≤ (u - aRq) / hRq)
    (hneg : ivHiAux 0 (polyDerivList q.num) ((u - aRq) / hRq) ((v - aRq) / hRq) ≤ 0) :
    AntitoneOn (fun t => qEval q ((t - aR) / hR)) (Icc (u : ℝ) (v : ℝ)) := by
  have hh : 0 < hR := by unfold hR bR aR; norm_num
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun t _ => (hasDerivAt_qComp q aR hR hh.ne' t).continuousAt.continuousWithinAt
  · exact fun t _ => (hasDerivAt_qComp q aR hR hh.ne' t).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [(hasDerivAt_qComp q aR hR hh.ne' t).deriv]
    have htm := interior_subset ht
    have hs1 : (((u - aRq) / hRq : ℚ) : ℝ) ≤ (t - aR) / hR := by
      have : (((u - aRq) / hRq : ℚ) : ℝ) = ((u : ℝ) - aR) / hR := by
        unfold hRq hR; norm_num [aRq, bRq, bR, aR]
      rw [this]; exact div_le_div_of_nonneg_right (by linarith [htm.1]) hh.le
    have hs2 : (t - aR) / hR ≤ (((v - aRq) / hRq : ℚ) : ℝ) := by
      have : (((v - aRq) / hRq : ℚ) : ℝ) = ((v : ℝ) - aR) / hR := by
        unfold hRq hR; norm_num [aRq, bRq, bR, aR]
      rw [this]; exact div_le_div_of_nonneg_right (by linarith [htm.2]) hh.le
    have hb := (polyEval_mul_pow_bounds 0 (polyDerivList q.num) hslo hs1 hs2).2
    simp only [pow_zero, one_mul] at hb
    have hnum_np : polyEval (polyDerivList q.num) ((t - aR) / hR) ≤ 0 :=
      le_trans hb (by exact_mod_cast hneg)
    have hden_pos : 0 < (q.den : ℝ) * hR := mul_pos (by exact_mod_cast hden) hh
    exact div_nonpos_of_nonpos_of_nonneg hnum_np hden_pos.le

private lemma gLeft_qComp_mono :
    AntitoneOn (fun t => qEval xLo_R ((t - aR) / hR)) (Icc gLo Gcut) ∧
    AntitoneOn (fun t => qEval xHi_R ((t - aR) / hR)) (Icc gLo Gcut) ∧
    AntitoneOn (fun t => qEval rLo_R ((t - aR) / hR)) (Icc gLo Gcut) ∧
    AntitoneOn (fun t => qEval rHi_R ((t - aR) / hR)) (Icc gLo Gcut) ∧
    MonotoneOn (fun t => qEval oxLo_R ((t - aR) / hR)) (Icc gLo Gcut) ∧
    MonotoneOn (fun t => qEval oxHi_R ((t - aR) / hR)) (Icc gLo Gcut) ∧
    AntitoneOn (fun t => qEval oyLo_R ((t - aR) / hR)) (Icc gLo Gcut) ∧
    AntitoneOn (fun t => qEval oyHi_R ((t - aR) / hR)) (Icc gLo Gcut) := by
  have hg1 : ((gLoq : ℚ) : ℝ) = gLo := by unfold gLoq gLo; norm_num
  have hg2 : ((Gcutq : ℚ) : ℝ) = Gcut := by unfold Gcutq Gcut; norm_num
  rw [← hg1, ← hg2]
  have hs0 : 0 ≤ (gLoq - aRq) / hRq := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact qComp_anti_of_iv xLo_R (by norm_num [xLo_R]) hs0 (by norm_num [ivHiAux, polyDerivList, polyDerivListAux, xLo_R, gLoq, Gcutq, aRq, bRq, hRq])
  · exact qComp_anti_of_iv xHi_R (by norm_num [xHi_R]) hs0 (by norm_num [ivHiAux, polyDerivList, polyDerivListAux, xHi_R, gLoq, Gcutq, aRq, bRq, hRq])
  · exact qComp_anti_of_iv rLo_R (by norm_num [rLo_R]) hs0 (by norm_num [ivHiAux, polyDerivList, polyDerivListAux, rLo_R, gLoq, Gcutq, aRq, bRq, hRq])
  · exact qComp_anti_of_iv rHi_R (by norm_num [rHi_R]) hs0 (by norm_num [ivHiAux, polyDerivList, polyDerivListAux, rHi_R, gLoq, Gcutq, aRq, bRq, hRq])
  · exact qComp_mono_of_iv oxLo_R (by norm_num [oxLo_R]) hs0 (by norm_num [ivLoAux, polyDerivList, polyDerivListAux, oxLo_R, gLoq, Gcutq, aRq, bRq, hRq])
  · exact qComp_mono_of_iv oxHi_R (by norm_num [oxHi_R]) hs0 (by norm_num [ivLoAux, polyDerivList, polyDerivListAux, oxHi_R, gLoq, Gcutq, aRq, bRq, hRq])
  · exact qComp_anti_of_iv oyLo_R (by norm_num [oyLo_R]) hs0 (by norm_num [ivHiAux, polyDerivList, polyDerivListAux, oyLo_R, gLoq, Gcutq, aRq, bRq, hRq])
  · exact qComp_anti_of_iv oyHi_R (by norm_num [oyHi_R]) hs0 (by norm_num [ivHiAux, polyDerivList, polyDerivListAux, oyHi_R, gLoq, Gcutq, aRq, bRq, hRq])

private lemma hBox_qComp_mono :
    AntitoneOn (fun t => qEval rLo_R ((t - aR) / hR)) (Icc hLo hHi) ∧
    AntitoneOn (fun t => qEval rHi_R ((t - aR) / hR)) (Icc hLo hHi) ∧
    MonotoneOn (fun t => qEval oxLo_R ((t - aR) / hR)) (Icc hLo hHi) ∧
    MonotoneOn (fun t => qEval oxHi_R ((t - aR) / hR)) (Icc hLo hHi) ∧
    AntitoneOn (fun t => qEval oyLo_R ((t - aR) / hR)) (Icc hLo hHi) ∧
    AntitoneOn (fun t => qEval oyHi_R ((t - aR) / hR)) (Icc hLo hHi) := by
  have hh1 : ((hLoq : ℚ) : ℝ) = hLo := by unfold hLoq hLo; norm_num
  have hh2 : ((hHiq : ℚ) : ℝ) = hHi := by unfold hHiq hHi; norm_num
  rw [← hh1, ← hh2]
  have hs0 : 0 ≤ (hLoq - aRq) / hRq := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact qComp_anti_of_iv rLo_R (by norm_num [rLo_R]) hs0 (by norm_num [ivHiAux, polyDerivList, polyDerivListAux, rLo_R, hLoq, hHiq, aRq, bRq, hRq])
  · exact qComp_anti_of_iv rHi_R (by norm_num [rHi_R]) hs0 (by norm_num [ivHiAux, polyDerivList, polyDerivListAux, rHi_R, hLoq, hHiq, aRq, bRq, hRq])
  · exact qComp_mono_of_iv oxLo_R (by norm_num [oxLo_R]) hs0 (by norm_num [ivLoAux, polyDerivList, polyDerivListAux, oxLo_R, hLoq, hHiq, aRq, bRq, hRq])
  · exact qComp_mono_of_iv oxHi_R (by norm_num [oxHi_R]) hs0 (by norm_num [ivLoAux, polyDerivList, polyDerivListAux, oxHi_R, hLoq, hHiq, aRq, bRq, hRq])
  · exact qComp_anti_of_iv oyLo_R (by norm_num [oyLo_R]) hs0 (by norm_num [ivHiAux, polyDerivList, polyDerivListAux, oyLo_R, hLoq, hHiq, aRq, bRq, hRq])
  · exact qComp_anti_of_iv oyHi_R (by norm_num [oyHi_R]) hs0 (by norm_num [ivHiAux, polyDerivList, polyDerivListAux, oyHi_R, hLoq, hHiq, aRq, bRq, hRq])

/-! ## 3. 极短段 `[Gcut, gHi]`（长度 `10⁻⁸`）的初等导数界延拓 -/

private lemma trig_bounds_short {t : ℝ} (ht : t ∈ Icc Gcut gHi) :
    (0.95 : ℝ) ≤ Real.cos t ∧ Real.cos t ≤ 1 ∧ (-0.29 : ℝ) ≤ Real.sin t ∧ Real.sin t ≤ (-0.27 : ℝ) := by
  have ht_lo : (-0.284 : ℝ) ≤ t := by unfold Gcut at ht; linarith [ht.1]
  have ht_hi : t ≤ (-0.283 : ℝ) := by unfold gHi at ht; linarith [ht.2]
  have hs0 : (0 : ℝ) ≤ -t := by linarith
  have hs1 : -t ≤ (0.284 : ℝ) := by linarith
  have hs2 : (0.283 : ℝ) ≤ -t := by linarith
  have hcb := DT.Lean18N.cos_bounds_12 (-t)
  have hsb := DT.Lean18N.sin_bounds_11_nn hs0
  refine ⟨?_, Real.cos_le_one t, ?_, ?_⟩
  · have hcos_lb : 1 - (-t) ^ 2 / 2 ≤ cosLo10' (-t) := by
      set u : ℝ := -t
      have hu2 : u ^ 2 ≤ (0.284 : ℝ) ^ 2 := pow_le_pow_left₀ hs0 hs1 2
      have h4 : u ^ 4 / 24 - u ^ 6 / 720 = u ^ 4 * (30 - u ^ 2) / 720 := by ring
      have h8 : u ^ 8 / 40320 - u ^ 10 / 3628800 = u ^ 8 * (90 - u ^ 2) / 3628800 := by ring
      have ht1 : 0 ≤ u ^ 4 * (30 - u ^ 2) / 720 :=
        div_nonneg (mul_nonneg (by positivity) (by nlinarith)) (by norm_num)
      have ht2 : 0 ≤ u ^ 8 * (90 - u ^ 2) / 3628800 :=
        div_nonneg (mul_nonneg (by positivity) (by nlinarith)) (by norm_num)
      unfold cosLo10'; linarith
    rw [Real.cos_neg] at hcb
    have hsq : (-t) ^ 2 ≤ (0.284 : ℝ) ^ 2 := pow_le_pow_left₀ hs0 hs1 2
    linarith [hcb.1]
  · have h := abs_sin_le_abs (x := t)
    rw [abs_of_neg (by linarith : t < 0)] at h
    have := (abs_le.mp h).1
    linarith
  · -- sin(-t) ≥ sinHi11'(-t) ≥ 0.27 ⇒ sin t ≤ -0.27
    have hsin_lb : (0.27 : ℝ) ≤ sinHi11' (-t) := by
      set u : ℝ := -t
      have hu2 : u ^ 2 ≤ (0.284 : ℝ) ^ 2 := pow_le_pow_left₀ hs0 hs1 2
      have hu3 : u ^ 3 ≤ (0.284 : ℝ) ^ 3 := pow_le_pow_left₀ hs0 hs1 3
      have t1 : 0 ≤ u ^ 5 * (42 - u ^ 2) / 5040 :=
        div_nonneg (mul_nonneg (by positivity) (by nlinarith)) (by norm_num)
      have t2 : 0 ≤ u ^ 9 * (110 - u ^ 2) / 39916800 :=
        div_nonneg (mul_nonneg (by positivity) (by nlinarith)) (by norm_num)
      have heq : sinHi11' u = u - u ^ 3 / 6 + u ^ 5 * (42 - u ^ 2) / 5040 + u ^ 9 * (110 - u ^ 2) / 39916800 := by
        unfold sinHi11'; ring
      rw [heq]; linarith
    have hsn : Real.sin (-t) = -Real.sin t := Real.sin_neg t
    linarith [hsb.1]

private lemma short_seg_bounds {U X G B : ℝ} {s : StripData}
    (hI : Ideal U X G B s)
    (hx_cut : s.x Gcut ∈ Icc (0.55 : ℝ) 0.57)
    (hr_cut : s.r Gcut ≤ (0.69 : ℝ))
    {g : ℝ} (hg : g ∈ Icc Gcut gHi) :
    s.x Gcut - (g - Gcut) ≤ s.x g ∧ s.x g ≤ s.x Gcut ∧
    s.r Gcut - (g - Gcut) ≤ s.r g ∧ s.r g ≤ s.r Gcut ∧
    s.O Gcut 0 ≤ s.O g 0 ∧ s.O g 0 ≤ s.O Gcut 0 + (g - Gcut) ∧
    s.O Gcut 1 - (g - Gcut) ≤ s.O g 1 ∧ s.O g 1 ≤ s.O Gcut 1 := by
  have hU_w := UIv_subset_wide hI.sel.a.u
  have hU_t := UIv_subset_tube hI.sel.a.u
  have hXb := DT.dottie_X_bounds hI.sel.a.hx hI.sel.a.eq
  have hsub_s : ∀ t ∈ Icc Gcut gHi, t ∈ Icc s.lo s.hi := fun t ht =>
    ⟨by rw [hI.lo]; unfold Gcut at ht; linarith [hXb.1, ht.1],
     by rw [hI.hi]; unfold gHi at ht; linarith [ht.2]⟩
  have hsub_t : ∀ t ∈ Icc Gcut gHi, t ∈ times X := fun t ht =>
    ⟨by unfold Gcut at ht; linarith [hXb.1, ht.1],
     by unfold gHi at ht; linarith [ht.2]⟩
  -- 先证 x' < 0，得 x(t) ≤ x(Gcut) ≤ 0.57
  have hxp_neg : ∀ t ∈ Icc Gcut gHi, s.x' t < 0 := fun t ht => by
    rw [hI.ode t (hsub_s t ht), DT.odeR]
    have htrig := trig_bounds_short ht
    have hxl := s.hx_lo t (hsub_s t ht)
    have hxh := s.hx_hi t (hsub_s t ht)
    have hnum_pos : 0 < DT.odeNum U t (s.x t) := by
      unfold DT.odeNum
      apply mul_pos (by nlinarith)
      have harg_lo : (0 : ℝ) ≤ s.x t * Real.cos t + Real.sin t := by nlinarith [htrig.1, htrig.2.2.1]
      have harg_hi : s.x t * Real.cos t + Real.sin t ≤ 0.62 := by nlinarith [htrig.2.1, htrig.2.2.2]
      have hmul : U * (s.x t * Real.cos t + Real.sin t) ≤ 1.5936 * 0.62 :=
        mul_le_mul hU_w.2 harg_hi harg_lo (by norm_num)
      linarith
    have hden_neg : DT.odeDen U t (s.x t) ≤ -0.08 :=
      DT.odeDen_le_neg_on_admissibleTube hU_t
        ⟨by unfold Gcut at ht; linarith [ht.1], by unfold gHi at ht; linarith [ht.2]⟩
        (hI.sel.a.tube (hsub_t t ht))
    exact div_neg_of_pos_of_neg hnum_pos (by linarith)
  have hx_anti : AntitoneOn s.x (Icc Gcut gHi) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (s.hd_x t (hsub_s t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (s.hd_x t (hsub_s t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      (fun t ht => by rw [(s.hd_x t (hsub_s t (interior_subset ht))).deriv]; exact (hxp_neg t (interior_subset ht)).le)
  -- 再证 -1 ≤ x' ≤ 0 且 0 < 1 + x' ≤ 0.6
  have hxp_bounds : ∀ t ∈ Icc Gcut gHi, -1 ≤ s.x' t ∧ s.x' t ≤ 0 ∧ 0 < 1 + s.x' t ∧ 1 + s.x' t ≤ 0.6 := fun t ht => by
    have hpos1 := s.hxp_pos t (hsub_s t ht)
    have hneg1 := hxp_neg t ht
    have hx_hi : s.x t ≤ 0.57 := (hx_anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1).trans hx_cut.2
    have hx_lo : 0.55 < s.x t := s.hx_lo t (hsub_s t ht)
    have htrig := trig_bounds_short ht
    rw [hI.ode t (hsub_s t ht), DT.odeR] at hneg1 ⊢
    have hnum_hi : DT.odeNum U t (s.x t) ≤ 0.45 := by
      unfold DT.odeNum
      have harg_lo : 0.23 ≤ s.x t * Real.cos t + Real.sin t := by nlinarith [htrig.1, htrig.2.2.1]
      have hfac_hi : 1 - U * (s.x t * Real.cos t + Real.sin t) ≤ 0.64 := by
        have hm : 1.5934 * 0.23 ≤ U * (s.x t * Real.cos t + Real.sin t) :=
          mul_le_mul hU_w.1 harg_lo (by norm_num) (by linarith [hU_w.1])
        linarith
      have hsq_hi : 1 - s.x t ^ 2 ≤ 0.70 := by nlinarith
      have hsq_nn : 0 ≤ 1 - s.x t ^ 2 := by nlinarith
      have hfac_nn : 0 ≤ 1 - U * (s.x t * Real.cos t + Real.sin t) := by
        have harg_hi : s.x t * Real.cos t + Real.sin t ≤ 0.30 := by nlinarith [htrig.2.1, htrig.2.2.2]
        have hm : U * (s.x t * Real.cos t + Real.sin t) ≤ 1.5936 * 0.30 :=
          mul_le_mul hU_w.2 harg_hi (by linarith) (by norm_num)
        linarith
      nlinarith
    have hden_hi : DT.odeDen U t (s.x t) ≤ -0.5 := by
      unfold DT.odeDen
      have harg_lo : 1.36 ≤ 3 * s.x t * Real.cos t + (1 - s.x t ^ 2) * Real.sin t := by
        have h1 : 3 * 0.55 * 0.95 ≤ 3 * s.x t * Real.cos t :=
          mul_le_mul (by linarith) htrig.1 (by norm_num) (by linarith)
        have h2 : 0.70 * (-0.29) ≤ (1 - s.x t ^ 2) * Real.sin t := by
          have hs_le : 1 - s.x t ^ 2 ≤ 0.70 := by nlinarith
          have hs_nn : 0 ≤ 1 - s.x t ^ 2 := by nlinarith
          nlinarith [htrig.2.2.1, htrig.2.2.2]
        linarith
      have hm : 1.5934 * 1.36 ≤ U * (3 * s.x t * Real.cos t + (1 - s.x t ^ 2) * Real.sin t) :=
        mul_le_mul hU_w.1 harg_lo (by norm_num) (by linarith [hU_w.1])
      nlinarith
    have hnum_lo : 0.35 ≤ DT.odeNum U t (s.x t) := by
      unfold DT.odeNum
      have harg_lo : 0 ≤ s.x t * Real.cos t + Real.sin t := by nlinarith [htrig.1, htrig.2.2.1]
      have harg_hi : s.x t * Real.cos t + Real.sin t ≤ 0.30 := by nlinarith [htrig.2.1, htrig.2.2.2]
      have hfac_lo : 0.52 ≤ 1 - U * (s.x t * Real.cos t + Real.sin t) := by
        have hm : U * (s.x t * Real.cos t + Real.sin t) ≤ 1.5936 * 0.30 :=
          mul_le_mul hU_w.2 harg_hi harg_lo (by norm_num)
        linarith
      have hsq_lo : 0.675 ≤ 1 - s.x t ^ 2 := by nlinarith
      nlinarith
    have hden_lo : -0.85 ≤ DT.odeDen U t (s.x t) := by
      unfold DT.odeDen
      have harg_hi : 3 * s.x t * Real.cos t + (1 - s.x t ^ 2) * Real.sin t ≤ 1.53 := by
        have h1 : 3 * s.x t * Real.cos t ≤ 3 * 0.57 * 1 :=
          mul_le_mul (by linarith) htrig.2.1 (by linarith [htrig.1]) (by norm_num)
        have h2 : (1 - s.x t ^ 2) * Real.sin t ≤ 0.675 * (-0.27) := by
          have hs_lo : 0.675 ≤ 1 - s.x t ^ 2 := by nlinarith
          nlinarith [htrig.2.2.2]
        linarith
      have harg_nn : 0 ≤ 3 * s.x t * Real.cos t + (1 - s.x t ^ 2) * Real.sin t := by
        have h1 : 3 * 0.55 * 0.95 ≤ 3 * s.x t * Real.cos t :=
          mul_le_mul (by linarith) htrig.1 (by norm_num) (by linarith)
        have h2 : 0.70 * (-0.29) ≤ (1 - s.x t ^ 2) * Real.sin t := by
          have hs_le : 1 - s.x t ^ 2 ≤ 0.70 := by nlinarith
          have hs_nn : 0 ≤ 1 - s.x t ^ 2 := by nlinarith
          nlinarith [htrig.2.2.1, htrig.2.2.2]
        linarith
      have hm : U * (3 * s.x t * Real.cos t + (1 - s.x t ^ 2) * Real.sin t) ≤ 1.5936 * 1.53 :=
        mul_le_mul hU_w.2 harg_hi harg_nn (by norm_num)
      nlinarith
    have hdiv_lo : -1 ≤ DT.odeNum U t (s.x t) / DT.odeDen U t (s.x t) := by
      rw [le_div_iff_of_neg (by linarith : DT.odeDen U t (s.x t) < 0)]; linarith
    have hdiv_hi : DT.odeNum U t (s.x t) / DT.odeDen U t (s.x t) ≤ -0.4 := by
      rw [div_le_iff_of_neg (by linarith : DT.odeDen U t (s.x t) < 0)]; linarith
    exact ⟨hdiv_lo, by linarith, by rw [hI.ode t (hsub_s t ht), DT.odeR] at hpos1; exact hpos1, by linarith⟩
  -- x(g) + g 单调增 ⇒ x(Gcut) - (g - Gcut) ≤ x(g)
  have hx_lo_mono : MonotoneOn (fun t => s.x t + t) (Icc Gcut gHi) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => ((s.hd_x t (hsub_s t ht)).add (hasDerivAt_id t)).continuousAt.continuousWithinAt)
      (fun t ht => ((s.hd_x t (hsub_s t (interior_subset ht))).add (hasDerivAt_id t)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have htm := interior_subset ht
        have hd : HasDerivAt (fun u => s.x u + u) (s.x' t + 1) t :=
          (s.hd_x t (hsub_s t htm)).add (hasDerivAt_id t)
        rw [hd.deriv]
        linarith [(hxp_bounds t htm).1])
  -- r 单调减 ⇒ r(t) ≤ r(Gcut) ≤ 0.69，进而 -1 ≤ r'(t) ≤ 0
  have hr_anti : AntitoneOn s.r (Icc Gcut gHi) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (s.hd_r t (hsub_s t ht)).continuousAt.continuousWithinAt)
      (fun t ht => (s.hd_r t (hsub_s t (interior_subset ht))).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have htm := interior_subset ht
        rw [(s.hd_r t (hsub_s t htm)).deriv]
        have := div_nonneg (mul_nonneg (s.hr_pos t (hsub_s t htm)).le (s.hxp_pos t (hsub_s t htm)).le)
          (by linarith [s.hx_lo t (hsub_s t htm)] : 0 ≤ s.x t)
        linarith)
  have hspeed_b : ∀ t ∈ Icc Gcut gHi,
      0 ≤ s.r t * (1 + s.x' t) / s.x t ∧ s.r t * (1 + s.x' t) / s.x t ≤ 0.8 ∧
      0 ≤ s.r t * (1 + s.x' t) / (s.x t * Real.sqrt (1 - s.x t ^ 2)) ∧
      s.r t * (1 + s.x' t) / (s.x t * Real.sqrt (1 - s.x t ^ 2)) ≤ 1 := fun t ht => by
    have hr_le : s.r t ≤ 0.69 := (hr_anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1).trans hr_cut
    have hr_pos := s.hr_pos t (hsub_s t ht)
    have hx_lo := s.hx_lo t (hsub_s t ht)
    have hx_hi : s.x t ≤ 0.57 := (hx_anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1).trans hx_cut.2
    have hxb := hxp_bounds t ht
    have hq_nn : 0 ≤ s.r t * (1 + s.x' t) / s.x t :=
      div_nonneg (mul_nonneg hr_pos.le hxb.2.2.1.le) (by linarith)
    have hq_le : s.r t * (1 + s.x' t) / s.x t ≤ 0.8 := by
      rw [div_le_iff₀ (by linarith : 0 < s.x t)]; nlinarith
    have hsq_lb : (0.8 : ℝ) ≤ Real.sqrt (1 - s.x t ^ 2) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
    have hq2_nn : 0 ≤ s.r t * (1 + s.x' t) / (s.x t * Real.sqrt (1 - s.x t ^ 2)) :=
      div_nonneg (mul_nonneg hr_pos.le hxb.2.2.1.le) (mul_nonneg (by linarith) (by linarith))
    have hq2_le : s.r t * (1 + s.x' t) / (s.x t * Real.sqrt (1 - s.x t ^ 2)) ≤ 1 := by
      rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
      have h1 : s.r t * (1 + s.x' t) ≤ 0.8 * s.x t := (div_le_iff₀ (by linarith)).mp hq_le
      nlinarith
    exact ⟨hq_nn, hq_le, hq2_nn, hq2_le⟩
  have hr_lo_mono : MonotoneOn (fun t => s.r t + t) (Icc Gcut gHi) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => ((s.hd_r t (hsub_s t ht)).add (hasDerivAt_id t)).continuousAt.continuousWithinAt)
      (fun t ht => ((s.hd_r t (hsub_s t (interior_subset ht))).add (hasDerivAt_id t)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have htm := interior_subset ht
        have hd : HasDerivAt (fun u => s.r u + u) (-(s.r t * (1 + s.x' t) / s.x t) + 1) t :=
          (s.hd_r t (hsub_s t htm)).add (hasDerivAt_id t)
        rw [hd.deriv]
        linarith [(hspeed_b t htm).2.1])
  -- O 的两分量求导与单调性
  have hd_ox : ∀ t ∈ Icc Gcut gHi,
      HasDerivAt (fun u => s.O u 0)
        (s.r t * (1 + s.x' t) / (s.x t * Real.sqrt (1 - s.x t ^ 2)) * Real.cos t) t := fun t ht => by
    have h := (s.hd_O t (hsub_s t ht)).inner ℝ (hasDerivAt_const t e0)
    have h1 : (fun u => inner ℝ (s.O u) e0) = fun u => s.O u 0 := funext fun u => by rw [dot2]; simp [e0]
    rw [h1] at h
    convert h using 1
    rw [inner_zero_right, zero_add, inner_smul_left, dot2]
    simp [e0, e1, eVec, linVec2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hd_oy : ∀ t ∈ Icc Gcut gHi,
      HasDerivAt (fun u => s.O u 1)
        (s.r t * (1 + s.x' t) / (s.x t * Real.sqrt (1 - s.x t ^ 2)) * Real.sin t) t := fun t ht => by
    have h := (s.hd_O t (hsub_s t ht)).inner ℝ (hasDerivAt_const t e1)
    have h1 : (fun u => inner ℝ (s.O u) e1) = fun u => s.O u 1 := funext fun u => by rw [dot2]; simp [e1]
    rw [h1] at h
    convert h using 1
    rw [inner_zero_right, zero_add, inner_smul_left, dot2]
    simp [e0, e1, eVec, linVec2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hox_mono : MonotoneOn (fun t => s.O t 0) (Icc Gcut gHi) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hd_ox t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd_ox t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hd_ox t (interior_subset ht)).deriv]
        exact mul_nonneg (hspeed_b t (interior_subset ht)).2.2.1 (by linarith [(trig_bounds_short (interior_subset ht)).1]))
  have hox_sub_anti : AntitoneOn (fun t => s.O t 0 - t) (Icc Gcut gHi) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => ((hd_ox t ht).sub (hasDerivAt_id t)).continuousAt.continuousWithinAt)
      (fun t ht => ((hd_ox t (interior_subset ht)).sub (hasDerivAt_id t)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have htm := interior_subset ht
        have hd : HasDerivAt (fun u => s.O u 0 - u)
            (s.r t * (1 + s.x' t) / (s.x t * Real.sqrt (1 - s.x t ^ 2)) * Real.cos t - 1) t :=
          (hd_ox t htm).sub (hasDerivAt_id t)
        rw [hd.deriv]
        have hs := hspeed_b t htm
        have ht1 := trig_bounds_short htm
        nlinarith [hs.2.2.1, hs.2.2.2, ht1.1, ht1.2.1])
  have hoy_anti : AntitoneOn (fun t => s.O t 1) (Icc Gcut gHi) :=
    antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (hd_oy t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd_oy t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hd_oy t (interior_subset ht)).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (hspeed_b t (interior_subset ht)).2.2.1
          (by linarith [(trig_bounds_short (interior_subset ht)).2.2.2]))
  have hoy_add_mono : MonotoneOn (fun t => s.O t 1 + t) (Icc Gcut gHi) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => ((hd_oy t ht).add (hasDerivAt_id t)).continuousAt.continuousWithinAt)
      (fun t ht => ((hd_oy t (interior_subset ht)).add (hasDerivAt_id t)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have htm := interior_subset ht
        have hd : HasDerivAt (fun u => s.O u 1 + u)
            (s.r t * (1 + s.x' t) / (s.x t * Real.sqrt (1 - s.x t ^ 2)) * Real.sin t + 1) t :=
          (hd_oy t htm).add (hasDerivAt_id t)
        rw [hd.deriv]
        have hs := hspeed_b t htm
        have ht1 := trig_bounds_short htm
        nlinarith [hs.2.2.1, hs.2.2.2, ht1.2.2.1, ht1.2.2.2])
  have hcut_m : Gcut ∈ Icc Gcut gHi := ⟨le_rfl, hg.1.trans hg.2⟩
  refine ⟨?_, hx_anti hcut_m hg hg.1, ?_, hr_anti hcut_m hg hg.1,
          hox_mono hcut_m hg hg.1, ?_, ?_, hoy_anti hcut_m hg hg.1⟩
  · have := hx_lo_mono hcut_m hg hg.1; linarith
  · have := hr_lo_mono hcut_m hg hg.1; linarith
  · have := hox_sub_anti hcut_m hg hg.1; linarith
  · have := hoy_add_mono hcut_m hg hg.1; linarith

/-! ## 4. 主定理：`Ideal` 直接推出 `s.r`、`s.O` 在 `G`、`H` 处的具体有理数上下界 -/

section MainBounds
variable {U X G B : ℝ} {s : StripData}

/-- 任意 `g ∈ [gLo, gHi]`（覆盖整个 `gTIv`）处 `s.r g`、`s.O g 0`、`s.O g 1`（及 `s.x g`）的具体有理数上下界。 -/
theorem r_O_bounds_on_gBox (hI : Ideal U X G B s) {g : ℝ} (hg : g ∈ Icc gLo gHi) :
    ((68869101 : ℝ) / 10 ^ 8 ≤ s.r g ∧ s.r g ≤ (68869946 : ℝ) / 10 ^ 8) ∧
    ((39145936 : ℝ) / 10 ^ 8 ≤ s.O g 0 ∧ s.O g 0 ≤ (39147890 : ℝ) / 10 ^ 8) ∧
    ((-28717205 : ℝ) / 10 ^ 8 ≤ s.O g 1 ∧ s.O g 1 ≤ (-28716135 : ℝ) / 10 ^ 8) := by
  have hencl := tight_enclosure_on_R_of_ideal hI
  have hm := gLeft_qComp_mono
  have haR_gLo : aR ≤ gLo := by unfold aR gLo; norm_num
  have hgLo_cut : gLo ≤ Gcut := by unfold gLo Gcut; norm_num
  have hcut_m : Gcut ∈ Icc gLo Gcut := ⟨hgLo_cut, le_rfl⟩
  have hgLo_m : gLo ∈ Icc gLo Gcut := ⟨le_rfl, hgLo_cut⟩
  have hcut_e := hencl Gcut ⟨haR_gLo.trans hgLo_cut, le_rfl⟩
  -- 端点数值求值（norm_num 直接闭合）
  have hv_xLo : (0.55 : ℝ) ≤ qEval xLo_R ((Gcut - aR) / hR) := by
    unfold qEval xLo_R Gcut hR bR aR; simp only [polyEval]; norm_num
  have hv_xHi : qEval xHi_R ((Gcut - aR) / hR) ≤ (0.57 : ℝ) := by
    unfold qEval xHi_R Gcut hR bR aR; simp only [polyEval]; norm_num
  have hv_rHi_cut : qEval rHi_R ((Gcut - aR) / hR) ≤ (0.69 : ℝ) := by
    unfold qEval rHi_R Gcut hR bR aR; simp only [polyEval]; norm_num
  have hv_rLo : (68869101 : ℝ) / 10 ^ 8 ≤ qEval rLo_R ((Gcut - aR) / hR) - (gHi - Gcut) := by
    unfold qEval rLo_R Gcut gHi hR bR aR; simp only [polyEval]; norm_num
  have hv_rHi : qEval rHi_R ((gLo - aR) / hR) ≤ (68869946 : ℝ) / 10 ^ 8 := by
    unfold qEval rHi_R gLo hR bR aR; simp only [polyEval]; norm_num
  have hv_oxLo : (39145936 : ℝ) / 10 ^ 8 ≤ qEval oxLo_R ((gLo - aR) / hR) := by
    unfold qEval oxLo_R gLo hR bR aR; simp only [polyEval]; norm_num
  have hv_oxHi : qEval oxHi_R ((Gcut - aR) / hR) + (gHi - Gcut) ≤ (39147890 : ℝ) / 10 ^ 8 := by
    unfold qEval oxHi_R Gcut gHi hR bR aR; simp only [polyEval]; norm_num
  have hv_oyLo : (-28717205 : ℝ) / 10 ^ 8 ≤ qEval oyLo_R ((Gcut - aR) / hR) - (gHi - Gcut) := by
    unfold qEval oyLo_R Gcut gHi hR bR aR; simp only [polyEval]; norm_num
  have hv_oyHi : qEval oyHi_R ((gLo - aR) / hR) ≤ (-28716135 : ℝ) / 10 ^ 8 := by
    unfold qEval oyHi_R gLo hR bR aR; simp only [polyEval]; norm_num
  have hg_pos : (0 : ℝ) ≤ gHi - Gcut := by unfold gHi Gcut; norm_num
  by_cases hle : g ≤ Gcut
  · have hgm : g ∈ Icc gLo Gcut := ⟨hg.1, hle⟩
    have ge := hencl g ⟨haR_gLo.trans hg.1, hle⟩
    exact ⟨⟨by linarith [ge.2.2.1, hm.2.2.1 hgm hcut_m hle, hv_rLo, hg_pos],
            by linarith [ge.2.2.2.1, hm.2.2.2.1 hgLo_m hgm hg.1, hv_rHi]⟩,
           ⟨by linarith [ge.2.2.2.2.1, hm.2.2.2.2.1 hgLo_m hgm hg.1, hv_oxLo],
            by linarith [ge.2.2.2.2.2.1, hm.2.2.2.2.2.1 hgm hcut_m hle, hv_oxHi, hg_pos]⟩,
           ⟨by linarith [ge.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.1 hgm hcut_m hle, hv_oyLo, hg_pos],
            by linarith [ge.2.2.2.2.2.2.2, hm.2.2.2.2.2.2.2 hgLo_m hgm hg.1, hv_oyHi]⟩⟩
  · push Not at hle
    have hx_cut : s.x Gcut ∈ Icc (0.55 : ℝ) 0.57 :=
      ⟨by linarith [hcut_e.1, hv_xLo], by linarith [hcut_e.2.1, hv_xHi]⟩
    have hr_cut : s.r Gcut ≤ (0.69 : ℝ) := by linarith [hcut_e.2.2.2.1, hv_rHi_cut]
    have hs := short_seg_bounds hI hx_cut hr_cut ⟨hle.le, hg.2⟩
    exact ⟨⟨by linarith [hs.2.2.1, hcut_e.2.2.1, hv_rLo, hg.2],
            by linarith [hs.2.2.2.1, hcut_e.2.2.2.1, hm.2.2.2.1 hgLo_m hcut_m hgLo_cut, hv_rHi]⟩,
           ⟨by linarith [hs.2.2.2.2.1, hcut_e.2.2.2.2.1, hm.2.2.2.2.1 hgLo_m hcut_m hgLo_cut, hv_oxLo],
            by linarith [hs.2.2.2.2.2.1, hcut_e.2.2.2.2.2.1, hv_oxHi, hg.2]⟩,
           ⟨by linarith [hs.2.2.2.2.2.2.1, hcut_e.2.2.2.2.2.2.1, hv_oyLo, hg.2],
            by linarith [hs.2.2.2.2.2.2.2, hcut_e.2.2.2.2.2.2.2, hm.2.2.2.2.2.2.2 hgLo_m hcut_m hgLo_cut, hv_oyHi]⟩⟩

/-- 任意 `h ∈ [hLo, hHi]`（覆盖整个 `hTIv`）处 `s.r h`、`s.O h 0`、`s.O h 1` 的具体有理数上下界。 -/
theorem r_O_bounds_on_hBox (hI : Ideal U X G B s) {h : ℝ} (hh : h ∈ Icc hLo hHi) :
    ((73768788 : ℝ) / 10 ^ 8 ≤ s.r h ∧ s.r h ≤ (73769214 : ℝ) / 10 ^ 8) ∧
    ((33387647 : ℝ) / 10 ^ 8 ≤ s.O h 0 ∧ s.O h 0 ≤ (33388696 : ℝ) / 10 ^ 8) ∧
    ((-26674675 : ℝ) / 10 ^ 8 ≤ s.O h 1 ∧ s.O h 1 ≤ (-26673967 : ℝ) / 10 ^ 8) := by
  have hencl := tight_enclosure_on_R_of_ideal hI
  have hm := hBox_qComp_mono
  have haR_hLo : aR ≤ hLo := by unfold aR hLo; norm_num
  have hhHi_cut : hHi ≤ Gcut := by unfold hHi Gcut; norm_num
  have he := hencl h ⟨haR_hLo.trans hh.1, hh.2.trans hhHi_cut⟩
  have hlo_m : hLo ∈ Icc hLo hHi := ⟨le_rfl, hh.1.trans hh.2⟩
  have hhi_m : hHi ∈ Icc hLo hHi := ⟨hh.1.trans hh.2, le_rfl⟩
  have hv_rLo : (73768788 : ℝ) / 10 ^ 8 ≤ qEval rLo_R ((hHi - aR) / hR) := by
    unfold qEval rLo_R hHi hR bR aR; simp only [polyEval]; norm_num
  have hv_rHi : qEval rHi_R ((hLo - aR) / hR) ≤ (73769214 : ℝ) / 10 ^ 8 := by
    unfold qEval rHi_R hLo hR bR aR; simp only [polyEval]; norm_num
  have hv_oxLo : (33387647 : ℝ) / 10 ^ 8 ≤ qEval oxLo_R ((hLo - aR) / hR) := by
    unfold qEval oxLo_R hLo hR bR aR; simp only [polyEval]; norm_num
  have hv_oxHi : qEval oxHi_R ((hHi - aR) / hR) ≤ (33388696 : ℝ) / 10 ^ 8 := by
    unfold qEval oxHi_R hHi hR bR aR; simp only [polyEval]; norm_num
  have hv_oyLo : (-26674675 : ℝ) / 10 ^ 8 ≤ qEval oyLo_R ((hHi - aR) / hR) := by
    unfold qEval oyLo_R hHi hR bR aR; simp only [polyEval]; norm_num
  have hv_oyHi : qEval oyHi_R ((hLo - aR) / hR) ≤ (-26673967 : ℝ) / 10 ^ 8 := by
    unfold qEval oyHi_R hLo hR bR aR; simp only [polyEval]; norm_num
  exact ⟨⟨by linarith [he.2.2.1, hm.1 hh hhi_m hh.2, hv_rLo],
          by linarith [he.2.2.2.1, hm.2.1 hlo_m hh hh.1, hv_rHi]⟩,
         ⟨by linarith [he.2.2.2.2.1, hm.2.2.1 hlo_m hh hh.1, hv_oxLo],
          by linarith [he.2.2.2.2.2.1, hm.2.2.2.1 hh hhi_m hh.2, hv_oxHi]⟩,
         ⟨by linarith [he.2.2.2.2.2.2.1, hm.2.2.2.2.1 hh hhi_m hh.2, hv_oyLo],
          by linarith [he.2.2.2.2.2.2.2, hm.2.2.2.2.2 hlo_m hh hh.1, hv_oyHi]⟩⟩

/-- 从 `Ideal U X G B s` 直接导出 `G` 处的 `s.r`、`s.O` 两分量有理数上下界。 -/
theorem r_O_bounds_at_G (hI : Ideal U X G B s) :
    ((68869101 : ℝ) / 10 ^ 8 ≤ s.r G ∧ s.r G ≤ (68869946 : ℝ) / 10 ^ 8) ∧
    ((39145936 : ℝ) / 10 ^ 8 ≤ s.O G 0 ∧ s.O G 0 ≤ (39147890 : ℝ) / 10 ^ 8) ∧
    ((-28717205 : ℝ) / 10 ^ 8 ≤ s.O G 1 ∧ s.O G 1 ≤ (-28716135 : ℝ) / 10 ^ 8) :=
  r_O_bounds_on_gBox hI (G_mem_box hI)

/-- 从 `Ideal U X G B s` 直接导出 `H = hOf G B` 处的 `s.r`、`s.O` 两分量有理数上下界。 -/
theorem r_O_bounds_at_H (hI : Ideal U X G B s) :
    ((73768788 : ℝ) / 10 ^ 8 ≤ s.r (hOf G B) ∧ s.r (hOf G B) ≤ (73769214 : ℝ) / 10 ^ 8) ∧
    ((33387647 : ℝ) / 10 ^ 8 ≤ s.O (hOf G B) 0 ∧ s.O (hOf G B) 0 ≤ (33388696 : ℝ) / 10 ^ 8) ∧
    ((-26674675 : ℝ) / 10 ^ 8 ≤ s.O (hOf G B) 1 ∧ s.O (hOf G B) 1 ≤ (-26673967 : ℝ) / 10 ^ 8) :=
  r_O_bounds_on_hBox hI (H_mem_box hI)

/-- 合并接口：从 `Ideal U X G B s` 一次导出 `G` 与 `H = hOf G B` 处 `s.r`、`s.O` 全部六个具体有理数上下界。 -/
theorem r_O_bounds_at_G_H (hI : Ideal U X G B s) :
    ((68869101 : ℝ) / 10 ^ 8 ≤ s.r G ∧ s.r G ≤ (68869946 : ℝ) / 10 ^ 8) ∧
    ((39145936 : ℝ) / 10 ^ 8 ≤ s.O G 0 ∧ s.O G 0 ≤ (39147890 : ℝ) / 10 ^ 8) ∧
    ((-28717205 : ℝ) / 10 ^ 8 ≤ s.O G 1 ∧ s.O G 1 ≤ (-28716135 : ℝ) / 10 ^ 8) ∧
    ((73768788 : ℝ) / 10 ^ 8 ≤ s.r (hOf G B) ∧ s.r (hOf G B) ≤ (73769214 : ℝ) / 10 ^ 8) ∧
    ((33387647 : ℝ) / 10 ^ 8 ≤ s.O (hOf G B) 0 ∧ s.O (hOf G B) 0 ≤ (33388696 : ℝ) / 10 ^ 8) ∧
    ((-26674675 : ℝ) / 10 ^ 8 ≤ s.O (hOf G B) 1 ∧ s.O (hOf G B) 1 ≤ (-26673967 : ℝ) / 10 ^ 8) :=
  let g := r_O_bounds_at_G hI
  let h := r_O_bounds_at_H hI
  ⟨g.1, g.2.1, g.2.2, h.1, h.2.1, h.2.2⟩

#print axioms tight_enclosure_on_R_of_ideal
#print axioms r_O_bounds_on_gBox
#print axioms r_O_bounds_on_hBox
#print axioms r_O_bounds_at_G
#print axioms r_O_bounds_at_H
#print axioms r_O_bounds_at_G_H

end MainBounds
end
end DT.Lean20B
