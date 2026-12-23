import Mirror

open scoped RealInnerProductSpace

namespace DT
namespace Lean12J
noncomputable section

/-!
# Lean12J: Formal Resolution of `DT.Window.LocalWalls` (`02` and `13`)

This module proves, inside the Lean 4 kernel with zero `sorry`/`admit`/`native_decide`/custom axioms:
1. Universal planar Delaunay geometry lemmas:
   - `inc_power_identity`, `four_of_cuts_empty_circle` (Power-Crossing Four Lemma),
   - `four_of_circumdiameter` (Circumdiameter Four Lemma),
   - `four_of_diametral` (Diametral-Disk Four Lemma),
   - `cuts_of_cone_norm` (Cone-to-Crossing Lemma).
2. Structural reduction of `DT.Window.LocalWalls`:
   - `shell_upper_bound`: automatic shell cutoff bound for `shell B e m k (i + 2)`,
   - `encloses_of_pool_guards` & `tail_of_pool_guards`: `FourGuards pool e m` + `S`-invariance
     yields `Encloses` at every scale `m * k^n` and `Tail K e m k`,
   - `pocket_step_of_zero`: `Pocket pool F (shell B e m g.k) e m g.k 0` + `pocket_in_pool`
     automatically transfers to `Pocket pool F (shell B e m g.k) e m g.k 1` (block `13`),
   - `radial_localWalls_of_pocket0`: reduces `W.LocalWalls` to `FourGuards`, `pocket_in_pool`,
     and `Pocket 0` on `pool`,
   - `localWalls_of_isometry` & `yAxisMirror`: transfers `LocalWalls` across `yAxisMirror`
     (right arm to left arm).
3. Direct kernel proof of `Pocket 0` (`pocket0_of_cert`) from 4 explicit `pool` witnesses
   (`P1`, `A90`, `D12`, `D15`) in rational `±0.0001` boxes + the empty switch circle `a2`,
   discharging `W.LocalWalls` (`localWalls_of_cert`) and plugging into `W.complete` (`six_of_cert`).
-/

private lemma norm_sq_eq (x : P) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [norm2]; ring

private lemma norm_sub_sq_eq (x y : P) : ‖x - y‖ ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [norm_sq_eq]; simp only [PiLp.sub_apply]

/-! ## Section 1: Universal Planar Geometry Lemmas -/

/-- Exact expansion of `inc q p a b` in terms of circle powers `‖z - O‖² - r²`. -/
theorem inc_power_identity (O : P) (r : ℝ) (q p a b : P) :
    inc q p a b =
      turn q p a * (‖b - O‖ ^ 2 - r ^ 2) -
      turn q p b * (‖a - O‖ ^ 2 - r ^ 2) +
      turn a b q * (‖p - O‖ ^ 2 - r ^ 2) -
      turn a b p * (‖q - O‖ ^ 2 - r ^ 2) := by
  simp only [inc, turn, norm2, PiLp.sub_apply]
  ring

/-- **Power-Crossing Four Lemma**: if `a, b ∈ D` lie on or inside `C(O, r)`,
`p, q` lie on or outside `C(O, r)` with at least one strictly outside, and
the chord `ab` properly crosses `qp` (`Cuts q p a b`), then `Four D q p`. -/
theorem four_of_cuts_empty_circle {D : Set P} {O q p a b : P} {r : ℝ}
    (ha : a ∈ D) (hb : b ∈ D) (hcut : Cuts q p a b)
    (hPa : ‖a - O‖ ^ 2 ≤ r ^ 2) (hPb : ‖b - O‖ ^ 2 ≤ r ^ 2)
    (hPp : r ^ 2 ≤ ‖p - O‖ ^ 2) (hPq : r ^ 2 ≤ ‖q - O‖ ^ 2)
    (hstrict : r ^ 2 < ‖p - O‖ ^ 2 ∨ r ^ 2 < ‖q - O‖ ^ 2) :
    Four D q p := by
  rcases hcut with ⟨h1, h2, h3, h4⟩
  refine ⟨a, ha, b, hb, h1, h2, ?_⟩
  rw [inc_power_identity O r q p a b]
  have t1 : turn q p a * (‖b - O‖ ^ 2 - r ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos h1.le (sub_nonpos.mpr hPb)
  have t2 : 0 ≤ turn q p b * (‖a - O‖ ^ 2 - r ^ 2) :=
    mul_nonneg_of_nonpos_of_nonpos h2.le (sub_nonpos.mpr hPa)
  rcases hstrict with hp | hq
  · have t3 : turn a b q * (‖p - O‖ ^ 2 - r ^ 2) < 0 :=
      mul_neg_of_neg_of_pos h3 (sub_pos.mpr hp)
    have t4 : 0 ≤ turn a b p * (‖q - O‖ ^ 2 - r ^ 2) :=
      mul_nonneg h4.le (sub_nonneg.mpr hPq)
    linarith
  · have t3 : turn a b q * (‖p - O‖ ^ 2 - r ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h3.le (sub_nonneg.mpr hPp)
    have t4 : 0 < turn a b p * (‖q - O‖ ^ 2 - r ^ 2) :=
      mul_pos h4 (sub_pos.mpr hq)
    linarith

/-- **Circumdiameter Four Lemma**: division-free and square-root-free exact test.
If `a, b ∈ D`, `0 < turn q p a`, `turn q p b < 0`, `turn q a b < 0`, and
`‖a - q‖² * ‖b - q‖² * ‖a - b‖² < (turn q a b)² * ‖p - q‖²`, then `Four D q p`. -/
theorem four_of_circumdiameter {D : Set P} {q p a b : P}
    (ha : a ∈ D) (hb : b ∈ D)
    (hta : 0 < turn q p a) (htb : turn q p b < 0) (htab : turn q a b < 0)
    (hrad : ‖a - q‖ ^ 2 * ‖b - q‖ ^ 2 * ‖a - b‖ ^ 2 < (turn q a b) ^ 2 * ‖p - q‖ ^ 2) :
    Four D q p := by
  refine ⟨a, ha, b, hb, hta, htb, ?_⟩
  let u0 : ℝ := p 0 - q 0
  let u1 : ℝ := p 1 - q 1
  let v0 : ℝ := ‖b - q‖ ^ 2 * (a 1 - q 1) - ‖a - q‖ ^ 2 * (b 1 - q 1)
  let v1 : ℝ := -(‖b - q‖ ^ 2 * (a 0 - q 0) - ‖a - q‖ ^ 2 * (b 0 - q 0))
  have hinc : inc q p a b = (u0 * v0 + u1 * v1) + turn q a b * ‖p - q‖ ^ 2 := by
    rw [translated_inc]
    simp only [u0, u1, v0, v1, turn, norm2, PiLp.sub_apply]
    ring
  have hvsq : v0 ^ 2 + v1 ^ 2 = ‖a - q‖ ^ 2 * ‖b - q‖ ^ 2 * ‖a - b‖ ^ 2 := by
    simp only [v0, v1, norm2, PiLp.sub_apply]
    ring
  have husq : u0 ^ 2 + u1 ^ 2 = ‖p - q‖ ^ 2 := by
    simp only [u0, u1, norm2, PiLp.sub_apply]
    ring
  have hcs : (u0 * v0 + u1 * v1) ^ 2 ≤ (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) := by
    nlinarith only [sq_nonneg (u0 * v1 - u1 * v0)]
  have hpq_pos : 0 < ‖p - q‖ ^ 2 := by
    by_contra hle
    have h0 : ‖p - q‖ ^ 2 = 0 := le_antisymm (not_lt.mp hle) (sq_nonneg _)
    rw [h0, mul_zero] at hrad
    have hnn : 0 ≤ ‖a - q‖ ^ 2 * ‖b - q‖ ^ 2 * ‖a - b‖ ^ 2 := by positivity
    linarith
  have hlt : (u0 * v0 + u1 * v1) ^ 2 < (-turn q a b * ‖p - q‖ ^ 2) ^ 2 := by
    have h1 : (u0 ^ 2 + u1 ^ 2) * (v0 ^ 2 + v1 ^ 2) <
        ‖p - q‖ ^ 2 * ((turn q a b) ^ 2 * ‖p - q‖ ^ 2) := by
      rw [husq, hvsq]
      exact mul_lt_mul_of_pos_left hrad hpq_pos
    linarith [show ‖p - q‖ ^ 2 * ((turn q a b) ^ 2 * ‖p - q‖ ^ 2) =
        (-turn q a b * ‖p - q‖ ^ 2) ^ 2 by ring]
  have hs_pos : 0 < -turn q a b * ‖p - q‖ ^ 2 := mul_pos (neg_pos.mpr htab) hpq_pos
  have hdot : u0 * v0 + u1 * v1 < -turn q a b * ‖p - q‖ ^ 2 := by
    nlinarith only [hlt, hs_pos]
  linarith

/-- **Diametral-Disk Four Lemma**: if `a, b ∈ D` lie on opposite sides of `q → p`
and strictly inside the diametral disk of `qp`, then `Four D q p`. -/
theorem four_of_diametral {D : Set P} {q p a b : P}
    (ha : a ∈ D) (hb : b ∈ D)
    (hta : 0 < turn q p a) (htb : turn q p b < 0)
    (hda : ⟪a - q, a - p⟫ < 0) (hdb : ⟪b - q, b - p⟫ < 0) :
    Four D q p := by
  refine ⟨a, ha, b, hb, hta, htb, ?_⟩
  rw [dot_inc]
  nlinarith only [hta, htb, hda, hdb]

/-- **Cone-to-Crossing Lemma**: if `q` sees `a` to the left of `p` and `b` to the right of `p`,
`turn a b q < 0`, and both `a, b` are strictly closer to `q` than `p` is (`≤ R < ‖p - q‖`),
then `Cuts q p a b` holds automatically. -/
theorem cuts_of_cone_norm {q p a b : P} {R : ℝ}
    (hta : 0 < turn q p a) (htb : turn q p b < 0) (hq : turn a b q < 0)
    (hR : 0 ≤ R) (haR : ‖a - q‖ ≤ R) (hbR : ‖b - q‖ ≤ R) (hpR : R < ‖p - q‖) :
    Cuts q p a b := by
  refine ⟨hta, htb, hq, ?_⟩
  have h0 : (-turn a b q) * (p 0 - q 0) =
      turn q p a * (b 0 - q 0) + (-turn q p b) * (a 0 - q 0) := by
    simp only [turn]; ring
  have h1 : (-turn a b q) * (p 1 - q 1) =
      turn q p a * (b 1 - q 1) + (-turn q p b) * (a 1 - q 1) := by
    simp only [turn]; ring
  have hna : ‖a - q‖ ^ 2 = (a 0 - q 0) ^ 2 + (a 1 - q 1) ^ 2 := norm_sub_sq_eq a q
  have hnb : ‖b - q‖ ^ 2 = (b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2 := norm_sub_sq_eq b q
  have hnp : ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := norm_sub_sq_eq p q
  have hcs : (b 0 - q 0) * (a 0 - q 0) + (b 1 - q 1) * (a 1 - q 1) ≤ ‖b - q‖ * ‖a - q‖ := by
    have hsq : ((b 0 - q 0) * (a 0 - q 0) + (b 1 - q 1) * (a 1 - q 1)) ^ 2 ≤
        (‖b - q‖ * ‖a - q‖) ^ 2 := by
      have hid : (‖b - q‖ * ‖a - q‖) ^ 2 =
          ((b 0 - q 0) ^ 2 + (b 1 - q 1) ^ 2) * ((a 0 - q 0) ^ 2 + (a 1 - q 1) ^ 2) := by
        rw [mul_pow, hnb, hna]
      rw [hid]
      nlinarith only [sq_nonneg ((b 0 - q 0) * (a 1 - q 1) - (b 1 - q 1) * (a 0 - q 0))]
    nlinarith only [hsq, mul_nonneg (norm_nonneg (b - q)) (norm_nonneg (a - q))]
  have hnorm_sq :
      ((-turn a b q) * ‖p - q‖) ^ 2 ≤
        (turn q p a * ‖b - q‖ + (-turn q p b) * ‖a - q‖) ^ 2 := by
    have hlhs : ((-turn a b q) * ‖p - q‖) ^ 2 =
        ((-turn a b q) * (p 0 - q 0)) ^ 2 + ((-turn a b q) * (p 1 - q 1)) ^ 2 := by
      rw [mul_pow, hnp]; ring
    have hexp :
        (turn q p a * (b 0 - q 0) + (-turn q p b) * (a 0 - q 0)) ^ 2 +
          (turn q p a * (b 1 - q 1) + (-turn q p b) * (a 1 - q 1)) ^ 2 =
        (turn q p a) ^ 2 * ‖b - q‖ ^ 2 + (-turn q p b) ^ 2 * ‖a - q‖ ^ 2 +
          2 * (turn q p a * (-turn q p b)) *
            ((b 0 - q 0) * (a 0 - q 0) + (b 1 - q 1) * (a 1 - q 1)) := by
      rw [hna, hnb]; ring
    have hprod : 0 ≤ 2 * (turn q p a * (-turn q p b)) := by nlinarith only [hta, htb]
    have hmul := mul_le_mul_of_nonneg_left hcs hprod
    rw [hlhs, h0, h1, hexp]
    linarith [show (turn q p a * ‖b - q‖ + (-turn q p b) * ‖a - q‖) ^ 2 =
        (turn q p a) ^ 2 * ‖b - q‖ ^ 2 + (-turn q p b) ^ 2 * ‖a - q‖ ^ 2 +
        2 * (turn q p a * (-turn q p b)) * (‖b - q‖ * ‖a - q‖) by ring]
  have hlin : (-turn a b q) * ‖p - q‖ ≤ turn q p a * ‖b - q‖ + (-turn q p b) * ‖a - q‖ := by
    have hnn1 : 0 ≤ (-turn a b q) * ‖p - q‖ := mul_nonneg (by linarith) (norm_nonneg _)
    have hnn2 : 0 ≤ turn q p a * ‖b - q‖ + (-turn q p b) * ‖a - q‖ :=
      add_nonneg (mul_nonneg hta.le (norm_nonneg _)) (mul_nonneg (by linarith) (norm_nonneg _))
    nlinarith only [hnorm_sq, hnn1, hnn2]
  have hup : turn q p a * ‖b - q‖ + (-turn q p b) * ‖a - q‖ ≤ (turn q p a - turn q p b) * R := by
    nlinarith only [hta, htb, haR, hbR]
  have hstrict : (turn q p a - turn q p b) * R < (turn q p a - turn q p b) * ‖p - q‖ := by
    nlinarith only [hta, htb, hpR]
  have hgt : -turn a b q < turn q p a - turn q p b := by
    have hppos : 0 < ‖p - q‖ := lt_of_le_of_lt hR hpR
    nlinarith only [hlin, hup, hstrict, hppos]
  have hid : turn a b p = turn a b q + (turn q p a - turn q p b) := by
    simp only [turn]; ring
  linarith

/-! ## Section 2: Structural Reduction of `DT.Window.LocalWalls` (`02`, `13`, Mirror) -/

/-- The first conjunct of `LocalWalls` holds unconditionally for `shell`. -/
theorem shell_upper_bound {B : Set P} {e : P} {m k : ℝ} :
    ∀ i : ℕ, ∀ p ∈ shell B e m k (i + 2), dist p e < 0.45 * (m * k ^ (i + 1)) :=
  fun i _ hp => hp.2.2 (i + 1) (by omega)

/-- Monotonicity of `Encloses` in the site set. -/
theorem encloses_mono {A B : Set P} {e : P} {m : ℝ} (sub : A ⊆ B) (h : Encloses A e m) :
    Encloses B e m := by
  intro n hn
  obtain ⟨z, hz, r, dr, lt⟩ := h n hn
  exact ⟨z, sub hz, r, dr, lt⟩

/-- Monotonicity of `Pocket` in the witness set. -/
theorem pocket_mono_sites {A B : Set P} {tag : P → P → Prop} {L : ℕ → Set P}
    {e : P} {m k : ℝ} {i : ℕ} (sub : A ⊆ B) (h : Pocket A tag L e m k i) :
    Pocket B tag L e m k i := by
  intro p hp q hq hlo hhi hqhi
  rcases h p hp q hq hlo hhi hqhi with ⟨a, ha, b, hb, h1, h2, h3⟩ | ht
  · exact .inl ⟨a, sub ha, b, sub hb, h1, h2, h3⟩
  · exact .inr ht

/-- Action of a similarity `g` fixing `e` on `e + r • flip a b z`. -/
theorem similar_map_offset (g : Similar) {e : P} (hf : g.f e = e) (r a b : ℝ) (z : P) :
    g.f (e + r • flip a b z) = e + (r * g.k) • flip (g.a * a) (g.b * b) z := by
  have he : g.c = e - g.k • flip g.a g.b e := by
    have h1 : g.c + g.k • flip g.a g.b e = e := hf
    exact eq_sub_of_add_eq h1
  have hadd : flip g.a g.b (e + r • flip a b z) =
      flip g.a g.b e + r • flip (g.a * a) (g.b * b) z := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [flip] <;> ring
  unfold Similar.f
  rw [he, hadd, smul_add, smul_smul, mul_comm g.k r]
  abel

/-- `HasCopy` propagates to all scales `m * g.k ^ n` under a `pool`-invariant similarity `g` fixing `e`. -/
theorem hasCopy_pow {pool S : Set P} {e : P} {m : ℝ} {g : Similar}
    (hf : g.f e = e) (copies : ∀ x ∈ pool, g.f x ∈ pool) (base : HasCopy pool S e m) :
    ∀ n : ℕ, HasCopy pool S e (m * g.k ^ n) := by
  intro n
  induction n with
  | zero => simpa using base
  | succ n ih =>
    obtain ⟨a, b, ha, hb, hsub⟩ := ih
    refine ⟨g.a * a, g.b * b, ?_, ?_, ?_⟩
    · calc (g.a * a) ^ 2 = g.a ^ 2 * a ^ 2 := by ring
        _ = 1 * 1 := by rw [g.ax, ha]
        _ = 1 := by norm_num
    · calc (g.b * b) ^ 2 = g.b ^ 2 * b ^ 2 := by ring
        _ = 1 * 1 := by rw [g.byy, hb]
        _ = 1 := by norm_num
    · intro z hz
      have hmem := copies _ (hsub z hz)
      rw [similar_map_offset g hf] at hmem
      simpa [pow_succ, mul_assoc] using hmem

/-- Normalize `FourGuards pool e m` to a unit model `S` at the origin with `HasCopy pool S e m`. -/
theorem model_of_fourGuards {pool : Set P} {e : P} {m : ℝ}
    (hm : 0 < m) (fg : FourGuards pool e m) :
    ∃ S : Set P, FourGuards S 0 1 ∧ HasCopy pool S e m := by
  let S : Set P := {u | e + m • u ∈ pool}
  have box_pull : ∀ {x y r : ℝ}, Box pool e m x y r → Box S 0 1 x y r := by
    intro x y r ⟨z, hz, hdr, hex, hey⟩
    let u : P := m⁻¹ • (z - e)
    have hu_mem : u ∈ S := by
      change e + m • (m⁻¹ • (z - e)) ∈ pool
      rw [smul_smul, mul_inv_cancel₀ hm.ne', one_smul, add_sub_cancel]
      exact hz
    have hdiff : z - e = m • u := by
      simp only [u, smul_smul, mul_inv_cancel₀ hm.ne', one_smul]
    refine ⟨u, hu_mem, ?_, ?_, ?_⟩
    · rw [dist_zero_right, mul_one]
      have hnorm : ‖z - e‖ = m * ‖u‖ := by
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hm]
      rw [dist_eq_norm, hnorm] at hdr
      nlinarith only [hm, hdr]
    · have hx : (z - e) 0 = m * u 0 := by rw [hdiff]; rfl
      rw [hx] at hex
      simp only [sub_zero, mul_one]
      have h1 : |m * (u 0 - x)| ≤ m * 0.0001 := by
        have : m * (u 0 - x) = m * u 0 - x * m := by ring
        rw [this]; linarith
      rw [abs_mul, abs_of_pos hm] at h1
      nlinarith only [hm, h1]
    · have hy : (z - e) 1 = m * u 1 := by rw [hdiff]; rfl
      rw [hy] at hey
      simp only [sub_zero, mul_one]
      have h1 : |m * (u 1 - y)| ≤ m * 0.0001 := by
        have : m * (u 1 - y) = m * u 1 - y * m := by ring
        rw [this]; linarith
      rw [abs_mul, abs_of_pos hm] at h1
      nlinarith only [hm, h1]
  refine ⟨S, ⟨box_pull fg.north, box_pull fg.east, box_pull fg.south, box_pull fg.extra⟩,
    1, 1, by norm_num, by norm_num, ?_⟩
  intro u hu
  have hflip : flip 1 1 u = u := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [flip]
  rw [hflip]
  exact hu

/-- `FourGuards pool e m` + `S`-invariance yields `Encloses pool e (m * g.k ^ n)` for EVERY `n`. -/
theorem encloses_of_pool_guards {pool : Set P} {e : P} {m : ℝ} {g : Similar}
    (hm : 0 < m) (hf : g.f e = e) (copies : ∀ x ∈ pool, g.f x ∈ pool)
    (fg : FourGuards pool e m) (n : ℕ) :
    Encloses pool e (m * g.k ^ n) := by
  obtain ⟨S, hS, hbase⟩ := model_of_fourGuards hm fg
  exact copy_encloses hS (mul_pos hm (pow_pos g.pos n)) (hasCopy_pow hf copies hbase n)

/-- `FourGuards pool e m` + `S`-invariance also constructs `Tail K e m g.k`. -/
theorem tail_of_pool_guards {K pool : Set P} {e : P} {m : ℝ} {g : Similar}
    (hm : 0 < m) (hlo : 0.036 < g.k) (hhi : g.k < 0.038)
    (inc : pool ⊆ K) (hf : g.f e = e) (copies : ∀ x ∈ pool, g.f x ∈ pool)
    (fg : FourGuards pool e m) :
    Tail K e m g.k := by
  obtain ⟨S, hS, hbase⟩ := model_of_fourGuards hm fg
  refine ⟨hm, hlo, hhi, S, hS, fun n => ?_⟩
  obtain ⟨a, b, ha, hb, hsub⟩ := hasCopy_pow hf copies hbase n
  exact ⟨a, b, ha, hb, fun z hz => inc (hsub z hz)⟩

/-- **Block `02 → 13` Transfer Theorem**:
`Pocket 0` on `pool` + `pocket_in_pool` automatically yields `Pocket 1` on `pool`! -/
theorem pocket_step_of_zero {B pool : Set P} {F : P → P → Prop} {e : P} {m : ℝ} {g : Similar}
    (rep : Repeat B pool e m g) (copies : ∀ x ∈ pool, g.f x ∈ pool)
    (keep : ∀ x ∈ pool, ∀ y ∈ pool, F x y → F (g.f x) (g.f y))
    (pocket_in_pool : ∀ x ∈ B, dist x e < 8.02 * m → x ∈ pool)
    (p0 : Pocket pool F (shell B e m g.k) e m g.k 0) :
    Pocket pool F (shell B e m g.k) e m g.k 1 := by
  intro p hp q hq hlo hhi hqhi
  have hp_lt0 : dist p e < 0.45 * m := by
    have h := hp.2.2 0 (by omega)
    simpa only [pow_zero, mul_one] using h
  obtain ⟨p0', hp0'B, rfl⟩ := rep.preimage p (rep.inside (by omega) hp) hp_lt0
  obtain ⟨q0', hq0'L2, rfl⟩ := rep.previous (i := 2) (by omega) hq
  have hp_dist : dist (g.f p0') e = g.k * dist p0' e := by
    calc dist (g.f p0') e = dist (g.f p0') (g.f e) := by rw [rep.fixed]
      _ = g.k * dist p0' e := g.scale p0' e
  have hq_dist : dist (g.f q0') e = g.k * dist q0' e := by
    calc dist (g.f q0') e = dist (g.f q0') (g.f e) := by rw [rep.fixed]
      _ = g.k * dist q0' e := g.scale q0' e
  have hlo0 : 0.45 * (m * g.k ^ 0) ≤ dist p0' e := by
    simp only [pow_zero, mul_one]
    rw [hp_dist, pow_one] at hlo
    exact le_of_mul_le_mul_left (by linarith) g.pos
  have hhi0 : dist p0' e < 8.02 * (m * g.k ^ 0) := by
    simp only [pow_zero, mul_one]
    rw [hp_dist, pow_one] at hhi
    exact lt_of_mul_lt_mul_left (by linarith) g.pos.le
  have hqhi0 : dist q0' e < 0.0171 * (m * g.k ^ 0) := by
    simp only [pow_zero, mul_one]
    rw [hq_dist, pow_one] at hqhi
    exact lt_of_mul_lt_mul_left (by linarith) g.pos.le
  have hp0'L0 : p0' ∈ shell B e m g.k 0 :=
    ⟨hp0'B, hlo0, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  rcases p0 p0' hp0'L0 q0' hq0'L2 hlo0 hhi0 hqhi0 with hfour | htag
  · exact .inl (g.copy_four copies hfour)
  · have hp0'_pool : p0' ∈ pool := pocket_in_pool p0' hp0'B (by simpa only [pow_zero, mul_one] using hhi0)
    have hq0'_pool : q0' ∈ pool := rep.inside (by omega) hq0'L2
    exact .inr (keep p0' hp0'_pool q0' hq0'_pool htag)

/-- **Master Structural Reduction for `radial` Windows**:
reduces all 5 conjuncts of `W.LocalWalls` to `FourGuards pool e m`, `pocket_in_pool`,
and `Pocket 0` on `pool`. -/
theorem radial_localWalls_of_pocket0
    {K B pool : Set P} {T : ℕ → Mesh} {h : P → ℝ} {e : P} {m : ℝ} {g : Similar}
    (t : Tail K e m g.k) (rep : Repeat B pool e m g)
    (inc : pool ⊆ K) (copies : ∀ x ∈ pool, g.f x ∈ pool)
    (labels : ∀ x ∈ pool, ∀ y ∈ pool, |h (g.f y) - h (g.f x)| = g.k * |h y - h x|)
    (F : P → P → Prop) (keep : ∀ x ∈ pool, ∀ y ∈ pool, F x y → F (g.f x) (g.f y))
    (fan : ∀ x y, F x y → Barrier T x y)
    (fg : FourGuards pool e m)
    (pocket_in_pool : ∀ x ∈ B, dist x e < 8.02 * m → x ∈ pool)
    (p0 : Pocket pool F (shell B e m g.k) e m g.k 0) :
    (radial t rep inc copies labels F keep fan).LocalWalls := by
  refine ⟨shell_upper_bound, ?_, ?_, ?_, ?_⟩
  · exact encloses_mono inc (encloses_of_pool_guards t.mpos rep.fixed copies fg 0)
  · exact encloses_of_pool_guards t.mpos rep.fixed copies fg 1
  · exact pocket_mono_sites inc p0
  · exact pocket_step_of_zero rep copies keep pocket_in_pool p0

/-- Vertical y-axis reflection `(-x, y)` packaged as an isometric `Similar`. -/
def yAxisMirror : Similar where
  c := 0
  k := 1
  a := -1
  b := 1
  pos := by norm_num
  ax := by norm_num
  byy := by norm_num

/-- Isometric similarity (`M.k = 1`) transfers `Encloses`. -/
theorem encloses_of_isometry {M : Similar} (hk : M.k = 1) {A B : Set P} {e : P} {m : ℝ}
    (hmap : ∀ x ∈ A, M.f x ∈ B) (h : Encloses A e m) :
    Encloses B (M.f e) m := by
  intro n hn
  let n' : P := flip M.a M.b n
  have hn' : 0 < ‖n'‖ := by rwa [flip_norm M.ax M.byy]
  obtain ⟨z, hz, r, dr, hlt⟩ := h n' hn'
  refine ⟨M.f z, hmap z hz, r, ?_, ?_⟩
  · rw [M.scale, hk, one_mul]; exact dr
  · have hsub : M.f z - M.f e = flip M.a M.b (z - e) := by
      apply PiLp.ext; intro i; fin_cases i <;> simp [Similar.f, flip, hk] <;> ring
    rw [hsub, flip_inner]
    simpa [n', flip_norm M.ax M.byy] using hlt

/-- Isometric similarity (`M.k = 1`) transfers `Pocket` (e.g. right arm → left arm via `yAxisMirror`). -/
theorem pocket_of_isometry {M : Similar} (hk : M.k = 1)
    {A B : Set P} {F G : P → P → Prop} {LA LB : ℕ → Set P} {e : P} {m k : ℝ} {i : ℕ}
    (hmap : ∀ x ∈ A, M.f x ∈ B)
    (hpre : ∀ j, ∀ y ∈ LB j, ∃ x ∈ LA j, M.f x = y)
    (htag : ∀ x y, F x y → G (M.f x) (M.f y))
    (hp : Pocket A F LA e m k i) :
    Pocket B G LB (M.f e) m k i := by
  intro p' hp' q' hq' hlo hhi hqhi
  obtain ⟨p, hpL, rfl⟩ := hpre i p' hp'
  obtain ⟨q, hqL, rfl⟩ := hpre (i + 2) q' hq'
  rw [M.scale, hk, one_mul] at hlo hhi hqhi
  rcases hp p hpL q hqL hlo hhi hqhi with hfour | ht
  · exact .inl (M.copy_four hmap hfour)
  · exact .inr (htag p q ht)

/-- Transferring all 5 conjuncts of `LocalWalls` across an isometric symmetry `M` (e.g. `yAxisMirror`). -/
theorem localWalls_of_isometry {M : Similar} (hk : M.k = 1)
    {K BR BL : Set P} {TR TL : ℕ → Mesh} {hR hL : P → ℝ} {e : P} {m k : ℝ}
    (WR : Window K BR e m k TR hR) (WL : Window K BL (M.f e) m k TL hL)
    (hfront : ∀ x ∈ WR.frontSet, M.f x ∈ WL.frontSet)
    (hbody : ∀ x ∈ WR.bodySet, M.f x ∈ WL.bodySet)
    (hpre : ∀ j, ∀ y ∈ WL.level j, ∃ x ∈ WR.level j, M.f x = y)
    (htag : ∀ x y, WR.tag x y → WL.tag (M.f x) (M.f y))
    (wallsR : WR.LocalWalls) :
    WL.LocalWalls := by
  rcases wallsR with ⟨hup, he0, he1, hp0, hp1⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i p' hp'
    obtain ⟨p, hp, rfl⟩ := hpre (i + 2) p' hp'
    rw [M.scale, hk, one_mul]
    exact hup i p hp
  · exact encloses_of_isometry hk hfront he0
  · exact encloses_of_isometry hk hbody he1
  · exact pocket_of_isometry hk hfront hpre htag hp0
  · exact pocket_of_isometry hk hbody hpre htag hp1

/-! ## Section 3: Direct Kernel Proof of `Pocket 0` from 4 Pool Witnesses -/

/-- Rational coordinate box of half-width `0.0001 * m` around `e + m • (x, y)`. -/
def BoxAt (D : Set P) (e : P) (m x y : ℝ) : Prop :=
  ∃ z ∈ D, |(z - e) 0 - x * m| ≤ 0.0001 * m ∧ |(z - e) 1 - y * m| ≤ 0.0001 * m

/-- Rational coordinate box for a site lying strictly on circle `C(O, r * m)`. -/
def CircleBoxAt (D : Set P) (e : P) (m : ℝ) (O : P) (r x y : ℝ) : Prop :=
  ∃ z ∈ D, dist z O = r * m ∧ |(z - e) 0 - x * m| ≤ 0.0001 * m ∧ |(z - e) 1 - y * m| ≤ 0.0001 * m

/-- Minimal 4-witness certificate in `D` (`P1`, `A90` on circle `a2`, plus `D12`, `D15`)
together with the rational enclosure of the switch circle `a2` (`O2`, `r2`). -/
structure PocketCert (D : Set P) (e : P) (m : ℝ) (O2 : P) (r2 : ℝ) : Prop where
  o2x : |(O2 - e) 0 - (-0.9990) * m| ≤ 0.0001 * m
  o2y : |(O2 - e) 1 - (-0.3899) * m| ≤ 0.0001 * m
  r2b : |r2 - 1.0699| ≤ 0.0001
  wP1 : CircleBoxAt D e m O2 r2 (-0.0258) 0.0545
  wA90 : CircleBoxAt D e m O2 r2 0.0420 (-0.1428)
  wD12 : BoxAt D e m 0.0593 0.0621
  wD15 : BoxAt D e m 0.1856 0.0855

/-- Scale-invariant linear cones covering all 14 components of `Level 0 ∩ B(E, 8.02 * m)`. -/
def ConeSW (e p : P) : Prop :=
  (p - e) 1 < 0 ∧ 0.55 * (p - e) 1 ≤ (p - e) 0 ∧ (p - e) 0 ≤ -0.165 * (p - e) 1

def ConeSE (e p : P) : Prop :=
  (p - e) 1 < 0 ∧ -0.35 * (p - e) 1 ≤ (p - e) 0 ∧ (p - e) 0 ≤ -2.5 * (p - e) 1

def ConeNE (e p : P) : Prop :=
  0 < (p - e) 1 ∧ 0.10 * (p - e) 1 ≤ (p - e) 0 ∧ (p - e) 0 ≤ 0.50 * (p - e) 1

def InThreeSectors (e p : P) : Prop :=
  ConeSW e p ∨ ConeSE e p ∨ ConeNE e p

/-- Helper: Cauchy-Schwarz bound on `|vx * qy - vy * qx|` for `‖q‖ < 0.0171`. -/
private lemma abs_det_le_norm (vx vy qx qy rB : ℝ)
    (hq : qx ^ 2 + qy ^ 2 ≤ 0.0171 ^ 2) (hv : vx ^ 2 + vy ^ 2 ≤ rB ^ 2) (hrB : 0 ≤ rB) :
    |vx * qy - vy * qx| ≤ 0.0171 * rB := by
  have h1 : (vx * qy - vy * qx) ^ 2 ≤ (vx ^ 2 + vy ^ 2) * (qx ^ 2 + qy ^ 2) := by
    nlinarith only [sq_nonneg (vx * qx + vy * qy)]
  have h2 : (vx ^ 2 + vy ^ 2) * (qx ^ 2 + qy ^ 2) ≤ (0.0171 * rB) ^ 2 := by
    have : (0.0171 * rB) ^ 2 = rB ^ 2 * 0.0171 ^ 2 := by ring
    rw [this]
    exact mul_le_mul hv hq (by positivity) (by positivity)
  have h3 : (vx * qy - vy * qx) ^ 2 ≤ (0.0171 * rB) ^ 2 := h1.trans h2
  rw [abs_le]
  constructor <;> nlinarith only [h3, hrB]

/-- Helper: `dist p q ≥ 0.4329` when `0.45 ≤ ‖p‖` and `‖q‖ < 0.0171`. -/
private lemma norm_sub_ge_pocket {p q : P} (hp : 0.45 ≤ ‖p‖) (hq : ‖q‖ < 0.0171) :
    0.4329 ≤ ‖p - q‖ := by
  have htri : ‖p‖ ≤ ‖p - q‖ + ‖q‖ := by
    simpa [sub_add_cancel] using norm_add_le (p - q) q
  linarith

/-- Helper: linear half-space cut implied by `r2 ≤ dist q O2` for `‖q‖ < 0.0171`. -/
private lemma q_halfspace_of_outside_a2 {O2 q : P} {r2 : ℝ}
    (ho2x : |O2 0 - (-0.9990)| ≤ 0.0001) (ho2y : |O2 1 - (-0.3899)| ≤ 0.0001)
    (hr2 : |r2 - 1.0699| ≤ 0.0001)
    (hqsq : q 0 ^ 2 + q 1 ^ 2 ≤ 0.0171 ^ 2)
    (hPq : r2 ≤ dist q O2) :
    -0.0062 ≤ 1.9980 * q 0 + 0.7798 * q 1 := by
  have hx := abs_le.mp ho2x
  have hy := abs_le.mp ho2y
  have hr := abs_le.mp hr2
  have hqx_lo : -0.0171 ≤ q 0 := by nlinarith only [hqsq, sq_nonneg (q 1)]
  have hqx_hi : q 0 ≤ 0.0171 := by nlinarith only [hqsq, sq_nonneg (q 1)]
  have hqy_lo : -0.0171 ≤ q 1 := by nlinarith only [hqsq, sq_nonneg (q 0)]
  have hqy_hi : q 1 ≤ 0.0171 := by nlinarith only [hqsq, sq_nonneg (q 0)]
  have hq_o2 : r2 ^ 2 ≤ (q 0 - O2 0) ^ 2 + (q 1 - O2 1) ^ 2 := by
    have h1 : r2 ^ 2 ≤ dist q O2 ^ 2 := by nlinarith only [hPq, hr.1, dist_nonneg (x := q) (y := O2)]
    rwa [dist_eq_norm, norm_sub_sq_eq] at h1
  have hr2sq : 1.0698 ^ 2 ≤ r2 ^ 2 := by nlinarith only [hr.1]
  have ho2xsq : O2 0 ^ 2 ≤ 0.9991 ^ 2 := by nlinarith only [hx.1, hx.2]
  have ho2ysq : O2 1 ^ 2 ≤ 0.3900 ^ 2 := by nlinarith only [hy.1, hy.2]
  have hq0o2 : -2 * q 0 * O2 0 ≤ 1.9980 * q 0 + 0.0002 * 0.0171 := by
    nlinarith only [hx.1, hx.2, hqx_lo, hqx_hi]
  have hq1o2 : -2 * q 1 * O2 1 ≤ 0.7798 * q 1 + 0.0002 * 0.0171 := by
    nlinarith only [hy.1, hy.2, hqy_lo, hqy_hi]
  have hexp : (q 0 - O2 0) ^ 2 + (q 1 - O2 1) ^ 2 =
      (q 0 ^ 2 + q 1 ^ 2) + (-2 * q 0 * O2 0) + (-2 * q 1 * O2 1) + O2 0 ^ 2 + O2 1 ^ 2 := by ring
  linarith

/-- Normalized Cone SW (`e = 0, m = 1`): discharged by `four_of_cuts_empty_circle` on `(A90, P1)`. -/
theorem four_coneSW_norm {D : Set P} {O2 p q : P} {r2 : ℝ}
    (cert : PocketCert D 0 1 O2 r2)
    (hsw : ConeSW 0 p) (hplo : 0.45 ≤ ‖p‖) (hqhi : ‖q‖ < 0.0171)
    (hPp : r2 ≤ dist p O2) (hPq : r2 ≤ dist q O2)
    (hstrict : r2 < dist p O2 ∨ r2 < dist q O2) :
    Four D q p := by
  obtain ⟨zP1, hP1D, hP1c, hP1x, hP1y⟩ := cert.wP1
  obtain ⟨zA, hAD, hAc, hAx, hAy⟩ := cert.wA90
  have ho2x : |O2 0 - (-0.9990)| ≤ 0.0001 := by simpa using cert.o2x
  have ho2y : |O2 1 - (-0.3899)| ≤ 0.0001 := by simpa using cert.o2y
  have hr2 := abs_le.mp cert.r2b
  have hP1xb := abs_le.mp (by simpa using hP1x)
  have hP1yb := abs_le.mp (by simpa using hP1y)
  have hAxb := abs_le.mp (by simpa using hAx)
  have hAyb := abs_le.mp (by simpa using hAy)
  have hpy : p 1 < 0 := by simpa using hsw.1
  have hpx1 : 0.55 * p 1 ≤ p 0 := by simpa using hsw.2.1
  have hpx2 : p 0 ≤ -0.165 * p 1 := by simpa using hsw.2.2
  have hqsq : q 0 ^ 2 + q 1 ^ 2 ≤ 0.0171 ^ 2 := by
    have h1 : ‖q‖ ^ 2 ≤ 0.0171 ^ 2 := by nlinarith only [hqhi, norm_nonneg q]
    rwa [norm_sq_eq] at h1
  have hqx_abs : |q 0| ≤ 0.0171 := by
    rw [abs_le]; constructor <;> nlinarith only [hqsq, sq_nonneg (q 1)]
  have hqy_abs : |q 1| ≤ 0.0171 := by
    rw [abs_le]; constructor <;> nlinarith only [hqsq, sq_nonneg (q 0)]
  have hqx := abs_le.mp hqx_abs
  have hqy := abs_le.mp hqy_abs
  have hq_half : -0.0062 ≤ 1.9980 * q 0 + 0.7798 * q 1 :=
    q_halfspace_of_outside_a2 ho2x ho2y cert.r2b hqsq hPq
  have hpy_neg : p 1 ≤ -0.39 := by
    have hpsq : 0.45 ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 := by
      have h1 : 0.45 ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith only [hplo, norm_nonneg p]
      rwa [norm_sq_eq] at h1
    have hpx_sq : p 0 ^ 2 ≤ (0.55 * p 1) ^ 2 := by nlinarith only [hpy, hpx1, hpx2]
    nlinarith only [hpsq, hpx_sq, hpy]
  -- 1. 0 < turn q p zA
  have hta : 0 < turn q p zA := by
    have hsplit : turn q p zA =
        (p 0 * zA 1 - p 1 * zA 0) + (q 0 * (p 1 - zA 1) - q 1 * (p 0 - zA 0)) := by
      simp only [turn]; ring
    rw [hsplit]
    rcases le_total (p 0) 0 with hpx_neg | hpx_pos
    · have hsq1 : (-(p 0 - zA 0)) ^ 2 ≤ (0.55 * (-p 1) + 0.0421) ^ 2 := by
        nlinarith only [hpx1, hpx_neg, hAxb.1, hAxb.2, hpy_neg]
      have hsq2 : (-(p 1 - zA 1)) ^ 2 ≤ (-p 1 - 0.1427) ^ 2 := by
        nlinarith only [hAyb.1, hAyb.2, hpy_neg]
      have hv : (-(p 0 - zA 0)) ^ 2 + (-(p 1 - zA 1)) ^ 2 ≤ (1.16 * (-p 1)) ^ 2 := by
        nlinarith only [hsq1, hsq2, hpy_neg]
      have hdet := abs_det_le_norm (-(p 0 - zA 0)) (-(p 1 - zA 1)) (q 0) (q 1) (1.16 * (-p 1))
        hqsq hv (by linarith)
      have hdet_eq : -(p 0 - zA 0) * q 1 - -(p 1 - zA 1) * q 0 =
          q 0 * (p 1 - zA 1) - q 1 * (p 0 - zA 0) := by ring
      rw [hdet_eq] at hdet
      have hdet_lo := (abs_le.mp hdet).1
      have hm1 : 0 ≤ p 0 * zA 1 := by nlinarith only [hpx_neg, hAyb.2]
      have hm2 : 0.0419 * (-p 1) ≤ -p 1 * zA 0 := by nlinarith only [hAxb.1, hpy_neg]
      linarith
    · have hsq1 : (-(p 0 - zA 0)) ^ 2 ≤ (0.165 * (-p 1)) ^ 2 := by
        nlinarith only [hpx_pos, hpx2, hAxb.1, hAxb.2, hpy_neg]
      have hsq2 : (-(p 1 - zA 1)) ^ 2 ≤ (-p 1 - 0.1427) ^ 2 := by
        nlinarith only [hAyb.1, hAyb.2, hpy_neg]
      have hv : (-(p 0 - zA 0)) ^ 2 + (-(p 1 - zA 1)) ^ 2 ≤ (1.02 * (-p 1)) ^ 2 := by
        nlinarith only [hsq1, hsq2, hpy_neg]
      have hdet := abs_det_le_norm (-(p 0 - zA 0)) (-(p 1 - zA 1)) (q 0) (q 1) (1.02 * (-p 1))
        hqsq hv (by linarith only [hpy_neg])
      have hdet_eq : -(p 0 - zA 0) * q 1 - -(p 1 - zA 1) * q 0 =
          q 0 * (p 1 - zA 1) - q 1 * (p 0 - zA 0) := by ring
      rw [hdet_eq] at hdet
      have hdet_lo := (abs_le.mp hdet).1
      have hm1 : (-0.165 * p 1) * (-0.1429) ≤ p 0 * zA 1 := by
        nlinarith only [hpx_pos, hpx2, hAyb.1, hAyb.2]
      have hm2 : 0.0419 * (-p 1) ≤ -p 1 * zA 0 := by nlinarith only [hAxb.1, hpy_neg]
      linarith only [hdet_lo, hm1, hm2, hpy_neg]
  -- 2. turn q p zP1 < 0
  have htb : turn q p zP1 < 0 := by
    have hsplit : turn q p zP1 =
        (p 0 * zP1 1 - p 1 * zP1 0) + (q 0 * (p 1 - zP1 1) - q 1 * (p 0 - zP1 0)) := by
      simp only [turn]; ring
    rw [hsplit]
    have hq0_lo : -0.00311 - 0.3903 * q 1 ≤ q 0 := by linarith
    have hpy_p1 : p 1 - zP1 1 < 0 := by linarith [hP1yb.1]
    have hstep : q 0 * (p 1 - zP1 1) ≤ (-0.00311 - 0.3903 * q 1) * (p 1 - zP1 1) := by
      nlinarith only [hq0_lo, hpy_p1]
    have hrew : (-0.00311 - 0.3903 * q 1) * (p 1 - zP1 1) - q 1 * (p 0 - zP1 0) =
        0.00311 * (zP1 1 - p 1) + q 1 * (0.3903 * (zP1 1 - p 1) - (p 0 - zP1 0)) := by ring
    rcases le_total (p 0) 0 with hpx_neg | hpx_pos
    · have hcq : |0.3903 * (zP1 1 - p 1) - (p 0 - zP1 0)| ≤ 0.941 * (-p 1) := by
        rw [abs_le]; constructor <;> linarith [hpx1, hpx_neg, hP1xb.1, hP1xb.2, hP1yb.1, hP1yb.2, hpy_neg]
      have hq1t : q 1 * (0.3903 * (zP1 1 - p 1) - (p 0 - zP1 0)) ≤ 0.0171 * (0.941 * (-p 1)) := by
        have h1 : |q 1 * (0.3903 * (zP1 1 - p 1) - (p 0 - zP1 0))| ≤ 0.0171 * (0.941 * (-p 1)) := by
          rw [abs_mul]; exact mul_le_mul hqy_abs hcq (abs_nonneg _) (by norm_num)
        exact (abs_le.mp h1).2
      have hm1 : p 0 * zP1 1 ≤ 0 := by nlinarith only [hpx_neg, hP1yb.1]
      have hm2 : -p 1 * zP1 0 ≤ -0.0257 * (-p 1) := by nlinarith only [hP1xb.2, hpy_neg]
      linarith [hP1yb.2]
    · have hcq : |0.3903 * (zP1 1 - p 1) - (p 0 - zP1 0)| ≤ 0.391 * (-p 1) := by
        rw [abs_le]; constructor <;> linarith [hpx_pos, hpx2, hP1xb.1, hP1xb.2, hP1yb.1, hP1yb.2, hpy_neg]
      have hq1t : q 1 * (0.3903 * (zP1 1 - p 1) - (p 0 - zP1 0)) ≤ 0.0171 * (0.391 * (-p 1)) := by
        have h1 : |q 1 * (0.3903 * (zP1 1 - p 1) - (p 0 - zP1 0))| ≤ 0.0171 * (0.391 * (-p 1)) := by
          rw [abs_mul]; exact mul_le_mul hqy_abs hcq (abs_nonneg _) (by norm_num)
        exact (abs_le.mp h1).2
      have hm1 : p 0 * zP1 1 ≤ (-0.165 * p 1) * 0.0546 := by
        nlinarith only [hpx_pos, hpx2, hP1yb.1, hP1yb.2]
      have hm2 : -p 1 * zP1 0 ≤ -0.0257 * (-p 1) := by nlinarith only [hP1xb.2, hpy_neg]
      linarith [hP1yb.2]
  -- 3. turn zA zP1 q < 0 (using hq_half)
  have hq_cut : turn zA zP1 q < 0 := by
    have hsplit : turn zA zP1 q =
        (zA 0 * zP1 1 - zA 1 * zP1 0) + (zP1 0 - zA 0) * q 1 - (zP1 1 - zA 1) * q 0 := by
      simp only [turn]; ring
    rw [hsplit]
    have ht0 : zA 0 * zP1 1 - zA 1 * zP1 0 ≤ -0.00133 := by
      have h1 : zA 0 * zP1 1 ≤ 0.0421 * 0.0546 := by nlinarith only [hAxb.1, hAxb.2, hP1yb.1, hP1yb.2]
      have h2 : -0.1427 * (-0.0257) ≤ zA 1 * zP1 0 := by nlinarith only [hAyb.1, hAyb.2, hP1xb.1, hP1xb.2]
      linarith
    have hq0t : -(zP1 1 - zA 1) * q 0 ≤ -0.1973 * q 0 + 0.0002 * 0.0171 := by
      nlinarith only [hP1yb.1, hP1yb.2, hAyb.1, hAyb.2, hqx.1, hqx.2]
    have hq1t : (zP1 0 - zA 0) * q 1 ≤ -0.0678 * q 1 + 0.0002 * 0.0171 := by
      nlinarith only [hP1xb.1, hP1xb.2, hAxb.1, hAxb.2, hqy.1, hqy.2]
    linarith [hq_half, hqy.1, hqy.2]
  -- 4. cuts_of_cone_norm (R = 0.20 < 0.4329 <= ‖p - q‖)
  have hAzq : ‖zA - q‖ ≤ 0.20 := by
    have hsq : ‖zA - q‖ ^ 2 ≤ 0.20 ^ 2 := by
      rw [norm_sub_sq_eq]
      have h1 : (zA 0 - q 0) ^ 2 ≤ 0.060 ^ 2 := by nlinarith only [hAxb.1, hAxb.2, hqx.1, hqx.2]
      have h2 : (zA 1 - q 1) ^ 2 ≤ 0.161 ^ 2 := by nlinarith only [hAyb.1, hAyb.2, hqy.1, hqy.2]
      linarith
    nlinarith only [hsq, norm_nonneg (zA - q)]
  have hP1zq : ‖zP1 - q‖ ≤ 0.20 := by
    have hsq : ‖zP1 - q‖ ^ 2 ≤ 0.20 ^ 2 := by
      rw [norm_sub_sq_eq]
      have h1 : (zP1 0 - q 0) ^ 2 ≤ 0.044 ^ 2 := by nlinarith only [hP1xb.1, hP1xb.2, hqx.1, hqx.2]
      have h2 : (zP1 1 - q 1) ^ 2 ≤ 0.072 ^ 2 := by nlinarith only [hP1yb.1, hP1yb.2, hqy.1, hqy.2]
      linarith
    nlinarith only [hsq, norm_nonneg (zP1 - q)]
  have hpq_gt : 0.20 < ‖p - q‖ := lt_of_lt_of_le (by norm_num) (norm_sub_ge_pocket hplo hqhi)
  have hcut : Cuts q p zA zP1 := cuts_of_cone_norm hta htb hq_cut (by norm_num) hAzq hP1zq hpq_gt
  -- 5. four_of_cuts_empty_circle
  have hPa : ‖zA - O2‖ ^ 2 ≤ r2 ^ 2 := by rw [← dist_eq_norm, hAc, mul_one]
  have hPb : ‖zP1 - O2‖ ^ 2 ≤ r2 ^ 2 := by rw [← dist_eq_norm, hP1c, mul_one]
  have hPp2 : r2 ^ 2 ≤ ‖p - O2‖ ^ 2 := by
    rw [← dist_eq_norm]; nlinarith only [hPp, hr2.1, dist_nonneg (x := p) (y := O2)]
  have hPq2 : r2 ^ 2 ≤ ‖q - O2‖ ^ 2 := by
    rw [← dist_eq_norm]; nlinarith only [hPq, hr2.1, dist_nonneg (x := q) (y := O2)]
  have hst2 : r2 ^ 2 < ‖p - O2‖ ^ 2 ∨ r2 ^ 2 < ‖q - O2‖ ^ 2 := by
    rcases hstrict with hp | hq
    · left; rw [← dist_eq_norm]; nlinarith only [hp, hr2.1, dist_nonneg (x := p) (y := O2)]
    · right; rw [← dist_eq_norm]; nlinarith only [hq, hr2.1, dist_nonneg (x := q) (y := O2)]
  exact four_of_cuts_empty_circle hAD hP1D hcut hPa hPb hPp2 hPq2 hst2

/-- Normalized Cone SE (`e = 0, m = 1`): discharged by `four_of_circumdiameter` on `(D15, A90)`. -/
theorem four_coneSE_norm {D : Set P} {O2 p q : P} {r2 : ℝ}
    (cert : PocketCert D 0 1 O2 r2)
    (hse : ConeSE 0 p) (hplo : 0.45 ≤ ‖p‖) (hqhi : ‖q‖ < 0.0171)
    (hPq : r2 ≤ dist q O2) :
    Four D q p := by
  obtain ⟨zD15, hD15D, hD15x, hD15y⟩ := cert.wD15
  obtain ⟨zA, hAD, _, hAx, hAy⟩ := cert.wA90
  have ho2x : |O2 0 - (-0.9990)| ≤ 0.0001 := by simpa using cert.o2x
  have ho2y : |O2 1 - (-0.3899)| ≤ 0.0001 := by simpa using cert.o2y
  have hD15xb := abs_le.mp (by simpa using hD15x)
  have hD15yb := abs_le.mp (by simpa using hD15y)
  have hAxb := abs_le.mp (by simpa using hAx)
  have hAyb := abs_le.mp (by simpa using hAy)
  have hpy : p 1 < 0 := by simpa using hse.1
  have hpx1 : -0.35 * p 1 ≤ p 0 := by simpa using hse.2.1
  have hpx2 : p 0 ≤ -2.5 * p 1 := by simpa using hse.2.2
  have hqsq : q 0 ^ 2 + q 1 ^ 2 ≤ 0.0171 ^ 2 := by
    have h1 : ‖q‖ ^ 2 ≤ 0.0171 ^ 2 := by nlinarith only [hqhi, norm_nonneg q]
    rwa [norm_sq_eq] at h1
  have hqx_abs : |q 0| ≤ 0.0171 := by
    rw [abs_le]; constructor <;> nlinarith only [hqsq, sq_nonneg (q 1)]
  have hqy_abs : |q 1| ≤ 0.0171 := by
    rw [abs_le]; constructor <;> nlinarith only [hqsq, sq_nonneg (q 0)]
  have hqx := abs_le.mp hqx_abs
  have hqy := abs_le.mp hqy_abs
  have hq_half : -0.0062 ≤ 1.9980 * q 0 + 0.7798 * q 1 :=
    q_halfspace_of_outside_a2 ho2x ho2y cert.r2b hqsq hPq
  have hpsq : 0.45 ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 := by
    have h1 : 0.45 ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith only [hplo, norm_nonneg p]
    rwa [norm_sq_eq] at h1
  have hpy_neg : p 1 ≤ -0.165 := by
    have hpx_sq : p 0 ^ 2 ≤ (2.5 * p 1) ^ 2 := by nlinarith only [hpy, hpx1, hpx2]
    nlinarith only [hpsq, hpx_sq, hpy]
  -- 1. 0 < turn q p zD15
  have hta : 0 < turn q p zD15 := by
    have hsplit : turn q p zD15 =
        (p 0 * zD15 1 - p 1 * zD15 0) + (q 0 * (p 1 - zD15 1) - q 1 * (p 0 - zD15 0)) := by
      simp only [turn]; ring
    rw [hsplit]
    have hm1 : (-0.35 * p 1) * 0.0854 ≤ p 0 * zD15 1 := by
      nlinarith only [hpx1, hpy, hD15yb.1]
    have hm2 : 0.1855 * (-p 1) ≤ -p 1 * zD15 0 := by nlinarith only [hD15xb.1, hpy]
    have he1 : -0.0171 * (-p 1 + 0.0856) ≤ q 0 * (p 1 - zD15 1) := by
      have h1 : p 1 - zD15 1 ≤ 0 := by linarith [hD15yb.1]
      have h2 : -(-p 1 + 0.0856) ≤ p 1 - zD15 1 := by linarith [hD15yb.2]
      nlinarith only [hqx.1, hqx.2, h1, h2]
    have he2 : -0.0171 * (2.5 * (-p 1) + 0.1857) ≤ -q 1 * (p 0 - zD15 0) := by
      have h1 : |p 0 - zD15 0| ≤ 2.5 * (-p 1) + 0.1857 := by
        rw [abs_le]; constructor <;> linarith [hpx1, hpx2, hD15xb.1, hD15xb.2, hpy]
      have h2 : |q 1 * (p 0 - zD15 0)| ≤ 0.0171 * (2.5 * (-p 1) + 0.1857) := by
        rw [abs_mul]; exact mul_le_mul hqy_abs h1 (abs_nonneg _) (by norm_num)
      linarith [(abs_le.mp h2).2]
    linarith
  -- 2. turn q p zA < 0
  have htb : turn q p zA < 0 := by
    have hsplit : turn q p zA =
        (p 0 * zA 1 - p 1 * zA 0) + (q 0 * (p 1 - zA 1) - q 1 * (p 0 - zA 0)) := by
      simp only [turn]; ring
    rw [hsplit]
    rcases le_total (p 0) (-0.8 * p 1) with hmid | hfar
    · have hpx_sq : p 0 ^ 2 ≤ (0.8 * p 1) ^ 2 := by nlinarith only [hpy, hpx1, hmid]
      have hpy_low : p 1 ≤ -0.35 := by nlinarith only [hpsq, hpx_sq, hpy]
      have hq0_lo : -0.00311 - 0.3903 * q 1 ≤ q 0 := by linarith
      have hpy_a : p 1 - zA 1 < 0 := by linarith [hAyb.1]
      have hstep : q 0 * (p 1 - zA 1) ≤ (-0.00311 - 0.3903 * q 1) * (p 1 - zA 1) := by
        nlinarith only [hq0_lo, hpy_a]
      have hrew : (-0.00311 - 0.3903 * q 1) * (p 1 - zA 1) - q 1 * (p 0 - zA 0) =
          0.00311 * (zA 1 - p 1) + q 1 * (0.3903 * (zA 1 - p 1) - (p 0 - zA 0)) := by ring
      rcases le_total (p 0) (-0.45 * p 1) with hnear | hmed
      · have hcq : |0.3903 * (zA 1 - p 1) - (p 0 - zA 0)| ≤ 0.065 * (-p 1) + 0.015 := by
          rw [abs_le]; constructor <;> linarith [hpx1, hnear, hAxb.1, hAxb.2, hAyb.1, hAyb.2, hpy_low]
        have hq1t : q 1 * (0.3903 * (zA 1 - p 1) - (p 0 - zA 0)) ≤
            0.0171 * (0.065 * (-p 1) + 0.015) := by
          have h1 : |q 1 * (0.3903 * (zA 1 - p 1) - (p 0 - zA 0))| ≤
              0.0171 * (0.065 * (-p 1) + 0.015) := by
            rw [abs_mul]; exact mul_le_mul hqy_abs hcq (abs_nonneg _) (by norm_num)
          exact (abs_le.mp h1).2
        have hm1 : p 0 * zA 1 ≤ (-0.35 * p 1) * (-0.1427) := by
          nlinarith only [hpx1, hpy_low, hAyb.2]
        have hm2 : -p 1 * zA 0 ≤ 0.0421 * (-p 1) := by nlinarith only [hAxb.2, hpy_low]
        linarith only [hstep, hrew, hq1t, hm1, hm2, hAyb.2, hpy_low]
      · have hcq : |0.3903 * (zA 1 - p 1) - (p 0 - zA 0)| ≤ 0.42 * (-p 1) + 0.015 := by
          rw [abs_le]; constructor <;> linarith only [hmed, hmid, hAxb.1, hAxb.2, hAyb.1, hAyb.2, hpy_low]
        have hq1t : q 1 * (0.3903 * (zA 1 - p 1) - (p 0 - zA 0)) ≤
            0.0171 * (0.42 * (-p 1) + 0.015) := by
          have h1 : |q 1 * (0.3903 * (zA 1 - p 1) - (p 0 - zA 0))| ≤
              0.0171 * (0.42 * (-p 1) + 0.015) := by
            rw [abs_mul]; exact mul_le_mul hqy_abs hcq (abs_nonneg _) (by norm_num)
          exact (abs_le.mp h1).2
        have hm1 : p 0 * zA 1 ≤ (-0.45 * p 1) * (-0.1427) := by
          nlinarith only [hmed, hpy_low, hAyb.2]
        have hm2 : -p 1 * zA 0 ≤ 0.0421 * (-p 1) := by nlinarith only [hAxb.2, hpy_low]
        linarith only [hstep, hrew, hq1t, hm1, hm2, hAyb.2, hpy_low]
    · -- Far East: p 0 >= -0.8 * p 1
      have hm1 : p 0 * zA 1 ≤ (-0.8 * p 1) * (-0.1427) := by nlinarith only [hfar, hpy, hAyb.2]
      have hm2 : -p 1 * zA 0 ≤ 0.0421 * (-p 1) := by nlinarith only [hAxb.2, hpy]
      have he1 : q 0 * (p 1 - zA 1) ≤ 0.0171 * (-p 1) := by
        have h1 : |p 1 - zA 1| ≤ -p 1 := by
          rw [abs_le]; constructor <;> linarith only [hAyb.1, hAyb.2, hpy_neg]
        have h2 : |q 0 * (p 1 - zA 1)| ≤ 0.0171 * (-p 1) := by
          rw [abs_mul]; exact mul_le_mul hqx_abs h1 (abs_nonneg _) (by norm_num)
        exact (abs_le.mp h2).2
      have he2 : -q 1 * (p 0 - zA 0) ≤ 0.0171 * (2.5 * (-p 1)) := by
        have h1 : |p 0 - zA 0| ≤ 2.5 * (-p 1) := by
          rw [abs_le]; constructor <;> linarith only [hfar, hpx2, hAxb.1, hAxb.2, hpy_neg]
        have h2 : |q 1 * (p 0 - zA 0)| ≤ 0.0171 * (2.5 * (-p 1)) := by
          rw [abs_mul]; exact mul_le_mul hqy_abs h1 (abs_nonneg _) (by norm_num)
        linarith only [(abs_le.mp h2).1]
      linarith only [hm1, hm2, he1, he2, hpy_neg]
  -- 3. Circumdiameter bound for (zD15, zA): 2R_global <= 0.3907 < 0.4329 <= ‖p - q‖
  have hdab2 : ‖zD15 - zA‖ ^ 2 ≤ 0.270 ^ 2 := by
    rw [norm_sub_sq_eq]
    have h1 : (zD15 0 - zA 0) ^ 2 ≤ 0.1438 ^ 2 := by nlinarith only [hD15xb.1, hD15xb.2, hAxb.1, hAxb.2]
    have h2 : (zD15 1 - zA 1) ^ 2 ≤ 0.2285 ^ 2 := by nlinarith only [hD15yb.1, hD15yb.2, hAyb.1, hAyb.2]
    linarith only [h1, h2]
  have htab_hi : turn q zD15 zA ≤ -0.0252 := by
    have hv : (zA 0 - zD15 0) ^ 2 + (zA 1 - zD15 1) ^ 2 ≤ 0.270 ^ 2 := by
      rw [norm_sub_sq_eq] at hdab2
      linarith only [hdab2, show (zA 0 - zD15 0) ^ 2 + (zA 1 - zD15 1) ^ 2 =
        (zD15 0 - zA 0) ^ 2 + (zD15 1 - zA 1) ^ 2 by ring]
    have hdet := abs_det_le_norm (zA 0 - zD15 0) (zA 1 - zD15 1) (q 0) (q 1) 0.270 hqsq hv (by norm_num)
    have hhi := (abs_le.mp hdet).2
    have hsplit : turn q zD15 zA =
        (zD15 0 * zA 1 - zD15 1 * zA 0) + ((zA 0 - zD15 0) * q 1 - (zA 1 - zD15 1) * q 0) := by
      simp only [turn]; ring
    have hd1 : zD15 0 * zA 1 ≤ 0.1855 * (-0.1427) := by nlinarith only [hD15xb.1, hAyb.2]
    have hd2 : 0.0854 * 0.0419 ≤ zD15 1 * zA 0 := by nlinarith only [hD15yb.1, hAxb.1]
    linarith only [hsplit, hhi, hd1, hd2]
  have htab : turn q zD15 zA < 0 := by linarith only [htab_hi]
  have hda2 : ‖zD15 - q‖ ^ 2 ≤ 0.222 ^ 2 := by
    rw [norm_sub_sq_eq]
    have hz1 : zD15 0 ^ 2 ≤ 0.1857 ^ 2 := by nlinarith only [hD15xb.1, hD15xb.2]
    have hz2 : zD15 1 ^ 2 ≤ 0.0856 ^ 2 := by nlinarith only [hD15yb.1, hD15yb.2]
    have hcs := abs_det_le_norm (zD15 1) (-zD15 0) (q 0) (q 1) 0.205 hqsq
      (by linarith only [hz1, hz2, show (-zD15 0) ^ 2 = zD15 0 ^ 2 by ring]) (by norm_num)
    have heq : zD15 1 * q 1 - -zD15 0 * q 0 = zD15 0 * q 0 + zD15 1 * q 1 := by ring
    rw [heq] at hcs
    have hlo := (abs_le.mp hcs).1
    linarith only [hz1, hz2, hqsq, hlo, show (zD15 0 - q 0) ^ 2 + (zD15 1 - q 1) ^ 2 =
      zD15 0 ^ 2 + zD15 1 ^ 2 + (q 0 ^ 2 + q 1 ^ 2) - 2 * (zD15 0 * q 0 + zD15 1 * q 1) by ring]
  have hdb2 : ‖zA - q‖ ^ 2 ≤ 0.167 ^ 2 := by
    rw [norm_sub_sq_eq]
    have hz1 : zA 0 ^ 2 ≤ 0.0421 ^ 2 := by nlinarith only [hAxb.1, hAxb.2]
    have hz2 : zA 1 ^ 2 ≤ 0.1429 ^ 2 := by nlinarith only [hAyb.1, hAyb.2]
    have hcs := abs_det_le_norm (zA 1) (-zA 0) (q 0) (q 1) 0.150 hqsq
      (by linarith only [hz1, hz2, show (-zA 0) ^ 2 = zA 0 ^ 2 by ring]) (by norm_num)
    have heq : zA 1 * q 1 - -zA 0 * q 0 = zA 0 * q 0 + zA 1 * q 1 := by ring
    rw [heq] at hcs
    have hlo := (abs_le.mp hcs).1
    linarith only [hz1, hz2, hqsq, hlo, show (zA 0 - q 0) ^ 2 + (zA 1 - q 1) ^ 2 =
      zA 0 ^ 2 + zA 1 ^ 2 + (q 0 ^ 2 + q 1 ^ 2) - 2 * (zA 0 * q 0 + zA 1 * q 1) by ring]
  have hpq2 : 0.4329 ^ 2 ≤ ‖p - q‖ ^ 2 := by
    have h := norm_sub_ge_pocket hplo hqhi
    nlinarith only [h]
  have hrad : ‖zD15 - q‖ ^ 2 * ‖zA - q‖ ^ 2 * ‖zD15 - zA‖ ^ 2 <
      (turn q zD15 zA) ^ 2 * ‖p - q‖ ^ 2 := by
    have h1 : ‖zD15 - q‖ ^ 2 * ‖zA - q‖ ^ 2 ≤ 0.222 ^ 2 * 0.167 ^ 2 :=
      mul_le_mul hda2 hdb2 (sq_nonneg _) (by positivity)
    have h2 : ‖zD15 - q‖ ^ 2 * ‖zA - q‖ ^ 2 * ‖zD15 - zA‖ ^ 2 ≤
        0.222 ^ 2 * 0.167 ^ 2 * 0.270 ^ 2 :=
      mul_le_mul h1 hdab2 (sq_nonneg _) (by positivity)
    have h3 : 0.0252 ^ 2 ≤ (turn q zD15 zA) ^ 2 := by nlinarith only [htab_hi]
    have h4 : 0.0252 ^ 2 * 0.4329 ^ 2 ≤ (turn q zD15 zA) ^ 2 * ‖p - q‖ ^ 2 :=
      mul_le_mul h3 hpq2 (by positivity) (sq_nonneg _)
    linarith only [h2, h4]
  exact four_of_circumdiameter hD15D hAD hta htb htab hrad

/-- Normalized Cone NE (`e = 0, m = 1`): discharged by `four_of_circumdiameter` on `(P1, D12)`. -/
theorem four_coneNE_norm {D : Set P} {O2 p q : P} {r2 : ℝ}
    (cert : PocketCert D 0 1 O2 r2)
    (hne : ConeNE 0 p) (hplo : 0.45 ≤ ‖p‖) (hqhi : ‖q‖ < 0.0171) :
    Four D q p := by
  obtain ⟨zP1, hP1D, _, hP1x, hP1y⟩ := cert.wP1
  obtain ⟨zD12, hD12D, hD12x, hD12y⟩ := cert.wD12
  have hP1xb := abs_le.mp (by simpa using hP1x)
  have hP1yb := abs_le.mp (by simpa using hP1y)
  have hD12xb := abs_le.mp (by simpa using hD12x)
  have hD12yb := abs_le.mp (by simpa using hD12y)
  have hpy : 0 < p 1 := by simpa using hne.1
  have hpx1 : 0.10 * p 1 ≤ p 0 := by simpa using hne.2.1
  have hpx2 : p 0 ≤ 0.50 * p 1 := by simpa using hne.2.2
  have hqsq : q 0 ^ 2 + q 1 ^ 2 ≤ 0.0171 ^ 2 := by
    have h1 : ‖q‖ ^ 2 ≤ 0.0171 ^ 2 := by nlinarith only [hqhi, norm_nonneg q]
    rwa [norm_sq_eq] at h1
  have hpy_pos : 0.40 ≤ p 1 := by
    have hpsq : 0.45 ^ 2 ≤ p 0 ^ 2 + p 1 ^ 2 := by
      have h1 : 0.45 ^ 2 ≤ ‖p‖ ^ 2 := by nlinarith only [hplo, norm_nonneg p]
      rwa [norm_sq_eq] at h1
    have hpx_sq : p 0 ^ 2 ≤ (0.50 * p 1) ^ 2 := by nlinarith only [hpy, hpx1, hpx2]
    nlinarith only [hpsq, hpx_sq, hpy]
  -- 1. 0 < turn q p zP1
  have hta : 0 < turn q p zP1 := by
    have hsplit : turn q p zP1 =
        (p 0 * zP1 1 - p 1 * zP1 0) + (q 0 * (p 1 - zP1 1) - q 1 * (p 0 - zP1 0)) := by
      simp only [turn]; ring
    rw [hsplit]
    have hsq1 : (-(p 0 - zP1 0)) ^ 2 ≤ (0.50 * p 1 + 0.0259) ^ 2 := by
      nlinarith only [hpx1, hpx2, hP1xb.1, hP1xb.2, hpy_pos]
    have hsq2 : (-(p 1 - zP1 1)) ^ 2 ≤ p 1 ^ 2 := by
      nlinarith only [hP1yb.1, hP1yb.2, hpy_pos]
    have hv : (-(p 0 - zP1 0)) ^ 2 + (-(p 1 - zP1 1)) ^ 2 ≤ (1.15 * p 1) ^ 2 := by
      nlinarith only [hsq1, hsq2, hpy_pos]
    have hdet := abs_det_le_norm (-(p 0 - zP1 0)) (-(p 1 - zP1 1)) (q 0) (q 1) (1.15 * p 1)
      hqsq hv (by linarith)
    have hdet_eq : -(p 0 - zP1 0) * q 1 - -(p 1 - zP1 1) * q 0 =
        q 0 * (p 1 - zP1 1) - q 1 * (p 0 - zP1 0) := by ring
    rw [hdet_eq] at hdet
    have hlo := (abs_le.mp hdet).1
    have hm1 : (0.10 * p 1) * 0.0544 ≤ p 0 * zP1 1 := by nlinarith only [hpx1, hpy, hP1yb.1]
    have hm2 : 0.0257 * p 1 ≤ -p 1 * zP1 0 := by nlinarith only [hP1xb.2, hpy]
    linarith only [hlo, hm1, hm2, hpy]
  -- 2. turn q p zD12 < 0
  have htb : turn q p zD12 < 0 := by
    have hsplit : turn q p zD12 =
        (p 0 * zD12 1 - p 1 * zD12 0) + (q 0 * (p 1 - zD12 1) - q 1 * (p 0 - zD12 0)) := by
      simp only [turn]; ring
    rw [hsplit]
    have hsq1 : (-(p 0 - zD12 0)) ^ 2 ≤ (0.50 * p 1) ^ 2 := by
      nlinarith only [hpx1, hpx2, hD12xb.1, hD12xb.2, hpy_pos]
    have hsq2 : (-(p 1 - zD12 1)) ^ 2 ≤ p 1 ^ 2 := by
      nlinarith only [hD12yb.1, hD12yb.2, hpy_pos]
    have hv : (-(p 0 - zD12 0)) ^ 2 + (-(p 1 - zD12 1)) ^ 2 ≤ (1.15 * p 1) ^ 2 := by
      nlinarith only [hsq1, hsq2, hpy_pos]
    have hdet := abs_det_le_norm (-(p 0 - zD12 0)) (-(p 1 - zD12 1)) (q 0) (q 1) (1.15 * p 1)
      hqsq hv (by linarith)
    have hdet_eq : -(p 0 - zD12 0) * q 1 - -(p 1 - zD12 1) * q 0 =
        q 0 * (p 1 - zD12 1) - q 1 * (p 0 - zD12 0) := by ring
    rw [hdet_eq] at hdet
    have hhi := (abs_le.mp hdet).2
    have hm1 : p 0 * zD12 1 ≤ (0.50 * p 1) * 0.0622 := by nlinarith only [hpx1, hpx2, hD12yb.1, hD12yb.2, hpy]
    have hm2 : -p 1 * zD12 0 ≤ -0.0592 * p 1 := by nlinarith only [hD12xb.1, hpy]
    linarith
  -- 3. Circumdiameter bound for (zP1, zD12): 2R_global <= 0.205 << 0.4329 <= ‖p - q‖
  have hdab2 : ‖zP1 - zD12‖ ^ 2 ≤ 0.086 ^ 2 := by
    rw [norm_sub_sq_eq]
    have h1 : (zP1 0 - zD12 0) ^ 2 ≤ 0.0853 ^ 2 := by nlinarith only [hP1xb.1, hP1xb.2, hD12xb.1, hD12xb.2]
    have h2 : (zP1 1 - zD12 1) ^ 2 ≤ 0.0078 ^ 2 := by nlinarith only [hP1yb.1, hP1yb.2, hD12yb.1, hD12yb.2]
    linarith
  have htab_hi : turn q zP1 zD12 ≤ -0.0033 := by
    have hv : (zD12 0 - zP1 0) ^ 2 + (zD12 1 - zP1 1) ^ 2 ≤ 0.086 ^ 2 := by
      rw [norm_sub_sq_eq] at hdab2; linarith [show (zD12 0 - zP1 0) ^ 2 + (zD12 1 - zP1 1) ^ 2 =
        (zP1 0 - zD12 0) ^ 2 + (zP1 1 - zD12 1) ^ 2 by ring]
    have hdet := abs_det_le_norm (zD12 0 - zP1 0) (zD12 1 - zP1 1) (q 0) (q 1) 0.086 hqsq hv (by norm_num)
    have hhi := (abs_le.mp hdet).2
    have hsplit : turn q zP1 zD12 =
        (zP1 0 * zD12 1 - zP1 1 * zD12 0) + ((zD12 0 - zP1 0) * q 1 - (zD12 1 - zP1 1) * q 0) := by
      simp only [turn]; ring
    have hd1 : zP1 0 * zD12 1 ≤ (-0.0257) * 0.0620 := by nlinarith only [hP1xb.2, hD12yb.1]
    have hd2 : 0.0544 * 0.0592 ≤ zP1 1 * zD12 0 := by nlinarith only [hP1yb.1, hD12xb.1]
    linarith
  have htab : turn q zP1 zD12 < 0 := by linarith
  have hda2 : ‖zP1 - q‖ ^ 2 ≤ 0.078 ^ 2 := by
    rw [norm_sub_sq_eq]
    have hz1 : zP1 0 ^ 2 ≤ 0.0259 ^ 2 := by nlinarith only [hP1xb.1, hP1xb.2]
    have hz2 : zP1 1 ^ 2 ≤ 0.0546 ^ 2 := by nlinarith only [hP1yb.1, hP1yb.2]
    have hcs := abs_det_le_norm (zP1 1) (-zP1 0) (q 0) (q 1) 0.061 hqsq (by linarith [show (-zP1 0) ^ 2 = zP1 0 ^ 2 by ring]) (by norm_num)
    have heq : zP1 1 * q 1 - -zP1 0 * q 0 = zP1 0 * q 0 + zP1 1 * q 1 := by ring
    rw [heq] at hcs
    have hlo := (abs_le.mp hcs).1
    linarith [show (zP1 0 - q 0) ^ 2 + (zP1 1 - q 1) ^ 2 =
      zP1 0 ^ 2 + zP1 1 ^ 2 + (q 0 ^ 2 + q 1 ^ 2) - 2 * (zP1 0 * q 0 + zP1 1 * q 1) by ring]
  have hdb2 : ‖zD12 - q‖ ^ 2 ≤ 0.104 ^ 2 := by
    rw [norm_sub_sq_eq]
    have hz1 : zD12 0 ^ 2 ≤ 0.0594 ^ 2 := by nlinarith only [hD12xb.1, hD12xb.2]
    have hz2 : zD12 1 ^ 2 ≤ 0.0622 ^ 2 := by nlinarith only [hD12yb.1, hD12yb.2]
    have hcs := abs_det_le_norm (zD12 1) (-zD12 0) (q 0) (q 1) 0.087 hqsq (by linarith [show (-zD12 0) ^ 2 = zD12 0 ^ 2 by ring]) (by norm_num)
    have heq : zD12 1 * q 1 - -zD12 0 * q 0 = zD12 0 * q 0 + zD12 1 * q 1 := by ring
    rw [heq] at hcs
    have hlo := (abs_le.mp hcs).1
    linarith [show (zD12 0 - q 0) ^ 2 + (zD12 1 - q 1) ^ 2 =
      zD12 0 ^ 2 + zD12 1 ^ 2 + (q 0 ^ 2 + q 1 ^ 2) - 2 * (zD12 0 * q 0 + zD12 1 * q 1) by ring]
  have hpq2 : 0.4329 ^ 2 ≤ ‖p - q‖ ^ 2 := by
    have h := norm_sub_ge_pocket hplo hqhi
    nlinarith only [h]
  have hrad : ‖zP1 - q‖ ^ 2 * ‖zD12 - q‖ ^ 2 * ‖zP1 - zD12‖ ^ 2 <
      (turn q zP1 zD12) ^ 2 * ‖p - q‖ ^ 2 := by
    have h1 : ‖zP1 - q‖ ^ 2 * ‖zD12 - q‖ ^ 2 ≤ 0.078 ^ 2 * 0.104 ^ 2 :=
      mul_le_mul hda2 hdb2 (sq_nonneg _) (by positivity)
    have h2 : ‖zP1 - q‖ ^ 2 * ‖zD12 - q‖ ^ 2 * ‖zP1 - zD12‖ ^ 2 ≤
        0.078 ^ 2 * 0.104 ^ 2 * 0.086 ^ 2 :=
      mul_le_mul h1 hdab2 (sq_nonneg _) (by positivity)
    have h3 : 0.0033 ^ 2 ≤ (turn q zP1 zD12) ^ 2 := by nlinarith only [htab_hi]
    have h4 : 0.0033 ^ 2 * 0.4329 ^ 2 ≤ (turn q zP1 zD12) ^ 2 * ‖p - q‖ ^ 2 :=
      mul_le_mul h3 hpq2 (by positivity) (sq_nonneg _)
    linarith
  exact four_of_circumdiameter hP1D hD12D hta htb htab hrad

/-- **Rescaling Theorem — Kernel Proof of `Pocket 0`**:
For ANY `(e, m)` with `0 < m`, `PocketCert D e m O2 r2` + 3-sector containment of `L 0 ∩ B(e, 8.02 m)`
+ empty switch circle `a2` (`r2 * m ≤ dist · O2`) + cocircular `tag` discharges `Pocket D tag L e m k 0`! -/
theorem pocket0_of_cert {D : Set P} {tag : P → P → Prop} {L : ℕ → Set P}
    {e O2 : P} {m k r2 : ℝ} (hm : 0 < m)
    (cert : PocketCert D e m O2 r2)
    (hsec : ∀ p ∈ L 0, 0.45 * m ≤ dist p e → dist p e < 8.02 * m → InThreeSectors e p)
    (hO2_L0 : ∀ p ∈ L 0, 0.45 * m ≤ dist p e → dist p e < 8.02 * m → r2 * m ≤ dist p O2)
    (hO2_L2 : ∀ q ∈ L 2, dist q e < 0.0171 * m → r2 * m ≤ dist q O2)
    (htag_eq : ∀ p ∈ L 0, ∀ q ∈ L 2, 0.45 * m ≤ dist p e → dist p e < 8.02 * m →
      dist q e < 0.0171 * m → dist p O2 = r2 * m → dist q O2 = r2 * m → tag p q) :
    Pocket D tag L e m k 0 := by
  intro p hp q hq hlo hhi hqhi
  simp only [pow_zero, mul_one] at hlo hhi hqhi
  have hp_o2 := hO2_L0 p hp hlo hhi
  have hq_o2 := hO2_L2 q hq hqhi
  by_cases hboth : dist p O2 = r2 * m ∧ dist q O2 = r2 * m
  · exact .inr (htag_eq p hp q hq hlo hhi hqhi hboth.1 hboth.2)
  left
  let Sm : Similar := { c := e, k := m, a := 1, b := 1, pos := hm, ax := by norm_num, byy := by norm_num }
  let D0 : Set P := {u | Sm.f u ∈ D}
  have hSm_eq : ∀ u : P, Sm.f u = e + m • u := by
    intro u
    have hf : flip 1 1 u = u := by apply PiLp.ext; intro i; fin_cases i <;> simp [flip]
    simp [Sm, Similar.f, hf]
  let pullPt : P → P := fun z => m⁻¹ • (z - e)
  have hSm_pull : ∀ z : P, Sm.f (pullPt z) = z := by
    intro z
    rw [hSm_eq]
    simp only [pullPt, smul_smul, mul_inv_cancel₀ hm.ne', one_smul, add_sub_cancel]
  have hdist_pull : ∀ z w : P, dist (pullPt z) (pullPt w) = dist z w / m := by
    intro z w
    have h1 : dist z w = m * dist (pullPt z) (pullPt w) := by
      calc dist z w = dist (Sm.f (pullPt z)) (Sm.f (pullPt w)) := by rw [hSm_pull, hSm_pull]
        _ = m * dist (pullPt z) (pullPt w) := Sm.scale _ _
    rw [h1, mul_div_cancel_left₀ _ hm.ne']
  have hnorm_pull : ∀ z : P, ‖pullPt z‖ = dist z e / m := by
    intro z
    have hp0 : pullPt e = 0 := by simp [pullPt]
    calc ‖pullPt z‖ = dist (pullPt z) 0 := (dist_zero_right _).symm
      _ = dist (pullPt z) (pullPt e) := by rw [hp0]
      _ = dist z e / m := hdist_pull z e
  have hcoord_pull : ∀ (z : P) (i : Fin 2), (pullPt z) i = (z - e) i / m := by
    intro z i
    simp [pullPt, div_eq_inv_mul]
  have pull_abs : ∀ {z : P} {i : Fin 2} {x : ℝ},
      |(z - e) i - x * m| ≤ 0.0001 * m → |(pullPt z - 0) i - x * 1| ≤ 0.0001 * 1 := by
    intro z i x h
    simp only [sub_zero, mul_one, hcoord_pull]
    have h1 : |m * ((z - e) i / m - x)| ≤ m * 0.0001 := by
      have heq : m * ((z - e) i / m - x) = (z - e) i - x * m := by field_simp [hm.ne']
      rw [heq]; linarith
    rw [abs_mul, abs_of_pos hm] at h1
    nlinarith only [hm, h1]
  have cert0 : PocketCert D0 0 1 (pullPt O2) r2 := by
    refine ⟨pull_abs cert.o2x, pull_abs cert.o2y, cert.r2b, ?_, ?_, ?_, ?_⟩
    · obtain ⟨z, hz, hc, hx, hy⟩ := cert.wP1
      refine ⟨pullPt z, ?_, ?_, pull_abs hx, pull_abs hy⟩
      · change Sm.f (pullPt z) ∈ D; rwa [hSm_pull]
      · rw [hdist_pull, hc, mul_div_cancel_right₀ _ hm.ne', mul_one]
    · obtain ⟨z, hz, hc, hx, hy⟩ := cert.wA90
      refine ⟨pullPt z, ?_, ?_, pull_abs hx, pull_abs hy⟩
      · change Sm.f (pullPt z) ∈ D; rwa [hSm_pull]
      · rw [hdist_pull, hc, mul_div_cancel_right₀ _ hm.ne', mul_one]
    · obtain ⟨z, hz, hx, hy⟩ := cert.wD12
      refine ⟨pullPt z, ?_, pull_abs hx, pull_abs hy⟩
      change Sm.f (pullPt z) ∈ D; rwa [hSm_pull]
    · obtain ⟨z, hz, hx, hy⟩ := cert.wD15
      refine ⟨pullPt z, ?_, pull_abs hx, pull_abs hy⟩
      change Sm.f (pullPt z) ∈ D; rwa [hSm_pull]
  have hp0_lo : 0.45 ≤ ‖pullPt p‖ := by
    rw [hnorm_pull, le_div_iff₀ hm]; exact hlo
  have hq0_hi : ‖pullPt q‖ < 0.0171 := by
    rw [hnorm_pull, div_lt_iff₀ hm]; exact hqhi
  have hPp0 : r2 ≤ dist (pullPt p) (pullPt O2) := by
    rw [hdist_pull, le_div_iff₀ hm]; exact hp_o2
  have hPq0 : r2 ≤ dist (pullPt q) (pullPt O2) := by
    rw [hdist_pull, le_div_iff₀ hm]; exact hq_o2
  have hfour0 : Four D0 (pullPt q) (pullPt p) := by
    rcases hsec p hp hlo hhi with hsw | hse | hne
    · have hsw0 : ConeSW 0 (pullPt p) := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [sub_zero, hcoord_pull] using div_neg_of_neg_of_pos hsw.1 hm
        · simpa [sub_zero, hcoord_pull, mul_div_assoc] using div_le_div_of_nonneg_right hsw.2.1 hm.le
        · simpa [sub_zero, hcoord_pull, mul_div_assoc, neg_div] using div_le_div_of_nonneg_right hsw.2.2 hm.le
      have hstrict0 : r2 < dist (pullPt p) (pullPt O2) ∨ r2 < dist (pullPt q) (pullPt O2) := by
        rcases lt_or_eq_of_le hp_o2 with hlt | heq
        · left; rw [hdist_pull, lt_div_iff₀ hm]; exact hlt
        · right
          have hne_q : dist q O2 ≠ r2 * m := fun hqe => hboth ⟨heq.symm, hqe⟩
          have hltq : r2 * m < dist q O2 := lt_of_le_of_ne hq_o2 hne_q.symm
          rw [hdist_pull, lt_div_iff₀ hm]; exact hltq
      exact four_coneSW_norm cert0 hsw0 hp0_lo hq0_hi hPp0 hPq0 hstrict0
    · have hse0 : ConeSE 0 (pullPt p) := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [sub_zero, hcoord_pull] using div_neg_of_neg_of_pos hse.1 hm
        · simpa [sub_zero, hcoord_pull, mul_div_assoc, neg_div] using div_le_div_of_nonneg_right hse.2.1 hm.le
        · simpa [sub_zero, hcoord_pull, mul_div_assoc, neg_div] using div_le_div_of_nonneg_right hse.2.2 hm.le
      exact four_coneSE_norm cert0 hse0 hp0_lo hq0_hi hPq0
    · have hne0 : ConeNE 0 (pullPt p) := by
        refine ⟨?_, ?_, ?_⟩
        · simpa [sub_zero, hcoord_pull] using div_pos hne.1 hm
        · simpa [sub_zero, hcoord_pull, mul_div_assoc] using div_le_div_of_nonneg_right hne.2.1 hm.le
        · simpa [sub_zero, hcoord_pull, mul_div_assoc] using div_le_div_of_nonneg_right hne.2.2 hm.le
      exact four_coneNE_norm cert0 hne0 hp0_lo hq0_hi
  have hpush := Sm.copy_four (A := D0) (B := D) (fun _ hz => hz) hfour0
  rwa [hSm_pull, hSm_pull] at hpush

/-- **Complete One-Shot Assembly for `W.LocalWalls` (`02` and `13`)**:
Combines `FourGuards`, `PocketCert`, `pocket_in_pool`, `InThreeSectors`, `EmptyCircleA2`,
and cocircular `tag` into `DT.Window.LocalWalls`. -/
theorem localWalls_of_cert
    {K B pool : Set P} {T : ℕ → Mesh} {h : P → ℝ} {e O2 : P} {m r2 : ℝ} {g : Similar}
    (t : Tail K e m g.k) (rep : Repeat B pool e m g)
    (inc : pool ⊆ K) (copies : ∀ x ∈ pool, g.f x ∈ pool)
    (labels : ∀ x ∈ pool, ∀ y ∈ pool, |h (g.f y) - h (g.f x)| = g.k * |h y - h x|)
    (F : P → P → Prop) (keep : ∀ x ∈ pool, ∀ y ∈ pool, F x y → F (g.f x) (g.f y))
    (fan : ∀ x y, F x y → Barrier T x y)
    (fg : FourGuards pool e m)
    (cert : PocketCert pool e m O2 r2)
    (pocket_in_pool : ∀ x ∈ B, dist x e < 8.02 * m → x ∈ pool)
    (hsec : ∀ p ∈ shell B e m g.k 0, 0.45 * m ≤ dist p e → dist p e < 8.02 * m → InThreeSectors e p)
    (hO2_L0 : ∀ p ∈ shell B e m g.k 0, 0.45 * m ≤ dist p e → dist p e < 8.02 * m → r2 * m ≤ dist p O2)
    (hO2_L2 : ∀ q ∈ shell B e m g.k 2, dist q e < 0.0171 * m → r2 * m ≤ dist q O2)
    (htag_eq : ∀ p ∈ shell B e m g.k 0, ∀ q ∈ shell B e m g.k 2,
      0.45 * m ≤ dist p e → dist p e < 8.02 * m → dist q e < 0.0171 * m →
      dist p O2 = r2 * m → dist q O2 = r2 * m → F p q) :
    (radial t rep inc copies labels F keep fan).LocalWalls :=
  radial_localWalls_of_pocket0 t rep inc copies labels F keep fan fg pocket_in_pool
    (pocket0_of_cert t.mpos cert hsec hO2_L0 hO2_L2 htag_eq)

/-- Direct integration with `DT.Window.complete`: `Adjacent` + `localWalls_of_cert` yields `W.Six`. -/
theorem six_of_cert
    {K B pool : Set P} {T : ℕ → Mesh} {h : P → ℝ} {e O2 : P} {m r2 : ℝ} {g : Similar}
    (t : Tail K e m g.k) (rep : Repeat B pool e m g)
    (inc : pool ⊆ K) (copies : ∀ x ∈ pool, g.f x ∈ pool)
    (labels : ∀ x ∈ pool, ∀ y ∈ pool, |h (g.f y) - h (g.f x)| = g.k * |h y - h x|)
    (F : P → P → Prop) (keep : ∀ x ∈ pool, ∀ y ∈ pool, F x y → F (g.f x) (g.f y))
    (fan : ∀ x y, F x y → Barrier T x y)
    (near : (radial t rep inc copies labels F keep fan).Adjacent)
    (fg : FourGuards pool e m)
    (cert : PocketCert pool e m O2 r2)
    (pocket_in_pool : ∀ x ∈ B, dist x e < 8.02 * m → x ∈ pool)
    (hsec : ∀ p ∈ shell B e m g.k 0, 0.45 * m ≤ dist p e → dist p e < 8.02 * m → InThreeSectors e p)
    (hO2_L0 : ∀ p ∈ shell B e m g.k 0, 0.45 * m ≤ dist p e → dist p e < 8.02 * m → r2 * m ≤ dist p O2)
    (hO2_L2 : ∀ q ∈ shell B e m g.k 2, dist q e < 0.0171 * m → r2 * m ≤ dist q O2)
    (htag_eq : ∀ p ∈ shell B e m g.k 0, ∀ q ∈ shell B e m g.k 2,
      0.45 * m ≤ dist p e → dist p e < 8.02 * m → dist q e < 0.0171 * m →
      dist p O2 = r2 * m → dist q O2 = r2 * m → F p q) :
    (radial t rep inc copies labels F keep fan).Six :=
  (radial t rep inc copies labels F keep fan).complete near
    (localWalls_of_cert t rep inc copies labels F keep fan fg cert pocket_in_pool hsec hO2_L0 hO2_L2 htag_eq)

#print axioms inc_power_identity
#print axioms four_of_cuts_empty_circle
#print axioms four_of_circumdiameter
#print axioms four_of_diametral
#print axioms cuts_of_cone_norm
#print axioms shell_upper_bound
#print axioms encloses_of_pool_guards
#print axioms tail_of_pool_guards
#print axioms pocket_step_of_zero
#print axioms radial_localWalls_of_pocket0
#print axioms localWalls_of_isometry
#print axioms four_coneSW_norm
#print axioms four_coneSE_norm
#print axioms four_coneNE_norm
#print axioms pocket0_of_cert
#print axioms localWalls_of_cert
#print axioms six_of_cert

end
end Lean12J
end DT
