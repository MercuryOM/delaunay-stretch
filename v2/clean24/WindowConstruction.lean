import R12K
import CoverageLedger
import Shell
import Adjacent
import Verify

open Filter Topology Metric Set DT.CoverageLedger
open scoped RealInnerProductSpace Classical

namespace DT
namespace WindowConstruction
noncomputable section

/-!
# Lean13F: Actual Window Construction (`Repeat`, `Band`, `Window`, `ShellRealization`)
from `R12K`'s `Core` / `T0` and Layer Construction, Bridged to `CoverageLedger`

This module derives from `R12K`'s actual `RealConfigJointData` (`Core`, `T0`, `fullConfig`,
`rightArm`, `realSim`, `joint_real_config_from_template`) — inside the Lean 4 kernel with
zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`:

1. **Exact Half-Plane & Pool Decomposition (Zero Extra Hypotheses Beyond `RealConfigJointData`)**:
   - `right_K_eq_rightArm` (`right D.K = rightArm D.Core D.T0 D.E D.k`) and
     `left_K_eq_mirror_rightArm`, eliminating infinite-layer half-plane assumptions.
   - `rightPool` (`(⋃ j, simIter E k j '' T0) ∪ {E}`), `pool_copies`, `g_fix_E`,
     `core_inter_simIter_empty` (`j ≥ 2`), `core_inter_pool_subset_two_layers`, and
     `simIter_T0_disjoint_ge3` (`|a - b| ≥ 3`).
2. **Exact `Repeat`, `Band`, Shell Periodicity, Shell Localization & `Tail`**:
   - `rightRepeat : Repeat (right D.K) (rightPoolOf D) D.E D.m D.g` (ZERO extra hypotheses!).
   - `pocket_in_pool : ∀ x ∈ right D.K, dist x D.E < 8.02 * D.m → x ∈ rightPoolOf D` (ZERO extra hypotheses!).
   - `rightLevel_band` (`Band D.E D.m D.k x i`) and `rightLevel_cover` (ZERO `FourGuards` needed!).
   - Exact shell periodicity `rightLevel_succ_eq_image` (`level (i + 1) = D.g.f '' level i` for `i ≥ 1`)
     and `rightLevel_eq_simIter_one`.
   - **Shell Localization** (`simIter_T0_mem_rightLevel_bounds`): `S^j(w) ∈ level i → i ≤ j ∧ j ≤ i + 2`,
     eliminating ALL infinite layers `j ≥ i + 3` and `j < i` for every shell `i : ℕ`!
   - **`Tail` & `ArmBands` from Two-Layer `FourGuards`**:
     reduces the infinite `∀ n : ℕ, HasCopy` requirement in `DT.Tail` to a SINGLE finite
     `FourGuards (D.T0 ∪ simIter D.E D.k 1 '' D.T0) D.E D.m` on layers `j ∈ {0, 1}`.
3. **Geometric `rightFanTag` & Self-Similar Label Extension**:
   - Defines `rightFanTag D` covering same-arc pairs and spoke-crossings on the central circle
     and ALL right-arm switch circles `j : ℕ`, proves symmetry, `pool`-invariance (`keep`),
     and `rightFanTag D x y → Barrier T' x y` directly from `R12K`'s `Spokes`.
   - Proves `extendRightLabel_selfSimilar`: constructs a unique self-similar label extension on all
     of `rightPoolOf D` from ONLY two finite overlap compatibilities (`T0 ∩ S(T0)` and `T0 ∩ S^2(T0)`),
     discharging `Window.labels` for all `j : ℕ`.
4. **Actual `DT.Window` Construction (`mkRightWindow`, `mkRightWindow_from_R12K_template`)**:
   - Directly instantiates `DT.Window D.K (right D.K) D.E D.m D.k T' h` via `DT.radial`
     from `R12K.joint_real_config_from_template`'s unified retriangulated mesh sequence `T'`.
5. **Actual `CoverageLedger.ShellRealization` & `11/12` Pullback Elimination**:
   - From a single-layer `TemplateDecomp D` (8 `Core` sets + 12 `T0` sets + ONLY TWO single-layer
     radial inequalities on `b1` and the 10 small `T0` components; ZERO assumptions on `j ≥ 1`),
     constructs `R0 : SiteL0 → Set P`, `R1 : SiteP → Set P`, `R2 : SiteP → Set P`, proves
     `ShellRealization W`, exact `core`/`pool` alignment, exact `S`-preimage alignment
     `R1 s = D.g.f '' preSlice0 s` & `R2 s = D.g.f '' R1 s`, and proves:
     - `adjacent_of_00_01_pool_ledger` (eliminating all 301 cells in blocks `11` & `12`),
     - Automatic `CellOK` discharge for all 11 `sameCircleArc` cells (plus `02` `a2_L0 × a2_L2`)
       and all 12 `guardSingleton` cells,
     - Exact `Pocket 0` radial filtering (only 14 of 23 `SiteL0` components can enter `dist < 8.02 * m`).
6. **Formal Counterexamples**:
   - Proves 4 concrete counterexamples showing why `hT0_min`, `hT0_max`, `b1`'s lower bound,
     and the small components' upper bound are strictly necessary and cannot be dropped.
-/

/-! ## Section 1: Half-Plane Decomposition & `rightPool` from `R12K` -/

/-- The self-similar right-arm pool: all similarity copies `S^j(T0)` (`j : ℕ`) together with `E`. -/
def rightPool (T0 : Set P) (E : P) (k : ℝ) : Set P :=
  (⋃ j : ℕ, simIter E k j '' T0) ∪ {E}

/-- The right-arm pool of `D : RealConfigJointData`. -/
def rightPoolOf (D : RealConfigJointData) : Set P :=
  rightPool D.T0 D.E D.k

/-- The radial shell sequence `shell (right D.K) D.E D.m D.k` of `D : RealConfigJointData`. -/
def rightLevelOf (D : RealConfigJointData) : ℕ → Set P :=
  shell (right D.K) D.E D.m D.k

theorem g_k_eq (D : RealConfigJointData) : D.g.k = D.k := rfl

theorem g_f_eq (D : RealConfigJointData) (z : P) :
    D.g.f z = simStep D.E D.k z :=
  realSim_f D.E D.hk0 z

theorem g_fix_E (D : RealConfigJointData) : D.g.f D.E = D.E := by
  rw [g_f_eq D, simStep_fix]

theorem g_dist_E (D : RealConfigJointData) (z : P) :
    dist (D.g.f z) D.E = D.k * dist z D.E := by
  calc
    dist (D.g.f z) D.E = dist (D.g.f z) (D.g.f D.E) := by rw [g_fix_E D]
    _ = D.g.k * dist z D.E := D.g.scale z D.E
    _ = D.k * dist z D.E := rfl

theorem rightArm_x_nonneg (D : RealConfigJointData) :
    ∀ z ∈ rightArm D.Core D.T0 D.E D.k, 0 ≤ z 0 := by
  have hineqs := concrete_param_tail_ineqs D.hk_lo D.hk_hi D.hm_lo D.hm_hi
    D.hEx D.hEnorm D.hdiff D.hsum D.hmirrorE
  have hrx := right_arm_tail_x_nonneg D.hk0 D.hk1 D.hm0 (by norm_num : (0 : ℝ) ≤ 987)
    hineqs.2.2.2.2.2.2
  intro z hz
  rcases hz with (hcore | hT) | hE
  · exact D.hCore_x z hcore
  · obtain ⟨j, ⟨w, hw, rfl⟩⟩ := mem_iUnion.mp hT
    cases j with
    | zero => simpa [simIter_zero] using D.hT0_x w hw
    | succ n => exact hrx.2 (n + 1) (Nat.succ_pos n) w (D.hT0_max w hw)
  · rw [mem_singleton_iff] at hE
    subst hE
    exact hrx.1

private lemma mirrorX_eq_self_of_x_zero {w : P} (hw0 : w 0 = 0) : mirrorX w = w := by
  apply PiLp.ext
  intro i
  fin_cases i
  · simp [mirrorX, hw0]
  · simp [mirrorX]

/-- Exact right half-plane identity: `right D.K = rightArm D.Core D.T0 D.E D.k`
    (proved from `RealConfigJointData` with zero extra hypotheses). -/
theorem right_K_eq_rightArm (D : RealConfigJointData) :
    right D.K = rightArm D.Core D.T0 D.E D.k := by
  ext z
  constructor
  · rintro ⟨hzK, hzx⟩
    rcases hzK with hr | ⟨w, hw, rfl⟩
    · exact hr
    · have hw0 : 0 ≤ w 0 := rightArm_x_nonneg D w hw
      have hmw0 : 0 ≤ -(w 0) := by simpa [mirrorX_apply_zero] using hzx
      have hzero : w 0 = 0 := by linarith
      rw [mirrorX_eq_self_of_x_zero hzero]
      exact hw
  · intro hz
    exact ⟨Or.inl hz, rightArm_x_nonneg D z hz⟩

/-- Exact left half-plane identity: `left D.K = mirrorX '' rightArm D.Core D.T0 D.E D.k`. -/
theorem left_K_eq_mirror_rightArm (D : RealConfigJointData) :
    left D.K = mirrorX '' rightArm D.Core D.T0 D.E D.k := by
  ext z
  constructor
  · rintro ⟨hzK, hzx⟩
    rcases hzK with hr | hl
    · have hz0 : 0 ≤ z 0 := rightArm_x_nonneg D z hr
      have hzero : z 0 = 0 := by linarith
      exact ⟨z, hr, mirrorX_eq_self_of_x_zero hzero⟩
    · exact hl
  · rintro ⟨w, hw, rfl⟩
    refine ⟨Or.inr ⟨w, hw, rfl⟩, ?_⟩
    rw [mirrorX_apply_zero]
    linarith [rightArm_x_nonneg D w hw]

/-- `D.K` is globally invariant under `mirrorX`. -/
theorem mirrorX_K_eq (D : RealConfigJointData) :
    mirrorX '' D.K = D.K := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases hw with hr | ⟨u, hu, rfl⟩
    · exact Or.inr ⟨w, hr, rfl⟩
    · rw [mirrorX_involutive]; exact Or.inl hu
  · intro hz
    refine ⟨mirrorX z, ?_, mirrorX_involutive z⟩
    rcases hz with hr | ⟨u, hu, rfl⟩
    · exact Or.inr ⟨z, hr, rfl⟩
    · rw [mirrorX_involutive]; exact Or.inl hu

theorem right_K_eq_core_union_pool (D : RealConfigJointData) :
    right D.K = D.Core ∪ rightPoolOf D := by
  rw [right_K_eq_rightArm D]
  unfold rightArm rightPoolOf rightPool
  exact Set.union_assoc D.Core _ {D.E}

theorem pool_subset_right (D : RealConfigJointData) :
    rightPoolOf D ⊆ right D.K := by
  rw [right_K_eq_core_union_pool D]
  exact Set.subset_union_right

theorem pool_subset_K (D : RealConfigJointData) :
    rightPoolOf D ⊆ D.K := fun _ hx => (pool_subset_right D hx).1

theorem pool_copies (D : RealConfigJointData) :
    ∀ x ∈ rightPoolOf D, D.g.f x ∈ rightPoolOf D := by
  intro x hx
  rw [g_f_eq D]
  rcases hx with hT | hE
  · obtain ⟨j, ⟨w, hw, rfl⟩⟩ := mem_iUnion.mp hT
    exact Or.inl (mem_iUnion.mpr ⟨j + 1, ⟨w, hw, (simIter_succ D.E D.k j w).symm⟩⟩)
  · rw [mem_singleton_iff] at hE
    subst hE
    rw [simStep_fix]
    exact Or.inr rfl

/-- `D.Core` is strictly disjoint from `S^j(T0)` for every `j ≥ 2` (and from `{E}`). -/
theorem core_inter_simIter_empty (D : RealConfigJointData)
    {j : ℕ} (hj : 2 ≤ j) :
    D.Core ∩ (simIter D.E D.k j '' D.T0) = ∅ := by
  ext z
  simp only [mem_inter_iff, mem_image, mem_empty_iff_false, iff_false, not_and]
  rintro hcore ⟨w, hw, rfl⟩
  have h1 : (33.4 : ℝ) * D.m ≤ dist D.E (simIter D.E D.k j w) := D.hCore_min _ hcore
  rw [simIter_dist_fix D.hk0.le] at h1
  have hpow : D.k ^ j ≤ D.k ^ 2 := pow_le_pow_of_le_one D.hk0.le D.hk1.le hj
  have hk2 : D.k ^ 2 < (0.038 : ℝ) ^ 2 := by nlinarith [D.hk_lo, D.hk_hi]
  have h2 : D.k ^ j * dist D.E w ≤ D.k ^ 2 * ((987 : ℝ) * D.m) :=
    mul_le_mul hpow (D.hT0_max w hw) dist_nonneg (pow_nonneg D.hk0.le 2)
  have h3 : D.k ^ 2 * ((987 : ℝ) * D.m) < (0.038 : ℝ) ^ 2 * ((987 : ℝ) * D.m) :=
    mul_lt_mul_of_pos_right hk2 (by linarith [D.hm0])
  linarith [D.hm0]

theorem E_not_mem_core (D : RealConfigJointData) : D.E ∉ D.Core := by
  intro hE
  have h1 := D.hCore_min D.E hE
  rw [dist_self] at h1
  linarith [D.hm0]

/-- `D.Core ∩ rightPoolOf D` can ONLY intersect layers `j = 0` and `j = 1`. -/
theorem core_inter_pool_subset_two_layers (D : RealConfigJointData) :
    D.Core ∩ rightPoolOf D ⊆ D.T0 ∪ simIter D.E D.k 1 '' D.T0 := by
  rintro z ⟨hcore, hpool⟩
  rcases hpool with hT | hE
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hT
    match j with
    | 0 => left; simpa [simIter_zero_image] using hj
    | 1 => right; exact hj
    | n + 2 =>
      exfalso
      have hmem : z ∈ D.Core ∩ (simIter D.E D.k (n + 2) '' D.T0) := ⟨hcore, hj⟩
      rw [core_inter_simIter_empty D (by omega)] at hmem
      exact hmem
  · rw [mem_singleton_iff] at hE
    subst hE
    exact (E_not_mem_core D hcore).elim

/-- Template layers separated by `≥ 3` are strictly disjoint: `S^a(T0) ∩ S^b(T0) = ∅` for `a + 3 ≤ b`. -/
theorem simIter_T0_disjoint_ge3 (D : RealConfigJointData)
    {a b : ℕ} (hab : a + 3 ≤ b) :
    (simIter D.E D.k a '' D.T0) ∩ (simIter D.E D.k b '' D.T0) = ∅ := by
  ext z
  simp only [mem_inter_iff, mem_image, mem_empty_iff_false, iff_false, not_and]
  rintro ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
  have hdist : dist D.E (simIter D.E D.k a x) = dist D.E (simIter D.E D.k b y) := by rw [hyx]
  rw [simIter_dist_fix D.hk0.le, simIter_dist_fix D.hk0.le] at hdist
  have hka : 0 < D.k ^ a := pow_pos D.hk0 a
  have hsplit : D.k ^ b ≤ D.k ^ a * D.k ^ 3 := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one D.hk0.le D.hk1.le hab
  have hk3 : D.k ^ 3 < (0.038 : ℝ) ^ 3 := by
    have hk2 : D.k ^ 2 < (0.038 : ℝ) ^ 2 := by nlinarith [D.hk_lo, D.hk_hi]
    nlinarith [D.hk_lo, D.hk_hi]
  have hlo : D.k ^ a * ((1.35 : ℝ) * D.m) ≤ D.k ^ a * dist D.E x :=
    mul_le_mul_of_nonneg_left (D.hT0_min x hx) hka.le
  have hhi : D.k ^ b * dist D.E y ≤ (D.k ^ a * D.k ^ 3) * ((987 : ℝ) * D.m) :=
    mul_le_mul hsplit (D.hT0_max y hy) dist_nonneg (mul_nonneg hka.le (pow_nonneg D.hk0.le 3))
  have hstrict : (D.k ^ a * D.k ^ 3) * ((987 : ℝ) * D.m) <
      D.k ^ a * ((0.038 : ℝ) ^ 3 * (987 : ℝ) * D.m) := by
    have hmul : D.k ^ 3 * ((987 : ℝ) * D.m) < (0.038 : ℝ) ^ 3 * ((987 : ℝ) * D.m) :=
      mul_lt_mul_of_pos_right hk3 (by linarith [D.hm0])
    have := mul_lt_mul_of_pos_left hmul hka
    linarith
  have hgap : (0.038 : ℝ) ^ 3 * (987 : ℝ) * D.m < (1.35 : ℝ) * D.m := by linarith [D.hm0]
  have hgap' : D.k ^ a * ((0.038 : ℝ) ^ 3 * (987 : ℝ) * D.m) < D.k ^ a * ((1.35 : ℝ) * D.m) :=
    mul_lt_mul_of_pos_left hgap hka
  linarith

/-! ## Section 2: `Repeat`, `Band`, Shell Localization & `Tail` -/

/-- Stronger preimage lemma: every `p ∈ rightPoolOf D` strictly inside `0.45 * m` has a preimage
    already inside `rightPoolOf D` (not merely `right D.K`). -/
theorem rightRepeat_preimage_in_pool (D : RealConfigJointData)
    {p : P} (hp : p ∈ rightPoolOf D) (hlt : dist p D.E < 0.45 * D.m) :
    ∃ q ∈ rightPoolOf D, D.g.f q = p := by
  rcases hp with hT | hE
  · obtain ⟨j, ⟨w, hw, rfl⟩⟩ := mem_iUnion.mp hT
    cases j with
    | zero =>
      exfalso
      rw [simIter_zero, dist_comm] at hlt
      linarith [D.hT0_min w hw, D.hm0]
    | succ n =>
      refine ⟨simIter D.E D.k n w, Or.inl (mem_iUnion.mpr ⟨n, ⟨w, hw, rfl⟩⟩), ?_⟩
      rw [g_f_eq D, ← simIter_succ]
  · rw [mem_singleton_iff] at hE
    subst hE
    exact ⟨D.E, Or.inr rfl, g_fix_E D⟩

/-- **Main Theorem 2A (`Repeat`)**: `Repeat (right D.K) (rightPoolOf D) D.E D.m D.g` holds
    UNCONDITIONALLY from `RealConfigJointData` (zero extra hypotheses!). -/
theorem rightRepeat (D : RealConfigJointData) :
    Repeat (right D.K) (rightPoolOf D) D.E D.m D.g where
  fixed := g_fix_E D
  start := by
    intro p hp hnotpool
    rw [right_K_eq_core_union_pool D] at hp
    have hcore : p ∈ D.Core := hp.resolve_right hnotpool
    have hmin := D.hCore_min p hcore
    rw [dist_comm] at hmin
    linarith [D.hm0]
  preimage := by
    intro p hp hlt
    obtain ⟨q, hq, heq⟩ := rightRepeat_preimage_in_pool D hp hlt
    exact ⟨q, pool_subset_right D hq, heq⟩

/-- **Bonus (`R12J` `pocket_in_pool` discharged automatically)**:
    every right-arm point within `8.02 * m` of `E` lies in `rightPoolOf D`. -/
theorem pocket_in_pool (D : RealConfigJointData) :
    ∀ x ∈ right D.K, dist x D.E < 8.02 * D.m → x ∈ rightPoolOf D := by
  intro x hx hlt
  rw [right_K_eq_core_union_pool D] at hx
  rcases hx with hcore | hpool
  · exfalso
    have hmin := D.hCore_min x hcore
    rw [dist_comm] at hmin
    linarith [D.hm0]
  · exact hpool

/-- **Main Theorem 2B (`Band` without `FourGuards`)**:
    every `x ∈ rightLevelOf D i` satisfies `DT.Band D.E D.m D.k x i`. -/
theorem rightLevel_band (D : RealConfigJointData)
    (i : ℕ) (x : P) (hx : x ∈ rightLevelOf D i) :
    Band D.E D.m D.k x i := by
  refine ⟨hx.2.1, ?_⟩
  cases i with
  | zero => exact .inl rfl
  | succ i =>
    have pos := mul_pos D.hm0 (pow_pos D.hk0 i)
    right
    rw [pow_succ]
    linarith [mul_lt_mul_of_pos_left D.hk_lo pos, hx.2.2 i (by omega)]

/-- Every `x ∈ right D.K` either equals `D.E` or lies in some radial shell `rightLevelOf D i`
    (proved without needing `FourGuards`). -/
theorem rightLevel_cover (D : RealConfigJointData)
    (x : P) (hx : x ∈ right D.K) :
    x = D.E ∨ ∃ i, x ∈ rightLevelOf D i := by
  by_cases h : x = D.E
  · exact .inl h
  · right
    have c := tendsto_pow_atTop_nhds_zero_of_lt_one D.hk0.le D.hk1
    have lim : Tendsto (fun n : ℕ => 0.45 * (D.m * D.k ^ n)) atTop (𝓝 0) := by
      simpa using ((c.const_mul D.m).const_mul 0.45)
    obtain ⟨n, hn⟩ := (lim.eventually_lt_const (dist_pos.mpr h)).exists
    have ex : ∃ n : ℕ, 0.45 * (D.m * D.k ^ n) ≤ dist x D.E := ⟨n, hn.le⟩
    exact ⟨Nat.find ex, hx, Nat.find_spec ex, fun j hj => lt_of_not_ge (Nat.find_min ex hj)⟩

theorem rightLevel_inner (D : RealConfigJointData)
    {i : ℕ} (hi : 1 ≤ i) :
    rightLevelOf D i ⊆ rightPoolOf D :=
  (rightRepeat D).inside hi

/-- **Exact Shell Periodicity**: for EVERY `i ≥ 1`, `level (i + 1) = D.g.f '' level i`. -/
theorem rightLevel_succ_eq_image (D : RealConfigJointData)
    {i : ℕ} (hi : 1 ≤ i) :
    rightLevelOf D (i + 1) = D.g.f '' rightLevelOf D i := by
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := (rightRepeat D).previous hi hy
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    have hz_pool : z ∈ rightPoolOf D := rightLevel_inner D hi hz
    refine ⟨pool_subset_right D (pool_copies D z hz_pool), ?_, ?_⟩
    · rw [g_dist_E D, pow_succ]
      have hge := hz.2.1
      have := mul_le_mul_of_nonneg_left hge D.hk0.le
      linarith
    · intro j hj
      cases j with
      | zero =>
        rw [g_dist_E D, pow_zero, mul_one]
        have hlt0 : dist z D.E < 0.45 * D.m := by
          simpa [pow_zero, mul_one] using hz.2.2 0 (by omega)
        have h1 : D.k * dist z D.E < D.k * (0.45 * D.m) :=
          mul_lt_mul_of_pos_left hlt0 D.hk0
        have h2 : D.k * (0.45 * D.m) < 0.45 * D.m := by
          nlinarith [D.hk1, D.hm0]
        linarith
      | succ j' =>
        rw [g_dist_E D, pow_succ]
        have hlt := hz.2.2 j' (by omega)
        have := mul_lt_mul_of_pos_left hlt D.hk0
        linarith

/-- Induction corollary: every periodic shell `i + 1` is `S^i '' level 1`. -/
theorem rightLevel_eq_simIter_one (D : RealConfigJointData) (i : ℕ) :
    rightLevelOf D (i + 1) = simIter D.E D.k i '' rightLevelOf D 1 := by
  induction i with
  | zero =>
    rw [simIter_zero_image]
  | succ n ih =>
    rw [rightLevel_succ_eq_image D (by omega), ih]
    ext y
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, by rw [g_f_eq D, ← simIter_succ]⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨simIter D.E D.k n z, ⟨z, hz, rfl⟩, by rw [g_f_eq D, ← simIter_succ]⟩

/-! ### Shell Localization Theorems (Eliminating All Infinite Layer Indices `j : ℕ`) -/

theorem core_subset_rightLevel0 (D : RealConfigJointData) :
    D.Core ⊆ rightLevelOf D 0 := by
  intro z hz
  refine ⟨(right_K_eq_core_union_pool D).symm ▸ Or.inl hz, ?_, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  rw [pow_zero, mul_one, dist_comm]
  linarith [D.hCore_min z hz, D.hm0]

theorem core_disjoint_rightLevel_pos (D : RealConfigJointData)
    {i : ℕ} (hi : 1 ≤ i) {z : P} (hz : z ∈ D.Core) :
    z ∉ rightLevelOf D i := by
  intro hmem
  have hlt0 : dist z D.E < 0.45 * D.m := by
    simpa [pow_zero, mul_one] using hmem.2.2 0 (by omega)
  have hmin := D.hCore_min z hz
  rw [dist_comm] at hmin
  linarith [D.hm0]

theorem E_not_mem_rightLevel (D : RealConfigJointData) (i : ℕ) :
    D.E ∉ rightLevelOf D i := by
  intro hmem
  have hge := hmem.2.1
  rw [dist_self] at hge
  have hpos : 0 < 0.45 * (D.m * D.k ^ i) := by
    have := mul_pos D.hm0 (pow_pos D.hk0 i)
    linarith
  linarith

theorem T0_subset_rightLevel0 (D : RealConfigJointData) :
    D.T0 ⊆ rightLevelOf D 0 := by
  intro w hw
  have hmemR : w ∈ right D.K :=
    pool_subset_right D (Or.inl (mem_iUnion.mpr ⟨0, ⟨w, hw, simIter_zero _ _ _⟩⟩))
  refine ⟨hmemR, ?_, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  rw [pow_zero, mul_one, dist_comm]
  linarith [D.hT0_min w hw, D.hm0]

/-- **Core Shell Localization Theorem**:
    `S^j(w)` (`w ∈ T0`) can belong to `shell i` ONLY IF **`i ≤ j ≤ i + 2`**!
    This eliminates ALL infinitely many deep layers `j ≥ i + 3` and shallow layers `j < i`
    simultaneously for EVERY shell `i : ℕ`. -/
theorem simIter_T0_mem_rightLevel_bounds (D : RealConfigJointData)
    {i j : ℕ} {w : P} (hw : w ∈ D.T0) (hmem : simIter D.E D.k j w ∈ rightLevelOf D i) :
    i ≤ j ∧ j ≤ i + 2 := by
  have hd : dist (simIter D.E D.k j w) D.E = D.k ^ j * dist D.E w := by
    rw [dist_comm, simIter_dist_fix D.hk0.le]
  constructor
  · by_contra hlt
    have hji : j < i := Nat.lt_of_not_ge hlt
    have hup := hmem.2.2 j hji
    rw [hd] at hup
    have hlo : D.k ^ j * ((1.35 : ℝ) * D.m) ≤ D.k ^ j * dist D.E w :=
      mul_le_mul_of_nonneg_left (D.hT0_min w hw) (pow_nonneg D.hk0.le j)
    have hpos : 0 < D.m * D.k ^ j := mul_pos D.hm0 (pow_pos D.hk0 j)
    linarith
  · by_contra hgt
    have hij : i + 3 ≤ j := by omega
    have hge := hmem.2.1
    rw [hd] at hge
    have hpow : D.k ^ j ≤ D.k ^ i * D.k ^ 3 := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one D.hk0.le D.hk1.le hij
    have hk3 : D.k ^ 3 < (0.038 : ℝ) ^ 3 := by
      have hk2 : D.k ^ 2 < (0.038 : ℝ) ^ 2 := by nlinarith [D.hk_lo, D.hk_hi]
      nlinarith [D.hk_lo, D.hk_hi]
    have hki : 0 < D.k ^ i := pow_pos D.hk0 i
    have h1 : D.k ^ j * dist D.E w ≤ (D.k ^ i * D.k ^ 3) * ((987 : ℝ) * D.m) :=
      mul_le_mul hpow (D.hT0_max w hw) dist_nonneg (mul_nonneg hki.le (pow_nonneg D.hk0.le 3))
    have h2 : D.k ^ 3 * ((987 : ℝ) * D.m) < (0.038 : ℝ) ^ 3 * ((987 : ℝ) * D.m) :=
      mul_lt_mul_of_pos_right hk3 (by linarith [D.hm0])
    have h3 : D.k ^ i * (D.k ^ 3 * ((987 : ℝ) * D.m)) <
        D.k ^ i * ((0.038 : ℝ) ^ 3 * ((987 : ℝ) * D.m)) :=
      mul_lt_mul_of_pos_left h2 hki
    have h4 : (0.038 : ℝ) ^ 3 * ((987 : ℝ) * D.m) < 0.45 * D.m := by linarith [D.hm0]
    have h5 : D.k ^ i * ((0.038 : ℝ) ^ 3 * ((987 : ℝ) * D.m)) < D.k ^ i * (0.45 * D.m) :=
      mul_lt_mul_of_pos_left h4 hki
    linarith

/-- `Level 0` only touches `Core`, `T0`, `S(T0)`, and `S^2(T0)`. -/
theorem rightLevel0_subset_finite_layers (D : RealConfigJointData) :
    rightLevelOf D 0 ⊆
      D.Core ∪ D.T0 ∪ simIter D.E D.k 1 '' D.T0 ∪ simIter D.E D.k 2 '' D.T0 := by
  intro z hz
  have hzR := hz.1
  rw [right_K_eq_core_union_pool D] at hzR
  rcases hzR with hcore | (hT | hE)
  · exact Or.inl (Or.inl (Or.inl hcore))
  · obtain ⟨j, ⟨w, hw, rfl⟩⟩ := mem_iUnion.mp hT
    have hbd := (simIter_T0_mem_rightLevel_bounds D hw hz).2
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact Or.inl (Or.inl (Or.inr (by simpa [simIter_zero] using hw)))
    · exact Or.inl (Or.inr ⟨w, hw, rfl⟩)
    · exact Or.inr ⟨w, hw, rfl⟩
  · rw [mem_singleton_iff] at hE
    subst hE
    exact (E_not_mem_rightLevel D 0 hz).elim

/-- Every positive shell `Level i` (`i ≥ 1`) only touches `S^i(T0)`, `S^(i+1)(T0)`, `S^(i+2)(T0)`. -/
theorem rightLevel_pos_subset_three_layers (D : RealConfigJointData)
    {i : ℕ} (hi : 1 ≤ i) :
    rightLevelOf D i ⊆
      simIter D.E D.k i '' D.T0 ∪
      simIter D.E D.k (i + 1) '' D.T0 ∪
      simIter D.E D.k (i + 2) '' D.T0 := by
  intro z hz
  have hzpool : z ∈ rightPoolOf D := rightLevel_inner D hi hz
  rcases hzpool with hT | hE
  · obtain ⟨j, ⟨w, hw, rfl⟩⟩ := mem_iUnion.mp hT
    have ⟨hlo, hhi⟩ := simIter_T0_mem_rightLevel_bounds D hw hz
    have hcases : j = i ∨ j = i + 1 ∨ j = i + 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact Or.inl (Or.inl ⟨w, hw, rfl⟩)
    · exact Or.inl (Or.inr ⟨w, hw, rfl⟩)
    · exact Or.inr ⟨w, hw, rfl⟩
  · rw [mem_singleton_iff] at hE
    subst hE
    exact (E_not_mem_rightLevel D i hz).elim

/-! ### Eliminating Infinite `HasCopy` in `DT.Tail` via Two-Layer `FourGuards` -/

private lemma similar_map_offset_aux (g : Similar) {e : P} (hf : g.f e = e) (r a b : ℝ) (z : P) :
    g.f (e + r • flip a b z) = e + (r * g.k) • flip (g.a * a) (g.b * b) z := by
  have he : g.c = e - g.k • flip g.a g.b e := eq_sub_of_add_eq hf
  have hadd : flip g.a g.b (e + r • flip a b z) =
      flip g.a g.b e + r • flip (g.a * a) (g.b * b) z := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [flip] <;> ring
  unfold Similar.f
  rw [he, hadd, smul_add, smul_smul, mul_comm g.k r]
  abel

private lemma hasCopy_pow_aux {pool S : Set P} {e : P} {m : ℝ} {g : Similar}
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
      rw [similar_map_offset_aux g hf] at hmem
      simpa [pow_succ, mul_assoc] using hmem

private lemma model_of_fourGuards_aux {pool : Set P} {e : P} {m : ℝ}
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

private lemma box_mono {A B : Set P} {e : P} {m x y r : ℝ}
    (hsub : A ⊆ B) (hb : Box A e m x y r) : Box B e m x y r := by
  obtain ⟨z, hz, h1, h2, h3⟩ := hb
  exact ⟨z, hsub hz, h1, h2, h3⟩

private lemma fourGuards_mono {A B : Set P} {e : P} {m : ℝ}
    (hsub : A ⊆ B) (fg : FourGuards A e m) : FourGuards B e m :=
  ⟨box_mono hsub fg.north, box_mono hsub fg.east, box_mono hsub fg.south, box_mono hsub fg.extra⟩

theorem two_layer_subset_pool (D : RealConfigJointData) :
    D.T0 ∪ simIter D.E D.k 1 '' D.T0 ⊆ rightPoolOf D := by
  rintro z (hz0 | hz1)
  · exact Or.inl (mem_iUnion.mpr ⟨0, ⟨z, hz0, simIter_zero _ _ _⟩⟩)
  · exact Or.inl (mem_iUnion.mpr ⟨1, hz1⟩)

/-- **Two-layer `FourGuards` ⇒ `Encloses (rightPoolOf D) D.E (D.m * D.k ^ n)` for ALL `n : ℕ`**. -/
theorem encloses_pool_of_two_layer_guards (D : RealConfigJointData)
    (fg : FourGuards (D.T0 ∪ simIter D.E D.k 1 '' D.T0) D.E D.m) (n : ℕ) :
    Encloses (rightPoolOf D) D.E (D.m * D.k ^ n) := by
  have fg_pool : FourGuards (rightPoolOf D) D.E D.m := fourGuards_mono (two_layer_subset_pool D) fg
  obtain ⟨S, hS, hbase⟩ := model_of_fourGuards_aux D.hm0 fg_pool
  exact copy_encloses hS (mul_pos D.hm0 (pow_pos D.hk0 n))
    (hasCopy_pow_aux (g_fix_E D) (pool_copies D) hbase n)

/-- **Main Theorem 2C (`Tail` from 2 finite layers)**:
    Eliminates the infinite `∀ n : ℕ, HasCopy` hypothesis in `DT.Tail`. -/
theorem tail_of_two_layer_guards (D : RealConfigJointData)
    (fg : FourGuards (D.T0 ∪ simIter D.E D.k 1 '' D.T0) D.E D.m) :
    Tail D.K D.E D.m D.k := by
  have fg_pool : FourGuards (rightPoolOf D) D.E D.m := fourGuards_mono (two_layer_subset_pool D) fg
  obtain ⟨S, hS, hbase⟩ := model_of_fourGuards_aux D.hm0 fg_pool
  refine ⟨D.hm0, D.hk_lo, D.hk_hi, S, hS, fun n => ?_⟩
  obtain ⟨a, b, ha, hb, hsub⟩ := hasCopy_pow_aux (g_fix_E D) (pool_copies D) hbase n
  exact ⟨a, b, ha, hb, fun z hz => pool_subset_K D (hsub z hz)⟩

/-- Direct `DT.ArmBands` instantiation for the right arm. -/
theorem rightArmBands (D : RealConfigJointData)
    (fg : FourGuards (D.T0 ∪ simIter D.E D.k 1 '' D.T0) D.E D.m) :
    ArmBands D.K (right D.K) D.E D.m D.k where
  tail := tail_of_two_layer_guards D fg
  cover := fun z hz =>
    match rightLevel_cover D z hz with
    | .inl heq => .inl heq
    | .inr ⟨i, hi⟩ => .inr ⟨i, rightLevel_band D i z hi⟩

/-! ## Section 3: Geometric `rightFanTag` & Self-Similar Label Extension -/

/-- Open-interval version of `Similar.mapCircle_arc_image` (for spoke-crossing invariance). -/
theorem mapCircle_arc_Ioo_image (g : Similar) (F : CircleChart) (l r : ℝ) :
    (g.mapCircle F).atAngle '' Ioo (g.mapArcL l r) (g.mapArcR l r) =
      g.f '' (F.atAngle '' Ioo l r) := by
  have hneg1 : (-1 : ℝ) ≠ 1 := by norm_num
  have atAngle_add_two_pi : ∀ t : ℝ, F.atAngle (t + 2 * Real.pi) = F.atAngle t := by
    intro t; apply PiLp.ext; intro i; fin_cases i
    · change F.atAngle (t + 2 * Real.pi) 0 = F.atAngle t 0
      rw [F.x, F.x, Real.cos_add_two_pi]
    · change F.atAngle (t + 2 * Real.pi) 1 = F.atAngle t 1
      rw [F.y, F.y, Real.sin_add_two_pi]
  ext z
  simp only [mem_image, Similar.mapCircle]
  rcases sq_eq_one_iff.mp g.ax with ha | ha <;> rcases sq_eq_one_iff.mp g.byy with hb | hb
  · simp only [Similar.angleShift, Similar.mapArcL, Similar.mapArcR, ha, hb, ↓reduceIte]
    constructor
    · rintro ⟨t, ht, rfl⟩; exact ⟨F.atAngle t, ⟨t, ht, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩; exact ⟨t, ht, rfl⟩
  · simp only [Similar.angleShift, Similar.mapArcL, Similar.mapArcR, ha, hb, hneg1, ↓reduceIte]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      exact ⟨F.atAngle (-t), ⟨-t, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
      exact ⟨-t, ⟨by linarith, by linarith⟩, by simp⟩
  · simp only [Similar.angleShift, Similar.mapArcL, Similar.mapArcR, ha, hb, hneg1, ↓reduceIte]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      exact ⟨F.atAngle (Real.pi - t), ⟨Real.pi - t, ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
      refine ⟨Real.pi - t, ⟨by linarith, by linarith⟩, ?_⟩
      congr 2; ring
  · simp only [Similar.angleShift, Similar.mapArcL, Similar.mapArcR, ha, hb, hneg1, ↓reduceIte]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      refine ⟨F.atAngle (t - Real.pi), ⟨t - Real.pi, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      congr 1
      have hrew : t + Real.pi = (t - Real.pi) + 2 * Real.pi := by ring
      rw [hrew, atAngle_add_two_pi]
    · rintro ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
      refine ⟨t + Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
      congr 1
      have hrew : t + Real.pi + Real.pi = t + 2 * Real.pi := by ring
      rw [hrew, atAngle_add_two_pi]

theorem rightArc_Icc_eq_simIter (D : RealConfigJointData) (j : ℕ) :
    (D.F (.right j)).atAngle '' Icc (D.l (.right j)) (D.r (.right j)) =
      simIter D.E D.k j '' (D.F₀.atAngle '' Icc D.l₀ D.r₀) := by
  change ((D.g.pow j).mapCircle D.F₀).atAngle ''
      Icc ((D.g.pow j).mapArcL D.l₀ D.r₀) ((D.g.pow j).mapArcR D.l₀ D.r₀) = _
  rw [(D.g.pow j).mapCircle_arc_image]
  ext z; simp [RealConfigJointData.g, realSim_pow_f]

theorem rightArc_Ioo_eq_simIter (D : RealConfigJointData) (j : ℕ) :
    (D.F (.right j)).atAngle '' Ioo (D.l (.right j)) (D.r (.right j)) =
      simIter D.E D.k j '' (D.F₀.atAngle '' Ioo D.l₀ D.r₀) := by
  change ((D.g.pow j).mapCircle D.F₀).atAngle ''
      Ioo ((D.g.pow j).mapArcL D.l₀ D.r₀) ((D.g.pow j).mapArcR D.l₀ D.r₀) = _
  rw [mapCircle_arc_Ioo_image]
  ext z; simp [RealConfigJointData.g, realSim_pow_f]

theorem rightArc_apex_eq_simIter (D : RealConfigJointData) (j : ℕ) :
    (D.F (.right j)).atAngle (D.apex (.right j)) =
      simIter D.E D.k j (D.F₀.atAngle D.apex₀) := by
  change ((D.g.pow j).mapCircle D.F₀).atAngle ((D.g.pow j).mapArcApex D.apex₀) = _
  rw [(D.g.pow j).mapCircle_atAngle_apex]
  exact realSim_pow_f D.E D.hk0 j (D.F₀.atAngle D.apex₀)

/-- Two distinct points on a single circular switch arc `idx`. -/
def SameArcPair (D : RealConfigJointData) (idx : RealConfigIdx) (p q : P) : Prop :=
  p ≠ q ∧
  p ∈ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx) ∧
  q ∈ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx)

/-- Pair `(p, q)` properly crosses an open spoke `(apex, atAngle t)` of switch circle `idx`. -/
def CrossesSpokePair (D : RealConfigJointData) (idx : RealConfigIdx) (p q : P) : Prop :=
  ∃ v ∈ (D.F idx).atAngle '' Ioo (D.l idx) (D.r idx),
    Crosses p q ((D.F idx).atAngle (D.apex idx)) v

/-- Pool-invariant switch-circle tag on the right arm (`j : ℕ`). -/
def poolFanTag (D : RealConfigJointData) (p q : P) : Prop :=
  ∃ j : ℕ, SameArcPair D (.right j) p q ∨ CrossesSpokePair D (.right j) p q

/-- Full right-arm geometric fan tag:
    all right-arm switch circles `j : ℕ` (same-arc & spoke-crossing),
    plus central-circle same-arc pairs and central-circle spoke-crossings involving `∉ rightPoolOf D`. -/
def rightFanTag (D : RealConfigJointData) (p q : P) : Prop :=
  poolFanTag D p q ∨
  SameArcPair D .center p q ∨
  (CrossesSpokePair D .center p q ∧ (p ∉ rightPoolOf D ∨ q ∉ rightPoolOf D))

/-- No point of `rightPoolOf D` lies on the central unit circle `‖p‖ = 1`. -/
theorem not_mem_pool_of_on_center (D : RealConfigJointData)
    {p : P} (hp : dist (0 : P) p = 1) :
    p ∉ rightPoolOf D := by
  have hineqs := concrete_param_tail_ineqs D.hk_lo D.hk_hi D.hm_lo D.hm_hi
    D.hEx D.hEnorm D.hdiff D.hsum D.hmirrorE
  have htail := central_tail_strict_outside D.hk0 D.hk1 D.hm0 (by norm_num : (0 : ℝ) ≤ 987)
    hineqs.2.2.2.1
  intro hpool
  rcases hpool with hT | hE
  · obtain ⟨j, ⟨w, hw, rfl⟩⟩ := mem_iUnion.mp hT
    cases j with
    | zero =>
      rw [simIter_zero] at hp
      linarith [D.hcent_T0 w hw]
    | succ n =>
      linarith [htail.2 (n + 1) (Nat.succ_pos n) w (D.hT0_max w hw)]
  · rw [mem_singleton_iff] at hE
    subst hE
    linarith [htail.1]

private lemma crosses_symm {p q a b : P} (h : Crosses p q a b) : Crosses q p a b := by
  rcases h with ⟨h1, h2⟩
  have hturn : ∀ x y z : P, turn y x z = -turn x y z := fun x y z => by unfold turn; ring
  constructor
  · have hmul : turn q p a * turn q p b = turn p q a * turn p q b := by
      rw [hturn q p a, hturn q p b]; ring
    linarith
  · linarith

theorem rightFanTag_symm (D : RealConfigJointData) :
    ∀ x y, rightFanTag D x y → rightFanTag D y x := by
  intro x y h
  rcases h with ⟨j, hsame | ⟨v, hv, hcr⟩⟩ | hsameC | ⟨⟨v, hv, hcr⟩, hnp⟩
  · exact Or.inl ⟨j, Or.inl ⟨hsame.1.symm, hsame.2.2, hsame.2.1⟩⟩
  · exact Or.inl ⟨j, Or.inr ⟨v, hv, crosses_symm hcr⟩⟩
  · exact Or.inr (Or.inl ⟨hsameC.1.symm, hsameC.2.2, hsameC.2.1⟩)
  · exact Or.inr (Or.inr ⟨⟨v, hv, crosses_symm hcr⟩, hnp.symm⟩)

/-- **Automatic `Window.keep` for `rightFanTag D`** (zero extra hypotheses!). -/
theorem rightFanTag_keep (D : RealConfigJointData) :
    ∀ x ∈ rightPoolOf D, ∀ y ∈ rightPoolOf D,
      rightFanTag D x y → rightFanTag D (D.g.f x) (D.g.f y) := by
  intro x hx y hy htag
  rcases htag with ⟨j, hsame | ⟨v, hv, hcr⟩⟩ | hsameC | ⟨_, hnp⟩
  · left
    refine ⟨j + 1, Or.inl ⟨?_, ?_, ?_⟩⟩
    · intro heq
      have hd : dist (D.g.f x) (D.g.f y) = 0 := by rw [heq, dist_self]
      rw [D.g.scale] at hd
      have hxy : dist x y = 0 := (mul_eq_zero.mp hd).resolve_left D.g.pos.ne'
      exact hsame.1 (dist_eq_zero.mp hxy)
    · rw [rightArc_Icc_eq_simIter D (j + 1)]
      have hxA := hsame.2.1
      rw [rightArc_Icc_eq_simIter D j] at hxA
      obtain ⟨w, hw, hw_eq⟩ := hxA
      refine ⟨w, hw, ?_⟩
      rw [simIter_succ, hw_eq, g_f_eq D]
    · rw [rightArc_Icc_eq_simIter D (j + 1)]
      have hyA := hsame.2.2
      rw [rightArc_Icc_eq_simIter D j] at hyA
      obtain ⟨w, hw, hw_eq⟩ := hyA
      refine ⟨w, hw, ?_⟩
      rw [simIter_succ, hw_eq, g_f_eq D]
  · left
    refine ⟨j + 1, Or.inr ⟨D.g.f v, ?_, ?_⟩⟩
    · rw [rightArc_Ioo_eq_simIter D (j + 1)]
      rw [rightArc_Ioo_eq_simIter D j] at hv
      obtain ⟨w, hw, hw_eq⟩ := hv
      refine ⟨w, hw, ?_⟩
      rw [simIter_succ, hw_eq, g_f_eq D]
    · have hapex : (D.F (.right (j + 1))).atAngle (D.apex (.right (j + 1))) =
          D.g.f ((D.F (.right j)).atAngle (D.apex (.right j))) := by
        rw [rightArc_apex_eq_simIter D (j + 1), rightArc_apex_eq_simIter D j, simIter_succ, g_f_eq D]
      rw [hapex]
      exact D.g.transverse hcr
  · exfalso
    obtain ⟨t, _, htx⟩ := hsameC.2.1
    have hdist : dist (0 : P) x = 1 := by
      have h0 : dist D.F_c.center x = D.F_c.r := by
        rw [← htx]; exact D.F_c.dist_center_atAngle t
      rwa [D.hc_center, D.hc_r] at h0
    exact not_mem_pool_of_on_center D hdist hx
  · exfalso
    rcases hnp with hnx | hny
    · exact hnx hx
    · exact hny hy

/-- **Automatic `Window.fan` (`rightFanTag D x y → Barrier T x y`) from `R12K`'s `Spokes`**. -/
theorem rightFanTag_barrier_of_spokes (D : RealConfigJointData) {T : ℕ → Mesh}
    (hsp : ∀ idx : RealConfigIdx, Spokes T (D.F idx) (D.l idx) (D.r idx) (D.apex idx)) :
    ∀ x y, rightFanTag D x y → Barrier T x y := by
  have hsame_bar : ∀ idx : RealConfigIdx, ∀ x y, SameArcPair D idx x y → Barrier T x y := by
    rintro idx x y ⟨hne, ⟨a, ha, rfl⟩, ⟨c, hc, rfl⟩⟩
    have hac : a ≠ c := fun h => hne (congrArg _ h)
    have hord := realArc_order D.g D.hX_pos D.hX_width D.hlr₀ D.hrd₀ D.hdl₀ idx
    exact fan_pair (hsp idx) hord.2.1 hord.2.2 ha hc hac
  have hcross_bar : ∀ idx : RealConfigIdx, ∀ x y, CrossesSpokePair D idx x y → Barrier T x y := by
    rintro idx x y ⟨_, ⟨t, ht, rfl⟩, hcr⟩
    let Rel : P → P → Prop := fun u v =>
      u = (D.F idx).atAngle (D.apex idx) ∧ v = (D.F idx).atAngle t
    refine block_barrier (F := Rel) ?_ ⟨_, _, ⟨rfl, rfl⟩, hcr⟩
    rintro a b ⟨rfl, rfl⟩
    exact hsp idx t ht
  intro x y htag
  rcases htag with ⟨j, hsame | hcr⟩ | hsameC | ⟨hcrC, _⟩
  · exact hsame_bar (.right j) x y hsame
  · exact hcross_bar (.right j) x y hcr
  · exact hsame_bar .center x y hsameC
  · exact hcross_bar .center x y hcrC

/-! ### Self-Similar Label Extension on `rightPoolOf D` (Eliminating Infinite-Layer `labels`) -/

/-- Any self-similar label satisfying `h (S x) - h E = k * (h x - h E)` on `rightPoolOf D`
    immediately satisfies `Window.labels`. -/
theorem labels_of_selfSimilar (D : RealConfigJointData) {h : P → ℝ}
    (hss : ∀ x ∈ rightPoolOf D, h (D.g.f x) - h D.E = D.k * (h x - h D.E)) :
    ∀ x ∈ rightPoolOf D, ∀ y ∈ rightPoolOf D,
      |h (D.g.f y) - h (D.g.f x)| = D.g.k * |h y - h x| := by
  intro x hx y hy
  have hx' := hss x hx
  have hy' := hss y hy
  have hdiff : h (D.g.f y) - h (D.g.f x) = D.k * (h y - h x) := by linarith
  rw [hdiff, abs_mul, abs_of_pos D.hk0, g_k_eq D]

/-- Unique self-similar extension of a single-layer template label `(h0, hE)` to `rightPoolOf D`
    (outside `rightPoolOf D`, falls back to `h_core`). -/
def extendRightLabel (D : RealConfigJointData)
    (h_core h0 : P → ℝ) (hE : ℝ) (z : P) : ℝ :=
  if hmem : ∃ j : ℕ, ∃ w ∈ D.T0, simIter D.E D.k j w = z then
    let j := Classical.choose hmem
    let w := Classical.choose (Classical.choose_spec hmem)
    hE + D.k ^ j * (h0 w - hE)
  else if z = D.E then
    hE
  else
    h_core z

/-- **Eliminating Infinite-Layer Label Conditions**:
    From ONLY two finite template-overlap compatibilities (`T0 ∩ S(T0)` and `T0 ∩ S^2(T0)`),
    `extendRightLabel D h_core h0 hE` satisfies exact self-similarity on ALL infinitely many
    layers `S^j(T0)` (`j : ℕ`) and therefore discharges `Window.labels` on all of `rightPoolOf D`! -/
theorem extendRightLabel_selfSimilar (D : RealConfigJointData)
    (h_core h0 : P → ℝ) (hE : ℝ)
    (hcompat1 : ∀ x ∈ D.T0, ∀ y ∈ D.T0, simIter D.E D.k 1 y = x →
      h0 x - hE = D.k * (h0 y - hE))
    (hcompat2 : ∀ x ∈ D.T0, ∀ y ∈ D.T0, simIter D.E D.k 2 y = x →
      h0 x - hE = D.k ^ 2 * (h0 y - hE)) :
    let h := extendRightLabel D h_core h0 hE
    (∀ j : ℕ, ∀ w ∈ D.T0, h (simIter D.E D.k j w) = hE + D.k ^ j * (h0 w - hE)) ∧
    h D.E = hE ∧
    (∀ x ∈ rightPoolOf D, h (D.g.f x) - h D.E = D.k * (h x - h D.E)) ∧
    (∀ x ∈ rightPoolOf D, ∀ y ∈ rightPoolOf D,
      |h (D.g.f y) - h (D.g.f x)| = D.g.k * |h y - h x|) := by
  intro h
  have hwell : ∀ a b : ℕ, ∀ x ∈ D.T0, ∀ y ∈ D.T0,
      simIter D.E D.k a x = simIter D.E D.k b y →
      D.k ^ a * (h0 x - hE) = D.k ^ b * (h0 y - hE) := by
    have hle_case : ∀ a b : ℕ, a ≤ b → ∀ x ∈ D.T0, ∀ y ∈ D.T0,
        simIter D.E D.k a x = simIter D.E D.k b y →
        D.k ^ a * (h0 x - hE) = D.k ^ b * (h0 y - hE) := by
      intro a b hab x hx y hy heq
      have hbd : ¬ a + 3 ≤ b := by
        intro hge3
        have hmem : simIter D.E D.k a x ∈
            (simIter D.E D.k a '' D.T0) ∩ (simIter D.E D.k b '' D.T0) :=
          ⟨⟨x, hx, rfl⟩, ⟨y, hy, heq.symm⟩⟩
        rw [simIter_T0_disjoint_ge3 D hge3] at hmem
        exact hmem
      have hcases : b = a ∨ b = a + 1 ∨ b = a + 2 := by omega
      rcases hcases with rfl | rfl | rfl
      · have hxy : x = y := simIter_injective D.E D.hk0 b heq
        rw [hxy]
      · have heq' : simIter D.E D.k a x = simIter D.E D.k a (simIter D.E D.k 1 y) := by
          rw [← simIter_add]; exact heq
        have hxy : x = simIter D.E D.k 1 y := simIter_injective D.E D.hk0 a heq'
        have hc := hcompat1 x hx y hy hxy.symm
        rw [hc, pow_succ]; ring
      · have heq' : simIter D.E D.k a x = simIter D.E D.k a (simIter D.E D.k 2 y) := by
          rw [← simIter_add]; exact heq
        have hxy : x = simIter D.E D.k 2 y := simIter_injective D.E D.hk0 a heq'
        have hc := hcompat2 x hx y hy hxy.symm
        rw [hc, pow_add]; ring
    intro a b x hx y hy heq
    rcases le_total a b with hab | hba
    · exact hle_case a b hab x hx y hy heq
    · exact (hle_case b a hba y hy x hx heq.symm).symm
  have heval : ∀ j : ℕ, ∀ w ∈ D.T0, h (simIter D.E D.k j w) = hE + D.k ^ j * (h0 w - hE) := by
    intro j w hw
    have hex : ∃ j' : ℕ, ∃ w' ∈ D.T0, simIter D.E D.k j' w' = simIter D.E D.k j w :=
      ⟨j, w, hw, rfl⟩
    dsimp only [h, extendRightLabel]
    rw [dite_eq_left hex]
    set j' := Classical.choose hex
    have hj' := Classical.choose_spec hex
    set w' := Classical.choose hj'
    obtain ⟨hw', heq⟩ := Classical.choose_spec hj'
    rw [hwell j' j w' hw' w hw heq]
  have hE_not_T : ¬ ∃ j : ℕ, ∃ w ∈ D.T0, simIter D.E D.k j w = D.E := by
    rintro ⟨j, w, hw, heq⟩
    have hd : dist D.E (simIter D.E D.k j w) = 0 := by rw [heq, dist_self]
    rw [simIter_dist_fix D.hk0.le] at hd
    have hpos : 0 < D.k ^ j * dist D.E w := by
      have hdw : 0 < dist D.E w := by linarith [D.hT0_min w hw, D.hm0]
      exact mul_pos (pow_pos D.hk0 j) hdw
    linarith
  have hE_val : h D.E = hE := by
    dsimp only [h, extendRightLabel]
    rw [dite_eq_right hE_not_T, ite_eq_left rfl]
  have hss : ∀ x ∈ rightPoolOf D, h (D.g.f x) - h D.E = D.k * (h x - h D.E) := by
    intro x hx
    rw [hE_val]
    rcases hx with hT | hxE
    · obtain ⟨j, ⟨w, hw, rfl⟩⟩ := mem_iUnion.mp hT
      rw [g_f_eq D, ← simIter_succ, heval (j + 1) w hw, heval j w hw, pow_succ]
      ring
    · rw [mem_singleton_iff] at hxE
      subst hxE
      rw [g_fix_E D, hE_val]
      ring
  exact ⟨heval, hE_val, hss, labels_of_selfSimilar D hss⟩

/-! ## Section 4: Actual `DT.Window` Construction from `R12K` -/

/-- **Main Theorem 4A (`DT.Window` constructor)**:
    Builds the actual right-arm `DT.Window D.K (right D.K) D.E D.m D.k T h` via `DT.radial`
    directly from `RealConfigJointData`, two-layer `FourGuards`, `R12K`'s `Spokes`, and `hlabels`. -/
def mkRightWindow (D : RealConfigJointData) {T : ℕ → Mesh} {h : P → ℝ}
    (fg : FourGuards (D.T0 ∪ simIter D.E D.k 1 '' D.T0) D.E D.m)
    (hsp : ∀ idx : RealConfigIdx, Spokes T (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (hlabels : ∀ x ∈ rightPoolOf D, ∀ y ∈ rightPoolOf D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|) :
    Window D.K (right D.K) D.E D.m D.k T h :=
  radial (tail_of_two_layer_guards D fg) (rightRepeat D) (pool_subset_K D) (pool_copies D)
    hlabels (rightFanTag D) (rightFanTag_keep D) (rightFanTag_barrier_of_spokes D hsp)

theorem mkRightWindow_level (D : RealConfigJointData) {T : ℕ → Mesh} {h : P → ℝ}
    (fg : FourGuards (D.T0 ∪ simIter D.E D.k 1 '' D.T0) D.E D.m)
    (hsp : ∀ idx : RealConfigIdx, Spokes T (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (hlabels : ∀ x ∈ rightPoolOf D, ∀ y ∈ rightPoolOf D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|) :
    (mkRightWindow D fg hsp hlabels).level = rightLevelOf D := rfl

theorem mkRightWindow_tag (D : RealConfigJointData) {T : ℕ → Mesh} {h : P → ℝ}
    (fg : FourGuards (D.T0 ∪ simIter D.E D.k 1 '' D.T0) D.E D.m)
    (hsp : ∀ idx : RealConfigIdx, Spokes T (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (hlabels : ∀ x ∈ rightPoolOf D, ∀ y ∈ rightPoolOf D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|) :
    (mkRightWindow D fg hsp hlabels).tag = rightFanTag D := rfl

theorem mkRightWindow_frontSet (D : RealConfigJointData) {T : ℕ → Mesh} {h : P → ℝ}
    (fg : FourGuards (D.T0 ∪ simIter D.E D.k 1 '' D.T0) D.E D.m)
    (hsp : ∀ idx : RealConfigIdx, Spokes T (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (hlabels : ∀ x ∈ rightPoolOf D, ∀ y ∈ rightPoolOf D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|) :
    (mkRightWindow D fg hsp hlabels).frontSet = D.K := rfl

theorem mkRightWindow_bodySet (D : RealConfigJointData) {T : ℕ → Mesh} {h : P → ℝ}
    (fg : FourGuards (D.T0 ∪ simIter D.E D.k 1 '' D.T0) D.E D.m)
    (hsp : ∀ idx : RealConfigIdx, Spokes T (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (hlabels : ∀ x ∈ rightPoolOf D, ∀ y ∈ rightPoolOf D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|) :
    (mkRightWindow D fg hsp hlabels).bodySet = rightPoolOf D := rfl

/-- **Main Theorem 4B (End-to-End `R12K` Template → Unified `T'` + `DT.Window`)**:
    Plugs `R12K.RealConfigJointData.joint_real_config_from_template` directly into `mkRightWindow`,
    producing ONE unified retriangulated mesh sequence `T'` and its actual right-arm `DT.Window`
    together with `Sample`, `ends`, and `Spokes`. (Explicitly keeps `R : DelaunayRealization`
    as an unproved input hypothesis.) -/
theorem mkRightWindow_from_R12K_template
    (D : RealConfigJointData)
    (A_core : SiteApprox D.Core) (A_T0 : SiteApprox D.T0)
    (depth : ℕ → ℕ) (hdepth_mono : Monotone depth) (hdepth_lim : Tendsto depth atTop atTop)
    (subdiv : ℕ → ℕ → ℕ) (hsub_mono : ∀ j, Monotone (fun n => subdiv n j))
    (minSub : ℕ → ℕ) (hminSub_lim : Tendsto minSub atTop atTop)
    (hminSub_le : ∀ n, ∀ j < depth n, minSub n ≤ subdiv n j)
    (hT0_err_anti : Antitone A_T0.err)
    (d_c : ℕ → ℕ) (hdc_lim : Tendsto d_c atTop atTop)
    (hsub_lim : ∀ j, Tendsto (fun n => subdiv n j) atTop atTop)
    (hCore_sub : ∀ n,
      arcFinset D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2) (d_c n) ⊆
        A_core.sites n ∪ (A_core.sites n).image mirrorX)
    (hCore_onB : ∀ n, ∀ z ∈ A_core.sites n,
      z ∈ insert zCorner (cArc D.X '' Icc 0 1) →
      z ∈ arcFinset D.F_c (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X) (3 * Real.pi / 2) (d_c n))
    (hT0_sub : ∀ m, arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m ⊆ A_T0.sites m)
    (hT0_onB : ∀ m, ∀ z ∈ A_T0.sites m, z ∈ arcTarget D.F₀ D.l₀ D.r₀ D.apex₀ →
      z ∈ arcFinset D.F₀ D.l₀ D.r₀ D.apex₀ m)
    (h0_Core_corners : ∀ z ∈ D.Core, dist D.F₀.center z = D.F₀.r →
      z ∈ arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h1_Core_corners : ∀ z ∈ D.Core, dist (simIter D.E D.k 1 D.F₀.center) z = D.k ^ 1 * D.F₀.r →
      z ∈ simIter D.E D.k 1 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h1_T0_corners : ∀ z ∈ D.T0, dist (simIter D.E D.k 1 D.F₀.center) z = D.k ^ 1 * D.F₀.r →
      z ∈ simIter D.E D.k 1 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (h2_T0_corners : ∀ z ∈ D.T0, dist (simIter D.E D.k 2 D.F₀.center) z = D.k ^ 2 * D.F₀.r →
      z ∈ simIter D.E D.k 2 '' arcCorners D.F₀ D.l₀ D.r₀ D.apex₀)
    (R : DelaunayRealization D.K
      (fullConfigSiteApprox A_core A_T0 D.E D.hk0 D.hk1
        D.hT0_max depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti))
    (fg : FourGuards (D.T0 ∪ simIter D.E D.k 1 '' D.T0) D.E D.m)
    (h : P → ℝ)
    (hlabels : ∀ x ∈ rightPoolOf D, ∀ y ∈ rightPoolOf D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|) :
    ∃ T' : ℕ → Mesh,
      (∀ n, ∀ z ∈ (T' n).sites, z ∈ D.K) ∧
      (∀ n, mirrorX D.E ∈ (T' n).sites ∧ D.E ∈ (T' n).sites) ∧
      Sample T' D.K ∧
      (∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx)) ∧
      Nonempty (Window D.K (right D.K) D.E D.m D.k T' h) := by
  obtain ⟨T', _, hsubK, hends, hsamp, hsp, _⟩ :=
    D.joint_real_config_from_template A_core A_T0 depth hdepth_mono hdepth_lim
      subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti d_c hdc_lim hsub_lim
      hCore_sub hCore_onB hT0_sub hT0_onB h0_Core_corners h1_Core_corners h1_T0_corners h2_T0_corners R
  exact ⟨T', hsubK, hends, hsamp, hsp, ⟨mkRightWindow D fg hsp hlabels⟩⟩

/-! ## Section 5: Actual `CoverageLedger.ShellRealization` from Single-Layer `Core` / `T0` -/

/-- **Single-layer atomic decomposition of `D.Core` (8 sets) and `D.T0` (12 sets)**.
    ZERO hypotheses on higher layers `j ≥ 1`! Only TWO single-layer radial inequalities:
    - `hb1_rad`: `12.5 * m ≤ dist E z ≤ 311 * m` on `b1` (actual: `[36.52 m, 43.99 m]`)
    - `hsmall_rad`: `dist E z ≤ 11.8 * m` on the 10 small `T0` components (actual: `≤ 5.52 m`) -/
structure TemplateDecomp (D : RealConfigJointData) where
  -- 8 Core components
  c : Set P
  b0 : Set P
  t0 : Set P
  rayZ : Set P
  rayC : Set P
  rayB : Set P
  rayT : Set P
  rayU : Set P
  -- 12 T0 components
  a0 : Set P
  b1 : Set P
  t1 : Set P
  rayW0 : Set P
  rayP0 : Set P
  rayR0 : Set P
  dot0 : Fin 6 → Set P
  -- Containment in Core and T0
  core_sub : c ⊆ D.Core ∧ b0 ⊆ D.Core ∧ t0 ⊆ D.Core ∧
    rayZ ⊆ D.Core ∧ rayC ⊆ D.Core ∧ rayB ⊆ D.Core ∧ rayT ⊆ D.Core ∧ rayU ⊆ D.Core
  core_cover : ∀ z ∈ D.Core,
    z ∈ c ∨ z ∈ b0 ∨ z ∈ t0 ∨ z ∈ rayZ ∨ z ∈ rayC ∨ z ∈ rayB ∨ z ∈ rayT ∨ z ∈ rayU
  T0_sub : a0 ⊆ D.T0 ∧ b1 ⊆ D.T0 ∧ t1 ⊆ D.T0 ∧
    rayW0 ⊆ D.T0 ∧ rayP0 ⊆ D.T0 ∧ rayR0 ⊆ D.T0 ∧ (∀ a : Fin 6, dot0 a ⊆ D.T0)
  T0_cover : ∀ w ∈ D.T0,
    w ∈ a0 ∨ w ∈ b1 ∨ w ∈ t1 ∨ w ∈ rayW0 ∨ w ∈ rayP0 ∨ w ∈ rayR0 ∨ (∃ a : Fin 6, w ∈ dot0 a)
  -- ONLY TWO single-layer finite radial bounds (zero hypotheses on j ≥ 1!)
  hb1_rad : ∀ z ∈ b1, 12.5 * D.m ≤ dist D.E z ∧ dist D.E z ≤ 311 * D.m
  hsmall_rad : ∀ z, (z ∈ t1 ∨ z ∈ rayW0 ∨ z ∈ rayP0 ∨ z ∈ rayR0 ∨ ∃ a : Fin 6, z ∈ dot0 a) →
    dist D.E z ≤ 11.8 * D.m

namespace TemplateDecomp

variable {D : RealConfigJointData} (TD : TemplateDecomp D)

/-- Helper: any small `T0` component (`dist ≤ 11.8 * m`) shifts strictly into `Level j` under `S^j`. -/
theorem small_simIter_mem_rightLevel (j : ℕ) {w : P}
    (hwT0 : w ∈ D.T0) (hsmall : dist D.E w ≤ 11.8 * D.m) :
    simIter D.E D.k j w ∈ rightLevelOf D j := by
  have hmemR : simIter D.E D.k j w ∈ right D.K :=
    pool_subset_right D (Or.inl (mem_iUnion.mpr ⟨j, ⟨w, hwT0, rfl⟩⟩))
  have hd : dist (simIter D.E D.k j w) D.E = D.k ^ j * dist D.E w := by
    rw [dist_comm, simIter_dist_fix D.hk0.le]
  refine ⟨hmemR, ?_, ?_⟩
  · rw [hd]
    have hlo : D.k ^ j * ((1.35 : ℝ) * D.m) ≤ D.k ^ j * dist D.E w :=
      mul_le_mul_of_nonneg_left (D.hT0_min w hwT0) (pow_nonneg D.hk0.le j)
    have hpos : 0 < D.m * D.k ^ j := mul_pos D.hm0 (pow_pos D.hk0 j)
    linarith
  · intro l hl
    rw [hd]
    have hpow : D.k ^ j ≤ D.k ^ l * D.k := by
      rw [← pow_succ]
      exact pow_le_pow_of_le_one D.hk0.le D.hk1.le (Nat.succ_le_of_lt hl)
    have hkl : 0 < D.k ^ l := pow_pos D.hk0 l
    have h1 : D.k ^ j * dist D.E w ≤ (D.k ^ l * D.k) * (11.8 * D.m) :=
      mul_le_mul hpow hsmall dist_nonneg (mul_nonneg hkl.le D.hk0.le)
    have h2 : D.k * (11.8 * D.m) < 0.038 * (11.8 * D.m) :=
      mul_lt_mul_of_pos_right D.hk_hi (by linarith [D.hm0])
    have h3 : 0.038 * (11.8 * D.m) < 0.45 * D.m := by linarith [D.hm0]
    have h4 : D.k ^ l * (D.k * (11.8 * D.m)) < D.k ^ l * (0.45 * D.m) :=
      mul_lt_mul_of_pos_left (lt_trans h2 h3) hkl
    linarith

/-- Helper: `S(b1)` (`b2`) lies 100% in `Level 0`. -/
theorem b1_simIter1_mem_rightLevel0 {w : P} (hw : w ∈ TD.b1) :
    simIter D.E D.k 1 w ∈ rightLevelOf D 0 := by
  have hwT0 : w ∈ D.T0 := TD.T0_sub.2.1 hw
  have hmemR : simIter D.E D.k 1 w ∈ right D.K :=
    pool_subset_right D (Or.inl (mem_iUnion.mpr ⟨1, ⟨w, hwT0, rfl⟩⟩))
  refine ⟨hmemR, ?_, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  rw [pow_zero, mul_one, dist_comm, simIter_dist_fix D.hk0.le, pow_one]
  have h1 : D.k * (12.5 * D.m) ≤ D.k * dist D.E w :=
    mul_le_mul_of_nonneg_left (TD.hb1_rad w hw).1 D.hk0.le
  have h2 : 0.036 * (12.5 * D.m) < D.k * (12.5 * D.m) :=
    mul_lt_mul_of_pos_right D.hk_lo (by linarith [D.hm0])
  linarith [D.hm0]

/-- Helper: for every `j ≥ 2`, `S^j(b1)` (`b_{j+1}`) lies 100% in `Level (j - 1)`. -/
theorem b1_simIter_mem_rightLevel_pred {j : ℕ} (hj : 2 ≤ j) {w : P} (hw : w ∈ TD.b1) :
    simIter D.E D.k j w ∈ rightLevelOf D (j - 1) := by
  have hwT0 : w ∈ D.T0 := TD.T0_sub.2.1 hw
  have hmemR : simIter D.E D.k j w ∈ right D.K :=
    pool_subset_right D (Or.inl (mem_iUnion.mpr ⟨j, ⟨w, hwT0, rfl⟩⟩))
  have hd : dist (simIter D.E D.k j w) D.E = D.k ^ j * dist D.E w := by
    rw [dist_comm, simIter_dist_fix D.hk0.le]
  have hkj : D.k ^ j = D.k ^ (j - 1) * D.k := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  refine ⟨hmemR, ?_, ?_⟩
  · rw [hd, hkj]
    have hkp : 0 < D.k ^ (j - 1) := pow_pos D.hk0 (j - 1)
    have h1 : D.k * (12.5 * D.m) ≤ D.k * dist D.E w :=
      mul_le_mul_of_nonneg_left (TD.hb1_rad w hw).1 D.hk0.le
    have h2 : 0.45 * D.m < D.k * (12.5 * D.m) := by nlinarith [D.hk_lo, D.hm0]
    have h3 : D.k ^ (j - 1) * (0.45 * D.m) < D.k ^ (j - 1) * (D.k * dist D.E w) :=
      mul_lt_mul_of_pos_left (lt_of_lt_of_le h2 h1) hkp
    linarith
  · intro l hl
    rw [hd]
    have hpow : D.k ^ j ≤ D.k ^ l * D.k ^ 2 := by
      rw [← pow_add]
      exact pow_le_pow_of_le_one D.hk0.le D.hk1.le (by omega)
    have hkl : 0 < D.k ^ l := pow_pos D.hk0 l
    have hk2 : D.k ^ 2 < (0.038 : ℝ) ^ 2 := by nlinarith [D.hk_lo, D.hk_hi]
    have h1 : D.k ^ j * dist D.E w ≤ (D.k ^ l * D.k ^ 2) * (311 * D.m) :=
      mul_le_mul hpow (TD.hb1_rad w hw).2 dist_nonneg (mul_nonneg hkl.le (pow_nonneg D.hk0.le 2))
    have h2 : D.k ^ 2 * (311 * D.m) < (0.038 : ℝ) ^ 2 * (311 * D.m) :=
      mul_lt_mul_of_pos_right hk2 (by linarith [D.hm0])
    have h3 : (0.038 : ℝ) ^ 2 * (311 * D.m) < 0.45 * D.m := by linarith [D.hm0]
    have h4 : D.k ^ l * (D.k ^ 2 * (311 * D.m)) < D.k ^ l * (0.45 * D.m) :=
      mul_lt_mul_of_pos_left (lt_trans h2 h3) hkl
    linarith

/-- Helper: distinct shells are pairwise disjoint. -/
private lemma rightLevel_disjoint {i j : ℕ} (hij : i ≠ j) {z : P}
    (hi : z ∈ rightLevelOf D i) (hj : z ∈ rightLevelOf D j) : False := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [hi.2.1, hj.2.2 i hlt]
  · linarith [hj.2.1, hi.2.2 j hgt]

/-- Exact 23-component realization of `Level 0` (`CoverageLedger.SiteL0`). -/
def R0 : SiteL0 → Set P
  | .c => TD.c
  | .b0 => TD.b0
  | .t0 => TD.t0
  | .a0 => TD.a0
  | .b1 => TD.b1
  | .t1 => TD.t1
  | .a1_L0 => (simIter D.E D.k 1 '' TD.a0) ∩ rightLevelOf D 0
  | .b2 => simIter D.E D.k 1 '' TD.b1
  | .a2_L0 => (simIter D.E D.k 2 '' TD.a0) ∩ rightLevelOf D 0
  | .Z => TD.rayZ
  | .C => TD.rayC
  | .B => TD.rayB
  | .T => TD.rayT
  | .U => TD.rayU
  | .W0 => TD.rayW0
  | .P0 => TD.rayP0
  | .R0 => TD.rayR0
  | .D00 => TD.dot0 ⟨0, by omega⟩
  | .D01 => TD.dot0 ⟨1, by omega⟩
  | .D02 => TD.dot0 ⟨2, by omega⟩
  | .D03 => TD.dot0 ⟨3, by omega⟩
  | .D04 => TD.dot0 ⟨4, by omega⟩
  | .D05 => TD.dot0 ⟨5, by omega⟩

/-- Exact 14-component realization of `Level 1` (`CoverageLedger.SiteP`). -/
def R1 : SiteP → Set P
  | .a_tail => (simIter D.E D.k 1 '' TD.a0) ∩ rightLevelOf D 1
  | .t_next => simIter D.E D.k 1 '' TD.t1
  | .a_mid => (simIter D.E D.k 2 '' TD.a0) ∩ rightLevelOf D 1
  | .b_next2 => simIter D.E D.k 2 '' TD.b1
  | .a_head => (simIter D.E D.k 3 '' TD.a0) ∩ rightLevelOf D 1
  | .W => simIter D.E D.k 1 '' TD.rayW0
  | .P => simIter D.E D.k 1 '' TD.rayP0
  | .R => simIter D.E D.k 1 '' TD.rayR0
  | .D0 => simIter D.E D.k 1 '' TD.dot0 ⟨0, by omega⟩
  | .D1 => simIter D.E D.k 1 '' TD.dot0 ⟨1, by omega⟩
  | .D2 => simIter D.E D.k 1 '' TD.dot0 ⟨2, by omega⟩
  | .D3 => simIter D.E D.k 1 '' TD.dot0 ⟨3, by omega⟩
  | .D4 => simIter D.E D.k 1 '' TD.dot0 ⟨4, by omega⟩
  | .D5 => simIter D.E D.k 1 '' TD.dot0 ⟨5, by omega⟩

/-- Exact 14-component realization of `Level 2`: literally `D.g.f '' R1 s`. -/
def R2 (s : SiteP) : Set P := D.g.f '' TD.R1 s

theorem R0_subset_level0 (s : SiteL0) : TD.R0 s ⊆ rightLevelOf D 0 := by
  cases s with
  | c => exact TD.core_sub.1.trans (core_subset_rightLevel0 D)
  | b0 => exact TD.core_sub.2.1.trans (core_subset_rightLevel0 D)
  | t0 => exact TD.core_sub.2.2.1.trans (core_subset_rightLevel0 D)
  | Z => exact TD.core_sub.2.2.2.1.trans (core_subset_rightLevel0 D)
  | C => exact TD.core_sub.2.2.2.2.1.trans (core_subset_rightLevel0 D)
  | B => exact TD.core_sub.2.2.2.2.2.1.trans (core_subset_rightLevel0 D)
  | T => exact TD.core_sub.2.2.2.2.2.2.1.trans (core_subset_rightLevel0 D)
  | U => exact TD.core_sub.2.2.2.2.2.2.2.trans (core_subset_rightLevel0 D)
  | a0 => exact TD.T0_sub.1.trans (T0_subset_rightLevel0 D)
  | b1 => exact TD.T0_sub.2.1.trans (T0_subset_rightLevel0 D)
  | t1 => exact TD.T0_sub.2.2.1.trans (T0_subset_rightLevel0 D)
  | W0 => exact TD.T0_sub.2.2.2.1.trans (T0_subset_rightLevel0 D)
  | P0 => exact TD.T0_sub.2.2.2.2.1.trans (T0_subset_rightLevel0 D)
  | R0 => exact TD.T0_sub.2.2.2.2.2.1.trans (T0_subset_rightLevel0 D)
  | D00 => exact (TD.T0_sub.2.2.2.2.2.2 ⟨0, by omega⟩).trans (T0_subset_rightLevel0 D)
  | D01 => exact (TD.T0_sub.2.2.2.2.2.2 ⟨1, by omega⟩).trans (T0_subset_rightLevel0 D)
  | D02 => exact (TD.T0_sub.2.2.2.2.2.2 ⟨2, by omega⟩).trans (T0_subset_rightLevel0 D)
  | D03 => exact (TD.T0_sub.2.2.2.2.2.2 ⟨3, by omega⟩).trans (T0_subset_rightLevel0 D)
  | D04 => exact (TD.T0_sub.2.2.2.2.2.2 ⟨4, by omega⟩).trans (T0_subset_rightLevel0 D)
  | D05 => exact (TD.T0_sub.2.2.2.2.2.2 ⟨5, by omega⟩).trans (T0_subset_rightLevel0 D)
  | a1_L0 => exact Set.inter_subset_right
  | a2_L0 => exact Set.inter_subset_right
  | b2 =>
    rintro _ ⟨w, hw, rfl⟩
    exact TD.b1_simIter1_mem_rightLevel0 hw

theorem R1_subset_level1 (s : SiteP) : TD.R1 s ⊆ rightLevelOf D 1 := by
  cases s with
  | a_tail => exact Set.inter_subset_right
  | a_mid => exact Set.inter_subset_right
  | a_head => exact Set.inter_subset_right
  | t_next =>
    rintro _ ⟨w, hw, rfl⟩
    exact small_simIter_mem_rightLevel 1 (TD.T0_sub.2.2.1 hw) (TD.hsmall_rad w (Or.inl hw))
  | b_next2 =>
    rintro _ ⟨w, hw, rfl⟩
    exact TD.b1_simIter_mem_rightLevel_pred (j := 2) (by omega) hw
  | W =>
    rintro _ ⟨w, hw, rfl⟩
    exact small_simIter_mem_rightLevel 1 (TD.T0_sub.2.2.2.1 hw)
      (TD.hsmall_rad w (Or.inr (Or.inl hw)))
  | P =>
    rintro _ ⟨w, hw, rfl⟩
    exact small_simIter_mem_rightLevel 1 (TD.T0_sub.2.2.2.2.1 hw)
      (TD.hsmall_rad w (Or.inr (Or.inr (Or.inl hw))))
  | R =>
    rintro _ ⟨w, hw, rfl⟩
    exact small_simIter_mem_rightLevel 1 (TD.T0_sub.2.2.2.2.2.1 hw)
      (TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inl hw)))))
  | D0 =>
    rintro _ ⟨w, hw, rfl⟩
    exact small_simIter_mem_rightLevel 1 (TD.T0_sub.2.2.2.2.2.2 ⟨0, by omega⟩ hw)
      (TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨0, by omega⟩, hw⟩)))))
  | D1 =>
    rintro _ ⟨w, hw, rfl⟩
    exact small_simIter_mem_rightLevel 1 (TD.T0_sub.2.2.2.2.2.2 ⟨1, by omega⟩ hw)
      (TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨1, by omega⟩, hw⟩)))))
  | D2 =>
    rintro _ ⟨w, hw, rfl⟩
    exact small_simIter_mem_rightLevel 1 (TD.T0_sub.2.2.2.2.2.2 ⟨2, by omega⟩ hw)
      (TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨2, by omega⟩, hw⟩)))))
  | D3 =>
    rintro _ ⟨w, hw, rfl⟩
    exact small_simIter_mem_rightLevel 1 (TD.T0_sub.2.2.2.2.2.2 ⟨3, by omega⟩ hw)
      (TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨3, by omega⟩, hw⟩)))))
  | D4 =>
    rintro _ ⟨w, hw, rfl⟩
    exact small_simIter_mem_rightLevel 1 (TD.T0_sub.2.2.2.2.2.2 ⟨4, by omega⟩ hw)
      (TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨4, by omega⟩, hw⟩)))))
  | D5 =>
    rintro _ ⟨w, hw, rfl⟩
    exact small_simIter_mem_rightLevel 1 (TD.T0_sub.2.2.2.2.2.2 ⟨5, by omega⟩ hw)
      (TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨5, by omega⟩, hw⟩)))))

theorem R2_subset_level2 (s : SiteP) : TD.R2 s ⊆ rightLevelOf D 2 := by
  rw [rightLevel_succ_eq_image D (i := 1) le_rfl]
  exact Set.image_mono (TD.R1_subset_level1 s)

/-- Exact `core` / `pool` alignment with `CoverageLedger.SiteL0.inPool`. -/
theorem R0_core_pool_align (s : SiteL0) :
    (s.inPool = false → TD.R0 s ⊆ D.Core) ∧ (s.inPool = true → TD.R0 s ⊆ rightPoolOf D) := by
  have hT0_pool : D.T0 ⊆ rightPoolOf D := fun w hw =>
    Or.inl (mem_iUnion.mpr ⟨0, ⟨w, hw, simIter_zero _ _ _⟩⟩)
  have hS1_pool : simIter D.E D.k 1 '' D.T0 ⊆ rightPoolOf D := fun _ hw =>
    Or.inl (mem_iUnion.mpr ⟨1, hw⟩)
  have hS2_pool : simIter D.E D.k 2 '' D.T0 ⊆ rightPoolOf D := fun _ hw =>
    Or.inl (mem_iUnion.mpr ⟨2, hw⟩)
  cases s with
  | c => exact ⟨fun _ => TD.core_sub.1, fun h => by simp [SiteL0.inPool] at h⟩
  | b0 => exact ⟨fun _ => TD.core_sub.2.1, fun h => by simp [SiteL0.inPool] at h⟩
  | t0 => exact ⟨fun _ => TD.core_sub.2.2.1, fun h => by simp [SiteL0.inPool] at h⟩
  | Z => exact ⟨fun _ => TD.core_sub.2.2.2.1, fun h => by simp [SiteL0.inPool] at h⟩
  | C => exact ⟨fun _ => TD.core_sub.2.2.2.2.1, fun h => by simp [SiteL0.inPool] at h⟩
  | B => exact ⟨fun _ => TD.core_sub.2.2.2.2.2.1, fun h => by simp [SiteL0.inPool] at h⟩
  | T => exact ⟨fun _ => TD.core_sub.2.2.2.2.2.2.1, fun h => by simp [SiteL0.inPool] at h⟩
  | U => exact ⟨fun _ => TD.core_sub.2.2.2.2.2.2.2, fun h => by simp [SiteL0.inPool] at h⟩
  | a0 => exact ⟨fun h => by simp [SiteL0.inPool] at h, fun _ => TD.T0_sub.1.trans hT0_pool⟩
  | b1 => exact ⟨fun h => by simp [SiteL0.inPool] at h, fun _ => TD.T0_sub.2.1.trans hT0_pool⟩
  | t1 => exact ⟨fun h => by simp [SiteL0.inPool] at h, fun _ => TD.T0_sub.2.2.1.trans hT0_pool⟩
  | W0 => exact ⟨fun h => by simp [SiteL0.inPool] at h, fun _ => TD.T0_sub.2.2.2.1.trans hT0_pool⟩
  | P0 => exact ⟨fun h => by simp [SiteL0.inPool] at h, fun _ => TD.T0_sub.2.2.2.2.1.trans hT0_pool⟩
  | R0 => exact ⟨fun h => by simp [SiteL0.inPool] at h, fun _ => TD.T0_sub.2.2.2.2.2.1.trans hT0_pool⟩
  | D00 => exact ⟨fun h => by simp [SiteL0.inPool] at h,
      fun _ => (TD.T0_sub.2.2.2.2.2.2 ⟨0, by omega⟩).trans hT0_pool⟩
  | D01 => exact ⟨fun h => by simp [SiteL0.inPool] at h,
      fun _ => (TD.T0_sub.2.2.2.2.2.2 ⟨1, by omega⟩).trans hT0_pool⟩
  | D02 => exact ⟨fun h => by simp [SiteL0.inPool] at h,
      fun _ => (TD.T0_sub.2.2.2.2.2.2 ⟨2, by omega⟩).trans hT0_pool⟩
  | D03 => exact ⟨fun h => by simp [SiteL0.inPool] at h,
      fun _ => (TD.T0_sub.2.2.2.2.2.2 ⟨3, by omega⟩).trans hT0_pool⟩
  | D04 => exact ⟨fun h => by simp [SiteL0.inPool] at h,
      fun _ => (TD.T0_sub.2.2.2.2.2.2 ⟨4, by omega⟩).trans hT0_pool⟩
  | D05 => exact ⟨fun h => by simp [SiteL0.inPool] at h,
      fun _ => (TD.T0_sub.2.2.2.2.2.2 ⟨5, by omega⟩).trans hT0_pool⟩
  | a1_L0 => exact ⟨fun h => by simp [SiteL0.inPool] at h,
      fun _ => Set.inter_subset_left.trans ((Set.image_mono TD.T0_sub.1).trans hS1_pool)⟩
  | b2 => exact ⟨fun h => by simp [SiteL0.inPool] at h,
      fun _ => (Set.image_mono TD.T0_sub.2.1).trans hS1_pool⟩
  | a2_L0 => exact ⟨fun h => by simp [SiteL0.inPool] at h,
      fun _ => Set.inter_subset_left.trans ((Set.image_mono TD.T0_sub.1).trans hS2_pool)⟩

theorem R1_subset_pool (s : SiteP) : TD.R1 s ⊆ rightPoolOf D :=
  (TD.R1_subset_level1 s).trans (rightLevel_inner D le_rfl)

theorem R2_subset_pool (s : SiteP) : TD.R2 s ⊆ rightPoolOf D :=
  (TD.R2_subset_level2 s).trans (rightLevel_inner D (by omega))

/-- **Cover theorem for `Level 0`** (eliminating all `j ≥ 3` and all small components at `j = 1, 2`). -/
theorem cover0 : ∀ p ∈ rightLevelOf D 0, ∃ s : SiteL0, p ∈ TD.R0 s := by
  intro p hp
  have hfin := rightLevel0_subset_finite_layers D hp
  rcases hfin with ((hcore | hT0) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
  · rcases TD.core_cover p hcore with h | h | h | h | h | h | h | h
    · exact ⟨.c, h⟩
    · exact ⟨.b0, h⟩
    · exact ⟨.t0, h⟩
    · exact ⟨.Z, h⟩
    · exact ⟨.C, h⟩
    · exact ⟨.B, h⟩
    · exact ⟨.T, h⟩
    · exact ⟨.U, h⟩
  · rcases TD.T0_cover p hT0 with h | h | h | h | h | h | ⟨a, ha⟩
    · exact ⟨.a0, h⟩
    · exact ⟨.b1, h⟩
    · exact ⟨.t1, h⟩
    · exact ⟨.W0, h⟩
    · exact ⟨.P0, h⟩
    · exact ⟨.R0, h⟩
    · fin_cases a
      · exact ⟨.D00, ha⟩
      · exact ⟨.D01, ha⟩
      · exact ⟨.D02, ha⟩
      · exact ⟨.D03, ha⟩
      · exact ⟨.D04, ha⟩
      · exact ⟨.D05, ha⟩
  · -- `p = S(w)` with `w ∈ T0` and `p ∈ Level 0`
    rcases TD.T0_cover w hw with h | h | h | h | h | h | ⟨a, ha⟩
    · exact ⟨.a1_L0, ⟨w, h, rfl⟩, hp⟩
    · exact ⟨.b2, ⟨w, h, rfl⟩⟩
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 1 hw (TD.hsmall_rad w (Or.inl h)))).elim
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 1 hw (TD.hsmall_rad w (Or.inr (Or.inl h))))).elim
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 1 hw (TD.hsmall_rad w (Or.inr (Or.inr (Or.inl h)))))).elim
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 1 hw (TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inl h))))))).elim
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 1 hw (TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha⟩))))))).elim
  · -- `p = S^2(w)` with `w ∈ T0` and `p ∈ Level 0`
    rcases TD.T0_cover w hw with h | h | h | h | h | h | ⟨a, ha⟩
    · exact ⟨.a2_L0, ⟨w, h, rfl⟩, hp⟩
    · exact (rightLevel_disjoint (by omega) hp
        (TD.b1_simIter_mem_rightLevel_pred (j := 2) (by omega) h)).elim
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 2 hw (TD.hsmall_rad w (Or.inl h)))).elim
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 2 hw (TD.hsmall_rad w (Or.inr (Or.inl h))))).elim
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 2 hw (TD.hsmall_rad w (Or.inr (Or.inr (Or.inl h)))))).elim
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 2 hw (TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inl h))))))).elim
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 2 hw (TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha⟩))))))).elim

/-- **Cover theorem for `Level 1`** (eliminating `Core`, `T0`, `j ≥ 4`, and non-matching components). -/
theorem cover1 : ∀ p ∈ rightLevelOf D 1, ∃ s : SiteP, p ∈ TD.R1 s := by
  intro p hp
  have hfin := rightLevel_pos_subset_three_layers D (i := 1) le_rfl hp
  rcases hfin with (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩
  · -- `p = S^1(w)` in `Level 1`
    rcases TD.T0_cover w hw with h | h | h | h | h | h | ⟨a, ha⟩
    · exact ⟨.a_tail, ⟨w, h, rfl⟩, hp⟩
    · exact (rightLevel_disjoint (by omega) hp (TD.b1_simIter1_mem_rightLevel0 h)).elim
    · exact ⟨.t_next, ⟨w, h, rfl⟩⟩
    · exact ⟨.W, ⟨w, h, rfl⟩⟩
    · exact ⟨.P, ⟨w, h, rfl⟩⟩
    · exact ⟨.R, ⟨w, h, rfl⟩⟩
    · fin_cases a
      · exact ⟨.D0, ⟨w, ha, rfl⟩⟩
      · exact ⟨.D1, ⟨w, ha, rfl⟩⟩
      · exact ⟨.D2, ⟨w, ha, rfl⟩⟩
      · exact ⟨.D3, ⟨w, ha, rfl⟩⟩
      · exact ⟨.D4, ⟨w, ha, rfl⟩⟩
      · exact ⟨.D5, ⟨w, ha, rfl⟩⟩
  · -- `p = S^2(w)` in `Level 1`
    rcases TD.T0_cover w hw with h | h | h | h | h | h | ⟨a, ha⟩
    · exact ⟨.a_mid, ⟨w, h, rfl⟩, hp⟩
    · exact ⟨.b_next2, ⟨w, h, rfl⟩⟩
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 2 hw (TD.hsmall_rad w (Or.inl h)))).elim
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 2 hw (TD.hsmall_rad w (Or.inr (Or.inl h))))).elim
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 2 hw (TD.hsmall_rad w (Or.inr (Or.inr (Or.inl h)))))).elim
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 2 hw (TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inl h))))))).elim
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 2 hw (TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha⟩))))))).elim
  · -- `p = S^3(w)` in `Level 1`
    rcases TD.T0_cover w hw with h | h | h | h | h | h | ⟨a, ha⟩
    · exact ⟨.a_head, ⟨w, h, rfl⟩, hp⟩
    · exact (rightLevel_disjoint (by omega) hp
        (TD.b1_simIter_mem_rightLevel_pred (j := 3) (by omega) h)).elim
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 3 hw (TD.hsmall_rad w (Or.inl h)))).elim
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 3 hw (TD.hsmall_rad w (Or.inr (Or.inl h))))).elim
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 3 hw (TD.hsmall_rad w (Or.inr (Or.inr (Or.inl h)))))).elim
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 3 hw (TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inl h))))))).elim
    · exact (rightLevel_disjoint (by omega) hp
        (small_simIter_mem_rightLevel 3 hw (TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, ha⟩))))))).elim

/-- **Cover theorem for `Level 2`** (immediate from `rightLevel_succ_eq_image` + `cover1`). -/
theorem cover2 : ∀ p ∈ rightLevelOf D 2, ∃ s : SiteP, p ∈ TD.R2 s := by
  intro p hp
  rw [rightLevel_succ_eq_image D (i := 1) le_rfl] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  obtain ⟨s, hs⟩ := TD.cover1 q hq
  exact ⟨s, ⟨q, hs, rfl⟩⟩

/-- **Main Theorem 5A (`CoverageLedger.ShellRealization`)**:
    Instantiates `CoverageLedger.ShellRealization` for `mkRightWindow D fg hsp hlabels`. -/
def mkShellRealization {T : ℕ → Mesh} {h : P → ℝ}
    (fg : FourGuards (D.T0 ∪ simIter D.E D.k 1 '' D.T0) D.E D.m)
    (hsp : ∀ idx : RealConfigIdx, Spokes T (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (hlabels : ∀ x ∈ rightPoolOf D, ∀ y ∈ rightPoolOf D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|) :
    ShellRealization (mkRightWindow D fg hsp hlabels) where
  R0 := TD.R0
  R1 := TD.R1
  R2 := TD.R2
  cover0 := TD.cover0
  cover1 := TD.cover1
  cover2 := TD.cover2

/-! ### Exact `S`-Preimage Map (`SiteP → SiteL0 ∩ pool`) & Block `11/12` Elimination -/

/-- Canonical `SiteL0` preimage of each periodic component `s : SiteP` under `S = D.g.f`. -/
def preL1 : SiteP → SiteL0
  | .a_tail => .a0
  | .t_next => .t1
  | .a_mid => .a1_L0
  | .b_next2 => .b2
  | .a_head => .a2_L0
  | .W => .W0
  | .P => .P0
  | .R => .R0
  | .D0 => .D00
  | .D1 => .D01
  | .D2 => .D02
  | .D3 => .D03
  | .D4 => .D04
  | .D5 => .D05

theorem preL1_inPool (s : SiteP) : (preL1 s).inPool = true := by
  cases s <;> rfl

/-- Exact `Level 0 ∩ pool` preimage slice of `R1 s`: `{x ∈ R0 (preL1 s) | D.g.f x ∈ rightLevelOf D 1}`. -/
def preSlice0 (s : SiteP) : Set P :=
  {x ∈ TD.R0 (preL1 s) | D.g.f x ∈ rightLevelOf D 1}

theorem preSlice0_subset_R0 (s : SiteP) : TD.preSlice0 s ⊆ TD.R0 (preL1 s) :=
  fun _ hx => hx.1

theorem preSlice0_subset_pool (s : SiteP) : TD.preSlice0 s ⊆ rightPoolOf D :=
  (TD.preSlice0_subset_R0 s).trans ((TD.R0_core_pool_align (preL1 s)).2 (preL1_inPool s))

/-- **Exact `S`-Image Identity for `Level 1`**: `R1 s = D.g.f '' preSlice0 s` for EVERY `s : SiteP`! -/
theorem R1_eq_image_preSlice0 (s : SiteP) :
    TD.R1 s = D.g.f '' TD.preSlice0 s := by
  have hg1 : ∀ w : P, D.g.f w = simIter D.E D.k 1 w := fun w => by
    rw [g_f_eq D, simIter_succ, simIter_zero]
  have hpush_a : ∀ j : ℕ, ∀ z,
      z ∈ (simIter D.E D.k (j + 1) '' TD.a0) ∩ rightLevelOf D 1 →
      ∃ u ∈ (simIter D.E D.k j '' TD.a0) ∩ rightLevelOf D 0, D.g.f u = z := by
    rintro j z ⟨⟨w, hw, rfl⟩, hz1⟩
    refine ⟨simIter D.E D.k j w, ⟨⟨w, hw, rfl⟩, ?_⟩, by rw [g_f_eq D, ← simIter_succ]⟩
    have hmemR : simIter D.E D.k j w ∈ right D.K :=
      pool_subset_right D (Or.inl (mem_iUnion.mpr ⟨j, ⟨w, TD.T0_sub.1 hw, rfl⟩⟩))
    refine ⟨hmemR, ?_, fun l hl => (Nat.not_lt_zero l hl).elim⟩
    rw [pow_zero, mul_one]
    have hge1 := hz1.2.1
    rw [pow_one, dist_comm, simIter_dist_fix D.hk0.le, pow_succ] at hge1
    rw [dist_comm, simIter_dist_fix D.hk0.le]
    have h1 : D.k * (0.45 * D.m) ≤ D.k * (D.k ^ j * dist D.E w) := by linarith
    exact le_of_mul_le_mul_left h1 D.hk0
  have hsmall_img : ∀ A : Set P, A ⊆ D.T0 → (∀ w ∈ A, dist D.E w ≤ 11.8 * D.m) →
      simIter D.E D.k 1 '' A = D.g.f '' {x ∈ A | D.g.f x ∈ rightLevelOf D 1} := by
    intro A hA hrad
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨w, ⟨hw, ?_⟩, hg1 w⟩
      rw [hg1 w]
      exact small_simIter_mem_rightLevel 1 (hA hw) (hrad w hw)
    · rintro ⟨w, ⟨hw, _⟩, rfl⟩
      exact ⟨w, hw, (hg1 w).symm⟩
  cases s with
  | a_tail =>
    ext z; constructor
    · intro hz
      obtain ⟨u, ⟨⟨w, hw, rfl⟩, _⟩, rfl⟩ := hpush_a 0 z hz
      rw [simIter_zero] at hz ⊢
      exact ⟨w, ⟨hw, hz.2⟩, rfl⟩
    · rintro ⟨w, ⟨hw, h1⟩, rfl⟩
      exact ⟨⟨w, hw, (hg1 w).symm⟩, h1⟩
  | a_mid =>
    ext z; constructor
    · intro hz
      obtain ⟨u, ⟨hu, hu0⟩, rfl⟩ := hpush_a 1 z hz
      exact ⟨u, ⟨⟨hu, hu0⟩, hz.2⟩, rfl⟩
    · rintro ⟨u, ⟨⟨⟨w, hw, rfl⟩, _⟩, h1⟩, rfl⟩
      exact ⟨⟨w, hw, by rw [g_f_eq D, ← simIter_succ]⟩, h1⟩
  | a_head =>
    ext z; constructor
    · intro hz
      obtain ⟨u, ⟨hu, hu0⟩, rfl⟩ := hpush_a 2 z hz
      exact ⟨u, ⟨⟨hu, hu0⟩, hz.2⟩, rfl⟩
    · rintro ⟨u, ⟨⟨⟨w, hw, rfl⟩, _⟩, h1⟩, rfl⟩
      exact ⟨⟨w, hw, by rw [g_f_eq D, ← simIter_succ]⟩, h1⟩
  | b_next2 =>
    ext z; constructor
    · rintro ⟨w, hw, rfl⟩
      refine ⟨simIter D.E D.k 1 w, ⟨⟨w, hw, rfl⟩, ?_⟩, by rw [g_f_eq D, ← simIter_succ]⟩
      rw [g_f_eq D, ← simIter_succ]
      exact TD.b1_simIter_mem_rightLevel_pred (j := 2) (by omega) hw
    · rintro ⟨_, ⟨⟨w, hw, rfl⟩, _⟩, rfl⟩
      exact ⟨w, hw, by rw [g_f_eq D, ← simIter_succ]⟩
  | t_next => exact hsmall_img TD.t1 TD.T0_sub.2.2.1 (fun w hw => TD.hsmall_rad w (Or.inl hw))
  | W => exact hsmall_img TD.rayW0 TD.T0_sub.2.2.2.1 (fun w hw => TD.hsmall_rad w (Or.inr (Or.inl hw)))
  | P =>
    exact hsmall_img TD.rayP0 TD.T0_sub.2.2.2.2.1
      (fun w hw => TD.hsmall_rad w (Or.inr (Or.inr (Or.inl hw))))
  | R =>
    exact hsmall_img TD.rayR0 TD.T0_sub.2.2.2.2.2.1
      (fun w hw => TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inl hw)))))
  | D0 =>
    exact hsmall_img (TD.dot0 ⟨0, by omega⟩) (TD.T0_sub.2.2.2.2.2.2 ⟨0, by omega⟩)
      (fun w hw => TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨0, by omega⟩, hw⟩)))))
  | D1 =>
    exact hsmall_img (TD.dot0 ⟨1, by omega⟩) (TD.T0_sub.2.2.2.2.2.2 ⟨1, by omega⟩)
      (fun w hw => TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨1, by omega⟩, hw⟩)))))
  | D2 =>
    exact hsmall_img (TD.dot0 ⟨2, by omega⟩) (TD.T0_sub.2.2.2.2.2.2 ⟨2, by omega⟩)
      (fun w hw => TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨2, by omega⟩, hw⟩)))))
  | D3 =>
    exact hsmall_img (TD.dot0 ⟨3, by omega⟩) (TD.T0_sub.2.2.2.2.2.2 ⟨3, by omega⟩)
      (fun w hw => TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨3, by omega⟩, hw⟩)))))
  | D4 =>
    exact hsmall_img (TD.dot0 ⟨4, by omega⟩) (TD.T0_sub.2.2.2.2.2.2 ⟨4, by omega⟩)
      (fun w hw => TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨4, by omega⟩, hw⟩)))))
  | D5 =>
    exact hsmall_img (TD.dot0 ⟨5, by omega⟩) (TD.T0_sub.2.2.2.2.2.2 ⟨5, by omega⟩)
      (fun w hw => TD.hsmall_rad w (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨5, by omega⟩, hw⟩)))))

/-- Pullback of `CellOK` under `D.g.f` on `rightPoolOf D`. -/
theorem pull_cellOK_pool {h : P → ℝ}
    (hlabels : ∀ x ∈ rightPoolOf D, ∀ y ∈ rightPoolOf D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|)
    {A B : Set P} (hA : A ⊆ rightPoolOf D) (hB : B ⊆ rightPoolOf D)
    (hc : CellOK (rightPoolOf D) (rightFanTag D) h A B) :
    CellOK (rightPoolOf D) (rightFanTag D) h (D.g.f '' A) (D.g.f '' B) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ s v supp gap
  obtain ⟨b, w, supp'⟩ := pull D.g (pool_copies D) supp
  rw [hlabels x (hA hx) y (hB hy), D.g.scale, g_k_eq D] at gap
  have gap' : dist x y < |h y - h x| := lt_of_mul_lt_mul_left gap D.hk0.le
  exact rightFanTag_keep D x (hA hx) y (hB hy) (hc x hx y hy b w supp' gap')

/-- **Main Theorem 5B (`CoverageLedger` + Block `11/12` Elimination on Actual `Window`)**:
    Proves `W.Adjacent` from ONLY blocks `00` (276 cells) and `01` (322 cells) — where
    the `preSlice0 × preSlice0` and `preSlice0 × R1` sub-slices use `rightPoolOf D` witnesses —
    AUTOMATICALLY eliminating ALL 301 cells in blocks `11` (105) and `12` (196)! -/
theorem adjacent_of_00_01_pool_ledger {T : ℕ → Mesh} {h : P → ℝ}
    (fg : FourGuards (D.T0 ∪ simIter D.E D.k 1 '' D.T0) D.E D.m)
    (hsp : ∀ idx : RealConfigIdx, Spokes T (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (hlabels : ∀ x ∈ rightPoolOf D, ∀ y ∈ rightPoolOf D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|)
    (h00 : ∀ p ∈ pairs00, ∀ c : PairClass, classify00 p.1 p.2 = c →
      CellOK D.K (rightFanTag D) h (TD.R0 p.1) (TD.R0 p.2))
    (h01 : ∀ p ∈ pairs01, ∀ c : PairClass, classify01 p.1 p.2 = c →
      CellOK D.K (rightFanTag D) h (TD.R0 p.1) (TD.R1 p.2))
    (h00_pool : ∀ p ∈ pairs11,
      CellOK (rightPoolOf D) (rightFanTag D) h (TD.preSlice0 p.1) (TD.preSlice0 p.2))
    (h01_pool : ∀ p ∈ pairs12,
      CellOK (rightPoolOf D) (rightFanTag D) h (TD.preSlice0 p.1) (TD.R1 p.2)) :
    (mkRightWindow D fg hsp hlabels).Adjacent := by
  let W := mkRightWindow D fg hsp hlabels
  let S := TD.mkShellRealization fg hsp hlabels
  refine adjacent_of_exhaustive_ledger W S (rightFanTag_symm D) h00 h01 ?_ ?_
  · intro p hp _ _
    change CellOK (rightPoolOf D) (rightFanTag D) h (TD.R1 p.1) (TD.R1 p.2)
    rw [TD.R1_eq_image_preSlice0 p.1, TD.R1_eq_image_preSlice0 p.2]
    exact pull_cellOK_pool hlabels (TD.preSlice0_subset_pool p.1)
      (TD.preSlice0_subset_pool p.2) (h00_pool p hp)
  · intro p hp _ _
    change CellOK (rightPoolOf D) (rightFanTag D) h (TD.R1 p.1) (TD.R2 p.2)
    rw [TD.R1_eq_image_preSlice0 p.1]
    exact pull_cellOK_pool hlabels (TD.preSlice0_subset_pool p.1)
      (TD.R1_subset_pool p.2) (h01_pool p hp)

/-! ### Automatic Kernel Discharge of `sameCircleArc` (11 cells + `02`), `guardSingleton` (12 cells) & `Pocket 0` Filtering -/

/-- Any two points on the same circular arc `idx` satisfy `CellOK` via `rightFanTag D`. -/
theorem cellOK_of_sameArc (D : RealConfigJointData) (Site : Set P) (h : P → ℝ)
    (idx : RealConfigIdx) (hidx : idx = .center ∨ ∃ j : ℕ, idx = .right j)
    {A B : Set P}
    (hA : A ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx))
    (hB : B ⊆ (D.F idx).atAngle '' Icc (D.l idx) (D.r idx)) :
    CellOK Site (rightFanTag D) h A B := by
  intro p hp q hq _ _ _ gap
  have hne : p ≠ q := by
    intro heq; subst heq; simp at gap
  have hsame : SameArcPair D idx p q := ⟨hne, hA hp, hB hq⟩
  rcases hidx with rfl | ⟨j, rfl⟩
  · exact Or.inr (Or.inl hsame)
  · exact Or.inl ⟨j, Or.inl hsame⟩

/-- **Automatic discharge of ALL 11 `sameCircleArc` cells in `CoverageLedger` (`00, 01, 11, 12`)
    plus the `02` cell `a2_L0 × a2_L2`**, from ONLY single-layer `c` and `a0` arc inclusions! -/
theorem sameCircleArc_cells_OK (Site : Set P) (h : P → ℝ)
    (hc_arc : TD.c ⊆ D.F_c.atAngle '' Icc (Real.pi / 2 - 2 * D.X) (Real.pi / 2 + 2 * D.X))
    (ha0_arc : TD.a0 ⊆ D.F₀.atAngle '' Icc D.l₀ D.r₀) :
    (∀ p ∈ pairs00, classify00 p.1 p.2 = .sameCircleArc →
      CellOK Site (rightFanTag D) h (TD.R0 p.1) (TD.R0 p.2)) ∧
    (∀ p ∈ pairs01, classify01 p.1 p.2 = .sameCircleArc →
      CellOK Site (rightFanTag D) h (TD.R0 p.1) (TD.R1 p.2)) ∧
    (∀ p ∈ pairs11, classify11 p.1 p.2 = .sameCircleArc →
      CellOK Site (rightFanTag D) h (TD.R1 p.1) (TD.R1 p.2)) ∧
    (∀ p ∈ pairs12, classify12 p.1 p.2 = .sameCircleArc →
      CellOK Site (rightFanTag D) h (TD.R1 p.1) (TD.R2 p.2)) ∧
    (∀ p ∈ TD.R0 .a2_L0, ∀ q ∈ TD.R2 .a_tail, rightFanTag D p q) := by
  have ha_sub : ∀ j : ℕ, simIter D.E D.k j '' TD.a0 ⊆
      (D.F (.right j)).atAngle '' Icc (D.l (.right j)) (D.r (.right j)) := by
    intro j
    rw [rightArc_Icc_eq_simIter D j]
    exact Set.image_mono ha0_arc
  have ha0_sub : TD.a0 ⊆ (D.F (.right 0)).atAngle '' Icc (D.l (.right 0)) (D.r (.right 0)) := by
    simpa [simIter_zero_image] using ha_sub 0
  have ha1_L0_sub : TD.R0 .a1_L0 ⊆
      (D.F (.right 1)).atAngle '' Icc (D.l (.right 1)) (D.r (.right 1)) :=
    Set.inter_subset_left.trans (ha_sub 1)
  have ha2_L0_sub : TD.R0 .a2_L0 ⊆
      (D.F (.right 2)).atAngle '' Icc (D.l (.right 2)) (D.r (.right 2)) :=
    Set.inter_subset_left.trans (ha_sub 2)
  have ha1_L1_sub : TD.R1 .a_tail ⊆
      (D.F (.right 1)).atAngle '' Icc (D.l (.right 1)) (D.r (.right 1)) :=
    Set.inter_subset_left.trans (ha_sub 1)
  have ha2_L1_sub : TD.R1 .a_mid ⊆
      (D.F (.right 2)).atAngle '' Icc (D.l (.right 2)) (D.r (.right 2)) :=
    Set.inter_subset_left.trans (ha_sub 2)
  have ha3_L1_sub : TD.R1 .a_head ⊆
      (D.F (.right 3)).atAngle '' Icc (D.l (.right 3)) (D.r (.right 3)) :=
    Set.inter_subset_left.trans (ha_sub 3)
  have hshift_R2 : ∀ j : ℕ, ∀ A : Set P, A ⊆ simIter D.E D.k j '' TD.a0 →
      D.g.f '' A ⊆ (D.F (.right (j + 1))).atAngle '' Icc (D.l (.right (j + 1))) (D.r (.right (j + 1))) := by
    intro j A hA
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hA hu
    rw [g_f_eq D, ← simIter_succ]
    exact ha_sub (j + 1) ⟨w, hw, rfl⟩
  have ha2_L2_sub : TD.R2 .a_tail ⊆
      (D.F (.right 2)).atAngle '' Icc (D.l (.right 2)) (D.r (.right 2)) :=
    hshift_R2 1 (TD.R1 .a_tail) Set.inter_subset_left
  have ha3_L2_sub : TD.R2 .a_mid ⊆
      (D.F (.right 3)).atAngle '' Icc (D.l (.right 3)) (D.r (.right 3)) :=
    hshift_R2 2 (TD.R1 .a_mid) Set.inter_subset_left
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ _ hcl
    cases a <;> cases b <;> simp [classify00, SiteL0.kind, localSeam00] at hcl
    · exact cellOK_of_sameArc D Site h .center (Or.inl rfl) hc_arc hc_arc
    · exact cellOK_of_sameArc D Site h (.right 0) (Or.inr ⟨0, rfl⟩) ha0_sub ha0_sub
    · exact cellOK_of_sameArc D Site h (.right 1) (Or.inr ⟨1, rfl⟩) ha1_L0_sub ha1_L0_sub
    · exact cellOK_of_sameArc D Site h (.right 2) (Or.inr ⟨2, rfl⟩) ha2_L0_sub ha2_L0_sub
  · rintro ⟨a, b⟩ _ hcl
    cases a <;> cases b <;> simp [classify01, SiteL0.kind, SiteP.kind] at hcl
    · exact cellOK_of_sameArc D Site h (.right 1) (Or.inr ⟨1, rfl⟩) ha1_L0_sub ha1_L1_sub
    · exact cellOK_of_sameArc D Site h (.right 2) (Or.inr ⟨2, rfl⟩) ha2_L0_sub ha2_L1_sub
  · rintro ⟨a, b⟩ _ hcl
    cases a <;> cases b <;> simp [classify11, SiteP.kind, localSeamPP] at hcl
    · exact cellOK_of_sameArc D Site h (.right 1) (Or.inr ⟨1, rfl⟩) ha1_L1_sub ha1_L1_sub
    · exact cellOK_of_sameArc D Site h (.right 2) (Or.inr ⟨2, rfl⟩) ha2_L1_sub ha2_L1_sub
    · exact cellOK_of_sameArc D Site h (.right 3) (Or.inr ⟨3, rfl⟩) ha3_L1_sub ha3_L1_sub
  · rintro ⟨a, b⟩ _ hcl
    cases a <;> cases b <;> simp [classify12, SiteP.kind] at hcl
    · exact cellOK_of_sameArc D Site h (.right 2) (Or.inr ⟨2, rfl⟩) ha2_L1_sub ha2_L2_sub
    · exact cellOK_of_sameArc D Site h (.right 3) (Or.inr ⟨3, rfl⟩) ha3_L1_sub ha3_L2_sub
  · intro p hp q hq
    have hne : p ≠ q := fun heq =>
      rightLevel_disjoint (i := 0) (j := 2) (by omega)
        (TD.R0_subset_level0 .a2_L0 hp) (heq ▸ TD.R2_subset_level2 .a_tail hq)
    exact Or.inl ⟨2, Or.inl ⟨hne, ha2_L0_sub hp, ha2_L2_sub hq⟩⟩

/-- **Automatic discharge of ALL 12 `guardSingleton` cells (`00` and `11`)**
    whenever each isolated dot `dot0 a` is a subsingleton. -/
theorem guardSingleton_cells_OK (Site : Set P) (h : P → ℝ)
    (hsub : ∀ a : Fin 6, (TD.dot0 a).Subsingleton) :
    (∀ p ∈ pairs00, classify00 p.1 p.2 = .guardSingleton →
      CellOK Site (rightFanTag D) h (TD.R0 p.1) (TD.R0 p.2)) ∧
    (∀ p ∈ pairs11, classify11 p.1 p.2 = .guardSingleton →
      CellOK Site (rightFanTag D) h (TD.R1 p.1) (TD.R1 p.2)) := by
  have hcell : ∀ {A : Set P}, A.Subsingleton → CellOK Site (rightFanTag D) h A A := by
    intro A hA p hp q hq _ _ _ gap
    have heq : p = q := hA hp hq
    subst heq; simp at gap
  constructor
  · rintro ⟨a, b⟩ _ hcl
    cases a <;> cases b <;> simp [classify00, SiteL0.kind, localSeam00] at hcl
    · exact hcell (hsub ⟨0, by omega⟩)
    · exact hcell (hsub ⟨1, by omega⟩)
    · exact hcell (hsub ⟨2, by omega⟩)
    · exact hcell (hsub ⟨3, by omega⟩)
    · exact hcell (hsub ⟨4, by omega⟩)
    · exact hcell (hsub ⟨5, by omega⟩)
  · rintro ⟨a, b⟩ _ hcl
    cases a <;> cases b <;> simp [classify11, SiteP.kind, localSeamPP] at hcl
    · exact hcell ((hsub ⟨0, by omega⟩).image _)
    · exact hcell ((hsub ⟨1, by omega⟩).image _)
    · exact hcell ((hsub ⟨2, by omega⟩).image _)
    · exact hcell ((hsub ⟨3, by omega⟩).image _)
    · exact hcell ((hsub ⟨4, by omega⟩).image _)
    · exact hcell ((hsub ⟨5, by omega⟩).image _)

/-- **Exact `Pocket 0` Radial Filtering**:
    All 8 `Core` components AND `b1` lie strictly outside `B(E, 8.02 * m)`,
    so ONLY the remaining 14 `SiteL0` components can enter `Pocket 0`! -/
theorem pocket0_excludes_core_and_b1 (s : SiteL0)
    (hs : s.inPool = false ∨ s = .b1) {z : P} (hz : z ∈ TD.R0 s) :
    8.02 * D.m < dist z D.E := by
  rcases hs with hcore | rfl
  · have hzc : z ∈ D.Core := (TD.R0_core_pool_align s).1 hcore hz
    have hmin := D.hCore_min z hzc
    rw [dist_comm] at hmin
    linarith [D.hm0]
  · have hmin := (TD.hb1_rad z hz).1
    rw [dist_comm] at hmin
    linarith [D.hm0]

end TemplateDecomp

/-! ## Section 6: Sharpness Counterexamples (Why the Remaining Finite Conditions Cannot Be Dropped) -/

private def pt (x y : ℝ) : P := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x else y)

private lemma dist_pt_zero (x : ℝ) (hx : 0 ≤ x) : dist (pt x 0) (0 : P) = x := by
  have hsq : dist (pt x 0) (0 : P) ^ 2 = x ^ 2 := by
    rw [dist_zero_right, norm2]
    simp [pt]
    ring
  nlinarith [dist_nonneg (x := pt x 0) (y := (0 : P)), hx]

/-- **Counterexample 1 (Necessity of `hT0_min ≥ 0.45 * m` for `Repeat`)**:
    With `E = 0, m = 1, k = 0.037, Core = ∅, T0 = {(0.4, 0)}`, `Repeat.preimage` FAILS. -/
theorem counterexample_repeat_fails_without_T0_min :
    let E : P := 0
    let k : ℝ := 0.037
    let m : ℝ := 1
    let T0 : Set P := {pt 0.4 0}
    let g : Similar := realSim E k (by norm_num)
    ¬ Repeat (rightArm ∅ T0 E k) (rightPool T0 E k) E m g := by
  intro E k m T0 g hrep
  have hp_pool : pt 0.4 0 ∈ rightPool T0 E k :=
    Or.inl (mem_iUnion.mpr ⟨0, ⟨pt 0.4 0, rfl, simIter_zero _ _ _⟩⟩)
  have hlt : dist (pt 0.4 0) E < 0.45 * m := by
    rw [dist_pt_zero 0.4 (by norm_num)]
    norm_num [m]
  obtain ⟨q, hq, hgq⟩ := hrep.preimage (pt 0.4 0) hp_pool hlt
  have hdg : dist (g.f q) E = k * dist q E := by
    calc dist (g.f q) E = dist (g.f q) (g.f E) := by rw [hrep.fixed]
      _ = g.k * dist q E := g.scale q E
      _ = k * dist q E := rfl
  rw [hgq, dist_pt_zero 0.4 (by norm_num)] at hdg
  have hq_le : dist q E ≤ 0.4 := by
    rcases hq with (hcore | hT) | hE
    · exact hcore.elim
    · obtain ⟨j, ⟨w, hw, rfl⟩⟩ := mem_iUnion.mp hT
      rw [mem_singleton_iff] at hw
      subst hw
      rw [dist_comm, simIter_dist_fix (by norm_num : (0 : ℝ) ≤ k), dist_comm,
        dist_pt_zero 0.4 (by norm_num)]
      have hpow : k ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hmul : k ^ j * (0.4 : ℝ) ≤ 1 * (0.4 : ℝ) :=
        mul_le_mul_of_nonneg_right hpow (by norm_num)
      linarith
    · rw [mem_singleton_iff] at hE
      subst hE
      rw [dist_self]; norm_num
  have hkval : k = 0.037 := rfl
  rw [hkval] at hdg
  linarith

/-- **Counterexample 2 (Necessity of `hT0_max` for 3-layer shell localization)**:
    If `w = (10000, 0) ∈ T0` (`dist > 987 * m`), then `S^3(w)` leaks into `Level 0`. -/
theorem counterexample_shell0_leak_without_T0_max :
    let E : P := 0
    let k : ℝ := 0.037
    let m : ℝ := 1
    let T0 : Set P := {pt 10000 0}
    simIter E k 3 (pt 10000 0) ∈ shell (rightArm ∅ T0 E k) E m k 0 := by
  intro E k m T0
  refine ⟨Or.inl (Or.inr (mem_iUnion.mpr ⟨3, ⟨pt 10000 0, rfl, rfl⟩⟩)), ?_,
    fun j hj => (Nat.not_lt_zero j hj).elim⟩
  rw [pow_zero, mul_one, dist_comm, simIter_dist_fix (by norm_num : (0 : ℝ) ≤ k),
    dist_comm, dist_pt_zero 10000 (by norm_num)]
  norm_num [k, m]

/-- **Counterexample 3 (Necessity of `b1` lower bound `12.5 * m ≤ dist E z`)**:
    If `w = (10, 0) ∈ b1`, then `S^1(w)` leaks into `Level 1` instead of staying in `Level 0`. -/
theorem counterexample_b1_too_small_leaks_to_level1 :
    let E : P := 0
    let k : ℝ := 0.037
    let m : ℝ := 1
    let T0 : Set P := {pt 10 0}
    simIter E k 1 (pt 10 0) ∈ shell (rightArm ∅ T0 E k) E m k 1 := by
  intro E k m T0
  refine ⟨Or.inl (Or.inr (mem_iUnion.mpr ⟨1, ⟨pt 10 0, rfl, rfl⟩⟩)), ?_, ?_⟩
  · rw [pow_one, dist_comm, simIter_dist_fix (by norm_num : (0 : ℝ) ≤ k),
      dist_comm, dist_pt_zero 10 (by norm_num)]
    norm_num [k, m]
  · intro j hj
    have hj0 : j = 0 := by omega
    subst hj0
    rw [pow_zero, mul_one, dist_comm, simIter_dist_fix (by norm_num : (0 : ℝ) ≤ k),
      dist_comm, dist_pt_zero 10 (by norm_num)]
    norm_num [k, m]

/-- **Counterexample 4 (Necessity of small-component upper bound `dist E z ≤ 11.8 * m`)**:
    If `w = (15, 0)` in a small `T0` component, then `S^1(w)` leaks into `Level 0` instead of `Level 1`. -/
theorem counterexample_small_too_large_leaks_to_level0 :
    let E : P := 0
    let k : ℝ := 0.037
    let m : ℝ := 1
    let T0 : Set P := {pt 15 0}
    simIter E k 1 (pt 15 0) ∈ shell (rightArm ∅ T0 E k) E m k 0 := by
  intro E k m T0
  refine ⟨Or.inl (Or.inr (mem_iUnion.mpr ⟨1, ⟨pt 15 0, rfl, rfl⟩⟩)), ?_,
    fun j hj => (Nat.not_lt_zero j hj).elim⟩
  rw [pow_zero, mul_one, dist_comm, simIter_dist_fix (by norm_num : (0 : ℝ) ≤ k),
    dist_comm, dist_pt_zero 15 (by norm_num)]
  norm_num [k, m]

end
end WindowConstruction
end DT

/-! ## Complete `#print axioms` Audit -/

#print axioms DT.WindowConstruction.rightArm_x_nonneg
#print axioms DT.WindowConstruction.right_K_eq_rightArm
#print axioms DT.WindowConstruction.left_K_eq_mirror_rightArm
#print axioms DT.WindowConstruction.mirrorX_K_eq
#print axioms DT.WindowConstruction.right_K_eq_core_union_pool
#print axioms DT.WindowConstruction.pool_copies
#print axioms DT.WindowConstruction.core_inter_simIter_empty
#print axioms DT.WindowConstruction.core_inter_pool_subset_two_layers
#print axioms DT.WindowConstruction.simIter_T0_disjoint_ge3
#print axioms DT.WindowConstruction.rightRepeat_preimage_in_pool
#print axioms DT.WindowConstruction.rightRepeat
#print axioms DT.WindowConstruction.pocket_in_pool
#print axioms DT.WindowConstruction.rightLevel_band
#print axioms DT.WindowConstruction.rightLevel_cover
#print axioms DT.WindowConstruction.rightLevel_inner
#print axioms DT.WindowConstruction.rightLevel_succ_eq_image
#print axioms DT.WindowConstruction.rightLevel_eq_simIter_one
#print axioms DT.WindowConstruction.core_subset_rightLevel0
#print axioms DT.WindowConstruction.core_disjoint_rightLevel_pos
#print axioms DT.WindowConstruction.E_not_mem_rightLevel
#print axioms DT.WindowConstruction.T0_subset_rightLevel0
#print axioms DT.WindowConstruction.simIter_T0_mem_rightLevel_bounds
#print axioms DT.WindowConstruction.rightLevel0_subset_finite_layers
#print axioms DT.WindowConstruction.rightLevel_pos_subset_three_layers
#print axioms DT.WindowConstruction.encloses_pool_of_two_layer_guards
#print axioms DT.WindowConstruction.tail_of_two_layer_guards
#print axioms DT.WindowConstruction.rightArmBands
#print axioms DT.WindowConstruction.mapCircle_arc_Ioo_image
#print axioms DT.WindowConstruction.rightArc_Icc_eq_simIter
#print axioms DT.WindowConstruction.rightArc_Ioo_eq_simIter
#print axioms DT.WindowConstruction.rightArc_apex_eq_simIter
#print axioms DT.WindowConstruction.not_mem_pool_of_on_center
#print axioms DT.WindowConstruction.rightFanTag_symm
#print axioms DT.WindowConstruction.rightFanTag_keep
#print axioms DT.WindowConstruction.rightFanTag_barrier_of_spokes
#print axioms DT.WindowConstruction.labels_of_selfSimilar
#print axioms DT.WindowConstruction.extendRightLabel_selfSimilar
#print axioms DT.WindowConstruction.mkRightWindow
#print axioms DT.WindowConstruction.mkRightWindow_from_R12K_template
#print axioms DT.WindowConstruction.TemplateDecomp.small_simIter_mem_rightLevel
#print axioms DT.WindowConstruction.TemplateDecomp.b1_simIter1_mem_rightLevel0
#print axioms DT.WindowConstruction.TemplateDecomp.b1_simIter_mem_rightLevel_pred
#print axioms DT.WindowConstruction.TemplateDecomp.R0_subset_level0
#print axioms DT.WindowConstruction.TemplateDecomp.R1_subset_level1
#print axioms DT.WindowConstruction.TemplateDecomp.R2_subset_level2
#print axioms DT.WindowConstruction.TemplateDecomp.R0_core_pool_align
#print axioms DT.WindowConstruction.TemplateDecomp.R1_subset_pool
#print axioms DT.WindowConstruction.TemplateDecomp.R2_subset_pool
#print axioms DT.WindowConstruction.TemplateDecomp.cover0
#print axioms DT.WindowConstruction.TemplateDecomp.cover1
#print axioms DT.WindowConstruction.TemplateDecomp.cover2
#print axioms DT.WindowConstruction.TemplateDecomp.mkShellRealization
#print axioms DT.WindowConstruction.TemplateDecomp.preL1_inPool
#print axioms DT.WindowConstruction.TemplateDecomp.R1_eq_image_preSlice0
#print axioms DT.WindowConstruction.TemplateDecomp.pull_cellOK_pool
#print axioms DT.WindowConstruction.TemplateDecomp.adjacent_of_00_01_pool_ledger
#print axioms DT.WindowConstruction.TemplateDecomp.cellOK_of_sameArc
#print axioms DT.WindowConstruction.TemplateDecomp.sameCircleArc_cells_OK
#print axioms DT.WindowConstruction.TemplateDecomp.guardSingleton_cells_OK
#print axioms DT.WindowConstruction.TemplateDecomp.pocket0_excludes_core_and_b1
#print axioms DT.WindowConstruction.counterexample_repeat_fails_without_T0_min
#print axioms DT.WindowConstruction.counterexample_shell0_leak_without_T0_max
#print axioms DT.WindowConstruction.counterexample_b1_too_small_leaks_to_level1
#print axioms DT.WindowConstruction.counterexample_small_too_large_leaks_to_level0
