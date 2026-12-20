import SpokeApprox
import WedgeExpand
import Wide
import RayStep

open Filter Topology Set
open scoped RealInnerProductSpace Classical

namespace DT
noncomputable section

/-!
# Lean9B: 有限多条几何递减射线同时截断的显式有限点集逼近

本模块严格分为两层：
1. **点集逼近层**（不依赖 `DT.Mesh`，不声称 Delaunay 合法性）：
   - 单条几何递减射线 `GeoRay` 及其含基点的显式有限截断 `GeoRay.trunc`；
   - 有限多条几何递减射线系统 `RaySystem` 及其同时截断的显式有限点集 `RaySystem.siteFinset`，
     严格证明：含基点、子集性、单调性、精确统一误差界（及指数衰减上界）趋零、目标集紧性与可数性；
   - 显式二进圆弧网格 `dyadicGrid` 与圆弧有限点集 `arcFinset`，以及通用有限点集逼近接口 `SiteApprox`
     和并集组合算子 `SiteApprox.union`。
2. **原引理接入与 Delaunay 合法性边界层**：
   - 直接接入 `RayStep.ray_full_labels`、`Wedge.pick_guard`、`Wedge.wedge`、`WedgeExpand.wedge_expand`、
     `Wide.pick_wide`、`Wide.wide_wedge`（包括极限集与有限截断层两个版本）；
   - 条件接入 `SpokeApprox.spokes_of_grid_approx`、`Fans.fan_pair`、`Limit.Sample`、`Limit.limit_support`
     与 `Four.long_of_local`；
   - 显式分离定理与反例，证明“点集逼近”在逻辑上严格弱于“Delaunay `Mesh` 合法性”。
-/

/-! ## 第一部分：单条几何递减射线 `GeoRay` -/

/-- 单条几何递减射线：`pt i = base + (rad * ratio ^ i) • dir`，满足 `0 ≤ rad` 与 `0 ≤ ratio < 1`。 -/
structure GeoRay where
  base : P
  dir : P
  rad : ℝ
  ratio : ℝ
  rad_nonneg : 0 ≤ rad
  ratio_nonneg : 0 ≤ ratio
  ratio_lt_one : ratio < 1

namespace GeoRay

/-- 第 `i` 个射线点。 -/
def pt (R : GeoRay) (i : ℕ) : P :=
  R.base + (R.rad * R.ratio ^ i) • R.dir

/-- 射线的紧闭极限点集：基点与全部射线点之并。 -/
def limitSet (R : GeoRay) : Set P :=
  insert R.base (Set.range R.pt)

/-- 第 `n` 级含基点的显式有限截断点集（包含基点 `R.base` 与前 `n` 个射线点 `i < n`）。 -/
def trunc (R : GeoRay) (n : ℕ) : Finset P :=
  insert R.base ((Finset.range n).image R.pt)

/-- 单条射线第 `n` 级截断的精确误差上界。 -/
def err (R : GeoRay) (n : ℕ) : ℝ :=
  R.rad * R.ratio ^ n * ‖R.dir‖

theorem dist_pt_base (R : GeoRay) (i : ℕ) :
    dist (R.pt i) R.base = R.rad * R.ratio ^ i * ‖R.dir‖ := by
  rw [pt, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg R.rad_nonneg (pow_nonneg R.ratio_nonneg i))]

theorem base_mem_limitSet (R : GeoRay) : R.base ∈ R.limitSet :=
  Set.mem_insert R.base _

theorem pt_mem_limitSet (R : GeoRay) (i : ℕ) : R.pt i ∈ R.limitSet :=
  Set.mem_insert_of_mem R.base ⟨i, rfl⟩

theorem base_mem_trunc (R : GeoRay) (n : ℕ) : R.base ∈ R.trunc n :=
  Finset.mem_insert_self R.base _

theorem pt_mem_trunc (R : GeoRay) {i n : ℕ} (hi : i < n) : R.pt i ∈ R.trunc n :=
  Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)

theorem trunc_subset_limitSet (R : GeoRay) (n : ℕ) : (R.trunc n : Set P) ⊆ R.limitSet := by
  intro x hx
  rw [Finset.mem_coe, trunc, Finset.mem_insert] at hx
  rcases hx with rfl | hx
  · exact R.base_mem_limitSet
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact R.pt_mem_limitSet i

theorem trunc_mono (R : GeoRay) : Monotone R.trunc := by
  intro m n hmn x hx
  rw [trunc, Finset.mem_insert] at hx ⊢
  rcases hx with rfl | hx
  · exact Or.inl rfl
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hmn), rfl⟩)

theorem err_nonneg (R : GeoRay) (n : ℕ) : 0 ≤ R.err n :=
  mul_nonneg (mul_nonneg R.rad_nonneg (pow_nonneg R.ratio_nonneg n)) (norm_nonneg R.dir)

theorem err_antitone (R : GeoRay) : Antitone R.err := by
  intro m n hmn
  unfold err
  have hpow : R.ratio ^ n ≤ R.ratio ^ m :=
    pow_le_pow_of_le_one R.ratio_nonneg R.ratio_lt_one.le hmn
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow R.rad_nonneg) (norm_nonneg R.dir)

theorem tendsto_err (R : GeoRay) : Tendsto R.err atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => R.ratio ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one R.ratio_nonneg R.ratio_lt_one
  have h1 : Tendsto (fun n : ℕ => R.rad * R.ratio ^ n * ‖R.dir‖) atTop (𝓝 (R.rad * 0 * ‖R.dir‖)) :=
    (hpow.const_mul R.rad).mul_const ‖R.dir‖
  change Tendsto (fun n : ℕ => R.rad * R.ratio ^ n * ‖R.dir‖) atTop (𝓝 0)
  simpa using h1

theorem tendsto_pt (R : GeoRay) : Tendsto R.pt atTop (𝓝 R.base) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have heq : (fun i => dist (R.pt i) R.base) = R.err := funext R.dist_pt_base
  rw [heq]
  exact R.tendsto_err

theorem approx_limitSet (R : GeoRay) (n : ℕ) :
    ∀ x ∈ R.limitSet, ∃ y ∈ R.trunc n, dist x y ≤ R.err n := by
  intro x hx
  rcases hx with rfl | ⟨i, rfl⟩
  · exact ⟨R.base, R.base_mem_trunc n, by simpa [dist_self] using R.err_nonneg n⟩
  · by_cases hi : i < n
    · exact ⟨R.pt i, R.pt_mem_trunc hi, by simpa [dist_self] using R.err_nonneg n⟩
    · refine ⟨R.base, R.base_mem_trunc n, ?_⟩
      rw [R.dist_pt_base]
      have hge : n ≤ i := Nat.le_of_not_lt hi
      exact R.err_antitone hge

theorem isCompact_limitSet (R : GeoRay) : IsCompact R.limitSet := by
  simpa [limitSet] using R.tendsto_pt.isCompact_insert_range

theorem countable_limitSet (R : GeoRay) : R.limitSet.Countable :=
  (Set.countable_range R.pt).insert R.base

theorem trunc_card_le (R : GeoRay) (n : ℕ) : (R.trunc n).card ≤ n + 1 := by
  unfold trunc
  calc
    (insert R.base ((Finset.range n).image R.pt)).card
        ≤ ((Finset.range n).image R.pt).card + 1 := Finset.card_insert_le _ _
    _ ≤ (Finset.range n).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
    _ = n + 1 := by rw [Finset.card_range]

/-- 特化：原项目中衰减比为 `1 / 1.18` 的标准保护射线。 -/
def ofDecay118 (base dir : P) (rad : ℝ) (hrad : 0 ≤ rad) : GeoRay where
  base := base
  dir := dir
  rad := rad
  ratio := (1 / 1.18 : ℝ)
  rad_nonneg := hrad
  ratio_nonneg := by norm_num
  ratio_lt_one := by norm_num

theorem ofDecay118_pt (base dir : P) (rad : ℝ) (hrad : 0 ≤ rad) (i : ℕ) :
    (ofDecay118 base dir rad hrad).pt i = base + (rad * (1 / 1.18 : ℝ) ^ i) • dir :=
  rfl

theorem ofDecay118_rad_decay (rad : ℝ) (i : ℕ) :
    rad * (1 / 1.18 : ℝ) ^ (i + 1) = (rad * (1 / 1.18 : ℝ) ^ i) / (1.18 : ℝ) := by
  rw [pow_succ]
  ring

/-- 接入 `RayStep.ray_full_labels`：标准 `1/1.18` 几何射线直接满足全射线标签差界。 -/
theorem ofDecay118_full_labels {base dir : P} {rad h0 : ℝ} {σ : ℕ → ℝ}
    (hrad : 0 ≤ rad) (hdir : ‖dir‖ = 1)
    (sstep : ∀ i, |(1.18 : ℝ) * σ i - σ (i + 1)| ≤ (0.18 : ℝ))
    (i j : ℕ) :
    |(h0 + (rad * (1 / 1.18 : ℝ) ^ i) * σ i) - (h0 + (rad * (1 / 1.18 : ℝ) ^ j) * σ j)| ≤
      dist ((ofDecay118 base dir rad hrad).pt i) ((ofDecay118 base dir rad hrad).pt j) := by
  simpa [ofDecay118_pt] using
    ray_full_labels (q := base) (u := dir) (r := fun k => rad * (1 / 1.18 : ℝ) ^ k)
      (σ := σ) (h0 := h0) hdir
      (fun k => mul_nonneg hrad (pow_nonneg (by norm_num) k))
      (fun k => ofDecay118_rad_decay rad k)
      sstep i j

end GeoRay

/-! ## 第二部分：有限多条几何递减射线同时截断 `RaySystem` -/

/-- 有限多条几何递减射线系统（可选带有限固定锚点集 `anchors`，如查询端点 `a, b` 或附加保护点）。 -/
structure RaySystem where
  m : ℕ
  rays : Fin m → GeoRay
  anchors : Finset P := ∅

namespace RaySystem

/-- 全体射线基点组成的有限集。 -/
def bases (S : RaySystem) : Finset P :=
  Finset.univ.image (fun k => (S.rays k).base)

/-- 系统的紧闭极限目标点集。 -/
def targetSet (S : RaySystem) : Set P :=
  (S.anchors : Set P) ∪ ⋃ k : Fin S.m, (S.rays k).limitSet

/-- 第 `n` 级**同时截断**的显式有限点集（包含 `anchors`、全部基点，以及每条射线前 `n` 个点）。 -/
def siteFinset (S : RaySystem) (n : ℕ) : Finset P :=
  S.anchors ∪ Finset.univ.biUnion (fun k => (S.rays k).trunc n)

private lemma finUnivNonempty {m : ℕ} (hm : 0 < m) : (Finset.univ : Finset (Fin m)).Nonempty :=
  ⟨⟨0, hm⟩, Finset.mem_univ _⟩

/-- 第 `n` 级同时截断的精确统一误差上界：`max_k err_k(n)`（当 `m = 0` 时为 `0`）。 -/
def uniformErr (S : RaySystem) (n : ℕ) : ℝ :=
  if h : 0 < S.m then
    Finset.univ.sup' (finUnivNonempty h) (fun k => (S.rays k).err n)
  else 0

/-- 全体射线首项尺度 `rad * ‖dir‖` 的最大值。 -/
def maxScale (S : RaySystem) : ℝ :=
  if h : 0 < S.m then
    Finset.univ.sup' (finUnivNonempty h) (fun k => (S.rays k).rad * ‖(S.rays k).dir‖)
  else 0

/-- 全体射线公比 `ratio` 的最大值（严格小于 `1`）。 -/
def maxRatio (S : RaySystem) : ℝ :=
  if h : 0 < S.m then
    Finset.univ.sup' (finUnivNonempty h) (fun k => (S.rays k).ratio)
  else 0

/-! ### 含基点与锚点性质 -/

theorem anchors_subset_siteFinset (S : RaySystem) (n : ℕ) :
    S.anchors ⊆ S.siteFinset n :=
  Finset.subset_union_left

theorem base_mem_siteFinset (S : RaySystem) (k : Fin S.m) (n : ℕ) :
    (S.rays k).base ∈ S.siteFinset n :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, (S.rays k).base_mem_trunc n⟩)

theorem bases_subset_siteFinset (S : RaySystem) (n : ℕ) :
    S.bases ⊆ S.siteFinset n := by
  intro x hx
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
  exact S.base_mem_siteFinset k n

theorem pt_mem_siteFinset (S : RaySystem) (k : Fin S.m) {i n : ℕ} (hi : i < n) :
    (S.rays k).pt i ∈ S.siteFinset n :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, (S.rays k).pt_mem_trunc hi⟩)

theorem base_mem_targetSet (S : RaySystem) (k : Fin S.m) :
    (S.rays k).base ∈ S.targetSet :=
  Or.inr (Set.mem_iUnion.mpr ⟨k, (S.rays k).base_mem_limitSet⟩)

theorem pt_mem_targetSet (S : RaySystem) (k : Fin S.m) (i : ℕ) :
    (S.rays k).pt i ∈ S.targetSet :=
  Or.inr (Set.mem_iUnion.mpr ⟨k, (S.rays k).pt_mem_limitSet i⟩)

/-! ### 子集性与单调性 -/

theorem siteFinset_subset_targetSet (S : RaySystem) (n : ℕ) :
    (S.siteFinset n : Set P) ⊆ S.targetSet := by
  intro x hx
  rw [Finset.mem_coe, siteFinset, Finset.mem_union] at hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hx
    exact Or.inr (Set.mem_iUnion.mpr ⟨k, (S.rays k).trunc_subset_limitSet n hk⟩)

theorem siteFinset_mono (S : RaySystem) : Monotone S.siteFinset := by
  intro m n hmn x hx
  rw [siteFinset, Finset.mem_union] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl hx
  · obtain ⟨k, hk, hmem⟩ := Finset.mem_biUnion.mp hx
    exact Or.inr (Finset.mem_biUnion.mpr ⟨k, hk, (S.rays k).trunc_mono hmn hmem⟩)

/-! ### 统一误差界、单调递减与指数趋零 -/

theorem err_le_uniformErr (S : RaySystem) (k : Fin S.m) (n : ℕ) :
    (S.rays k).err n ≤ S.uniformErr n := by
  have hm : 0 < S.m := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ k))
  unfold uniformErr
  rw [dite_eq_left hm]
  exact Finset.le_sup' (f := fun j => (S.rays j).err n) (Finset.mem_univ k)

theorem uniformErr_nonneg (S : RaySystem) (n : ℕ) : 0 ≤ S.uniformErr n := by
  by_cases hm : 0 < S.m
  · exact ((S.rays ⟨0, hm⟩).err_nonneg n).trans (S.err_le_uniformErr ⟨0, hm⟩ n)
  · unfold uniformErr
    rw [dite_eq_right hm]

theorem uniformErr_antitone (S : RaySystem) : Antitone S.uniformErr := by
  intro m n hmn
  by_cases hm : 0 < S.m
  · unfold uniformErr
    rw [dite_eq_left hm, dite_eq_left hm]
    refine Finset.sup'_le _ _ fun k _ => ?_
    exact ((S.rays k).err_antitone hmn).trans
      (Finset.le_sup' (f := fun j => (S.rays j).err m) (Finset.mem_univ k))
  · unfold uniformErr
    rw [dite_eq_right hm, dite_eq_right hm]

theorem maxScale_nonneg (S : RaySystem) : 0 ≤ S.maxScale := by
  by_cases hm : 0 < S.m
  · unfold maxScale
    rw [dite_eq_left hm]
    exact (mul_nonneg (S.rays ⟨0, hm⟩).rad_nonneg (norm_nonneg _)).trans
      (Finset.le_sup' (f := fun j => (S.rays j).rad * ‖(S.rays j).dir‖) (Finset.mem_univ ⟨0, hm⟩))
  · unfold maxScale
    rw [dite_eq_right hm]

theorem maxRatio_nonneg (S : RaySystem) : 0 ≤ S.maxRatio := by
  by_cases hm : 0 < S.m
  · unfold maxRatio
    rw [dite_eq_left hm]
    exact (S.rays ⟨0, hm⟩).ratio_nonneg.trans
      (Finset.le_sup' (f := fun j => (S.rays j).ratio) (Finset.mem_univ ⟨0, hm⟩))
  · unfold maxRatio
    rw [dite_eq_right hm]

theorem maxRatio_lt_one (S : RaySystem) : S.maxRatio < 1 := by
  by_cases hm : 0 < S.m
  · unfold maxRatio
    rw [dite_eq_left hm, Finset.sup'_lt_iff]
    intro k _
    exact (S.rays k).ratio_lt_one
  · unfold maxRatio
    rw [dite_eq_right hm]
    norm_num

/-- 显式统一几何衰减上界：`uniformErr n ≤ maxScale * maxRatio ^ n`。 -/
theorem uniformErr_le_geom (S : RaySystem) (n : ℕ) :
    S.uniformErr n ≤ S.maxScale * S.maxRatio ^ n := by
  by_cases hm : 0 < S.m
  · unfold uniformErr maxScale maxRatio
    rw [dite_eq_left hm, dite_eq_left hm, dite_eq_left hm]
    refine Finset.sup'_le _ _ fun k _ => ?_
    have hscale : (S.rays k).rad * ‖(S.rays k).dir‖ ≤
        Finset.univ.sup' (finUnivNonempty hm) (fun j => (S.rays j).rad * ‖(S.rays j).dir‖) :=
      Finset.le_sup' (f := fun j => (S.rays j).rad * ‖(S.rays j).dir‖) (Finset.mem_univ k)
    have hratio : (S.rays k).ratio ≤
        Finset.univ.sup' (finUnivNonempty hm) (fun j => (S.rays j).ratio) :=
      Finset.le_sup' (f := fun j => (S.rays j).ratio) (Finset.mem_univ k)
    have hpow : (S.rays k).ratio ^ n ≤
        (Finset.univ.sup' (finUnivNonempty hm) (fun j => (S.rays j).ratio)) ^ n :=
      pow_le_pow_left₀ (S.rays k).ratio_nonneg hratio n
    have hscale_nn : 0 ≤ (S.rays k).rad * ‖(S.rays k).dir‖ :=
      mul_nonneg (S.rays k).rad_nonneg (norm_nonneg _)
    calc
      (S.rays k).err n = ((S.rays k).rad * ‖(S.rays k).dir‖) * (S.rays k).ratio ^ n := by
        unfold GeoRay.err; ring
      _ ≤ (Finset.univ.sup' (finUnivNonempty hm) (fun j => (S.rays j).rad * ‖(S.rays j).dir‖)) *
          (Finset.univ.sup' (finUnivNonempty hm) (fun j => (S.rays j).ratio)) ^ n :=
        mul_le_mul hscale hpow (pow_nonneg (S.rays k).ratio_nonneg n) (hscale_nn.trans hscale)
  · unfold uniformErr maxScale maxRatio
    rw [dite_eq_right hm, dite_eq_right hm, dite_eq_right hm]
    simp

/-- 统一误差趋零：`S.uniformErr n → 0`。 -/
theorem tendsto_uniformErr (S : RaySystem) : Tendsto S.uniformErr atTop (𝓝 0) := by
  have hgeom : Tendsto (fun n : ℕ => S.maxScale * S.maxRatio ^ n) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one S.maxRatio_nonneg S.maxRatio_lt_one
    simpa using hpow.const_mul S.maxScale
  exact squeeze_zero S.uniformErr_nonneg S.uniformErr_le_geom hgeom

/-- 统一逼近定理：目标集 `S.targetSet` 中任意点到第 `n` 级同时截断集的距离不超过 `S.uniformErr n`。 -/
theorem uniform_approx (S : RaySystem) (n : ℕ) :
    ∀ x ∈ S.targetSet, ∃ y ∈ S.siteFinset n, dist x y ≤ S.uniformErr n := by
  intro x hx
  rcases hx with hx | hx
  · exact ⟨x, S.anchors_subset_siteFinset n hx, by simpa [dist_self] using S.uniformErr_nonneg n⟩
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
    obtain ⟨y, hy, hdist⟩ := (S.rays k).approx_limitSet n x hk
    refine ⟨y, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hy⟩), ?_⟩
    exact hdist.trans (S.err_le_uniformErr k n)

/-- 一致 ε-N 形式：对任意 `ε > 0`，存在 `N` 使所有 `n ≥ N` 对目标集一致 ε-逼近。 -/
theorem uniform_approx_eventually (S : RaySystem) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ S.targetSet, ∃ y ∈ S.siteFinset n, dist x y < ε := by
  obtain ⟨N, hN⟩ := (S.tendsto_uniformErr.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨N, fun n hn x hx => ?_⟩
  obtain ⟨y, hy, hdist⟩ := S.uniform_approx n x hx
  exact ⟨y, hy, lt_of_le_of_lt hdist (hN n hn)⟩

/-! ### 目标集的紧性与可数性（对接 `Compact.lean` / `Conclusion.lean`） -/

theorem isCompact_targetSet (S : RaySystem) : IsCompact S.targetSet :=
  S.anchors.finite_toSet.isCompact.union (isCompact_iUnion fun k => (S.rays k).isCompact_limitSet)

theorem countable_targetSet (S : RaySystem) : S.targetSet.Countable :=
  S.anchors.countable_toSet.union (Set.countable_iUnion fun k => (S.rays k).countable_limitSet)

/-- 第 `n` 级同时截断有限点集的显式基数上界：`card ≤ anchors.card + m * (n + 1)`。 -/
theorem siteFinset_card_le (S : RaySystem) (n : ℕ) :
    (S.siteFinset n).card ≤ S.anchors.card + S.m * (n + 1) := by
  unfold siteFinset
  calc
    (S.anchors ∪ Finset.univ.biUnion (fun k => (S.rays k).trunc n)).card
        ≤ S.anchors.card + (Finset.univ.biUnion (fun k => (S.rays k).trunc n)).card :=
          Finset.card_union_le _ _
    _ ≤ S.anchors.card + ∑ k : Fin S.m, ((S.rays k).trunc n).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ S.anchors.card + ∑ _k : Fin S.m, (n + 1) :=
          Nat.add_le_add_left (Finset.sum_le_sum fun k _ => (S.rays k).trunc_card_le n) _
    _ = S.anchors.card + S.m * (n + 1) := by simp

end RaySystem

/-! ## 第三部分：显式二进圆弧网格与通用点集逼近接口 `SiteApprox` -/

/-- 区间 `[l, r]` 上的第 `n` 层第 `k` 个二进等分参数点。 -/
def dyadicPt (l r : ℝ) (n k : ℕ) : ℝ :=
  l + (k : ℝ) / ((2 : ℝ) ^ n) * (r - l)

/-- 区间 `[l, r]` 上的第 `n` 层显式有限二进参数网格（含端点 `l, r`，共 `2^n + 1` 点）。 -/
def dyadicGrid (l r : ℝ) (n : ℕ) : Finset ℝ :=
  (Finset.range (2 ^ n + 1)).image (dyadicPt l r n)

theorem left_mem_dyadicGrid (l r : ℝ) (n : ℕ) : l ∈ dyadicGrid l r n := by
  refine Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), ?_⟩
  simp [dyadicPt]

theorem right_mem_dyadicGrid (l r : ℝ) (n : ℕ) : r ∈ dyadicGrid l r n := by
  refine Finset.mem_image.mpr ⟨2 ^ n, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
  have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
  simp only [dyadicPt, Nat.cast_pow, Nat.cast_ofNat, div_self h2, one_mul]
  ring

theorem dyadicGrid_subset_Icc {l r : ℝ} (hlr : l ≤ r) (n : ℕ) :
    (dyadicGrid l r n : Set ℝ) ⊆ Set.Icc l r := by
  intro s hs
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
  have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ n := by
    have : k ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact_mod_cast this
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hq0 : 0 ≤ (k : ℝ) / (2 : ℝ) ^ n := div_nonneg (Nat.cast_nonneg k) h2pos.le
  have hq1 : (k : ℝ) / (2 : ℝ) ^ n ≤ 1 := (div_le_one h2pos).mpr hk_le
  have hrl : 0 ≤ r - l := sub_nonneg.mpr hlr
  constructor
  · unfold dyadicPt; nlinarith
  · unfold dyadicPt; nlinarith

theorem dyadicGrid_mono (l r : ℝ) : Monotone (dyadicGrid l r) := by
  intro m n hmn s hs
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
  have hkle : k ≤ 2 ^ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine Finset.mem_image.mpr ⟨k * 2 ^ (n - m), Finset.mem_range.mpr ?_, ?_⟩
  · have hmul : k * 2 ^ (n - m) ≤ 2 ^ m * 2 ^ (n - m) := Nat.mul_le_mul_right _ hkle
    rw [← Nat.pow_add, Nat.add_sub_of_le hmn] at hmul
    exact Nat.lt_succ_of_le hmul
  · unfold dyadicPt
    congr 1
    congr 1
    have hsplit : (2 : ℝ) ^ n = (2 : ℝ) ^ m * (2 : ℝ) ^ (n - m) := by
      rw [← pow_add, Nat.add_sub_of_le hmn]
    have hne : (2 : ℝ) ^ (n - m) ≠ 0 := by positivity
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hsplit, mul_div_mul_right _ _ hne]

theorem dyadicGrid_approx {l r : ℝ} (hlr : l ≤ r) (n : ℕ) :
    ∀ t ∈ Set.Icc l r, ∃ s ∈ dyadicGrid l r n, |s - t| ≤ (r - l) / (2 : ℝ) ^ n := by
  intro t ht
  rcases hlr.eq_or_lt with rfl | hlt
  · have htl : t = l := le_antisymm ht.2 ht.1
    subst htl
    exact ⟨t, left_mem_dyadicGrid t t n, by simp⟩
  · have hrl : 0 < r - l := sub_pos.mpr hlt
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    set u : ℝ := (t - l) / (r - l) * (2 : ℝ) ^ n
    have hu0 : 0 ≤ u := mul_nonneg (div_nonneg (sub_nonneg.mpr ht.1) hrl.le) h2pos.le
    have hu1 : u ≤ (2 : ℝ) ^ n := by
      have hfrac : (t - l) / (r - l) ≤ 1 := (div_le_one hrl).mpr (by linarith [ht.2])
      calc
        u = (t - l) / (r - l) * (2 : ℝ) ^ n := rfl
        _ ≤ 1 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hfrac h2pos.le
        _ = (2 : ℝ) ^ n := one_mul _
    set k : ℕ := Nat.floor u
    have hk_le_u : (k : ℝ) ≤ u := Nat.floor_le hu0
    have hu_lt_k1 : u < (k : ℝ) + 1 := Nat.lt_floor_add_one u
    have hk_le_pow : k ≤ 2 ^ n := by
      have : (k : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
        simpa [Nat.cast_pow, Nat.cast_ofNat] using hk_le_u.trans hu1
      exact Nat.cast_le.mp this
    refine ⟨dyadicPt l r n k,
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_pow), rfl⟩, ?_⟩
    have hdiff : t - dyadicPt l r n k = (u - (k : ℝ)) * ((r - l) / (2 : ℝ) ^ n) := by
      unfold dyadicPt u
      field_simp [hrl.ne', h2pos.ne']
      ring
    have hlo : 0 ≤ t - dyadicPt l r n k := by
      rw [hdiff]
      exact mul_nonneg (sub_nonneg.mpr hk_le_u) (div_nonneg hrl.le h2pos.le)
    have hhi : t - dyadicPt l r n k ≤ (r - l) / (2 : ℝ) ^ n := by
      rw [hdiff]
      have h1 : u - (k : ℝ) ≤ 1 := by linarith
      calc
        (u - (k : ℝ)) * ((r - l) / (2 : ℝ) ^ n)
            ≤ 1 * ((r - l) / (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_right h1 (div_nonneg hrl.le h2pos.le)
        _ = (r - l) / (2 : ℝ) ^ n := one_mul _
    rw [abs_sub_comm, abs_of_nonneg hlo]
    exact hhi

theorem tendsto_dyadic_step (c : ℝ) : Tendsto (fun n : ℕ => c / (2 : ℝ) ^ n) atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have heq : (fun n : ℕ => c / (2 : ℝ) ^ n) = fun n : ℕ => c * (1 / 2 : ℝ) ^ n := by
    funext n
    rw [one_div, inv_pow, div_eq_mul_inv]
  rw [heq]
  simpa using hpow.const_mul c

/-- 圆弧参数化 `CircleChart.atAngle` 的精确 Lipschitz 弦长上界。 -/
theorem CircleChart.dist_atAngle_le (F : CircleChart) (s t : ℝ) :
    dist (F.atAngle s) (F.atAngle t) ≤ F.r * |s - t| := by
  have hsq : dist (F.atAngle s) (F.atAngle t) ^ 2 =
      4 * F.r ^ 2 * Real.sin ((s - t) / 2) ^ 2 := by
    rw [dist_eq_norm, norm2]
    simp only [PiLp.sub_apply, F.x, F.y, add_sub_add_left_eq_sub, ← mul_sub,
      Real.cos_sub_cos, Real.sin_sub_sin]
    have hcs := Real.sin_sq_add_cos_sq ((s + t) / 2)
    nlinarith
  have hsin : |Real.sin ((s - t) / 2)| ≤ |(s - t) / 2| := Real.abs_sin_le_abs
  have hsin2 : Real.sin ((s - t) / 2) ^ 2 ≤ ((s - t) / 2) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs ((s - t) / 2)]
    exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr hsin
  have hle2 : dist (F.atAngle s) (F.atAngle t) ^ 2 ≤ (F.r * |s - t|) ^ 2 := by
    rw [hsq, mul_pow, sq_abs]
    have hr2 : 0 ≤ 4 * F.r ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hsin2 hr2]
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg F.pos.le (abs_nonneg _))).mp hle2

/-- 单条圆弧含扇形顶点 `F.atAngle apex` 的紧目标集。 -/
def arcTarget (F : CircleChart) (l r apex : ℝ) : Set P :=
  insert (F.atAngle apex) (F.atAngle '' Set.Icc l r)

/-- 单条圆弧含扇形顶点 `F.atAngle apex` 的显式二进有限截断点集。 -/
def arcFinset (F : CircleChart) (l r apex : ℝ) (n : ℕ) : Finset P :=
  insert (F.atAngle apex) ((dyadicGrid l r n).image F.atAngle)

theorem isCompact_arcTarget (F : CircleChart) (l r apex : ℝ) :
    IsCompact (arcTarget F l r apex) :=
  (isCompact_Icc.image F.continuous_atAngle).insert (F.atAngle apex)

/-- 纯点集逼近接口：严格独立于 `DT.Mesh` 与 Delaunay 合法性。 -/
structure SiteApprox (K : Set P) where
  sites : ℕ → Finset P
  err : ℕ → ℝ
  err_nonneg : ∀ n, 0 ≤ err n
  subset : ∀ n, (sites n : Set P) ⊆ K
  mono : Monotone sites
  approx : ∀ n, ∀ z ∈ K, ∃ y ∈ sites n, dist z y ≤ err n
  tendsto_err : Tendsto err atTop (𝓝 0)

/-- 有限多条几何递减射线同时截断给出的纯点集逼近实例。 -/
def RaySystem.toSiteApprox (S : RaySystem) : SiteApprox S.targetSet where
  sites := S.siteFinset
  err := S.uniformErr
  err_nonneg := S.uniformErr_nonneg
  subset := S.siteFinset_subset_targetSet
  mono := S.siteFinset_mono
  approx := S.uniform_approx
  tendsto_err := S.tendsto_uniformErr

/-- 显式二进圆弧网格给出的纯点集逼近实例。 -/
def arcSiteApprox (F : CircleChart) {l r : ℝ} (hlr : l ≤ r) (apex : ℝ) :
    SiteApprox (arcTarget F l r apex) where
  sites := arcFinset F l r apex
  err := fun n => F.r * ((r - l) / (2 : ℝ) ^ n)
  err_nonneg := fun n => mul_nonneg F.pos.le (div_nonneg (sub_nonneg.mpr hlr) (by positivity))
  subset := by
    intro n x hx
    rw [Finset.mem_coe, arcFinset, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Set.mem_insert _ _
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      exact Set.mem_insert_of_mem _ ⟨s, dyadicGrid_subset_Icc hlr n hs, rfl⟩
  mono := by
    intro m n hmn x hx
    rw [arcFinset, Finset.mem_insert] at hx ⊢
    rcases hx with rfl | hx
    · exact Or.inl rfl
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
      exact Or.inr (Finset.mem_image.mpr ⟨s, dyadicGrid_mono l r hmn hs, rfl⟩)
  approx := by
    intro n x hx
    rcases hx with rfl | ⟨t, ht, rfl⟩
    · refine ⟨F.atAngle apex, Finset.mem_insert_self _ _, ?_⟩
      simpa [dist_self] using mul_nonneg F.pos.le (div_nonneg (sub_nonneg.mpr hlr) (by positivity))
    · obtain ⟨s, hs, hst⟩ := dyadicGrid_approx hlr n t ht
      refine ⟨F.atAngle s, Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨s, hs, rfl⟩), ?_⟩
      calc
        dist (F.atAngle t) (F.atAngle s) ≤ F.r * |t - s| := F.dist_atAngle_le t s
        _ = F.r * |s - t| := by rw [abs_sub_comm]
        _ ≤ F.r * ((r - l) / (2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left hst F.pos.le
  tendsto_err := by
    simpa using (tendsto_dyadic_step (r - l)).const_mul F.r

/-- 两个纯点集逼近的并集组合（例如“有限条几何递减射线”与“圆弧二进网格”同时截断）。 -/
def SiteApprox.union {K₁ K₂ : Set P} (A₁ : SiteApprox K₁) (A₂ : SiteApprox K₂) :
    SiteApprox (K₁ ∪ K₂) where
  sites := fun n => A₁.sites n ∪ A₂.sites n
  err := fun n => max (A₁.err n) (A₂.err n)
  err_nonneg := fun n => le_trans (A₁.err_nonneg n) (le_max_left _ _)
  subset := by
    intro n x hx
    rw [Finset.mem_coe, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact Or.inl (A₁.subset n hx)
    · exact Or.inr (A₂.subset n hx)
  mono := fun _ _ hmn => Finset.union_subset_union (A₁.mono hmn) (A₂.mono hmn)
  approx := by
    intro n z hz
    rcases hz with hz | hz
    · obtain ⟨y, hy, hd⟩ := A₁.approx n z hz
      exact ⟨y, Finset.mem_union_left _ hy, hd.trans (le_max_left _ _)⟩
    · obtain ⟨y, hy, hd⟩ := A₂.approx n z hz
      exact ⟨y, Finset.mem_union_right _ hy, hd.trans (le_max_right _ _)⟩
  tendsto_err := by
    simpa using A₁.tendsto_err.max A₂.tendsto_err

/-! ## 第四部分：接入原项目引理（`WedgeExpand`、`Wide`、`SpokeApprox`、`Fans`、`Limit`、`Four`） -/

/-- 接入 `WedgeExpand.wedge_expand`：当 `S : RaySystem` 中包含某条标准 `1/1.18` 保护射线时，
    自动放电 `ho : o ∈ S.targetSet` 与 `hray : ∀ i, o + (w0_rad * (1/1.18)^i) • v ∈ S.targetSet`。 -/
theorem RaySystem.wedge_expand_of_mem (S : RaySystem) {k : Fin S.m}
    {o u u0 w w0 v : P} {s t w0_rad : ℝ} (hw0_nn : 0 ≤ w0_rad)
    (hk : S.rays k = GeoRay.ofDecay118 o v w0_rad hw0_nn)
    (hs : 0 < s) (ht : 0 < t)
    (hfirst : 0.55 * max s t ≤ w0_rad)
    (hu0 : ‖u0‖ = 1) (hw0 : ‖w0‖ = 1) (hv : ‖v‖ = 1)
    (hu : ‖u - u0‖ ≤ 0.0005) (hw : ‖w - w0‖ ≤ 0.0005)
    (hnorm_u : 0.999 ≤ ‖u‖ ^ 2) (hnorm_w : 0.999 ≤ ‖w‖ ^ 2)
    (hdet_lo : 0.002 < det2 u0 w0) (hdet_hi : det2 u0 w0 < 0.748)
    (huv : 0.782 < det2 u0 v) (hvw : 0.782 < det2 v w0) :
    Four S.targetSet (o + s • u) (o + t • w) := by
  have ho : o ∈ S.targetSet := by
    have := S.base_mem_targetSet k
    rwa [hk] at this
  have hray : ∀ i : ℕ, o + (w0_rad * (1 / 1.18 : ℝ) ^ i) • v ∈ S.targetSet := by
    intro i
    have := S.pt_mem_targetSet k i
    rwa [hk] at this
  exact wedge_expand ho hray hs ht hfirst hu0 hw0 hv hu hw hnorm_u hnorm_w hdet_lo hdet_hi huv hvw

/-- 有限层 `Wedge` 接入：对给定 `(s, t)`，存在显式截断层阈值 `N`，
    使得对一切 `n ≥ N`，`Four (S.siteFinset n : Set P) (o + s • u) (o + t • w)` 在有限点集上直接成立。 -/
theorem RaySystem.wedge_expand_finite (S : RaySystem) {k : Fin S.m}
    {o u u0 w w0 v : P} {s t w0_rad : ℝ} (hw0_nn : 0 ≤ w0_rad)
    (hk : S.rays k = GeoRay.ofDecay118 o v w0_rad hw0_nn)
    (hs : 0 < s) (ht : 0 < t)
    (hfirst : 0.55 * max s t ≤ w0_rad)
    (hu0 : ‖u0‖ = 1) (hw0 : ‖w0‖ = 1) (hv : ‖v‖ = 1)
    (hu : ‖u - u0‖ ≤ 0.0005) (hw : ‖w - w0‖ ≤ 0.0005)
    (hnorm_u : 0.999 ≤ ‖u‖ ^ 2) (hnorm_w : 0.999 ≤ ‖w‖ ^ 2)
    (hdet_lo : 0.002 < det2 u0 w0) (hdet_hi : det2 u0 w0 < 0.748)
    (huv : 0.782 < det2 u0 v) (hvw : 0.782 < det2 v w0) :
    ∃ N : ℕ, ∀ n ≥ N, Four (S.siteFinset n : Set P) (o + s • u) (o + t • w) := by
  have hm : 0 < max s t := lt_of_lt_of_le hs (le_max_left s t)
  obtain ⟨i, hr_lo, hr_hi⟩ := pick_guard hm hfirst
  refine ⟨i + 1, fun n hn => ?_⟩
  have ho : o ∈ (S.siteFinset n : Set P) := by
    have := S.base_mem_siteFinset k n
    rwa [hk] at this
  have hwi : o + (w0_rad * (1 / 1.18 : ℝ) ^ i) • v ∈ (S.siteFinset n : Set P) := by
    have := S.pt_mem_siteFinset k (i := i) (n := n) (Nat.lt_of_succ_le hn)
    rwa [hk] at this
  set r := w0_rad * (1 / 1.18 : ℝ) ^ i
  have hr_pos : 0 < r := by
    have : 0 < 0.55 * max s t := by positivity
    linarith
  have hpert := det2_perturb_le hu0 hw0 hu hw
  have hpert_u := det2_perturb_left hv hu
  have hpert_w := det2_perturb_right hv hw
  have hduw_pos : 0 < det2 u w := by linarith [(abs_le.mp hpert).1]
  have hduw_hi : det2 u w ≤ 0.75 := by linarith [(abs_le.mp hpert).2]
  have hduv_lo : 0.78 ≤ det2 u v := by linarith [(abs_le.mp hpert_u).1]
  have hdvw_lo : 0.78 ≤ det2 v w := by linarith [(abs_le.mp hpert_w).1]
  refine wedge ho hwi hs ht hr_lo hr_hi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [turn_smul_add]
    exact mul_pos (mul_pos hs ht) hduw_pos
  · rw [turn_smul_add]
    have := mul_le_mul_of_nonneg_left hduw_hi (mul_pos hs ht).le
    linarith
  · rw [turn_smul_add]
    have := mul_le_mul_of_nonneg_left hduv_lo (mul_pos hs hr_pos).le
    linarith
  · rw [turn_smul_add]
    have := mul_le_mul_of_nonneg_left hdvw_lo (mul_pos hr_pos ht).le
    linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have := mul_le_mul_of_nonneg_left hnorm_u (sq_nonneg s)
    linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have := mul_le_mul_of_nonneg_left hnorm_w (sq_nonneg t)
    linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, one_pow, mul_one]

/-- 极限集 `S.targetSet` 上的 `Wide.wide_wedge` 接入。 -/
theorem RaySystem.wide_wedge_of_mem (S : RaySystem) {k : Fin S.m}
    {o u w v : P} {s t w0_rad : ℝ} (hw0_nn : 0 ≤ w0_rad)
    (hk : S.rays k = GeoRay.ofDecay118 o v w0_rad hw0_nn)
    (hs : 0 < s) (ht : 0 < t)
    (hfirst : 0.22 * max s t ≤ w0_rad)
    (hv : ‖v‖ = 1)
    (hdet_pos : 0 < det2 u w) (hdet_hi : det2 u w ≤ 0.2)
    (huv : 0.9 ≤ det2 u v) (hvw : 0.9 ≤ det2 v w)
    (hnorm_u : 0.9 ≤ ‖u‖ ^ 2) (hnorm_w : 0.9 ≤ ‖w‖ ^ 2) :
    Four S.targetSet (o + s • u) (o + t • w) := by
  have hm : 0 < max s t := lt_of_lt_of_le hs (le_max_left s t)
  obtain ⟨i, hr_lo, hr_hi⟩ := pick_wide hm hfirst
  have ho : o ∈ S.targetSet := by
    have := S.base_mem_targetSet k
    rwa [hk] at this
  have hwi : o + (w0_rad * (1 / 1.18 : ℝ) ^ i) • v ∈ S.targetSet := by
    have := S.pt_mem_targetSet k i
    rwa [hk] at this
  set r := w0_rad * (1 / 1.18 : ℝ) ^ i
  have hr_pos : 0 < r := by
    have : 0 < 0.22 * max s t := by positivity
    linarith
  refine wide_wedge ho hwi hs ht hr_lo hr_hi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [turn_smul_add]; exact mul_pos (mul_pos hs ht) hdet_pos
  · rw [turn_smul_add]
    have := mul_le_mul_of_nonneg_left hdet_hi (mul_pos hs ht).le
    linarith
  · rw [turn_smul_add]
    have := mul_le_mul_of_nonneg_left huv (mul_pos hs hr_pos).le
    linarith
  · rw [turn_smul_add]
    have := mul_le_mul_of_nonneg_left hvw (mul_pos hr_pos ht).le
    linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have := mul_le_mul_of_nonneg_left hnorm_u (sq_nonneg s)
    linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have := mul_le_mul_of_nonneg_left hnorm_w (sq_nonneg t)
    linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, one_pow, mul_one]

/-- 有限层 `Wide.wide_wedge` 接入：同样只需单条 `1/1.18` 保护射线截断到显式阈值 `N`。 -/
theorem RaySystem.wide_wedge_finite (S : RaySystem) {k : Fin S.m}
    {o u w v : P} {s t w0_rad : ℝ} (hw0_nn : 0 ≤ w0_rad)
    (hk : S.rays k = GeoRay.ofDecay118 o v w0_rad hw0_nn)
    (hs : 0 < s) (ht : 0 < t)
    (hfirst : 0.22 * max s t ≤ w0_rad)
    (hv : ‖v‖ = 1)
    (hdet_pos : 0 < det2 u w) (hdet_hi : det2 u w ≤ 0.2)
    (huv : 0.9 ≤ det2 u v) (hvw : 0.9 ≤ det2 v w)
    (hnorm_u : 0.9 ≤ ‖u‖ ^ 2) (hnorm_w : 0.9 ≤ ‖w‖ ^ 2) :
    ∃ N : ℕ, ∀ n ≥ N, Four (S.siteFinset n : Set P) (o + s • u) (o + t • w) := by
  have hm : 0 < max s t := lt_of_lt_of_le hs (le_max_left s t)
  obtain ⟨i, hr_lo, hr_hi⟩ := pick_wide hm hfirst
  refine ⟨i + 1, fun n hn => ?_⟩
  have ho : o ∈ (S.siteFinset n : Set P) := by
    have := S.base_mem_siteFinset k n
    rwa [hk] at this
  have hwi : o + (w0_rad * (1 / 1.18 : ℝ) ^ i) • v ∈ (S.siteFinset n : Set P) := by
    have := S.pt_mem_siteFinset k (i := i) (n := n) (Nat.lt_of_succ_le hn)
    rwa [hk] at this
  set r := w0_rad * (1 / 1.18 : ℝ) ^ i
  have hr_pos : 0 < r := by
    have : 0 < 0.22 * max s t := by positivity
    linarith
  refine wide_wedge ho hwi hs ht hr_lo hr_hi ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [turn_smul_add]; exact mul_pos (mul_pos hs ht) hdet_pos
  · rw [turn_smul_add]
    have := mul_le_mul_of_nonneg_left hdet_hi (mul_pos hs ht).le
    linarith
  · rw [turn_smul_add]
    have := mul_le_mul_of_nonneg_left huv (mul_pos hs hr_pos).le
    linarith
  · rw [turn_smul_add]
    have := mul_le_mul_of_nonneg_left hvw (mul_pos hr_pos ht).le
    linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have := mul_le_mul_of_nonneg_left hnorm_u (sq_nonneg s)
    linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have := mul_le_mul_of_nonneg_left hnorm_w (sq_nonneg t)
    linarith
  · rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hv, one_pow, mul_one]

/-- 联合“有限多条几何递减射线 + 换向圆弧二进网格”同时截断的显式纯点集逼近。 -/
def rayAndArcApprox (S : RaySystem) (F : CircleChart) {l r : ℝ} (hlr : l ≤ r) (apex : ℝ) :
    SiteApprox (S.targetSet ∪ arcTarget F l r apex) :=
  S.toSiteApprox.union (arcSiteApprox F hlr apex)

theorem isCompact_rayAndArcTarget (S : RaySystem) (F : CircleChart) (l r apex : ℝ) :
    IsCompact (S.targetSet ∪ arcTarget F l r apex) :=
  S.isCompact_targetSet.union (isCompact_arcTarget F l r apex)

/-- 接入 `SpokeApprox.spokes_of_grid_approx`：
    自动放电 `hε_lim` 与 `h_grid`，显式保留 `T : ℕ → Mesh` 及扇形边实现 `h_edges` 为未证前提。 -/
theorem spokes_of_dyadicGrid
    {T : ℕ → Mesh} {F : CircleChart} {l r apex : ℝ} (hlr : l ≤ r)
    (h_edges : ∀ n, ∀ s ∈ dyadicGrid l r n, s ∈ Set.Ioo l r →
      (T n).edge (F.atAngle apex) (F.atAngle s)) :
    Spokes T F l r apex := by
  refine spokes_of_grid_approx (grid := fun n => (dyadicGrid l r n : Set ℝ))
    (ε := fun n => (r - l) / (2 : ℝ) ^ n) (tendsto_dyadic_step (r - l)) ?_ ?_
  · intro n s hs hioo
    exact h_edges n s (Finset.mem_coe.mp hs) hioo
  · intro t ht
    refine Eventually.of_forall fun n => ?_
    obtain ⟨s, hs, hdist⟩ := dyadicGrid_approx hlr n t ⟨ht.1.le, ht.2.le⟩
    exact ⟨s, Finset.mem_coe.mpr hs, hdist⟩

/-- 进一步接入 `Fans.fan_pair`：在同样的网格边实现前提下推出同圆弧任意两点间的 `DT.Barrier`。 -/
theorem fan_pair_of_dyadicGrid
    {T : ℕ → Mesh} {F : CircleChart} {l r apex a c : ℝ}
    (hlr : l ≤ r) (rd : r < apex) (dl : apex < l + 2 * Real.pi)
    (ha : a ∈ Set.Icc l r) (hc : c ∈ Set.Icc l r) (ne : a ≠ c)
    (h_edges : ∀ n, ∀ s ∈ dyadicGrid l r n, s ∈ Set.Ioo l r →
      (T n).edge (F.atAngle apex) (F.atAngle s)) :
    Barrier T (F.atAngle a) (F.atAngle c) :=
  fan_pair (spokes_of_dyadicGrid hlr h_edges) rd dl ha hc ne

/-- 纯点集收敛推论（不涉及 `Mesh`）：任何 `SiteApprox K` 都为 `K` 中每点给出收敛采样序列。 -/
theorem SiteApprox.exists_seq {K : Set P} (A : SiteApprox K) :
    ∀ z ∈ K, ∃ a : ℕ → P, (∀ n, a n ∈ A.sites n) ∧ Tendsto a atTop (𝓝 z) := by
  intro z hz
  choose a ha hdist using fun n => A.approx n z hz
  refine ⟨a, ha, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) A.tendsto_err
  rw [dist_comm]
  exact hdist n

/-- 接入 `Limit.Sample`：若已存在 Delaunay 网格序列 `T` 且每层站点包含 `A.sites n`，
    则自动满足 `DT.Sample T K`。 -/
theorem SiteApprox.sample_of_sites_sup {K : Set P} (A : SiteApprox K)
    {T : ℕ → Mesh} (hsup : ∀ n, A.sites n ⊆ (T n).sites) :
    Sample T K := by
  intro z hz
  obtain ⟨a, ha, hlim⟩ := A.exists_seq z hz
  exact ⟨a, fun n => hsup n (ha n), hlim⟩

theorem RaySystem.sample_of_sites_sup (S : RaySystem)
    {T : ℕ → Mesh} (hsup : ∀ n, S.siteFinset n ⊆ (T n).sites) :
    Sample T S.targetSet :=
  S.toSiteApprox.sample_of_sites_sup hsup

/-- 接入 `Limit.limit_support`：只需外部给出合法 `T : ℕ → Mesh` 及站点包含 `S.siteFinset n`。 -/
theorem RaySystem.limit_support_of_sites_sup (S : RaySystem)
    {T : ℕ → Mesh} (hsup : ∀ n, S.siteFinset n ⊆ (T n).sites)
    {j : ℕ → ℕ} (hj : StrictMono j) {x y : ℕ → P} {p q : P}
    (edge : ∀ n, (T (j n)).edge (x n) (y n))
    (xp : Tendsto x atTop (𝓝 p)) (yq : Tendsto y atTop (𝓝 q)) :
    ∃ s v, Support S.targetSet p q s v :=
  limit_support (S.sample_of_sites_sup hsup) hj edge xp yq

/-- 接入 `Four.long_of_local`：若外部给出合法 `T : ℕ → Mesh` 且站点恰好为 `S.siteFinset n`，
    则自动放电 `IsCompact`、`sub` 与 `Sample` 三个前提。 -/
theorem RaySystem.long_of_local_of_sites_eq (S : RaySystem)
    {T : ℕ → Mesh} (hsites : ∀ n, (T n).sites = S.siteFinset n)
    (h : P → ℝ) (test : LocalTests T S.targetSet h) :
    Long T h := by
  refine long_of_local S.isCompact_targetSet ?_ ?_ h test
  · intro n x hx
    rw [hsites n] at hx
    exact S.siteFinset_subset_targetSet n hx
  · exact S.sample_of_sites_sup (fun n => by rw [hsites n])

/-! ## 第五部分：严格区分“点集逼近”与“Delaunay 合法性” -/

/-- 点集逼近与 Delaunay 合法性的显式契约边界（仅定义接口，**绝不假设其存在性**）。 -/
structure DelaunayRealization (K : Set P) (A : SiteApprox K) where
  mesh : ℕ → Mesh
  sites_eq : ∀ n, (mesh n).sites = A.sites n

theorem DelaunayRealization.sub {K : Set P} {A : SiteApprox K}
    (R : DelaunayRealization K A) :
    ∀ n, ∀ x ∈ (R.mesh n).sites, x ∈ K := by
  intro n x hx
  rw [R.sites_eq n] at hx
  exact A.subset n hx

theorem DelaunayRealization.sample {K : Set P} {A : SiteApprox K}
    (R : DelaunayRealization K A) :
    Sample R.mesh K :=
  A.sample_of_sites_sup (fun n => by rw [R.sites_eq n])

theorem DelaunayRealization.ends_of_zero {K : Set P} {A : SiteApprox K}
    (R : DelaunayRealization K A) {a b : P}
    (ha : a ∈ A.sites 0) (hb : b ∈ A.sites 0) :
    ∀ n, a ∈ (R.mesh n).sites ∧ b ∈ (R.mesh n).sites := by
  intro n
  rw [R.sites_eq n]
  exact ⟨A.mono (Nat.zero_le n) ha, A.mono (Nat.zero_le n) hb⟩

/-- 显式平面坐标点构造器（用于反例）。 -/
def pt2 (x y : ℝ) : P :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then x else y)

/-- 逻辑分离定理 1（反例）：拥有有限点集逼近并不自动蕴含任意平面连边满足 Delaunay 空圆性。
    对长菱形四点 `{(0,0), (2,0), (1,1/2), (1,-1/2)}`，长对角线 `(0,0)-(2,0)` 虽然满足 `Clear`，
    但严格违反 `DT.EmptyDisk`，因此在任何包含这四点的合法 `DT.Mesh` 中均不可能作为边出现。 -/
theorem bad_diag_not_emptyDisk :
    let p := pt2 0 0
    let q := pt2 2 0
    let a := pt2 1 (1 / 2)
    let b := pt2 1 (-(1 / 2))
    let S : Finset P := {p, q, a, b}
    Clear S p q ∧ ¬ EmptyDisk S p q := by
  intro p q a b S
  constructor
  · intro z hz ⟨hzp, hzq, hbet⟩
    have hmem : z = p ∨ z = q ∨ z = a ∨ z = b := by
      simpa [S] using hz
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hzp rfl
    · exact hzq rfl
    · have hpq : dist p q = 2 := by
        rw [dist_eq_norm]
        have hsq : ‖p - q‖ ^ 2 = 2 ^ 2 := by
          rw [norm2]; simp [p, q, pt2]; norm_num
        nlinarith [norm_nonneg (p - q)]
      have hpa : dist p a ^ 2 = (5 / 4 : ℝ) := by
        rw [dist_eq_norm, norm2]; simp [p, a, pt2]; norm_num
      have haq : dist a q ^ 2 = (5 / 4 : ℝ) := by
        rw [dist_eq_norm, norm2]; simp [a, q, pt2]; norm_num
      have hpa_gt : (1 : ℝ) < dist p a := by
        nlinarith [dist_nonneg (x := p) (y := a)]
      have haq_gt : (1 : ℝ) < dist a q := by
        nlinarith [dist_nonneg (x := a) (y := q)]
      unfold Between at hbet
      linarith
    · have hpq : dist p q = 2 := by
        rw [dist_eq_norm]
        have hsq : ‖p - q‖ ^ 2 = 2 ^ 2 := by
          rw [norm2]; simp [p, q, pt2]; norm_num
        nlinarith [norm_nonneg (p - q)]
      have hpb : dist p b ^ 2 = (5 / 4 : ℝ) := by
        rw [dist_eq_norm, norm2]; simp [p, b, pt2]; norm_num
      have hbq : dist b q ^ 2 = (5 / 4 : ℝ) := by
        rw [dist_eq_norm, norm2]; simp [b, q, pt2]; norm_num
      have hpb_gt : (1 : ℝ) < dist p b := by
        nlinarith [dist_nonneg (x := p) (y := b)]
      have hbq_gt : (1 : ℝ) < dist b q := by
        nlinarith [dist_nonneg (x := b) (y := q)]
      unfold Between at hbet
      linarith
  · rintro ⟨c, heq, hle⟩
    have hsq_eq : dist c p ^ 2 = dist c q ^ 2 := by rw [heq]
    have hsq_a : dist c p ^ 2 ≤ dist c a ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (hle a (by simp [S])) 2
    have hsq_b : dist c p ^ 2 ≤ dist c b ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (hle b (by simp [S])) 2
    simp only [dist_eq_norm, norm2, PiLp.sub_apply, p, q, a, b, pt2,
      ↓reduceIte, one_ne_zero] at hsq_eq hsq_a hsq_b
    linarith

/-- 逻辑分离定理 2（空边集不是合法 `Mesh`）：对任意至少含两个不同点的有限点集 `V`，
    空边关系 `fun _ _ => False` 无法构成 `DT.Mesh`（违反极大性 `Mesh.maximal`）。 -/
theorem empty_edge_not_mesh {V : Finset P} {x y : P}
    (hx : x ∈ V) (hy : y ∈ V) (hne : x ≠ y) :
    ¬ ∃ T : Mesh, T.sites = V ∧ ∀ u v, ¬ T.edge u v := by
  rintro ⟨T, hV, hno⟩
  let F : Finset (P × P) := (V ×ˢ V).filter (fun p => p.1 ≠ p.2)
  have hFne : F.Nonempty := ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩⟩
  obtain ⟨⟨u, v⟩, huv, hmin⟩ := Finset.exists_min_image F (fun p => dist p.1 p.2) hFne
  obtain ⟨hmem, hne_uv⟩ := Finset.mem_filter.mp huv
  obtain ⟨hu, hv⟩ := Finset.mem_product.mp hmem
  have hclear : Clear T.sites u v := by
    rintro z hz ⟨hzu, hzv, hbet⟩
    rw [hV] at hz
    have hlt : dist u z < dist u v := by
      unfold Between at hbet
      have hpos : 0 < dist z v := dist_pos.mpr hzv
      linarith
    have huz_mem : (u, z) ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hz⟩, hzu.symm⟩
    exact hlt.not_ge (hmin (u, z) huz_mem)
  have hcompat : Compatible T.edge u v := fun a b hab => (hno a b hab).elim
  have hedge : T.edge u v := T.maximal (hV ▸ hu) (hV ▸ hv) hne_uv hclear hcompat
  exact hno u v hedge

/-! ## 第六部分（Lean10F）：二进圆弧网格 `arcFinset` 的显式 `DT.Mesh`、`h_edges` 放电与全局扩展边界 -/

/-- 将第 `n` 层二进圆弧网格 `dyadicGrid l r n` 与顶点 `apex`（满足 `l < r < apex < l + 2π`）
    显式组织为按角严格递增的 `CircleSample F`，指定扇形顶点为 `apex`。 -/
def dyadicArcSample (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi) (n : ℕ) :
    CircleSample F where
  m := 2 ^ n + 2
  hm := Nat.le_add_left 2 (2 ^ n)
  ang := fun i => if i.val ≤ 2 ^ n then dyadicPt l r n i.val else apex
  strictMono := by
    intro i j hij
    have hrl : 0 < r - l := sub_pos.mpr hlr
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    dsimp only
    by_cases hi : i.val ≤ 2 ^ n
    · by_cases hj : j.val ≤ 2 ^ n
      · rw [ite_eq_left hi, ite_eq_left hj]
        unfold dyadicPt
        have hlt_cast : (i.val : ℝ) < (j.val : ℝ) := Nat.cast_lt.mpr hij
        have hdiv : (i.val : ℝ) / (2 : ℝ) ^ n < (j.val : ℝ) / (2 : ℝ) ^ n :=
          div_lt_div_of_pos_right hlt_cast h2pos
        linarith [mul_lt_mul_of_pos_right hdiv hrl]
      · rw [ite_eq_left hi, ite_eq_right hj]
        have hle_cast : (i.val : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hi
        have hq1 : (i.val : ℝ) / (2 : ℝ) ^ n ≤ 1 := (div_le_one h2pos).mpr hle_cast
        have hpt_le : dyadicPt l r n i.val ≤ r := by
          unfold dyadicPt
          nlinarith
        exact lt_of_le_of_lt hpt_le rd
    · have : i.val < j.val := hij
      have := j.isLt
      omega
  span_lt := by
    have hnot : ¬ (2 ^ n + 2 - 1 ≤ 2 ^ n) := by omega
    have h0 : 0 ≤ 2 ^ n := Nat.zero_le _
    dsimp only
    rw [ite_eq_right hnot, ite_eq_left h0]
    simpa [dyadicPt] using dl
  apexIdx := ⟨2 ^ n + 1, by omega⟩

theorem dyadicArcSample_apex (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi) (n : ℕ) :
    (dyadicArcSample F hlr rd dl n).apex = F.atAngle apex := by
  have hnot : ¬ (2 ^ n + 1 ≤ 2 ^ n) := by omega
  simp only [CircleSample.apex, CircleSample.pt, dyadicArcSample, ite_eq_right hnot]

theorem dyadicArcSample_sites_eq (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi) (n : ℕ) :
    (dyadicArcSample F hlr rd dl n).sites = arcFinset F l r apex n := by
  ext x
  simp only [CircleSample.sites, CircleSample.pt, arcFinset, dyadicGrid, Finset.mem_image,
    Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_range]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases hi : i.val ≤ 2 ^ n
    · right
      refine ⟨dyadicPt l r n i.val, ⟨i.val, Nat.lt_succ_of_le hi, rfl⟩, ?_⟩
      simp only [dyadicArcSample, ite_eq_left hi]
    · left
      simp only [dyadicArcSample, ite_eq_right hi]
  · rintro (rfl | ⟨s, ⟨k, hk, rfl⟩, rfl⟩)
    · refine ⟨(⟨2 ^ n + 1, by dsimp [dyadicArcSample]; omega⟩ :
        Fin (dyadicArcSample F hlr rd dl n).m), ?_⟩
      have hnot : ¬ (2 ^ n + 1 ≤ 2 ^ n) := by omega
      simp only [dyadicArcSample, ite_eq_right hnot]
    · have hkle : k ≤ 2 ^ n := Nat.lt_succ_iff.mp hk
      refine ⟨(⟨k, by dsimp [dyadicArcSample]; omega⟩ :
        Fin (dyadicArcSample F hlr rd dl n).m), ?_⟩
      simp only [dyadicArcSample, ite_eq_left hkle]

/-- 单空圆面二进网格的显式合法 `DT.Mesh` 序列（不假设目标边，直接由 `CircleSample.toMesh` 构造）。 -/
def arcFanMesh (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi) (n : ℕ) : Mesh :=
  (dyadicArcSample F hlr rd dl n).toMesh

theorem arcFanMesh_sites_eq (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi) (n : ℕ) :
    (arcFanMesh F hlr rd dl n).sites = arcFinset F l r apex n :=
  dyadicArcSample_sites_eq F hlr rd dl n

/-- 单空圆面上的实际 `DelaunayRealization` 实例：对单圆弧二进逼近构造合法有限 Delaunay 网格序列。 -/
def arcFanRealization (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi) :
    DelaunayRealization (arcTarget F l r apex) (arcSiteApprox F hlr.le apex) where
  mesh := arcFanMesh F hlr rd dl
  sites_eq := arcFanMesh_sites_eq F hlr rd dl

/-- `arcFanMesh` 中所有边共享同一空圆心证书 `c = F.center`。 -/
theorem arcFanMesh_shared_emptyDisk (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi) (n : ℕ) :
    ∃ c : P, ∀ x y, (arcFanMesh F hlr rd dl n).edge x y →
      dist c x = dist c y ∧ ∀ z ∈ (arcFanMesh F hlr rd dl n).sites, dist c x ≤ dist c z :=
  (dyadicArcSample F hlr rd dl n).fanEdge_shared_emptyDisk
    (dyadicArcSample F hlr rd dl n).empty_sites

/-- 放电 `h_edges`（全二进网格版本，含端点）：`arcFanMesh` 无条件包含从 `F.atAngle apex`
    到每个二进网格点 `F.atAngle s` 的扇形边。 -/
theorem arcFanMesh_edges_all (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi) (n : ℕ) :
    ∀ s ∈ dyadicGrid l r n, (arcFanMesh F hlr rd dl n).edge (F.atAngle apex) (F.atAngle s) := by
  intro s hs
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
  have hkle : k ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  let i : Fin (dyadicArcSample F hlr rd dl n).m := ⟨k, by dsimp [dyadicArcSample]; omega⟩
  have hi_ne : i ≠ (dyadicArcSample F hlr rd dl n).apexIdx := by
    intro h
    have hval := congrArg Fin.val h
    dsimp [i, dyadicArcSample] at hval
    omega
  have hspoke := (dyadicArcSample F hlr rd dl n).toMesh_spoke hi_ne
  have hpt : (dyadicArcSample F hlr rd dl n).pt i = F.atAngle (dyadicPt l r n k) := by
    change F.atAngle (if k ≤ 2 ^ n then dyadicPt l r n k else apex) = F.atAngle (dyadicPt l r n k)
    rw [ite_eq_left hkle]
  rwa [dyadicArcSample_apex, hpt] at hspoke

/-- 直接接入 `spokes_of_dyadicGrid`：对单空圆面无条件导出 `DT.Spokes`，零 `h_edges` 假设。 -/
theorem arcFanMesh_spokes (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi) :
    Spokes (arcFanMesh F hlr rd dl) F l r apex :=
  spokes_of_dyadicGrid hlr.le (fun n s hs _ => arcFanMesh_edges_all F hlr rd dl n s hs)

/-- 直接接入 `fan_pair_of_dyadicGrid`：对单空圆面无条件导出同弧任意两点间的 `DT.Barrier`。 -/
theorem arcFanMesh_fan_pair (F : CircleChart) {l r apex a c : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi)
    (ha : a ∈ Set.Icc l r) (hc : c ∈ Set.Icc l r) (ne : a ≠ c) :
    Barrier (arcFanMesh F hlr rd dl) (F.atAngle a) (F.atAngle c) :=
  fan_pair_of_dyadicGrid hlr.le rd dl ha hc ne
    (fun n s hs _ => arcFanMesh_edges_all F hlr rd dl n s hs)

/-- 直接接入 `Limit.Sample`：单空圆面显式网格序列无条件满足 `DT.Sample`。 -/
theorem arcFanMesh_sample (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi) :
    Sample (arcFanMesh F hlr rd dl) (arcTarget F l r apex) :=
  (arcFanRealization F hlr rd dl).sample

/-- 全局网格序列上的二进空圆面重剖分：
    给定任意全局 `T : ℕ → Mesh`（**不假设 `T n` 已含任何扇形目标边**），只要每层满足：
    1. 开圆盘 `B(F.center, F.r)` 不含 `(T n).sites` 中的点；
    2. `arcFinset F l r apex n ⊆ (T n).sites`；
    3. `(T n).sites` 中所有落在圆周 `∂B(F.center, F.r)` 上的点恰好属于 `arcFinset F l r apex n`，
    则逐层替换该面内连边所得全局网格序列 `T'` 保持点集与全部外部边不变，且无条件满足 `h_edges`、`Spokes` 与 `Barrier`。 -/
def retriangulateArcSeq {T : ℕ → Mesh} (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi)
    (hempty : ∀ n, ∀ z ∈ (T n).sites, F.r ≤ dist F.center z)
    (hsub : ∀ n, arcFinset F l r apex n ⊆ (T n).sites)
    (hon : ∀ n, ∀ z ∈ (T n).sites, dist F.center z = F.r → z ∈ arcFinset F l r apex n)
    (n : ℕ) : Mesh :=
  (dyadicArcSample F hlr rd dl n).retriangulateMesh (T n) (hempty n)
    (fun i => hsub n (by rw [← dyadicArcSample_sites_eq F hlr rd dl n]; exact (dyadicArcSample F hlr rd dl n).pt_mem_sites i))
    (fun z hz hdist => by
      have hmem : z ∈ (dyadicArcSample F hlr rd dl n).sites := by
        rw [dyadicArcSample_sites_eq F hlr rd dl n]
        exact hon n z hz hdist
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
      exact ⟨i, hi.symm⟩)

theorem retriangulateArcSeq_sites_eq {T : ℕ → Mesh} (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi)
    (hempty : ∀ n, ∀ z ∈ (T n).sites, F.r ≤ dist F.center z)
    (hsub : ∀ n, arcFinset F l r apex n ⊆ (T n).sites)
    (hon : ∀ n, ∀ z ∈ (T n).sites, dist F.center z = F.r → z ∈ arcFinset F l r apex n)
    (n : ℕ) :
    (retriangulateArcSeq F hlr rd dl hempty hsub hon n).sites = (T n).sites := rfl

theorem retriangulateArcSeq_edges {T : ℕ → Mesh} (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi)
    (hempty : ∀ n, ∀ z ∈ (T n).sites, F.r ≤ dist F.center z)
    (hsub : ∀ n, arcFinset F l r apex n ⊆ (T n).sites)
    (hon : ∀ n, ∀ z ∈ (T n).sites, dist F.center z = F.r → z ∈ arcFinset F l r apex n)
    (n : ℕ) :
    ∀ s ∈ dyadicGrid l r n,
      (retriangulateArcSeq F hlr rd dl hempty hsub hon n).edge (F.atAngle apex) (F.atAngle s) := by
  intro s hs
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hs
  have hkle : k ≤ 2 ^ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  let i : Fin (dyadicArcSample F hlr rd dl n).m := ⟨k, by dsimp [dyadicArcSample]; omega⟩
  have hi_ne : i ≠ (dyadicArcSample F hlr rd dl n).apexIdx := by
    intro h
    have hval := congrArg Fin.val h
    dsimp [i, dyadicArcSample] at hval
    omega
  have hspoke := (dyadicArcSample F hlr rd dl n).retriangulateMesh_spoke (T n) (hempty n)
    (fun j => hsub n (by rw [← dyadicArcSample_sites_eq F hlr rd dl n]; exact (dyadicArcSample F hlr rd dl n).pt_mem_sites j))
    (fun z hz hdist => by
      have hmem : z ∈ (dyadicArcSample F hlr rd dl n).sites := by
        rw [dyadicArcSample_sites_eq F hlr rd dl n]
        exact hon n z hz hdist
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
      exact ⟨j, hj.symm⟩)
    hi_ne
  have hpt : (dyadicArcSample F hlr rd dl n).pt i = F.atAngle (dyadicPt l r n k) := by
    change F.atAngle (if k ≤ 2 ^ n then dyadicPt l r n k else apex) = F.atAngle (dyadicPt l r n k)
    rw [ite_eq_left hkle]
  rwa [dyadicArcSample_apex, hpt] at hspoke

theorem retriangulateArcSeq_spokes {T : ℕ → Mesh} (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi)
    (hempty : ∀ n, ∀ z ∈ (T n).sites, F.r ≤ dist F.center z)
    (hsub : ∀ n, arcFinset F l r apex n ⊆ (T n).sites)
    (hon : ∀ n, ∀ z ∈ (T n).sites, dist F.center z = F.r → z ∈ arcFinset F l r apex n) :
    Spokes (retriangulateArcSeq F hlr rd dl hempty hsub hon) F l r apex :=
  spokes_of_dyadicGrid hlr.le
    (fun n s hs _ => retriangulateArcSeq_edges F hlr rd dl hempty hsub hon n s hs)

theorem retriangulateArcSeq_fan_pair {T : ℕ → Mesh} (F : CircleChart) {l r apex a c : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi)
    (ha : a ∈ Set.Icc l r) (hc : c ∈ Set.Icc l r) (ne : a ≠ c)
    (hempty : ∀ n, ∀ z ∈ (T n).sites, F.r ≤ dist F.center z)
    (hsub : ∀ n, arcFinset F l r apex n ⊆ (T n).sites)
    (hon : ∀ n, ∀ z ∈ (T n).sites, dist F.center z = F.r → z ∈ arcFinset F l r apex n) :
    Barrier (retriangulateArcSeq F hlr rd dl hempty hsub hon) (F.atAngle a) (F.atAngle c) :=
  fan_pair_of_dyadicGrid hlr.le rd dl ha hc ne
    (fun n s hs _ => retriangulateArcSeq_edges F hlr rd dl hempty hsub hon n s hs)

theorem retriangulateArcSeq_sample {T : ℕ → Mesh} {K : Set P} (F : CircleChart) {l r apex : ℝ}
    (hlr : l < r) (rd : r < apex) (dl : apex < l + 2 * Real.pi)
    (hempty : ∀ n, ∀ z ∈ (T n).sites, F.r ≤ dist F.center z)
    (hsub : ∀ n, arcFinset F l r apex n ⊆ (T n).sites)
    (hon : ∀ n, ∀ z ∈ (T n).sites, dist F.center z = F.r → z ∈ arcFinset F l r apex n)
    (hsamp : Sample T K) :
    Sample (retriangulateArcSeq F hlr rd dl hempty hsub hon) K :=
  hsamp

/-! ### 全局扩展不可推出的 `arcFinset` / `rayAndArcApprox` 形式化反例 -/

/-- 反例 A（`arcFinset` 上仅知存在 `DT.Mesh` 不能推出 `h_edges`）：
    对 `l = 0, r = π, apex = 3π/2, n = 1`，`π/2 ∈ dyadicGrid 0 π 1 ∩ Ioo 0 π`，
    存在完全同点集的合法 `T_alt : Mesh`（`T_alt.sites = arcFinset F 0 π (3π/2) 1`），
    却严格不含有目标扇形边 `(F.atAngle (3π/2), F.atAngle (π/2))`。 -/
theorem exists_arcMesh_without_dyadic_spoke (F : CircleChart) :
    Real.pi / 2 ∈ dyadicGrid 0 Real.pi 1 ∧
    Real.pi / 2 ∈ Set.Ioo 0 Real.pi ∧
    ∃ T_alt : Mesh,
      T_alt.sites = arcFinset F 0 Real.pi (3 * Real.pi / 2) 1 ∧
      ¬ T_alt.edge (F.atAngle (3 * Real.pi / 2)) (F.atAngle (Real.pi / 2)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmem_grid : Real.pi / 2 ∈ dyadicGrid 0 Real.pi 1 := by
    refine Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    unfold dyadicPt; ring
  have hmem_ioo : Real.pi / 2 ∈ Set.Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  refine ⟨hmem_grid, hmem_ioo, (quadCircleSample F ⟨0, by omega⟩).toMesh, ?_, ?_⟩
  · ext x
    simp only [CircleSample.toMesh_sites, CircleSample.sites, CircleSample.pt, quadCircleSample,
      arcFinset, dyadicGrid, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i
      · right; exact ⟨0, ⟨0, by omega, by unfold dyadicPt; ring⟩, rfl⟩
      · right; exact ⟨Real.pi / 2, ⟨1, by omega, by unfold dyadicPt; ring⟩, rfl⟩
      · right; exact ⟨Real.pi, ⟨2, by omega, by unfold dyadicPt; ring⟩, rfl⟩
      · left; rfl
    · rintro (rfl | ⟨s, ⟨k, hk, rfl⟩, rfl⟩)
      · exact ⟨⟨3, by omega⟩, rfl⟩
      · have hk3 : k < 3 := by omega
        interval_cases k
        · exact ⟨⟨0, by omega⟩, by unfold dyadicPt; simp⟩
        · exact ⟨⟨1, by omega⟩, by unfold dyadicPt; congr 1; simp; ring⟩
        · exact ⟨⟨2, by omega⟩, by unfold dyadicPt; congr 1; simp⟩
  · rintro ⟨i, j, hij, hx, hy⟩
    have hi : i = (⟨3, by omega⟩ : Fin 4) :=
      (quadCircleSample F ⟨0, by omega⟩).pt_injective
        (by simpa [CircleSample.pt, quadCircleSample] using hx.symm)
    have hj : j = (⟨1, by omega⟩ : Fin 4) :=
      (quadCircleSample F ⟨0, by omega⟩).pt_injective
        (by simpa [CircleSample.pt, quadCircleSample] using hy.symm)
    subst hi; subst hj
    rcases hij with ⟨_, h1 | h2⟩ | (h1 | h2)
    · simp [quadCircleSample] at h1
    · simp [quadCircleSample] at h2
    · have h := congrArg Fin.val h1; simp [CircleSample.next, quadCircleSample] at h
    · have h := congrArg Fin.val h2; simp [CircleSample.next, quadCircleSample] at h

/-- 反例 B（`rayAndArcApprox` 并集组合不自动保持单圆面的空圆证书）：
    若射线系统 `S` 含有一条以 `F.center` 为基点的几何递减射线，则组合逼近 `rayAndArcApprox`
    在每一层 `n` 的有限点集上均使圆周直径弦 `(F.atAngle 0, F.atAngle π)` 同时违反 `Clear` 与 `EmptyDisk`。 -/
theorem center_ray_breaks_rayAndArc_emptyDisk (F : CircleChart)
    (dir : P) (rad : ℝ) (hrad : 0 ≤ rad) (n : ℕ) :
    let R : GeoRay := GeoRay.ofDecay118 F.center dir rad hrad
    let S : RaySystem := ⟨1, fun _ => R, ∅⟩
    let A := rayAndArcApprox S F (l := 0) (r := Real.pi) Real.pi_pos.le (3 * Real.pi / 2)
    ¬ Clear (A.sites n) (F.atAngle 0) (F.atAngle Real.pi) ∧
    ¬ EmptyDisk (A.sites n) (F.atAngle 0) (F.atAngle Real.pi) := by
  intro R S A
  have hc : F.center ∈ A.sites n :=
    Finset.mem_union_left _ (S.base_mem_siteFinset (⟨0, by dsimp [S]; omega⟩ : Fin S.m) n)
  exact interior_site_breaks_emptyDisk_and_clear F hc

#print axioms GeoRay.trunc_subset_limitSet
#print axioms GeoRay.trunc_mono
#print axioms GeoRay.approx_limitSet
#print axioms GeoRay.tendsto_err
#print axioms GeoRay.isCompact_limitSet
#print axioms GeoRay.trunc_card_le
#print axioms GeoRay.ofDecay118_full_labels
#print axioms RaySystem.base_mem_siteFinset
#print axioms RaySystem.bases_subset_siteFinset
#print axioms RaySystem.siteFinset_subset_targetSet
#print axioms RaySystem.siteFinset_mono
#print axioms RaySystem.uniformErr_le_geom
#print axioms RaySystem.tendsto_uniformErr
#print axioms RaySystem.uniform_approx
#print axioms RaySystem.uniform_approx_eventually
#print axioms RaySystem.isCompact_targetSet
#print axioms RaySystem.countable_targetSet
#print axioms RaySystem.siteFinset_card_le
#print axioms dyadicGrid_subset_Icc
#print axioms dyadicGrid_mono
#print axioms dyadicGrid_approx
#print axioms CircleChart.dist_atAngle_le
#print axioms RaySystem.toSiteApprox
#print axioms arcSiteApprox
#print axioms SiteApprox.union
#print axioms rayAndArcApprox
#print axioms isCompact_rayAndArcTarget
#print axioms RaySystem.wedge_expand_of_mem
#print axioms RaySystem.wedge_expand_finite
#print axioms RaySystem.wide_wedge_of_mem
#print axioms RaySystem.wide_wedge_finite
#print axioms spokes_of_dyadicGrid
#print axioms fan_pair_of_dyadicGrid
#print axioms SiteApprox.exists_seq
#print axioms SiteApprox.sample_of_sites_sup
#print axioms RaySystem.sample_of_sites_sup
#print axioms RaySystem.limit_support_of_sites_sup
#print axioms RaySystem.long_of_local_of_sites_eq
#print axioms DelaunayRealization.sub
#print axioms DelaunayRealization.sample
#print axioms DelaunayRealization.ends_of_zero
#print axioms bad_diag_not_emptyDisk
#print axioms empty_edge_not_mesh
#print axioms dyadicArcSample
#print axioms dyadicArcSample_sites_eq
#print axioms arcFanMesh
#print axioms arcFanMesh_sites_eq
#print axioms arcFanRealization
#print axioms arcFanMesh_shared_emptyDisk
#print axioms arcFanMesh_edges_all
#print axioms arcFanMesh_spokes
#print axioms arcFanMesh_fan_pair
#print axioms arcFanMesh_sample
#print axioms retriangulateArcSeq
#print axioms retriangulateArcSeq_sites_eq
#print axioms retriangulateArcSeq_edges
#print axioms retriangulateArcSeq_spokes
#print axioms retriangulateArcSeq_fan_pair
#print axioms retriangulateArcSeq_sample
#print axioms exists_arcMesh_without_dyadic_spoke
#print axioms center_ray_breaks_rayAndArc_emptyDisk

end
end DT
