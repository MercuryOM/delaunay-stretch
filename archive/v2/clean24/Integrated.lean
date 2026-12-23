import Joint
import MeshBridge
import StrictSign
open Filter Topology Metric Set
open scoped RealInnerProductSpace Classical

namespace DT
namespace Lean13K
theorem lower_without_initial_mesh
    (D : RealConfigJointData)
    (hCore_compact : IsCompact D.Core) (hT0_compact : IsCompact D.T0)
    (A_core : SiteApprox D.Core) (A_T0 : SiteApprox D.T0)
    (depth : ℕ → ℕ) (hdepth_mono : Monotone depth) (hdepth_lim : Tendsto depth atTop atTop)
    (subdiv : ℕ → ℕ → ℕ) (hsub_mono : ∀ j, Monotone (fun n => subdiv n j))
    (minSub : ℕ → ℕ) (hminSub_lim : Tendsto minSub atTop atTop)
    (hminSub_le : ∀ n, ∀ j < depth n, minSub n ≤ subdiv n j)
    (hT0_err_anti : Antitone A_T0.err)
    (d_c : ℕ → ℕ) (hdc_lim : Tendsto d_c atTop atTop)
    (hsub_lim : ∀ j, Tendsto (fun n => subdiv n j) atTop atTop)
    -- 单层采样与有限接触角点条件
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
    -- `Center` 与 `LocalWalls` 最小剩余几何前提
    (hguards_core : ∀ n, Axial D.Core (Zheight n))
    (hE1_lo : -0.42 ≤ D.E 1) (hE1_hi : D.E 1 ≤ 0.25)
    (hCore_wing : ∀ p ∈ D.Core, p 0 ≠ 0 → -1.18 < p 1 ∧ p 1 < 1 ∧ -1 - p 1 < p 0)
    (wallsCert : ReducedLocalWallsCert D)
    -- 标签函数 `h`、正则性 `Regular` 与右臂 `00`/`01` 相邻检查（已消除 `11`/`12` 与整个左臂！）
    {U : ℝ} (hu : 1 ≤ U) {A : Set P} (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ D.K)
    (h : P → ℝ) (cont : ContinuousOn h D.K)
    (cal : h D.E - h (mirrorX D.E) = U * dist (mirrorX D.E) D.E)
    (hlabelsR : ∀ x ∈ rightPool D, ∀ y ∈ rightPool D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|)
    (hmirror_h : ∀ x ∈ D.K, ∀ y ∈ D.K, |h (mirrorX y) - h (mirrorX x)| = |h y - h x|)
    (h00 : Check D.K (rightTag D) h (shell (right D.K) D.E D.m D.k) 0 0)
    (h01 : Check D.K (rightTag D) h (shell (right D.K) D.E D.m D.k) 0 1)
    (h00_pool : CoverageLedger.CellOK (rightPool D) (rightTag D) h
      (shell (right D.K) D.E D.m D.k 0 ∩ rightPool D)
      (shell (right D.K) D.E D.m D.k 0 ∩ rightPool D))
    (h01_pool : CoverageLedger.CellOK (rightPool D) (rightTag D) h
      (shell (right D.K) D.E D.m D.k 0 ∩ rightPool D)
      (shell (right D.K) D.E D.m D.k 1))
    (reg : Regular D.K A h) :
    Witnesses U ∧ (∀ u : ℝ, Universal u → U ≤ u) := by
  obtain ⟨R⟩ := DT.realize_samples (K := D.K) (fullConfigSiteApprox A_core A_T0 D.E D.hk0 D.hk1 D.hT0_max depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti)
  obtain ⟨T', _, hsubK, hends, hsamp, ⟨hcenter⟩, hspokes, _, _, _⟩ :=
    joint_windows_and_center_from_template D A_core A_T0 depth hdepth_mono hdepth_lim
      subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti d_c hdc_lim hsub_lim
      hCore_sub hCore_onB hT0_sub hT0_onB
      h0_Core_corners h1_Core_corners h1_T0_corners h2_T0_corners
      hguards_core hE1_lo hE1_hi hCore_wing wallsCert R
  have hapex0_mem : D.F₀.atAngle D.apex₀ ∈ D.T0 :=
    A_T0.subset 0 (hT0_sub 0 (Finset.mem_insert_self _ _))
  have hcomp : IsCompact D.K :=
    isCompact_fullConfig hCore_compact hT0_compact D.hk0 D.hk1 D.hm0 (by norm_num : (0 : ℝ) ≤ 987) D.hT0_max
  let WR := mkRightWindow D hspokes wallsCert.fg hlabelsR
  let WL := mkLeftWindow D hspokes wallsCert.fg hlabelsR hmirror_h
  have hwallsR : WR.LocalWalls := right_localWalls D hspokes hapex0_mem wallsCert hlabelsR
  have hwallsL : WL.LocalWalls := left_localWalls_of_right D hspokes wallsCert.fg hlabelsR hmirror_h hwallsR
  have hadjR : WR.Adjacent := right_adjacent_of_00_01_pool D hspokes wallsCert.fg hlabelsR h00 h01 h00_pool h01_pool
  have hadjL : WL.Adjacent := left_adjacent_of_right D hspokes wallsCert.fg hlabelsR hmirror_h hadjR
  have hlong : Long T' h :=
    six_long hcenter hcomp hsubK hsamp WL WR (WL.complete hadjL hwallsL) (WR.complete hadjR hwallsR)
  have hwit : Witnesses U :=
    compact_lower hu T' (mirrorX D.E) D.E hends (mirrorX_E_ne_E D) D.K A hcomp hsubK h cont cal hlong reg
      (countable_cover exc count (cont.mono incl))
  exact ⟨hwit, (witnesses_iff U).mp hwit⟩
#print axioms lower_without_initial_mesh
end Lean13K
end DT
