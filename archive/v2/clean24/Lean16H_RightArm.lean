import Lean15F
import Lean15H_LowerSeams

/-!
# Lean16H：右臂低维归约总装与 14 个同条带极限基点闭合（独立命名空间 `DT.Lean16H`）

本模块严格只读导入 `Lean15F` 与 `Lean15H_LowerSeams`（及其传递 `.olean`），
使用单进程 `lean -j1 -DautoImplicit=false` 编译，零 `sorry`、零 `admit`、
零 `native_decide`、零自定义公理、**绝不将待证 `CellOK` 作为假设**。

核心推进（相对 `Lean15H` 与 `Lean15F`）：
1. **消除 `Lean15H` 对 14 个同条带极限基点的 `hfar : CellOK` 假设**：
   - 证明 `CellOK` 关于见证集合的反单调性 `cellOK_of_dom_mono`（从而 `CellOK (rightPool D) → CellOK D.K`）；
   - 证明无需 `g.f '' K_set ⊆ K_set` 的迭代预像回拉 `support_pull_preimage_iter` 与
     `copy_strip_lower_rail_stop`（统一覆盖 Strip 1/2/3 下轨，仅依赖原条带 `curvature (-1) < 0` 与像点成员性）；
   - **全部 14 个同条带极限基点 (`l = ∞`) 逐条闭合**（`#32, #34, #54, #56, #95, #96, #115, #116, #149, #150, #617, #618, #641, #642`）：
     - Strip 0 下轨（`#32 b0×Z`, `#34 b0×B`）：内点 `SameStrip` + 远端点 `Four D.K Z B`；
     - Strip 0 上轨（`#54 t0×C`, `#56 t0×T`）：内点直接复用 `UpperRailComplete.realFirstStripGuardSegs16`（`T:3` 保护盒，**无 `hcurv_top`/`hcos_top`/`hguard_top` 假设**）+ 远端点 `Four D.K C T`；
     - Strip 1 下轨（`#95 b1×T`, `#96 b1×U`）：内点预像回拉 `SameStrip` + 远端点 `Four D.K T U`；
     - Strip 1 上轨（`#115 t1×W0`, `#116 t1×P0`）：内点直接复用 `UpperRailComplete.realCopyStripGuardSegs10`（`D04` 保护盒，见证严格落在 `rightPool D`）+ 远端点 `Four (rightPool D) W0 P0`；
     - Strip 2 下轨（`#149 b2×P0`, `#150 b2×R0`）：内点 2 次迭代预像回拉 `SameStrip`（见证严格落在 `rightPool D`）+ 远端点 `Four (rightPool D) P0 R0`；
     - Strip 2 上轨（`#617 t2×W1`, `#618 t2×P1`）：经 `LocalFanReduction.pull_cellOK` 由 `#115, #116` **零新增见证**自动导出；
     - Strip 3 下轨（`#641 b3×P1`, `#642 b3×R1`）：经 `LocalFanReduction.pull_cellOK` 由 `#149, #150` **零新增见证**自动导出。
   - **同时消除 7 条 1D 异轨边线的 `hdual : CellOK` 假设**：
     以 `Four D_wit (S.rail (-1) S.lo) (S.rail 1 S.hi)` 直接导出 `cellOK_bot_bot_1d_edge_of_four` 与
     `cellOK_top_top_1d_edge_of_four`（精确对齐 `StripDualFourWitnesses.diagBotTop`）。
2. **内核 `decide` 核验 39 类归约到右臂 `00`/`01`/`00_pool`/`01_pool` 的精确分解与 `11`/`12` 原像映射**：
   - `reduced39 = reduced00 (21) + reduced01 (8) + reduced11 (6) + reduced12 (4)`；
   - `reduced00_pool = 7`、`reduced01_pool = 6`；
   - 全部 10 条 `bodySetPool` 归约格（`11` 块 6 格 + `12` 块 4 格）均经 `decide` 精确对应至
     `00`/`01` 中 `bothInPool = true` 的原像格。
3. **同一组真实标签 `fullConfigLabel`、同一重剖分网格 `T'`、同一 `rightTag D` 总装接入右臂 `00`/`01` 与 `Lean15F`**：
   - 证明 `rightTag_symm` 与 `RightShellCover`（不依赖 `T'`/`h`/`R2`）到 `h00, h01, h00_pool, h01_pool` 的精确分解定理
     `right_00_01_of_cover_and_reduced29`；
   - 证明 `unified_real_label_same_T_right_arm_00_01_and_lower`：联合 `Lean15F.fullConfigLabel_params_from_stripODE`、
     `Lean15H.r12k_unified_T_spokes_tag_and_seams`、`seam7_rightTag_all`、本模块 14 个同条带极限基点闭合与
     `Lean15F.lower_from_fullConfigLabel_and_stripODE`，在同一 `h := fullConfigLabel ...`、同一 `T'`、同一 `rightTag D` 下
     导出右臂 `00`/`01`（及 `WR.Adjacent` 含 `11`/`12`）并在显式剩余前提下导出下界 `Witnesses U ∧ (∀ u, Universal u → U ≤ u)`
     （**绝不假设上界 `Core U`**）。
-/

open Filter Topology Metric Set Real
open scoped RealInnerProductSpace Classical

namespace DT
namespace Lean16H
noncomputable section

open DT.CoverageLedger
open DT.Lean13G
open DT.Lean13K
open DT.Lean14B
open DT.Lean15F
open DT.Lean15H
open DT.LocalFanReduction

/-! ## 第一部分：见证域反单调、`rightTag` 对称性与无全域封闭预像回拉 -/

/-- `CellOK` 关于见证集合的反单调性：较小见证集 `D₁ ⊆ D₂` 给出更强的 `CellOK`。
    特别地，任意 `CellOK (rightPool D)` 自动推出 `CellOK D.K`。 -/
theorem cellOK_of_dom_mono {D₁ D₂ : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {A B : Set P} (hsub : D₁ ⊆ D₂) (hc : CellOK D₁ tag h A B) :
    CellOK D₂ tag h A B :=
  fun p hp q hq s v supp gap =>
    hc p hp q hq s v ⟨supp.1, supp.2.1, supp.2.2.1, fun z hz => supp.2.2.2 z (hsub hz)⟩ gap

/-- `rightPool D ⊆ D.K` 下，`CellOK (rightPool D) (rightTag D)` 自动升级为 `CellOK D.K (rightTag D)`。 -/
theorem cellOK_K_of_rightPool (D : RealConfigJointData) {h : P → ℝ} {A B : Set P}
    (hc : CellOK (rightPool D) (rightTag D) h A B) :
    CellOK D.K (rightTag D) h A B :=
  cellOK_of_dom_mono (rightPool_sub_K D) hc

/-- 线段真交叉 `Crosses` 的第一对端点对称性。 -/
private lemma crosses_symm_left {p q a b : P} (h : Crosses p q a b) : Crosses q p a b := by
  unfold Crosses at h ⊢
  refine ⟨?_, ?_⟩
  · have heq : turn q p a * turn q p b = turn p q a * turn p q b := by unfold turn; ring
    rw [heq]; exact h.1
  · have heq : turn a b q * turn a b p = turn a b p * turn a b q := by ring
    rw [heq]; exact h.2

/-- `rightTag D` 的对称性：`rightTag D p q → rightTag D q p`。 -/
theorem rightTag_symm (D : RealConfigJointData) :
    ∀ x y, rightTag D x y → rightTag D y x := by
  have hArc : ∀ idx p q, circleArcTag D idx p q → circleArcTag D idx q p := by
    rintro idx p q ⟨a, c, ha, hc, hne, hp, hq⟩
    exact ⟨c, a, hc, ha, hne.symm, hq, hp⟩
  have hCross : ∀ idx p q, circleCrossTag D idx p q → circleCrossTag D idx q p := by
    rintro idx p q ⟨t, ht, hcr⟩
    exact ⟨t, ht, crosses_symm_left hcr⟩
  intro x y htag
  rcases htag with hc | ⟨hcc, hnot⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
  · exact Or.inl (hArc .center x y hc)
  · exact Or.inr (Or.inl ⟨hCross .center x y hcc, hnot.symm⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨j, hArc (.right j) x y hj⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j, hCross (.right j) x y hj⟩))

/-- **单步预像回拉**（无需 `g.f '' K_set ⊆ K_set`）：
    任意 `Support K_set (g.f p) (g.f q)` 自动回拉至 `Support (g.f ⁻¹' K_set) p q`。 -/
theorem support_pull_preimage (g : Similar) {K_set : Set P} {p q v : P} {s : ℝ}
    (hsupp : Support K_set (g.f p) (g.f q) s v) :
    ∃ b w, Support (g.f ⁻¹' K_set) p q b w :=
  pull g (fun _ hx => hx) hsupp

/-- **迭代预像回拉**（覆盖 Strip 1/2/3 的 `m = 1, 2, 3` 次复制）：
    任意 `Support K_set (g.f^[m] p) (g.f^[m] q)` 自动回拉至 `Support (g.f^[m] ⁻¹' K_set) p q`。 -/
theorem support_pull_preimage_iter (g : Similar) (m : ℕ) {K_set : Set P} {p q v : P} {s : ℝ}
    (hsupp : Support K_set (g.f^[m] p) (g.f^[m] q) s v) :
    ∃ b w, Support (g.f^[m] ⁻¹' K_set) p q b w := by
  induction m generalizing K_set s v with
  | zero => exact ⟨s, v, by simpa using hsupp⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at hsupp
    obtain ⟨b₁, w₁, h₁⟩ := support_pull_preimage g hsupp
    obtain ⟨b₂, w₂, h₂⟩ := ih h₁
    refine ⟨b₂, w₂, ?_⟩
    simpa [Set.preimage, Function.iterate_succ_apply'] using h₂

/-- **`D.g` 作用下 `CellOK (rightPool D)` 的直接前推**（封装 `pull_cellOK`）。 -/
theorem cellOK_rightPool_map_g (D : RealConfigJointData) {h : P → ℝ}
    (hlabelsR : ∀ x ∈ rightPool D, ∀ y ∈ rightPool D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|)
    {U V : Set P} (hU : U ⊆ rightPool D) (hV : V ⊆ rightPool D)
    (hc : CellOK (rightPool D) (rightTag D) h U V) :
    CellOK (rightPool D) (rightTag D) h (D.g.f '' U) (D.g.f '' V) :=
  pull_cellOK D.g (rightPool_copies D) hlabelsR (rightTag_keep D) hU hV hc

/-- **一般复制条带下轨开内点支撑排除**（统一覆盖 `m = 0, 1, 2, 3` 及任意见证域 `K_set`）：
    无需 `g.f '' K_set ⊆ K_set`、无需端点 `NormalAt`。 -/
theorem copy_strip_lower_rail_stop {S : StripData} {K_set : Set P} (g_sim : Similar) (m : ℕ)
    {g_p g_q s : ℝ} {v : P}
    (hrail_img : ∀ g ∈ Icc S.lo S.hi, g_sim.f^[m] (S.rail (-1) g) ∈ K_set)
    (hmate_img : ∀ g ∈ Ioo S.lo S.hi, g_sim.f^[m] (S.rail 1 g) ∈ K_set)
    (hcurv_bot : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0)
    (hp : g_p ∈ Ioo S.lo S.hi) (hq : g_q ∈ Icc S.lo S.hi) (hne : g_p ≠ g_q)
    (hsupp : Support K_set (g_sim.f^[m] (S.rail (-1) g_p)) (g_sim.f^[m] (S.rail (-1) g_q)) s v) :
    False := by
  obtain ⟨b, w, hsupp'⟩ := support_pull_preimage_iter g_sim m hsupp
  have hmem : ∀ᶠ u in 𝓝 g_p, S.rail (-1) u ∈ g_sim.f^[m] ⁻¹' K_set :=
    Filter.mem_of_superset (Ioo_mem_nhds hp.1 hp.2) fun u hu => hrail_img u (Ioo_subset_Icc_self hu)
  have hbrk : Bracket (g_sim.f^[m] ⁻¹' K_set) (S.rail (-1) g_p) (S.rail (-1) g_q) :=
    S.strip_bracket_lower_rail hp hq hne hmem (hmate_img g_p hp) hcurv_bot
  exact bracket_stop hsupp' (S.rail_ne_of_ne (by norm_num) (Ioo_subset_Icc_self hp) hq hne) hbrk

/-! ## 第二部分：14 个同条带极限基点 (`l = ∞`) —— 零 `hfar : CellOK` 假设直接闭合！ -/

/-- **通用下轨极限基点定理（零 `hfar : CellOK` 假设！）**：
    对任意复制层 `m : ℕ`、任意端点 `g_end ∈ {lo, hi}` 与远端点 `g_far`：
    - `g = g_end`：同点平凡矛盾；
    - `g ∈ Ioo S.lo S.hi`：`copy_strip_lower_rail_stop` 直接得出 `False`；
    - `g = g_far`：显式 `Four` 见证 `hfour_ends` 经 `excludes_four` 直接得出 `False`。 -/
theorem cellOK_strip_lower_limit_base_of_four
    {K_set : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {S : StripData} (g_sim : Similar) (m : ℕ) {g_end g_far : ℝ}
    (hend : (g_end = S.lo ∧ g_far = S.hi) ∨ (g_end = S.hi ∧ g_far = S.lo))
    (hrail_img : ∀ g ∈ Icc S.lo S.hi, g_sim.f^[m] (S.rail (-1) g) ∈ K_set)
    (hmate_img : ∀ g ∈ Ioo S.lo S.hi, g_sim.f^[m] (S.rail 1 g) ∈ K_set)
    (hcurv_bot : ∀ g ∈ Ioo S.lo S.hi, S.curvature (-1) g < 0)
    (hfour_ends : Four K_set (g_sim.f^[m] (S.rail (-1) S.lo)) (g_sim.f^[m] (S.rail (-1) S.hi))) :
    CellOK K_set tag h ((fun g => g_sim.f^[m] (S.rail (-1) g)) '' Icc S.lo S.hi)
      {g_sim.f^[m] (S.rail (-1) g_end)} := by
  rintro _ ⟨g, hg, rfl⟩ q hq s v supp gap
  rw [mem_singleton_iff] at hq; subst hq
  have hlo_le_hi : S.lo ≤ S.hi := hg.1.trans hg.2
  have hg_end_icc : g_end ∈ Icc S.lo S.hi := by
    rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨le_rfl, hlo_le_hi⟩
    · exact ⟨hlo_le_hi, le_rfl⟩
  rcases endpoint_trichotomy hg hend with rfl | hioo | rfl
  · simp at gap
  · have hne : g ≠ g_end := by
      rcases hend with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hioo.1.ne'
      · exact hioo.2.ne
    exact (copy_strip_lower_rail_stop g_sim m hrail_img hmate_img hcurv_bot hioo hg_end_icc hne supp).elim
  · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (excludes_four supp (four_swap hfour_ends)).elim
    · exact (excludes_four supp hfour_ends).elim

/-- **首条带 `t0` 上轨极限基点定理（`#54 t0×C`, `#56 t0×T`，零 `hfar : CellOK`、直接复用 `realFirstStripGuardSegs16`）**。 -/
theorem cellOK_first_upper_limit_base_T3_of_four
    {K_set : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {S₀ : StripData} {g_end g_far : ℝ}
    (hend : (g_end = S₀.lo ∧ g_far = S₀.hi) ∨ (g_end = S₀.hi ∧ g_far = S₀.lo))
    (hlo : (-739086 / 1000000 : ℝ) ≤ S₀.lo) (hhi : S₀.hi ≤ -283907 / 1000000)
    (hT_box : S₀.rail 1 S₀.hi 0 ∈ Icc (52347 / 50000 : ℝ) (20939 / 20000) ∧
      S₀.rail 1 S₀.hi 1 ∈ Icc (-1517 / 20000 : ℝ) (-237 / 3125))
    (hxp_seg : ∀ gseg ∈ realFirstStripGuardSegs16, ∀ g ∈ Icc S₀.lo S₀.hi,
      g ∈ Icc gseg.base.a gseg.base.b → S₀.x' g ≤ gseg.base.xpHi)
    (hend_box : ∀ gseg ∈ realFirstStripGuardSegs16,
      let ga := max S₀.lo gseg.base.a
      let gb := min S₀.hi gseg.base.b
      ga ≤ gb →
        gseg.base.xLo ≤ S₀.x gb ∧ S₀.x ga ≤ gseg.base.xHi ∧
        gseg.base.rLo ≤ S₀.r gb ∧
        gseg.pxLo ≤ S₀.rail 1 ga 0 ∧ S₀.rail 1 gb 0 ≤ gseg.pxHi ∧
        gseg.pyLo ≤ S₀.rail 1 gb 1 ∧ S₀.rail 1 ga 1 ≤ gseg.pyHi)
    (hrail : ∀ g ∈ Icc S₀.lo S₀.hi, S₀.rail 1 g ∈ K_set)
    (hmates : ∀ g ∈ Ioo S₀.lo S₀.hi, S₀.rail (-1) g ∈ K_set)
    (hT3_mem : guardT3 (S₀.rail 1 S₀.hi) ∈ K_set)
    (hfour_top : Four K_set (S₀.rail 1 S₀.lo) (S₀.rail 1 S₀.hi)) :
    CellOK K_set tag h (S₀.rail 1 '' Icc S₀.lo S₀.hi) {S₀.rail 1 g_end} := by
  rintro _ ⟨g, hg, rfl⟩ q hq s v supp gap
  rw [mem_singleton_iff] at hq; subst hq
  have hlo_le_hi : S₀.lo ≤ S₀.hi := hg.1.trans hg.2
  have hg_end_icc : g_end ∈ Icc S₀.lo S₀.hi := by
    rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨le_rfl, hlo_le_hi⟩
    · exact ⟨hlo_le_hi, le_rfl⟩
  rcases endpoint_trichotomy hg hend with rfl | hioo | rfl
  · simp at gap
  · have hne : g ≠ g_end := by
      rcases hend with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hioo.1.ne'
      · exact hioo.2.ne
    exact (S₀.strip_stop_first_upper_rail_of_T3 hlo hhi hT_box hxp_seg hend_box
      hrail hmates hT3_mem hg hg_end_icc hne (Or.inl hioo) supp).elim
  · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (excludes_four supp (four_swap hfour_top)).elim
    · exact (excludes_four supp hfour_top).elim

/-- **缩放副本 `t1` 上轨极限基点定理（`#115 t1×W0`, `#116 t1×P0`，直接复用 `realCopyStripGuardSegs10` + `guardD04`，
    零 `hfar : CellOK`）**。 -/
theorem cellOK_copy_upper_limit_base_D04_of_four
    (D : RealConfigJointData) {K_set : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {S_copy : StripData} {g_end g_far : ℝ}
    (hend : (g_end = S_copy.lo ∧ g_far = S_copy.hi) ∨ (g_end = S_copy.hi ∧ g_far = S_copy.lo))
    (hH_lo : (-398988 / 1000000 : ℝ) ≤ S_copy.lo) (hG_hi : S_copy.hi ≤ -283907 / 1000000)
    (hH_box : S_copy.rail 1 S_copy.lo 0 ∈ Icc (104091 / 100000 : ℝ) (26023 / 25000) ∧
      S_copy.rail 1 S_copy.lo 1 ∈ Icc (-1407 / 25000 : ℝ) (-5627 / 100000))
    (hG_box : S_copy.rail 1 S_copy.hi 0 ∈ Icc (52347 / 50000 : ℝ) (20939 / 20000) ∧
      S_copy.rail 1 S_copy.hi 1 ∈ Icc (-1517 / 20000 : ℝ) (-237 / 3125))
    (hxp_seg : ∀ gseg ∈ realCopyStripGuardSegs10, ∀ g ∈ Icc S_copy.lo S_copy.hi,
      g ∈ Icc gseg.base.a gseg.base.b → S_copy.x' g ≤ gseg.base.xpHi)
    (hend_box : ∀ gseg ∈ realCopyStripGuardSegs10,
      let ga := max S_copy.lo gseg.base.a
      let gb := min S_copy.hi gseg.base.b
      ga ≤ gb →
        gseg.base.xLo ≤ S_copy.x gb ∧ S_copy.x ga ≤ gseg.base.xHi ∧
        gseg.base.rLo ≤ S_copy.r gb ∧
        gseg.pxLo ≤ S_copy.rail 1 ga 0 ∧ S_copy.rail 1 gb 0 ≤ gseg.pxHi ∧
        gseg.pyLo ≤ S_copy.rail 1 gb 1 ∧ S_copy.rail 1 ga 1 ≤ gseg.pyHi)
    (hrail_img : ∀ g ∈ Icc S_copy.lo S_copy.hi, D.g.f (S_copy.rail 1 g) ∈ K_set)
    (hmate_img : ∀ g ∈ Ioo S_copy.lo S_copy.hi, D.g.f (S_copy.rail (-1) g) ∈ K_set)
    (hD04_mem : guardD04 (D.g.f (S_copy.rail 1 S_copy.lo)) (D.g.f (S_copy.rail 1 S_copy.hi)) ∈ K_set)
    (hfour_top : Four K_set (D.g.f (S_copy.rail 1 S_copy.lo)) (D.g.f (S_copy.rail 1 S_copy.hi))) :
    CellOK K_set tag h ((fun g => D.g.f (S_copy.rail 1 g)) '' Icc S_copy.lo S_copy.hi)
      {D.g.f (S_copy.rail 1 g_end)} := by
  have ha1 : D.g.a = 1 := rfl
  have hb1 : D.g.b = -1 := rfl
  rintro _ ⟨g, hg, rfl⟩ q hq s v supp gap
  rw [mem_singleton_iff] at hq; subst hq
  have hlo_le_hi : S_copy.lo ≤ S_copy.hi := hg.1.trans hg.2
  have hg_end_icc : g_end ∈ Icc S_copy.lo S_copy.hi := by
    rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨le_rfl, hlo_le_hi⟩
    · exact ⟨hlo_le_hi, le_rfl⟩
  rcases endpoint_trichotomy hg hend with rfl | hioo | rfl
  · simp at gap
  · have hne : g ≠ g_end := by
      rcases hend with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hioo.1.ne'
      · exact hioo.2.ne
    exact (S_copy.strip_stop_copy_upper_rail_of_D04 D.g ha1 hb1 0
      le_rfl le_rfl hH_lo hG_hi hH_box hG_box hxp_seg hend_box
      (by simpa using hrail_img) (by simpa using hmate_img) (by simpa using hD04_mem)
      hg hg_end_icc hne (Or.inl hioo) (by simpa using supp)).elim
  · rcases hend with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (excludes_four supp (four_swap hfour_top)).elim
    · exact (excludes_four supp hfour_top).elim

/-- **14 个同条带极限基点 (`l = ∞`) 全量总装定理（零 `hfar : CellOK` 假设！）**：
    在同一组真实标签 `h` 与 `rightTag D` 下，一次性严格证出 `Lean13G.reduced39` 中全部
    **14 条条带局部接缝**（`#32, #34, #54, #56, #95, #96, #115, #116, #149, #150, #617, #618, #641, #642`）
    在各自极限基点 `q = R.base` 处的 `CellOK`！
    - 仅需 **5** 个原始非门端点 `Four` 见证（`(Z,B), (C,T), (T,U)` 在 `D.K`；`(W0,P0), (P0,R0)` 在 `rightPool D`）；
    - `#617, #618, #641, #642` **零新增见证**，直接经 `LocalFanReduction.pull_cellOK` 从 `#115, #116, #149, #150` 导出；
    - `#115, #116, #149, #150` 同时提供 `rightPool D`（直供 `h00_pool`）及经 `cellOK_K_of_rightPool` 自动升级的 `D.K`（直供 `h00`）！ -/
theorem strip14_limit_base_all
    (D : RealConfigJointData) {h : P → ℝ}
    (hlabelsR : ∀ x ∈ rightPool D, ∀ y ∈ rightPool D,
      |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|)
    (S₀ S_copy : StripData)
    -- Strip 0 (`b0, t0`: `[-X, G]`) 参数包络与 `T:3` 保护点
    (hS0_lo : (-739086 / 1000000 : ℝ) ≤ S₀.lo) (hS0_hi : S₀.hi ≤ -283907 / 1000000)
    (hT_box : S₀.rail 1 S₀.hi 0 ∈ Icc (52347 / 50000 : ℝ) (20939 / 20000) ∧
      S₀.rail 1 S₀.hi 1 ∈ Icc (-1517 / 20000 : ℝ) (-237 / 3125))
    (hxp_first : ∀ gseg ∈ realFirstStripGuardSegs16, ∀ g ∈ Icc S₀.lo S₀.hi,
      g ∈ Icc gseg.base.a gseg.base.b → S₀.x' g ≤ gseg.base.xpHi)
    (hend_first : ∀ gseg ∈ realFirstStripGuardSegs16,
      let ga := max S₀.lo gseg.base.a
      let gb := min S₀.hi gseg.base.b
      ga ≤ gb →
        gseg.base.xLo ≤ S₀.x gb ∧ S₀.x ga ≤ gseg.base.xHi ∧
        gseg.base.rLo ≤ S₀.r gb ∧
        gseg.pxLo ≤ S₀.rail 1 ga 0 ∧ S₀.rail 1 gb 0 ≤ gseg.pxHi ∧
        gseg.pyLo ≤ S₀.rail 1 gb 1 ∧ S₀.rail 1 ga 1 ≤ gseg.pyHi)
    -- Copy strip (`S_copy`: `[H, G]`) 参数包络与 `D04` 保护点
    (hH_lo : (-398988 / 1000000 : ℝ) ≤ S_copy.lo) (hG_hi : S_copy.hi ≤ -283907 / 1000000)
    (hC_le : S_copy.lo ≤ S_copy.hi)
    (hH_box : S_copy.rail 1 S_copy.lo 0 ∈ Icc (104091 / 100000 : ℝ) (26023 / 25000) ∧
      S_copy.rail 1 S_copy.lo 1 ∈ Icc (-1407 / 25000 : ℝ) (-5627 / 100000))
    (hG_box : S_copy.rail 1 S_copy.hi 0 ∈ Icc (52347 / 50000 : ℝ) (20939 / 20000) ∧
      S_copy.rail 1 S_copy.hi 1 ∈ Icc (-1517 / 20000 : ℝ) (-237 / 3125))
    (hxp_copy : ∀ gseg ∈ realCopyStripGuardSegs10, ∀ g ∈ Icc S_copy.lo S_copy.hi,
      g ∈ Icc gseg.base.a gseg.base.b → S_copy.x' g ≤ gseg.base.xpHi)
    (hend_copy : ∀ gseg ∈ realCopyStripGuardSegs10,
      let ga := max S_copy.lo gseg.base.a
      let gb := min S_copy.hi gseg.base.b
      ga ≤ gb →
        gseg.base.xLo ≤ S_copy.x gb ∧ S_copy.x ga ≤ gseg.base.xHi ∧
        gseg.base.rLo ≤ S_copy.r gb ∧
        gseg.pxLo ≤ S_copy.rail 1 ga 0 ∧ S_copy.rail 1 gb 0 ≤ gseg.pxHi ∧
        gseg.pyLo ≤ S_copy.rail 1 gb 1 ∧ S_copy.rail 1 ga 1 ≤ gseg.pyHi)
    -- 曲率负性（仅下轨；上轨已由 16/10 段保护盒完全消除！）
    (hcurv0_bot : ∀ g ∈ Ioo S₀.lo S₀.hi, S₀.curvature (-1) g < 0)
    (hcurvC_bot : ∀ g ∈ Ioo S_copy.lo S_copy.hi, S_copy.curvature (-1) g < 0)
    -- 构型与 `rightPool D` 归属（注：`b1` 的开内点属于 `rightPool D`，`b1` 端点 `T, U` 位于 `core`）
    (hb0_mem : ∀ g ∈ Icc S₀.lo S₀.hi, S₀.rail (-1) g ∈ D.K)
    (ht0_mem : ∀ g ∈ Icc S₀.lo S₀.hi, S₀.rail 1 g ∈ D.K)
    (hT3_mem : guardT3 (S₀.rail 1 S₀.hi) ∈ D.K)
    (hb1_mem : ∀ g ∈ Icc S_copy.lo S_copy.hi, D.g.f (S_copy.rail (-1) g) ∈ D.K)
    (hb1_pool_ioo : ∀ g ∈ Ioo S_copy.lo S_copy.hi, D.g.f (S_copy.rail (-1) g) ∈ rightPool D)
    (ht1_pool : ∀ g ∈ Icc S_copy.lo S_copy.hi, D.g.f (S_copy.rail 1 g) ∈ rightPool D)
    (hb2_pool : ∀ g ∈ Icc S_copy.lo S_copy.hi, D.g.f^[2] (S_copy.rail (-1) g) ∈ rightPool D)
    (hD04_pool : guardD04 (D.g.f (S_copy.rail 1 S_copy.lo)) (D.g.f (S_copy.rail 1 S_copy.hi)) ∈ rightPool D)
    -- 全部 5 对原始端点 `Four` 见证（零 `CellOK` 假设！）
    (hfour_ZB : Four D.K (S₀.rail (-1) S₀.lo) (S₀.rail (-1) S₀.hi))
    (hfour_CT : Four D.K (S₀.rail 1 S₀.lo) (S₀.rail 1 S₀.hi))
    (hfour_TU : Four D.K (D.g.f (S_copy.rail (-1) S_copy.lo)) (D.g.f (S_copy.rail (-1) S_copy.hi)))
    (hfour_W0P0 : Four (rightPool D) (D.g.f (S_copy.rail 1 S_copy.lo)) (D.g.f (S_copy.rail 1 S_copy.hi)))
    (hfour_P0R0 : Four (rightPool D) (D.g.f^[2] (S_copy.rail (-1) S_copy.lo)) (D.g.f^[2] (S_copy.rail (-1) S_copy.hi))) :
    let b0 := S₀.rail (-1) '' Icc S₀.lo S₀.hi
    let t0 := S₀.rail 1 '' Icc S₀.lo S₀.hi
    let b1 := (fun g => D.g.f (S_copy.rail (-1) g)) '' Icc S_copy.lo S_copy.hi
    let t1 := (fun g => D.g.f (S_copy.rail 1 g)) '' Icc S_copy.lo S_copy.hi
    let b2 := (fun g => D.g.f^[2] (S_copy.rail (-1) g)) '' Icc S_copy.lo S_copy.hi
    let t2 := D.g.f '' t1
    let b3 := D.g.f '' b2
    let pZ := S₀.rail (-1) S₀.lo
    let pB := S₀.rail (-1) S₀.hi
    let pC := S₀.rail 1 S₀.lo
    let pT := S₀.rail 1 S₀.hi
    let pT1 := D.g.f (S_copy.rail (-1) S_copy.lo)
    let pU := D.g.f (S_copy.rail (-1) S_copy.hi)
    let pW0 := D.g.f (S_copy.rail 1 S_copy.lo)
    let pP0 := D.g.f (S_copy.rail 1 S_copy.hi)
    let pP0b := D.g.f^[2] (S_copy.rail (-1) S_copy.lo)
    let pR0 := D.g.f^[2] (S_copy.rail (-1) S_copy.hi)
    let pW1 := D.g.f pW0
    let pP1 := D.g.f pP0
    let pP1b := D.g.f pP0b
    let pR1 := D.g.f pR0
    -- Strip 0 (`00` / `D.K`): #32, #34, #54, #56
    CellOK D.K (rightTag D) h b0 {pZ} ∧
    CellOK D.K (rightTag D) h b0 {pB} ∧
    CellOK D.K (rightTag D) h t0 {pC} ∧
    CellOK D.K (rightTag D) h t0 {pT} ∧
    -- Strip 1 (`00` / `D.K` & `rightPool D`): #95, #96, #115, #116
    CellOK D.K (rightTag D) h b1 {pT1} ∧
    CellOK D.K (rightTag D) h b1 {pU} ∧
    CellOK (rightPool D) (rightTag D) h t1 {pW0} ∧
    CellOK (rightPool D) (rightTag D) h t1 {pP0} ∧
    -- Strip 2 lower (`00` / `rightPool D`): #149, #150
    CellOK (rightPool D) (rightTag D) h b2 {pP0b} ∧
    CellOK (rightPool D) (rightTag D) h b2 {pR0} ∧
    -- Strip 2 upper (`11` / `rightPool D`, 零新增见证!): #617, #618
    CellOK (rightPool D) (rightTag D) h t2 {pW1} ∧
    CellOK (rightPool D) (rightTag D) h t2 {pP1} ∧
    -- Strip 3 lower (`11` / `rightPool D`, 零新增见证!): #641, #642
    CellOK (rightPool D) (rightTag D) h b3 {pP1b} ∧
    CellOK (rightPool D) (rightTag D) h b3 {pR1} := by
  intro b0 t0 b1 t1 b2 t2 b3 pZ pB pC pT pT1 pU pW0 pP0 pP0b pR0 pW1 pP1 pP1b pR1
  have hlo_le_hiC : S_copy.lo ≤ S_copy.hi := hC_le
  -- Strip 0
  have h32 : CellOK D.K (rightTag D) h b0 {pZ} := by
    simpa [b0, pZ] using cellOK_strip_lower_limit_base_of_four (tag := rightTag D) (h := h)
      (S := S₀) D.g 0 (Or.inl ⟨rfl, rfl⟩)
      (by simpa using hb0_mem) (fun g hg => by simpa using ht0_mem g (Ioo_subset_Icc_self hg))
      hcurv0_bot (by simpa using hfour_ZB)
  have h34 : CellOK D.K (rightTag D) h b0 {pB} := by
    simpa [b0, pB] using cellOK_strip_lower_limit_base_of_four (tag := rightTag D) (h := h)
      (S := S₀) D.g 0 (Or.inr ⟨rfl, rfl⟩)
      (by simpa using hb0_mem) (fun g hg => by simpa using ht0_mem g (Ioo_subset_Icc_self hg))
      hcurv0_bot (by simpa using hfour_ZB)
  have h54 : CellOK D.K (rightTag D) h t0 {pC} :=
    cellOK_first_upper_limit_base_T3_of_four (Or.inl ⟨rfl, rfl⟩) hS0_lo hS0_hi hT_box
      hxp_first hend_first ht0_mem (fun g hg => hb0_mem g (Ioo_subset_Icc_self hg)) hT3_mem hfour_CT
  have h56 : CellOK D.K (rightTag D) h t0 {pT} :=
    cellOK_first_upper_limit_base_T3_of_four (Or.inr ⟨rfl, rfl⟩) hS0_lo hS0_hi hT_box
      hxp_first hend_first ht0_mem (fun g hg => hb0_mem g (Ioo_subset_Icc_self hg)) hT3_mem hfour_CT
  -- Strip 1 lower (`b1` over `D.K`)
  have ht1_K : ∀ g ∈ Icc S_copy.lo S_copy.hi, D.g.f (S_copy.rail 1 g) ∈ D.K :=
    fun g hg => rightPool_sub_K D (ht1_pool g hg)
  have h95 : CellOK D.K (rightTag D) h b1 {pT1} := by
    simpa [b1, pT1] using cellOK_strip_lower_limit_base_of_four (tag := rightTag D) (h := h)
      (S := S_copy) D.g 1 (Or.inl ⟨rfl, rfl⟩)
      (by simpa using hb1_mem) (fun g hg => by simpa using ht1_K g (Ioo_subset_Icc_self hg))
      hcurvC_bot (by simpa using hfour_TU)
  have h96 : CellOK D.K (rightTag D) h b1 {pU} := by
    simpa [b1, pU] using cellOK_strip_lower_limit_base_of_four (tag := rightTag D) (h := h)
      (S := S_copy) D.g 1 (Or.inr ⟨rfl, rfl⟩)
      (by simpa using hb1_mem) (fun g hg => by simpa using ht1_K g (Ioo_subset_Icc_self hg))
      hcurvC_bot (by simpa using hfour_TU)
  -- Strip 1 upper (`t1` over `rightPool D`)
  have h115 : CellOK (rightPool D) (rightTag D) h t1 {pW0} :=
    cellOK_copy_upper_limit_base_D04_of_four D (Or.inl ⟨rfl, rfl⟩) hH_lo hG_hi hH_box hG_box
      hxp_copy hend_copy ht1_pool hb1_pool_ioo hD04_pool hfour_W0P0
  have h116 : CellOK (rightPool D) (rightTag D) h t1 {pP0} :=
    cellOK_copy_upper_limit_base_D04_of_four D (Or.inr ⟨rfl, rfl⟩) hH_lo hG_hi hH_box hG_box
      hxp_copy hend_copy ht1_pool hb1_pool_ioo hD04_pool hfour_W0P0
  -- Strip 2 lower (`b2` over `rightPool D`; `t2` 自动由 `rightPool_copies` 得出!)
  have ht2_pool : ∀ g ∈ Ioo S_copy.lo S_copy.hi, D.g.f^[2] (S_copy.rail 1 g) ∈ rightPool D := by
    intro g hg
    have hm := rightPool_copies D _ (ht1_pool g (Ioo_subset_Icc_self hg))
    simpa [Function.iterate_succ_apply', Function.iterate_one] using hm
  have h149 : CellOK (rightPool D) (rightTag D) h b2 {pP0b} := by
    simpa [b2, pP0b] using cellOK_strip_lower_limit_base_of_four (tag := rightTag D) (h := h)
      (S := S_copy) D.g 2 (Or.inl ⟨rfl, rfl⟩) hb2_pool ht2_pool hcurvC_bot hfour_P0R0
  have h150 : CellOK (rightPool D) (rightTag D) h b2 {pR0} := by
    simpa [b2, pR0] using cellOK_strip_lower_limit_base_of_four (tag := rightTag D) (h := h)
      (S := S_copy) D.g 2 (Or.inr ⟨rfl, rfl⟩) hb2_pool ht2_pool hcurvC_bot hfour_P0R0
  -- Strip 2 upper (`t2 = D.g.f '' t1`, 零新增见证!)
  have ht1_sub : t1 ⊆ rightPool D := by
    rintro _ ⟨g, hg, rfl⟩; exact ht1_pool g hg
  have hW0_mem : pW0 ∈ rightPool D := ht1_pool S_copy.lo ⟨le_rfl, hlo_le_hiC⟩
  have hP0_mem : pP0 ∈ rightPool D := ht1_pool S_copy.hi ⟨hlo_le_hiC, le_rfl⟩
  have h617 : CellOK (rightPool D) (rightTag D) h t2 {pW1} := by
    simpa [t2, pW1, Set.image_singleton] using
      cellOK_rightPool_map_g D hlabelsR ht1_sub (singleton_subset_iff.mpr hW0_mem) h115
  have h618 : CellOK (rightPool D) (rightTag D) h t2 {pP1} := by
    simpa [t2, pP1, Set.image_singleton] using
      cellOK_rightPool_map_g D hlabelsR ht1_sub (singleton_subset_iff.mpr hP0_mem) h116
  -- Strip 3 lower (`b3 = D.g.f '' b2`, 零新增见证!)
  have hb2_sub : b2 ⊆ rightPool D := by
    rintro _ ⟨g, hg, rfl⟩; exact hb2_pool g hg
  have hP0b_mem : pP0b ∈ rightPool D := hb2_pool S_copy.lo ⟨le_rfl, hlo_le_hiC⟩
  have hR0_mem : pR0 ∈ rightPool D := hb2_pool S_copy.hi ⟨hlo_le_hiC, le_rfl⟩
  have h641 : CellOK (rightPool D) (rightTag D) h b3 {pP1b} := by
    simpa [b3, pP1b, Set.image_singleton] using
      cellOK_rightPool_map_g D hlabelsR hb2_sub (singleton_subset_iff.mpr hP0b_mem) h149
  have h642 : CellOK (rightPool D) (rightTag D) h b3 {pR1} := by
    simpa [b3, pR1, Set.image_singleton] using
      cellOK_rightPool_map_g D hlabelsR hb2_sub (singleton_subset_iff.mpr hR0_mem) h150
  exact ⟨h32, h34, h54, h56, h95, h96, h115, h116, h149, h150, h617, h618, h641, h642⟩

/-- 将任一极限基点 `CellOK` 与 `l ∈ ℕ` 处 `hnat` 合流至整条射线 `R.limitSet`。 -/
theorem strip_limitSet_of_base_and_nat {K_set : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {A : Set P} (R : GeoRay)
    (hbase : CellOK K_set tag h A {R.base})
    (hnat : ∀ p ∈ A, ∀ l : ℕ, Passed K_set tag h p (R.pt l)) :
    CellOK K_set tag h A R.limitSet :=
  cellOK_of_insert_right hbase <| cellOK_of_passed <| by
    intro p hp _ hq
    rcases hq with ⟨l, rfl⟩
    exact hnat p hp l

/-! ## 第三部分：7 条 1D 异轨边线 —— 消除 `Lean15H` 的 `hdual : CellOK` 假设！ -/

/-- **下轨 × 下一条带下轨 1D 边线（零 `hdual : CellOK` 假设）**：
    远双端点 `(S.rail (-1) S.lo, S.rail 1 S.hi)` 直接由 `Four` 见证 `hdual_four`
    （即 `StripDualFourWitnesses.diagBotTop`）放电！ -/
theorem cellOK_bot_bot_1d_edge_of_four (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} {S : StripData} {γ₂ : ℝ → P} {v_lo v_hi : ℝ}
    (hcoinc : γ₂ v_lo = S.rail 1 S.hi)
    (hbot_mem : ∀ u ∈ Icc S.lo S.hi, S.rail (-1) u ∈ K_set)
    (htop_mem : ∀ u ∈ Ioo S.lo S.hi, S.rail 1 u ∈ K_set)
    (hdiff_neg : ∀ u ∈ Ioo S.lo S.hi, ⟪S.normal (-1) u, S.rail 1 S.hi - S.rail (-1) u⟫ < 0)
    (hgate : |h (S.rail 1 S.hi) - h (S.rail (-1) S.hi)| ≤ dist (S.rail (-1) S.hi) (S.rail 1 S.hi))
    (hdual_four : Four K_set (S.rail (-1) S.lo) (S.rail 1 S.hi))
    (h2d_open : ∀ u ∈ Icc S.lo S.hi, ∀ v ∈ Ioc v_lo v_hi, Passed K_set (rightTag D) h (S.rail (-1) u) (γ₂ v)) :
    CellOK K_set (rightTag D) h (S.rail (-1) '' Icc S.lo S.hi) (γ₂ '' Icc v_lo v_hi) :=
  cellOK_bot_bot_1d_edge_rightTag D hcoinc hbot_mem htop_mem hdiff_neg hgate
    (cellOK_singleton_four (Or.inl hdual_four)) h2d_open

/-- **上轨 × 下一条带上轨 1D 边线（零 `hdual : CellOK` 假设）**：
    远双端点 `(S.rail (-1) S.lo, S.rail 1 S.hi)` 直接由 `Four` 见证 `hdual_four` 放电！ -/
theorem cellOK_top_top_1d_edge_of_four (D : RealConfigJointData)
    {K_set : Set P} {h : P → ℝ} {S : StripData} {γ₁ : ℝ → P} {u_lo u_hi : ℝ}
    (hcoinc : γ₁ u_hi = S.rail (-1) S.lo)
    (htop_mem : ∀ v ∈ Icc S.lo S.hi, S.rail 1 v ∈ K_set)
    (hbot_mem : ∀ v ∈ Ioo S.lo S.hi, S.rail (-1) v ∈ K_set)
    (hdiff_neg : ∀ v ∈ Ioo S.lo S.hi, ⟪S.normal 1 v, S.rail (-1) S.lo - S.rail 1 v⟫ < 0)
    (hgate : |h (S.rail 1 S.lo) - h (S.rail (-1) S.lo)| ≤ dist (S.rail (-1) S.lo) (S.rail 1 S.lo))
    (hdual_four : Four K_set (S.rail (-1) S.lo) (S.rail 1 S.hi))
    (h2d_open : ∀ u ∈ Ico u_lo u_hi, ∀ v ∈ Icc S.lo S.hi, Passed K_set (rightTag D) h (γ₁ u) (S.rail 1 v)) :
    CellOK K_set (rightTag D) h (γ₁ '' Icc u_lo u_hi) (S.rail 1 '' Icc S.lo S.hi) :=
  cellOK_top_top_1d_edge_rightTag D hcoinc htop_mem hbot_mem hdiff_neg hgate
    (cellOK_singleton_four (Or.inl hdual_four)) h2d_open

/-! ## 第四部分：内核 `decide` 核验 39 类归约到右臂 `00`/`01`/`00_pool`/`01_pool` 与 `11`/`12` 原像映射 -/

def isReduced00 (a b : SiteL0) : Bool :=
  reduced39.any fun e =>
    match e.pair with
    | .b00 x y => (x == a && y == b) || (x == b && y == a)
    | _ => false

def isReduced01 (a : SiteL0) (b : SiteP) : Bool :=
  reduced39.any fun e =>
    match e.pair with
    | .b01 x y => x == a && y == b
    | _ => false

def isBlock11 (e : ReducedPairEntry) : Bool :=
  match e.pair with | .b11 _ _ => true | _ => false

def isBlock12 (e : ReducedPairEntry) : Bool :=
  match e.pair with | .b12 _ _ => true | _ => false

def isBlock00 (e : ReducedPairEntry) : Bool :=
  match e.pair with | .b00 _ _ => true | _ => false

def isBlock01 (e : ReducedPairEntry) : Bool :=
  match e.pair with | .b01 _ _ => true | _ => false

/-- `11`/`12` 块全部 10 条 `bodySetPool` 归约格到 `00`/`01` 中 `bothInPool = true` 原像格的精确映射 `(targetPid, preimagePid)`。 -/
def preimage10 : List (Nat × Nat) :=
  [ (719, 348),  -- 12: t2 × t3      ← 01_pool: t1 × t2
    (749, 378),  -- 12: b3 × b4      ← 01_pool: b2 × b3
    (737, 366),  -- 12: a2_L1 × W2   ← 01_pool: a1_L0 × W1
    (804, 503),  -- 12: R1 × a3_L2   ← 01_pool: R0 × a2_L1
    (604, 78),   -- 11: a1_L1 × W1   ← 00_pool: a0 × W0
    (617, 115),  -- 11: t2 × W1      ← 00_pool: t1 × W0
    (618, 116),  -- 11: t2 × P1      ← 00_pool: t1 × P0
    (641, 149),  -- 11: b3 × P1      ← 00_pool: b2 × P0
    (642, 150),  -- 11: b3 × R1      ← 00_pool: b2 × R0
    (652, 165) ] -- 11: a3_L1 × R1   ← 00_pool: a2_L0 × R0

/-- 内核核验：`reduced39` 按四区块精确分解为 `21 (00) + 8 (01) + 6 (11) + 4 (12) = 39`，
    其中 `00_pool` 含 7 格、`01_pool` 含 6 格，且 `00 + 01 = 29 = frontSetK`、`11 + 12 = 10 = bodySetPool`。 -/
theorem reduced39_block_decomposition :
    (reduced39.filter isBlock00).length = 21 ∧
    (reduced39.filter isBlock01).length = 8 ∧
    (reduced39.filter isBlock11).length = 6 ∧
    (reduced39.filter isBlock12).length = 4 ∧
    (reduced39.filter (fun e => isBlock00 e && e.pair.bothInPool)).length = 7 ∧
    (reduced39.filter (fun e => isBlock01 e && e.pair.bothInPool)).length = 6 ∧
    (reduced39.filter (fun e => isBlock00 e || isBlock01 e)).length = 29 ∧
    (reduced39.filter (fun e => isBlock11 e || isBlock12 e)).length = 10 ∧
    (reduced39.filter (fun e => isBlock00 e || isBlock01 e)).all (fun e => e.scope == .frontSetK) = true ∧
    (reduced39.filter (fun e => isBlock11 e || isBlock12 e)).all (fun e => e.scope == .bodySetPool) = true := by
  decide

/-- 内核核验：全部 10 条 `11`/`12` 归约格均精确落入 `preimage10`，且每条原像均在 `reduced39` 中、
    属于 `00`（当目标在 `11`）或 `01`（当目标在 `12`），且双端严格满足 `bothInPool = true`！ -/
theorem preimage10_covers_all_bodySet_reduced :
    preimage10.length = 10 ∧
    preimage10.map Prod.fst =
      (reduced39.filter (fun e => e.scope == .bodySetPool)).map (fun e => e.pairId) ∧
    preimage10.all (fun ⟨dst, src⟩ =>
      match reduced39.find? (fun e => e.pairId == dst),
            reduced39.find? (fun e => e.pairId == src) with
      | some ed, some es =>
        ed.scope == .bodySetPool &&
        ed.pair.bothInPool &&
        es.scope == .frontSetK &&
        es.pair.bothInPool &&
        ((isBlock11 ed && isBlock00 es) || (isBlock12 ed && isBlock01 es))
      | _, _ => false) = true := by
  decide

/-! ## 第五部分：同一真实标签 `fullConfigLabel`、同一 `T'`、同一 `rightTag D` → 右臂 `00`/`01` 与 `Lean15F` 总装 -/

/-- 与 `T'`/`h`/`R2` 无关的右臂 `Level 0 / Level 1` 原子覆盖结构（精确对应 `CoverageLedger`）。 -/
structure RightShellCover (D : RealConfigJointData) where
  R0 : SiteL0 → Set P
  R1 : SiteP → Set P
  cover0 : ∀ p ∈ shell (right D.K) D.E D.m D.k 0, ∃ s : SiteL0, p ∈ R0 s
  cover1 : ∀ p ∈ shell (right D.K) D.E D.m D.k 1, ∃ s : SiteP, p ∈ R1 s
  pool_cover0 : ∀ p ∈ shell (right D.K) D.E D.m D.k 0 ∩ rightPool D,
    ∃ s : SiteL0, s.inPool = true ∧ p ∈ R0 s

/-- **39 类归约接入右臂 `00`/`01` 主桥接定理（同一 `h`、同一 `rightTag D`）**：
    - `00`（276 格）= 非归约 255 格（`h00_nonred`）+ 归约 21 格（`h00_red21`）；
    - `01`（322 格）= 非归约 314 格（`h01_nonred`）+ 归约 8 格（`h01_red8`）；
    - `00_pool` / `01_pool`（覆盖全部 10 条 `11`/`12` 归约格原像！）：`h00_pool_red7`/`h01_pool_red6` + 非归约 `pool` 格；
    输出精确匹配 `Lean15F.lower_from_fullConfigLabel_and_stripODE` 所需的四项参数
    `h00, h01, h00_pool, h01_pool`！ -/
theorem right_00_01_of_cover_and_reduced29
    (D : RealConfigJointData) (S : RightShellCover D) {h : P → ℝ}
    (h00_nonred : ∀ p ∈ pairs00, isReduced00 p.1 p.2 = false →
      CellOK D.K (rightTag D) h (S.R0 p.1) (S.R0 p.2))
    (h00_red21 : ∀ p ∈ pairs00, isReduced00 p.1 p.2 = true →
      CellOK D.K (rightTag D) h (S.R0 p.1) (S.R0 p.2))
    (h01_nonred : ∀ p ∈ pairs01, isReduced01 p.1 p.2 = false →
      CellOK D.K (rightTag D) h (S.R0 p.1) (S.R1 p.2))
    (h01_red8 : ∀ p ∈ pairs01, isReduced01 p.1 p.2 = true →
      CellOK D.K (rightTag D) h (S.R0 p.1) (S.R1 p.2))
    (h00_pool_nonred : ∀ p ∈ pairs00, p.1.inPool = true → p.2.inPool = true →
      isReduced00 p.1 p.2 = false → CellOK (rightPool D) (rightTag D) h (S.R0 p.1) (S.R0 p.2))
    (h00_pool_red7 : ∀ p ∈ pairs00, p.1.inPool = true → p.2.inPool = true →
      isReduced00 p.1 p.2 = true → CellOK (rightPool D) (rightTag D) h (S.R0 p.1) (S.R0 p.2))
    (h01_pool_nonred : ∀ p ∈ pairs01, p.1.inPool = true →
      isReduced01 p.1 p.2 = false → CellOK (rightPool D) (rightTag D) h (S.R0 p.1) (S.R1 p.2))
    (h01_pool_red6 : ∀ p ∈ pairs01, p.1.inPool = true →
      isReduced01 p.1 p.2 = true → CellOK (rightPool D) (rightTag D) h (S.R0 p.1) (S.R1 p.2)) :
    Check D.K (rightTag D) h (shell (right D.K) D.E D.m D.k) 0 0 ∧
    Check D.K (rightTag D) h (shell (right D.K) D.E D.m D.k) 0 1 ∧
    CellOK (rightPool D) (rightTag D) h
      (shell (right D.K) D.E D.m D.k 0 ∩ rightPool D)
      (shell (right D.K) D.E D.m D.k 0 ∩ rightPool D) ∧
    CellOK (rightPool D) (rightTag D) h
      (shell (right D.K) D.E D.m D.k 0 ∩ rightPool D)
      (shell (right D.K) D.E D.m D.k 1) := by
  have hsym := rightTag_symm D
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- h00
    intro p hp q hq s v supp gap
    obtain ⟨a, ha⟩ := S.cover0 p hp
    obtain ⟨b, hb⟩ := S.cover0 q hq
    rcases mem_pairs00_or_swap a b with hm | hm
    · by_cases hr : isReduced00 a b = true
      · exact h00_red21 (a, b) hm hr p ha q hb s v supp gap
      · exact h00_nonred (a, b) hm (Bool.eq_false_iff.mpr hr) p ha q hb s v supp gap
    · by_cases hr : isReduced00 b a = true
      · exact cellOK_swap hsym (h00_red21 (b, a) hm hr) p ha q hb s v supp gap
      · exact cellOK_swap hsym (h00_nonred (b, a) hm (Bool.eq_false_iff.mpr hr)) p ha q hb s v supp gap
  · -- h01
    intro p hp q hq s v supp gap
    obtain ⟨a, ha⟩ := S.cover0 p hp
    obtain ⟨b, hb⟩ := S.cover1 q hq
    by_cases hr : isReduced01 a b = true
    · exact h01_red8 (a, b) (mem_pairs01 a b) hr p ha q hb s v supp gap
    · exact h01_nonred (a, b) (mem_pairs01 a b) (Bool.eq_false_iff.mpr hr) p ha q hb s v supp gap
  · -- h00_pool
    intro p hp q hq s v supp gap
    obtain ⟨a, haP, ha⟩ := S.pool_cover0 p hp
    obtain ⟨b, hbP, hb⟩ := S.pool_cover0 q hq
    rcases mem_pairs00_or_swap a b with hm | hm
    · by_cases hr : isReduced00 a b = true
      · exact h00_pool_red7 (a, b) hm haP hbP hr p ha q hb s v supp gap
      · exact h00_pool_nonred (a, b) hm haP hbP (Bool.eq_false_iff.mpr hr) p ha q hb s v supp gap
    · by_cases hr : isReduced00 b a = true
      · exact cellOK_swap hsym (h00_pool_red7 (b, a) hm hbP haP hr) p ha q hb s v supp gap
      · exact cellOK_swap hsym (h00_pool_nonred (b, a) hm hbP haP (Bool.eq_false_iff.mpr hr)) p ha q hb s v supp gap
  · -- h01_pool
    intro p hp q hq s v supp gap
    obtain ⟨a, haP, ha⟩ := S.pool_cover0 p hp
    obtain ⟨b, hb⟩ := S.cover1 q hq
    by_cases hr : isReduced01 a b = true
    · exact h01_pool_red6 (a, b) (mem_pairs01 a b) haP hr p ha q hb s v supp gap
    · exact h01_pool_nonred (a, b) (mem_pairs01 a b) haP (Bool.eq_false_iff.mpr hr) p ha q hb s v supp gap

/-- **端到端总联合主定理（同一组真实标签 `fullConfigLabel`、同一重剖分网格 `T'`、同一 `rightTag D`！）**：
    同时串联：
    - `Lean15F.fullConfigLabel_params_from_stripODE`（零校准假设，固定真实 `h := Lean13E.fullConfigLabel ...`）；
    - `Lean15H.r12k_unified_T_spokes_tag_and_seams`（零初始网格 `R` 假设，产出唯一 `T'`、`Spokes T'`、
      `rightTag D → Barrier T'` 与 7 个同圆接缝）；
    - 本模块 `strip14_limit_base_all`（**全部 14 个同条带极限基点 `l = ∞`，零 `hfar : CellOK` 假设**）；
    - 本模块 `right_00_01_of_cover_and_reduced29`（产出右臂 `h00, h01, h00_pool, h01_pool`）；
    - `Lean13K.right_adjacent_of_00_01_pool`（自动推出完整 `WR.Adjacent`，消除 `11`/`12`）与
      `Lean15F.lower_from_fullConfigLabel_and_stripODE`（**不假设上界 `Core U`**，输出下界 `Witnesses U ∧ ∀ u, Universal u → U ≤ u`）。 -/
theorem unified_real_label_same_T_right_arm_00_01_and_lower
    (D : RealConfigJointData) (S : StripData)
    {U G D_ang α H : ℝ} (hu : 1 ≤ U)
    -- 1. 有限条带 ODE 与初值/换向零接触前提（零校准假设）
    (hlo : S.lo < -D.X) (hhi : G < S.hi)
    (hcosX : Real.cos D.X = D.X)
    (hXH : -D.X ≤ H) (hHG : H ≤ G) (hH : H = -G - D_ang + α)
    (hswitch : α + Real.sin α = D_ang - Real.sin D_ang)
    (hsinD : 0 < Real.sin D_ang) (hsinα : 0 < Real.sin α)
    (hr0 : S.r (-D.X) = D.X / S.x (-D.X))
    (hO0 : S.O (-D.X) = (Real.cos (Real.pi / 2 - D.X) - S.r (-D.X) * S.c (-D.X)) • eVec (-D.X))
    (hinit_K0 : odeK0 U (-D.X) (S.x (-D.X)) = U * Real.sin D.X - 1)
    (hode : ∀ g ∈ Icc (-D.X) G, odeDen U g (S.x g) * S.x' g = odeNum U g (S.x g))
    (hswitchM : Lean13E.switchM U G D_ang α H (S.x G) (S.x H) = 0)
    (hk_eq : D.k = glueScale (switchRadius (S.r G) (S.x G) D_ang) α (S.r H) (S.x H))
    (hE_eq : D.E = glueFixedPoint (S.rail 1 G) (S.rail (-1) H) D.k)
    -- 2. 单层紧性、采样与有限接触角点条件
    (hCore_compact : IsCompact D.Core) (hT0_compact : IsCompact D.T0)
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
    -- 3. `Center` 与 `LocalWalls` 最小剩余几何前提
    (hguards_core : ∀ n, Axial D.Core (Zheight n))
    (hE1_lo : -0.42 ≤ D.E 1) (hE1_hi : D.E 1 ≤ 0.25)
    (hCore_wing : ∀ p ∈ D.Core, p 0 ≠ 0 → -1.18 < p 1 ∧ p 1 < 1 ∧ -1 - p 1 < p 0)
    (wallsCert : ReducedLocalWallsCert D)
    -- 4. 有限片段标签连续性、有限重合与虚轴归零条件
    (hCore hT0 : P → ℝ)
    (hCore_cont : ContinuousOn hCore D.Core) (hT0_cont : ContinuousOn hT0 D.T0)
    (hCore_T0 : ∀ z ∈ D.Core, z ∈ D.T0 → hCore z = hT0 z)
    (hCore_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.Core →
      hCore (simStep D.E D.k w) =
        glueLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k (hT0 w))
    (hT0_S1 : ∀ w ∈ D.T0, simStep D.E D.k w ∈ D.T0 →
      hT0 (simStep D.E D.k w) =
        glueLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k (hT0 w))
    (hT0_S2 : ∀ w ∈ D.T0, simIter D.E D.k 2 w ∈ D.T0 →
      hT0 (simIter D.E D.k 2 w) =
        (glueLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)^[2] (hT0 w))
    (hCore_axis : ∀ z ∈ D.Core, z 0 = 0 → hCore z = 0)
    (hT0_axis : ∀ w ∈ D.T0, w 0 = 0 → hT0 w = 0)
    -- 5. 右臂 `00`/`01` 原子覆盖与非归约/归约格证书（绑定到同一真实 `fullConfigLabel` 与 `rightTag D`）
    (cov : RightShellCover D)
    (h00_nonred : ∀ p ∈ pairs00, isReduced00 p.1 p.2 = false →
      CellOK D.K (rightTag D)
        (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k
          (glueFixedLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)
          hCore hT0)
        (cov.R0 p.1) (cov.R0 p.2))
    (h00_red21 : ∀ p ∈ pairs00, isReduced00 p.1 p.2 = true →
      CellOK D.K (rightTag D)
        (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k
          (glueFixedLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)
          hCore hT0)
        (cov.R0 p.1) (cov.R0 p.2))
    (h01_nonred : ∀ p ∈ pairs01, isReduced01 p.1 p.2 = false →
      CellOK D.K (rightTag D)
        (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k
          (glueFixedLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)
          hCore hT0)
        (cov.R0 p.1) (cov.R1 p.2))
    (h01_red8 : ∀ p ∈ pairs01, isReduced01 p.1 p.2 = true →
      CellOK D.K (rightTag D)
        (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k
          (glueFixedLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)
          hCore hT0)
        (cov.R0 p.1) (cov.R1 p.2))
    (h00_pool_nonred : ∀ p ∈ pairs00, p.1.inPool = true → p.2.inPool = true →
      isReduced00 p.1 p.2 = false →
      CellOK (rightPool D) (rightTag D)
        (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k
          (glueFixedLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)
          hCore hT0)
        (cov.R0 p.1) (cov.R0 p.2))
    (h00_pool_red7 : ∀ p ∈ pairs00, p.1.inPool = true → p.2.inPool = true →
      isReduced00 p.1 p.2 = true →
      CellOK (rightPool D) (rightTag D)
        (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k
          (glueFixedLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)
          hCore hT0)
        (cov.R0 p.1) (cov.R0 p.2))
    (h01_pool_nonred : ∀ p ∈ pairs01, p.1.inPool = true →
      isReduced01 p.1 p.2 = false →
      CellOK (rightPool D) (rightTag D)
        (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k
          (glueFixedLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)
          hCore hT0)
        (cov.R0 p.1) (cov.R1 p.2))
    (h01_pool_red6 : ∀ p ∈ pairs01, p.1.inPool = true →
      isReduced01 p.1 p.2 = true →
      CellOK (rightPool D) (rightTag D)
        (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k
          (glueFixedLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)
          hCore hT0)
        (cov.R0 p.1) (cov.R1 p.2))
    -- 6. 14 条带极限基点所用最小原始数据（5 对 `Four` 见证 + 16/10 段保护盒包络，零 `hfar : CellOK`!）
    (hS0_lo : (-739086 / 1000000 : ℝ) ≤ -D.X) (hS0_hi : G ≤ -283907 / 1000000)
    (hH_lo : (-398988 / 1000000 : ℝ) ≤ H)
    (hH_box : S.rail 1 H 0 ∈ Icc (104091 / 100000 : ℝ) (26023 / 25000) ∧
      S.rail 1 H 1 ∈ Icc (-1407 / 25000 : ℝ) (-5627 / 100000))
    (hG_box : S.rail 1 G 0 ∈ Icc (52347 / 50000 : ℝ) (20939 / 20000) ∧
      S.rail 1 G 1 ∈ Icc (-1517 / 20000 : ℝ) (-237 / 3125))
    (hxp_first : ∀ gseg ∈ realFirstStripGuardSegs16, ∀ g ∈ Icc (-D.X) G,
      g ∈ Icc gseg.base.a gseg.base.b → S.x' g ≤ gseg.base.xpHi)
    (hend_first : ∀ gseg ∈ realFirstStripGuardSegs16,
      let ga := max (-D.X) gseg.base.a
      let gb := min G gseg.base.b
      ga ≤ gb →
        gseg.base.xLo ≤ S.x gb ∧ S.x ga ≤ gseg.base.xHi ∧
        gseg.base.rLo ≤ S.r gb ∧
        gseg.pxLo ≤ S.rail 1 ga 0 ∧ S.rail 1 gb 0 ≤ gseg.pxHi ∧
        gseg.pyLo ≤ S.rail 1 gb 1 ∧ S.rail 1 ga 1 ≤ gseg.pyHi)
    (hxp_copy : ∀ gseg ∈ realCopyStripGuardSegs10, ∀ g ∈ Icc H G,
      g ∈ Icc gseg.base.a gseg.base.b → S.x' g ≤ gseg.base.xpHi)
    (hend_copy : ∀ gseg ∈ realCopyStripGuardSegs10,
      let ga := max H gseg.base.a
      let gb := min G gseg.base.b
      ga ≤ gb →
        gseg.base.xLo ≤ S.x gb ∧ S.x ga ≤ gseg.base.xHi ∧
        gseg.base.rLo ≤ S.r gb ∧
        gseg.pxLo ≤ S.rail 1 ga 0 ∧ S.rail 1 gb 0 ≤ gseg.pxHi ∧
        gseg.pyLo ≤ S.rail 1 gb 1 ∧ S.rail 1 ga 1 ≤ gseg.pyHi)
    (hcurv0_bot : ∀ g ∈ Ioo (-D.X) G, S.curvature (-1) g < 0)
    (hb0_mem : ∀ g ∈ Icc (-D.X) G, S.rail (-1) g ∈ D.K)
    (ht0_mem : ∀ g ∈ Icc (-D.X) G, S.rail 1 g ∈ D.K)
    (hT3_mem : guardT3 (S.rail 1 G) ∈ D.K)
    (hb1_mem : ∀ g ∈ Icc H G, D.g.f (S.rail (-1) g) ∈ D.K)
    (hb1_pool_ioo : ∀ g ∈ Ioo H G, D.g.f (S.rail (-1) g) ∈ rightPool D)
    (ht1_pool : ∀ g ∈ Icc H G, D.g.f (S.rail 1 g) ∈ rightPool D)
    (hb2_pool : ∀ g ∈ Icc H G, D.g.f^[2] (S.rail (-1) g) ∈ rightPool D)
    (hD04_pool : guardD04 (D.g.f (S.rail 1 H)) (D.g.f (S.rail 1 G)) ∈ rightPool D)
    (hfour_ZB : Four D.K (S.rail (-1) (-D.X)) (S.rail (-1) G))
    (hfour_CT : Four D.K (S.rail 1 (-D.X)) (S.rail 1 G))
    (hfour_TU : Four D.K (D.g.f (S.rail (-1) H)) (D.g.f (S.rail (-1) G)))
    (hfour_W0P0 : Four (rightPool D) (D.g.f (S.rail 1 H)) (D.g.f (S.rail 1 G)))
    (hfour_P0R0 : Four (rightPool D) (D.g.f^[2] (S.rail (-1) H)) (D.g.f^[2] (S.rail (-1) G)))
    -- 7. 正则性前提（属 G 组，显式保留）
    {A : Set P} (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ D.K)
    (reg : Regular D.K A
      (Lean13E.fullConfigLabel D.Core D.T0 D.E D.k
        (glueFixedLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k)
        hCore hT0)) :
    let P_star := glueFixedLabel (labelTop D.X (S.arcLen 1 (-D.X)) G) (labelBot (S.arcLen (-1) (-D.X)) H) D.k
    let h := Lean13E.fullConfigLabel D.Core D.T0 D.E D.k P_star hCore hT0
    let S₀ := S.restrict (-D.X) G hlo.le hhi.le
    let S_copy := S.restrict H G (by linarith) hhi.le
    -- A. 精确校准与右臂 `00`/`01` 检查（同一 `h`、同一 `rightTag D`）
    P_star = U * D.E 0 ∧
    Check D.K (rightTag D) h (shell (right D.K) D.E D.m D.k) 0 0 ∧
    Check D.K (rightTag D) h (shell (right D.K) D.E D.m D.k) 0 1 ∧
    CellOK (rightPool D) (rightTag D) h
      (shell (right D.K) D.E D.m D.k 0 ∩ rightPool D)
      (shell (right D.K) D.E D.m D.k 0 ∩ rightPool D) ∧
    CellOK (rightPool D) (rightTag D) h
      (shell (right D.K) D.E D.m D.k 0 ∩ rightPool D)
      (shell (right D.K) D.E D.m D.k 1) ∧
    -- B. 全部 14 个同条带极限基点 (`l = ∞`，同一 `h`、`rightTag D`，零 `hfar : CellOK` 假设!)
    (let b0 := S₀.rail (-1) '' Icc S₀.lo S₀.hi
     let t0 := S₀.rail 1 '' Icc S₀.lo S₀.hi
     let b1 := (fun g => D.g.f (S_copy.rail (-1) g)) '' Icc S_copy.lo S_copy.hi
     let t1 := (fun g => D.g.f (S_copy.rail 1 g)) '' Icc S_copy.lo S_copy.hi
     let b2 := (fun g => D.g.f^[2] (S_copy.rail (-1) g)) '' Icc S_copy.lo S_copy.hi
     let t2 := D.g.f '' t1
     let b3 := D.g.f '' b2
     CellOK D.K (rightTag D) h b0 {S₀.rail (-1) S₀.lo} ∧
     CellOK D.K (rightTag D) h b0 {S₀.rail (-1) S₀.hi} ∧
     CellOK D.K (rightTag D) h t0 {S₀.rail 1 S₀.lo} ∧
     CellOK D.K (rightTag D) h t0 {S₀.rail 1 S₀.hi} ∧
     CellOK D.K (rightTag D) h b1 {D.g.f (S_copy.rail (-1) S_copy.lo)} ∧
     CellOK D.K (rightTag D) h b1 {D.g.f (S_copy.rail (-1) S_copy.hi)} ∧
     CellOK (rightPool D) (rightTag D) h t1 {D.g.f (S_copy.rail 1 S_copy.lo)} ∧
     CellOK (rightPool D) (rightTag D) h t1 {D.g.f (S_copy.rail 1 S_copy.hi)} ∧
     CellOK (rightPool D) (rightTag D) h b2 {D.g.f^[2] (S_copy.rail (-1) S_copy.lo)} ∧
     CellOK (rightPool D) (rightTag D) h b2 {D.g.f^[2] (S_copy.rail (-1) S_copy.hi)} ∧
     CellOK (rightPool D) (rightTag D) h t2 {D.g.f (D.g.f (S_copy.rail 1 S_copy.lo))} ∧
     CellOK (rightPool D) (rightTag D) h t2 {D.g.f (D.g.f (S_copy.rail 1 S_copy.hi))} ∧
     CellOK (rightPool D) (rightTag D) h b3 {D.g.f (D.g.f^[2] (S_copy.rail (-1) S_copy.lo))} ∧
     CellOK (rightPool D) (rightTag D) h b3 {D.g.f (D.g.f^[2] (S_copy.rail (-1) S_copy.hi))}) ∧
    -- C. 同一个重剖分网格 `T'`（含 `Sample`、全族 `Spokes`、`rightTag D → Barrier T'`、7 条同圆接缝与完整 `WR.Adjacent`）
    (∃ T' : ℕ → Mesh,
      Sample T' D.K ∧
      (∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx)) ∧
      (∀ x y, rightTag D x y → Barrier T' x y) ∧
      (∀ hlabelsR : ∀ x ∈ rightPool D, ∀ y ∈ rightPool D,
          |h (D.g.f y) - h (D.g.f x)| = D.k * |h y - h x|,
        ∀ hsp : ∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx),
          (mkRightWindow D hsp wallsCert.fg hlabelsR).Adjacent) ∧
      (let dom131 : Set ℝ := Icc (0 : ℝ) (16618139 / 16777216)
       let dom165 : Set ℝ := Icc (0 : ℝ) (11608025 / 16777216)
       let dom604 : Set ℝ := Icc (8309069 / 8388608 : ℝ) 1
       let dom652 : Set ℝ := Icc (0 : ℝ) (11608025 / 16777216)
       CellOK D.K (Barrier T') h (centralArc D '' Icc (0 : ℝ) 1) {ptC D} ∧
       CellOK D.K (Barrier T') h (switchArc D 0 '' Icc (0 : ℝ) 1) {ptB D} ∧
       CellOK D.K (Barrier T') h (switchArc D 0 '' Icc (0 : ℝ) 1) {ptW0 D} ∧
       CellOK D.K (Barrier T') h (switchArc D 1 '' dom131) {ptU D} ∧
       CellOK D.K (Barrier T') h (switchArc D 2 '' dom165) {ptR0 D} ∧
       CellOK (rightPool D) (Barrier T') h (switchArc D 1 '' dom604) {ptW1 D} ∧
       CellOK (rightPool D) (Barrier T') h (switchArc D 3 '' dom652) {ptR1 D})) ∧
    -- D. 严格无上界下界结论（绝不假设 `Core U`！）
    (Witnesses U ∧ (∀ u : ℝ, Universal u → U ≤ u)) := by
  intro P_star h S₀ S_copy
  -- 1. 从 ODE 获取精确校准与 `hlabelsR`
  obtain ⟨hP_cal, _, _, hlabelsR, _, _⟩ :=
    fullConfigLabel_params_from_stripODE D S hlo hhi hcosX hXH hHG hH hswitch hsinD hsinα
      hr0 hO0 hinit_K0 hode hswitchM hk_eq hE_eq hCore_compact hT0_compact
      hCore_cont hT0_cont hCore_T0 hCore_S1 hT0_S1 hT0_S2 hCore_axis hT0_axis
  -- 2. 由右臂 29 个归约格 + 569 个非归约格组装 `h00, h01, h00_pool, h01_pool`
  obtain ⟨h00, h01, h00_pool, h01_pool⟩ :=
    right_00_01_of_cover_and_reduced29 D cov
      h00_nonred h00_red21 h01_nonred h01_red8
      h00_pool_nonred h00_pool_red7 h01_pool_nonred h01_pool_red6
  -- 3. 闭合全部 14 个同条带极限基点（零 `hfar : CellOK` 假设！）
  have hcurvC_bot : ∀ g ∈ Ioo S_copy.lo S_copy.hi, S_copy.curvature (-1) g < 0 := fun g hg =>
    hcurv0_bot g ⟨lt_of_le_of_lt hXH hg.1, hg.2⟩
  have h14 :=
    strip14_limit_base_all D hlabelsR S₀ S_copy
      hS0_lo hS0_hi hG_box hxp_first hend_first
      hH_lo hS0_hi hHG hH_box hG_box hxp_copy hend_copy
      hcurv0_bot hcurvC_bot
      hb0_mem ht0_mem hT3_mem hb1_mem hb1_pool_ioo ht1_pool hb2_pool hD04_pool
      hfour_ZB hfour_CT hfour_TU hfour_W0P0 hfour_P0R0
  -- 4. 由 `MeshBridge` + `R12K` 获取同一个 `T'`、全族 `Spokes`、`rightTag D → Barrier T'` 与 7 条同圆接缝
  obtain ⟨T', _, _, _, hsamp, hspokes, hfanR, _, _, _, _, _, hseam7, _, _⟩ :=
    r12k_unified_T_spokes_tag_and_seams D A_core A_T0 depth hdepth_mono hdepth_lim
      subdiv hsub_mono minSub hminSub_lim hminSub_le hT0_err_anti d_c hdc_lim hsub_lim
      hCore_sub hCore_onB hT0_sub hT0_onB h0_Core_corners h1_Core_corners h1_T0_corners h2_T0_corners
  have hseam7_K := hseam7 (K_set := D.K) (h := h)
  have hseam7_pool := hseam7 (K_set := rightPool D) (h := h)
  -- 5. 直接接入 `Lean15F.lower_from_fullConfigLabel_and_stripODE`（零上界假设！）
  have hlow :=
    lower_from_fullConfigLabel_and_stripODE D S hu hlo hhi hcosX hXH hHG hH hswitch hsinD hsinα
      hr0 hO0 hinit_K0 hode hswitchM hk_eq hE_eq hCore_compact hT0_compact
      A_core A_T0 depth hdepth_mono hdepth_lim subdiv hsub_mono minSub hminSub_lim hminSub_le
      hT0_err_anti d_c hdc_lim hsub_lim hCore_sub hCore_onB hT0_sub hT0_onB
      h0_Core_corners h1_Core_corners h1_T0_corners h2_T0_corners
      hguards_core hE1_lo hE1_hi hCore_wing wallsCert
      hCore hT0 hCore_cont hT0_cont hCore_T0 hCore_S1 hT0_S1 hT0_S2 hCore_axis hT0_axis
      exc count incl h00 h01 h00_pool h01_pool reg
  refine ⟨hP_cal, h00, h01, h00_pool, h01_pool, h14, ?_, hlow⟩
  refine ⟨T', hsamp, hspokes, hfanR, ?_,
    ⟨hseam7_K.1, hseam7_K.2.1, hseam7_K.2.2.1, hseam7_K.2.2.2.1, hseam7_K.2.2.2.2.1,
     hseam7_pool.2.2.2.2.2.1, hseam7_pool.2.2.2.2.2.2⟩⟩
  intro hlab hsp
  exact right_adjacent_of_00_01_pool D hsp wallsCert.fg hlab h00 h01 h00_pool h01_pool

/-! ## 第六部分：公理全量审计 (`#print axioms`) -/

#print axioms cellOK_of_dom_mono
#print axioms cellOK_K_of_rightPool
#print axioms rightTag_symm
#print axioms support_pull_preimage
#print axioms support_pull_preimage_iter
#print axioms cellOK_rightPool_map_g
#print axioms copy_strip_lower_rail_stop
#print axioms cellOK_strip_lower_limit_base_of_four
#print axioms cellOK_first_upper_limit_base_T3_of_four
#print axioms cellOK_copy_upper_limit_base_D04_of_four
#print axioms strip14_limit_base_all
#print axioms strip_limitSet_of_base_and_nat
#print axioms cellOK_bot_bot_1d_edge_of_four
#print axioms cellOK_top_top_1d_edge_of_four
#print axioms reduced39_block_decomposition
#print axioms preimage10_covers_all_bodySet_reduced
#print axioms right_00_01_of_cover_and_reduced29
#print axioms unified_real_label_same_T_right_arm_00_01_and_lower

end
end Lean16H
end DT