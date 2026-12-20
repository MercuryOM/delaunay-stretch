import Lean23I
import Lean23J
import Lean23L
import Lean23N

/-!
# Lean25B：短上轨 `p.rep i '' p.upper p.H`（全部 `i ≥ 1`）在 `p.pool` 与 `p.built.K` 下的自 `Tiles` 闭合

命名空间：`DT.Lean25B`
依赖：`Lean23I`、`Lean23J`、`Lean23L`、`Lean23N`。

核心策略：
1. 在未复制空间取短上轨中间参数 `gMid := -354215 / 10^6`（恰为 `readSeg 13` 中心）对应的真实点
   `p.s.rail 1 gMid` 与已有精确原像守卫 `guardD04Pre (p.s.rail 1 p.H) p.T`（其在 `p.pt 1` 下的像恰为
   `(p.extra 4).1 ∈ p.pool`）。
2. 利用 `Frames21.frame 11 intervalH`、`frame 15 intervalG`、`frame 13 gMidIv` 与 `Lean23I.mem_rail1Iv`
   导出 `p.s.rail 1 p.H`、`p.T`、`p.s.rail 1 gMid` 的 `10^{-8}` 级紧 `PBox`，并复用
   `guardD04Pre_box_of_endpoint_boxes` 得到 `guardD04Pre` 的有理包围盒。
3. 经无除法精确整数区间检查器 `Lean23N.checkFourZ`（内核 `by decide`）验证该四点组构成严格 `Four` 证法，
   从而排除双端点 `{p.s.rail 1 p.H, p.T}` 在原像集 `{x | p.pt 1 x ∈ p.pool}` 下的任意 `Support`。
4. 由 `pull ((planSim p).iter 1)` 推回复制层 `i = 1`，排除 `Support p.pool p.W (p.rep 1 p.topSite).1 s v`。
5. 结合 `Lean23I.plan_copy_upper_pair_dichotomy` 与 `Lean23L.rep_one_upperH_eq_exitSite` 闭合
   `Tiles p.built p.pool (p.rep 1 '' p.upper p.H) (p.rep 1 '' p.upper p.H)`。
6. 借助 `Lean23J.tiles_rep_transfer_pool` 与 `tiles_rep_transfer_pool_to_K` 一次性转移到全部 `i ≥ 1`，
   同时覆盖 `W = p.pool` 与 `W = p.built.K`。

全部定理对任意 `p : Plan` 成立，无额外假设、无 `sorry`、`admit`、`native_decide` 或新公理。
-/

open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped Classical

namespace DT.Lean25B
noncomputable section

/-! ## 1. 端点与中间轨点 `gMid` 的紧包围盒 -/

/-- `readSeg 13` 精确中心参数 `gMid = -0.354215`（缩放因子 `S = 10^20`）。 -/
def gMidZ : ℤ := -35421500000000000000
def gMid : ℝ := (gMidZ : ℝ) / SR
def gMidIv : Iv := Iv.ofIntScaled gMidZ

/-- 三个轨点与 `guardD04Pre` 的字面量 `PBox`（宽度分别 ≤ `1e-7` 与 `5e-5`）。 -/
def boxH : PBox := PBox.ofScaled 104091079000000000000 104091089000000000000 (-5627624000000000000) (-5627614000000000000)
def boxG : PBox := PBox.ofScaled 104694051000000000000 104694061000000000000 (-7584156000000000000) (-7584146000000000000)
def boxMid : PBox := PBox.ofScaled 104350592000000000000 104350602000000000000 (-6488358000000000000) (-6488348000000000000)
def boxD04 : PBox := PBox.ofScaled 105628000000000000000 105633000000000000000 (-6288000000000000000) (-6285000000000000000)

/-- `gMid ∈ Icc p.H p.G` 且落在 `times p.X` 与 `Window 13` 内。 -/
lemma gMid_mem_short (p : Plan) : gMid ∈ Icc p.H p.G := by
  obtain ⟨_, _, hH⟩ := goodH p
  obtain ⟨_, _, hG⟩ := goodG p
  have h1z : intervalH.hi ≤ gMidZ := by decide
  have h2z : gMidZ ≤ intervalG.lo := by decide
  constructor
  · exact hH.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast h1z) SR_pos.le)
  · exact (div_le_div_of_nonneg_right (by exact_mod_cast h2z) SR_pos.le).trans hG.1

lemma gMid_mem_times (p : Plan) : gMid ∈ times p.X :=
  DT.Lean23I.first_subset_times p (DT.Lean23I.short_subset_first p (gMid_mem_short p))

lemma gMid_window13 : DT.Radial21.Window 13 gMid := by
  rw [DT.Radial21.Window, ctr_eq (by decide : (13 : ℕ) < 16), w_eq, abs_le]
  norm_num [gMid, gMidZ, SR, S]

lemma gMid_mem_iv : gMidIv.mem gMid :=
  Iv.mem_ofIntScaled gMidZ

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma mem_boxH (p : Plan) : boxH.mem (p.s.rail 1 p.H) := by
  obtain ⟨ha, _, hc⟩ := goodH p
  have hr := DT.Lean23I.mem_rail1Iv ha hc (frameH p)
  exact ⟨Iv.mem_mono hr.1 (by decide) (by decide),
         Iv.mem_mono hr.2 (by decide) (by decide)⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma mem_boxG (p : Plan) : boxG.mem p.T := by
  obtain ⟨ha, _, hc⟩ := goodG p
  have hr := DT.Lean23I.mem_rail1Iv ha hc (frameG p)
  exact ⟨Iv.mem_mono hr.1 (by decide) (by decide),
         Iv.mem_mono hr.2 (by decide) (by decide)⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
lemma mem_boxMid (p : Plan) : boxMid.mem (p.s.rail 1 gMid) := by
  have hf := frame_ok (by decide : (13 : ℕ) < 16) (gMid_mem_times p) gMid_window13 gMid_mem_iv
  have hr := DT.Lean23I.mem_rail1Iv (gMid_mem_times p) gMid_mem_iv hf
  exact ⟨Iv.mem_mono hr.1 (by decide) (by decide),
         Iv.mem_mono hr.2 (by decide) (by decide)⟩

lemma mem_boxD04 (p : Plan) : boxD04.mem (guardD04Pre (p.s.rail 1 p.H) p.T) := by
  have hH := DT.Lean23I.plan_H_box p
  have hG := DT.Lean23I.plan_T_box p
  have hd := guardD04Pre_box_of_endpoint_boxes hH.1 hH.2 hG.1 hG.2
  constructor
  · simp only [Iv.mem, boxD04, PBox.ofScaled, SR, S]
    constructor <;> norm_num at hd ⊢ <;> linarith [hd.1.1, hd.1.2]
  · simp only [Iv.mem, boxD04, PBox.ofScaled, SR, S]
    constructor <;> norm_num at hd ⊢ <;> linarith [hd.2.1, hd.2.2]

/-! ## 2. 内核 `by decide` 四点组阻挡证书 -/

lemma check_four_endpoints : checkFourZ boxH boxG boxMid boxD04 = true := by decide

/-- 原像集中双端点 `{p.s.rail 1 p.H, p.T}` 拥有严格 `Four` 证法。 -/
theorem four_pre_endpoints (p : Plan) :
    Four { x : P | p.pt 1 x ∈ p.pool } (p.s.rail 1 p.H) p.T := by
  have haW : p.s.rail 1 gMid ∈ { x : P | p.pt 1 x ∈ p.pool } :=
    DT.Lean23I.plan_copy_upper_mem_pool p 0 (gMid_mem_short p)
  have hbW : guardD04Pre (p.s.rail 1 p.H) p.T ∈ { x : P | p.pt 1 x ∈ p.pool } := by
    change p.pt 1 (guardD04Pre (p.s.rail 1 p.H) p.T) ∈ p.pool
    rw [← DT.Lean23I.planSim_iter_f_eq_pt, (DT.Lean23I.planSim p).iter_f,
      guardD04_iter_eq_map_pre (DT.Lean23I.planSim p) rfl rfl (p.s.rail 1 p.H) p.T 0,
      DT.Lean23I.planSim_f_rail1_H p, DT.Lean23I.planSim_f_eq_pt1 p p.T]
    simpa [Plan.pt, Plan.Y, simIter] using DT.Lean23I.plan_guardD04_iter_mem_pool p 0
  exact checkFourZ_to_four check_four_endpoints
    (mem_boxH p) (mem_boxG p) (mem_boxMid p) (mem_boxD04 p) haW hbW

/-- 排除未复制双端点 `{p.s.rail 1 p.H, p.T}` 在原像集下的任何 `Support`。 -/
theorem pre_endpoints_no_support (p : Plan) {s : ℝ} {v : P}
    (hsupp : Support { x : P | p.pt 1 x ∈ p.pool } (p.s.rail 1 p.H) p.T s v) : False :=
  excludes_four hsupp (four_pre_endpoints p)

/-- 排除第 1 复制层双端点 `p.pt 1 (p.s.rail 1 p.H)` 与 `p.pt 1 p.T` 在 `p.pool` 下的任何 `Support`。 -/
theorem copy1_endpoints_no_support_pool (p : Plan) {s : ℝ} {v : P}
    (hsupp : Support p.pool (p.pt 1 (p.s.rail 1 p.H)) (p.pt 1 p.T) s v) : False := by
  let A : Set P := { x : P | p.pt 1 x ∈ p.pool }
  have hsub : ∀ x ∈ A, ((DT.Lean23I.planSim p).iter 1).f x ∈ p.pool := by
    intro x hx
    rw [DT.Lean23I.planSim_iter_f_eq_pt]
    exact hx
  have hsupp' : Support p.pool (((DT.Lean23I.planSim p).iter 1).f (p.s.rail 1 p.H))
      (((DT.Lean23I.planSim p).iter 1).f p.T) s v := by
    simpa [DT.Lean23I.planSim_iter_f_eq_pt] using hsupp
  obtain ⟨sA, vA, hsuppA⟩ := pull ((DT.Lean23I.planSim p).iter 1) hsub hsupp'
  exact pre_endpoints_no_support p hsuppA

/-- 显式端点写法：排除 `Support p.pool p.W (p.rep 1 p.topSite).1 s v`。 -/
theorem endpoints_no_support_pool (p : Plan) {s : ℝ} {v : P}
    (hsupp : Support p.pool p.W (p.rep 1 p.topSite).1 s v) : False := by
  have hW : p.pt 1 (p.s.rail 1 p.H) = p.W :=
    congrArg Prod.fst (DT.Lean23L.rep_one_upperH_eq_exitSite p)
  have hY : p.pt 1 p.T = (p.rep 1 p.topSite).1 := rfl
  rw [← hW, ← hY] at hsupp
  exact copy1_endpoints_no_support_pool p hsupp

/-- `p.built.K` 版本：排除 `Support p.built.K p.W (p.rep 1 p.topSite).1 s v`。 -/
theorem endpoints_no_support_K (p : Plan) {s : ℝ} {v : P}
    (hsupp : Support p.built.K p.W (p.rep 1 p.topSite).1 s v) : False :=
  endpoints_no_support_pool p (DT.Lean23J.support_mono (DT.Lean23J.pool_subset_K p) hsupp)

/-- 直接导出双端点 `p.exitSite` 与 `p.rep 1 p.topSite` 的 `Agrees`（`p.pool` 与 `p.built.K`）。 -/
theorem agrees_exitSite_rep_one_topSite_pool (p : Plan) :
    Agrees p.built p.pool p.exitSite (p.rep 1 p.topSite) := by
  intro s v hsupp
  exact (endpoints_no_support_pool p hsupp).elim

theorem agrees_exitSite_rep_one_topSite_K (p : Plan) :
    Agrees p.built p.built.K p.exitSite (p.rep 1 p.topSite) := by
  intro s v hsupp
  exact (endpoints_no_support_K p hsupp).elim

/-! ## 3. 第 1 复制层与全部 `i ≥ 1` 的自 `Tiles` 主定理 -/

lemma ground_rep_one_short_upper_subset_pool (p : Plan) :
    ground (p.rep 1 '' p.upper p.H) ⊆ p.pool := by
  rintro _ ⟨_, ⟨_, ⟨g, hg, rfl⟩, rfl⟩, rfl⟩
  exact DT.Lean23I.plan_copy_upper_mem_pool p 0 hg

/-- **主定理（第 1 复制层，`W = p.pool`，无额外假设）**：
    `Tiles p.built p.pool (p.rep 1 '' p.upper p.H) (p.rep 1 '' p.upper p.H)`。 -/
theorem tiles_rep_one_short_upper_pool (p : Plan) :
    Tiles p.built p.pool (p.rep 1 '' p.upper p.H) (p.rep 1 '' p.upper p.H) := by
  rintro _ ⟨_, ⟨g_p, hp, rfl⟩, rfl⟩ _ ⟨_, ⟨g_q, hq, rfl⟩, rfl⟩
  by_cases hne : g_p = g_q
  · subst hne
    intro s v hsupp hlt
    simp at hlt
  · intro s v hsupp
    have hsupp' : Support p.pool (p.pt 1 (p.s.rail 1 g_p)) (p.pt 1 (p.s.rail 1 g_q)) s v := by
      simpa [Plan.rep, Plan.pt] using hsupp
    rcases DT.Lean23I.plan_copy_upper_pair_dichotomy p 0 hp hq hne hsupp' with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (copy1_endpoints_no_support_pool p hsupp').elim
    · exact (copy1_endpoints_no_support_pool p (support_swap hsupp')).elim

/-- 第 1 复制层，`W = p.built.K`。 -/
theorem tiles_rep_one_short_upper_K (p : Plan) :
    Tiles p.built p.built.K (p.rep 1 '' p.upper p.H) (p.rep 1 '' p.upper p.H) :=
  DT.Lean23J.tiles_mono_W p (DT.Lean23J.pool_subset_K p) (tiles_rep_one_short_upper_pool p)

private lemma rep_image_rep (p : Plan) (n m : ℕ) (A : Part) :
    p.rep n '' (p.rep m '' A) = p.rep (n + m) '' A := by
  ext x
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, DT.Lean23J.rep_add p n m a⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨p.rep m a, ⟨a, ha, rfl⟩, (DT.Lean23J.rep_add p n m a).symm⟩

/-- **主定理（所有 `i ≥ 1`，`W = p.pool`，无额外假设）**。 -/
theorem tiles_rep_short_upper_pool (p : Plan) {i : ℕ} (hi : 1 ≤ i) :
    Tiles p.built p.pool (p.rep i '' p.upper p.H) (p.rep i '' p.upper p.H) := by
  have heq : (i - 1) + 1 = i := Nat.sub_add_cancel hi
  rw [← heq, ← rep_image_rep p (i - 1) 1 (p.upper p.H)]
  exact DT.Lean23J.tiles_rep_transfer_pool p (i - 1)
    (tiles_rep_one_short_upper_pool p)
    (ground_rep_one_short_upper_subset_pool p)
    (ground_rep_one_short_upper_subset_pool p)

/-- **主定理（所有 `i ≥ 1`，`W = p.built.K`，无额外假设）**。 -/
theorem tiles_rep_short_upper_K (p : Plan) {i : ℕ} (hi : 1 ≤ i) :
    Tiles p.built p.built.K (p.rep i '' p.upper p.H) (p.rep i '' p.upper p.H) := by
  have heq : (i - 1) + 1 = i := Nat.sub_add_cancel hi
  rw [← heq, ← rep_image_rep p (i - 1) 1 (p.upper p.H)]
  exact DT.Lean23J.tiles_rep_transfer_pool_to_K p (i - 1)
    (tiles_rep_one_short_upper_pool p)
    (ground_rep_one_short_upper_subset_pool p)
    (ground_rep_one_short_upper_subset_pool p)

/-- 汇总定理：同时给出 `p.pool` 与 `p.built.K` 下全部 `i ≥ 1` 的短上轨自 `Tiles` 结论。 -/
theorem short_upper_self_tiles_all (p : Plan) :
    (∀ i : ℕ, 1 ≤ i → Tiles p.built p.pool (p.rep i '' p.upper p.H) (p.rep i '' p.upper p.H)) ∧
    (∀ i : ℕ, 1 ≤ i → Tiles p.built p.built.K (p.rep i '' p.upper p.H) (p.rep i '' p.upper p.H)) :=
  ⟨fun _ hi => tiles_rep_short_upper_pool p hi,
   fun _ hi => tiles_rep_short_upper_K p hi⟩

/-! ## 4. 公理审计 -/

#print axioms four_pre_endpoints
#print axioms pre_endpoints_no_support
#print axioms copy1_endpoints_no_support_pool
#print axioms endpoints_no_support_pool
#print axioms endpoints_no_support_K
#print axioms agrees_exitSite_rep_one_topSite_pool
#print axioms agrees_exitSite_rep_one_topSite_K
#print axioms tiles_rep_one_short_upper_pool
#print axioms tiles_rep_one_short_upper_K
#print axioms tiles_rep_short_upper_pool
#print axioms tiles_rep_short_upper_K
#print axioms short_upper_self_tiles_all

end
end DT.Lean25B
