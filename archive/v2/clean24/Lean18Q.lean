import Lean17E

/-!
# Lean18Q：`DT.Lean17E.OppositeContactChain` 适用性的敌对审计与端到端构造

本模块在不修改任何上游文件的前提下，对 `DT.Lean17E.OppositeContactChain`（及
`DT.Lean15K.GeomOppositeContacts`）的全部 36 个字段做逐项敌对审计，并形式化：

1. **7 个可证冗余字段与最小等价结构 `OppositeContactChainMin`**：
   - `hpre_eq`（由 `hmid_nil` 推出，在 `Lean17E` 中未被读取）
   - `hO₂_lt_post`（由 `hpost_centers` 推出，在 `Lean17E` 中未被读取）
   - `hr₀`、`ha0₀`、`ha1₀`、`hd₀_x`（全部由 `d₀ : DiskData (pole 0) q₀` 与 `hsp₀ : SplitGate q₀`
     推出，因为 `d₀.order` 与 `d₀.hi` 排除 `u true = radian a true` 退化分支）
   - `hpost_lastX_lt`（由 `postChain : OpenChain p_out post (pole G.D)` 与
     `hpout_split : SplitGate p_out` 推出）
   - 构造 `OppositeContactChainMin ρ` 並证毕与 `OppositeContactChain ρ` 的双向转换。

2. **首末边界与强制内盘引理**：
   - `first_disk_cannot_upper_contact` / `last_disk_cannot_lower_contact`：在真实 `StrictRun` 中，
     上接触盘不可能是首盘、下接触盘不可能是末盘，因此 `OppositeContactChain` 中
     `pre ≠ []`、`post ≠ []` 的非对称设计对相反接触盘是**数学上必然成立的**；
   - `strict_disk_nondeg_of_stop` / `strict_disk_nondeg_of_start`；
   - `first_disk_x_pos_and_leftX_zero` / `last_disk_x_lt_and_rightX_eq`。

3. **根轴单调性：从 `StrictRun` 自动导出 `hL₁_nn` 与 `hR₂_le`**：
   - `disk_leftX_lt_of_splitGate`：共享 `SplitGate q` 且 `d₀.x < d₁.x` 的两圆盘必有
     `d₀.leftX < d₁.leftX`（严格不等）；
   - `disk_rightX_lt_of_splitGate`：对偶地必有 `d₀.rightX < d₁.rightX`（严格不等）；
   - `strictTail_leftX_lt`：沿 `StrictTail` 归纳，任意内盘满足 `x₀_leftX < d.leftX` 且
     `d.rightX < D`。

4. **从真实相邻异号接触 `DiskData` 精确提取 `GeomOppositeContacts` 几何参数**：
   - `opp_contact_geom_from_disks`：由 `d₁ : DiskData p_in g_mid`（`rail true = 0, rail false > 0`）、
     `d₂ : DiskData g_mid p_out`（`rail true > 0, rail false = 0`）与 `toll g_mid = 2`
     精确提取 `(φ, Mg, a₁, m₁, a₂, m₂, O₁, O₂)` 并证毕全部角度界、圆周接触方程、
     严格跨轴、`hpin_* / hpout_*` 与 `d₁.cost = s₁₀`、`d₂.cost = s₂₀`。

5. **从真实 `StrictRun 0 xs D` 构造 `OppositeContactChain ρ`（涵盖 `midPreChain = none` 四盘边界）**：
   - `StrictTail.toOpenChain`：将任意 `StrictTail x₀ p ss D` 转化为 `OpenChain p ss (pole D)`
     （仅末盘替换为 `d.resetRight`，保持 `ss` 逐项不变）；
   - `StrictRunOppSplit`：记录真实 `StrictRun 0 xs D` 在一对相邻异号接触盘处的切分
     （覆盖 `midPre = []` 即 `midPreChain = none` 四盘情形与 `midPre ≠ []` 一般情形）；
   - `OppositeContactChain.ofStrictRun`：构造 `C : DT.Lean17E.OppositeContactChain ρ` 并证毕
     `C.xs₀ = xs`、`C.G.D = D`、`C.pre = d₀.cost :: midPre`、`C.post = post`、
     `C.midPreChain.isNone ↔ midPre = []`；
   - `ofStrictRun_max_impossible`：直接接入 `DT.Lean17E.OppositeContactChain.opposite_contacts_chain_max_impossible`。

所有定理零 `sorry` / `admit` / `native_decide` / 自定义公理。
-/

namespace DT.Lean18Q

open Real Filter Topology
open DT.Ladder
open DT.Lean15K
open DT.Lean16E
open DT.Lean17E

/-! ## 第一部分：圆盘非退化与首末边界引理 -/

/-- 若 `d : DiskData p q` 的出口门是 `SplitGate q`，则 `0 < d.r ∧ 0 < d.a ∧ d.a < π`。 -/
theorem strict_disk_nondeg_of_stop {p q : Sites} (d : DiskData p q) (hsp : SplitGate q) :
    0 < d.r ∧ 0 < d.a ∧ d.a < π := by
  have hr : 0 < d.r := by
    have h1 := hsp.1
    rw [d.stop true] at h1
    simp only [xyArc, xy1, ite_true, one_mul] at h1
    by_contra h
    have hr0 : d.r = 0 := le_antisymm (not_lt.mp h) d.hr
    simp [hr0] at h1
  have ha0 : 0 < d.a := by
    have h1 := hsp.1
    rw [d.stop true] at h1
    simp only [xyArc, xy1, ite_true, one_mul, radian] at h1
    by_contra h
    have ha : d.a = 0 := le_antisymm (not_lt.mp h) d.ha
    have hle : cos (d.v true) ≤ cos d.a := by rw [ha, cos_zero]; exact cos_le_one _
    nlinarith
  have ha1 : d.a < π := by
    have h2 := hsp.2
    rw [d.stop false] at h2
    simp only [xyArc, xy1, Bool.false_eq_true, ite_false, neg_mul, one_mul, radian] at h2
    by_contra h
    have ha : d.a = π := le_antisymm d.bound (not_lt.mp h)
    have hle : cos (d.v false) ≤ cos (π - d.a) := by
      rw [ha, sub_self, cos_zero]; exact cos_le_one _
    nlinarith
  exact ⟨hr, ha0, ha1⟩

/-- 若 `d : DiskData p q` 的入口门是 `SplitGate p`，则 `0 < d.r ∧ 0 < d.a ∧ d.a < π`。 -/
theorem strict_disk_nondeg_of_start {p q : Sites} (d : DiskData p q) (hsp : SplitGate p) :
    0 < d.r ∧ 0 < d.a ∧ d.a < π := by
  have hr : 0 < d.r := by
    have h1 := hsp.1
    rw [d.start true] at h1
    simp only [xyArc, xy1, ite_true, one_mul] at h1
    by_contra h
    have hr0 : d.r = 0 := le_antisymm (not_lt.mp h) d.hr
    simp [hr0] at h1
  have ha0 : 0 < d.a := by
    have h1 := hsp.1
    rw [d.start true] at h1
    simp only [xyArc, xy1, ite_true, one_mul, radian] at h1
    by_contra h
    have ha : d.a = 0 := le_antisymm (not_lt.mp h) d.ha
    have hle : cos (d.u true) ≤ cos d.a := by rw [ha, cos_zero]; exact cos_le_one _
    nlinarith
  have ha1 : d.a < π := by
    have h2 := hsp.2
    rw [d.start false] at h2
    simp only [xyArc, xy1, Bool.false_eq_true, ite_false, neg_mul, one_mul, radian] at h2
    by_contra h
    have ha : d.a = π := le_antisymm d.bound (not_lt.mp h)
    have hle : cos (d.u false) ≤ cos (π - d.a) := by
      rw [ha, sub_self, cos_zero]; exact cos_le_one _
    nlinarith
  exact ⟨hr, ha0, ha1⟩

/-- 对任意 `d : DiskData (pole L) q` 与 `SplitGate q`，
    必有 `0 < d.r`、`0 < d.a < π`、`d.leftX = L` 且 `L < d.x`（由 `d.order` 排除 `u = +radian` 分支）。 -/
theorem first_disk_x_gt_and_leftX_eq {L : ℝ} {q : Sites} (d : DiskData (pole L) q)
    (hsp : SplitGate q) :
    0 < d.r ∧ 0 < d.a ∧ d.a < π ∧ d.leftX = L ∧ L < d.x := by
  obtain ⟨hr, ha0, ha1⟩ := strict_disk_nondeg_of_stop d hsp
  have h0 : pole L true = xyArc d.x d.r d.a true (d.u true) := d.start true
  have hy : xyArc d.x d.r d.a true (d.u true) 1 = 0 := by
    have := congrArg (fun z : DT.P => z 1) h0.symm; simpa [pole] using this
  rcases contact_end d.x d.r d.a (d.u true) true (d.lo true)
      ((d.order true).trans (d.hi true)) (d.width true) hy with hz | hpos | hneg
  · linarith
  · exfalso
    have hv_eq : d.v true = radian d.a true :=
      le_antisymm (d.hi true) (hpos ▸ d.order true)
    have h1 := hsp.1
    rw [d.stop true, hv_eq, arc_finish] at h1
    simp [xy1] at h1
  · have hxeq : xyArc d.x d.r d.a true (d.u true) 0 = L := by
      have := congrArg (fun z : DT.P => z 0) h0.symm; simpa [pole] using this
    rw [hneg, arc_start] at hxeq
    simp only [xy0] at hxeq
    have hL : d.leftX = L := hxeq
    have hsp_sin : 0 < sin d.a := sin_pos_of_pos_of_lt_pi ha0 ha1
    refine ⟨hr, ha0, ha1, hL, ?_⟩
    simp only [DiskData.leftX] at hL
    nlinarith [mul_pos hr hsp_sin]

/-- 对偶：任意 `d : DiskData p (pole R)` 与 `SplitGate p`，
    必有 `0 < d.r`、`0 < d.a < π`、`d.rightX = R` 且 `d.x < R`。 -/
theorem last_disk_x_lt_and_rightX_eq {R : ℝ} {p : Sites} (d : DiskData p (pole R))
    (hsp : SplitGate p) :
    0 < d.r ∧ 0 < d.a ∧ d.a < π ∧ d.rightX = R ∧ d.x < R := by
  obtain ⟨hr, ha0, ha1⟩ := strict_disk_nondeg_of_start d hsp
  have h0 : pole R true = xyArc d.x d.r d.a true (d.v true) := d.stop true
  have hy : xyArc d.x d.r d.a true (d.v true) 1 = 0 := by
    have := congrArg (fun z : DT.P => z 1) h0.symm; simpa [pole] using this
  rcases contact_end d.x d.r d.a (d.v true) true ((d.lo true).trans (d.order true))
      (d.hi true) (d.width true) hy with hz | hpos | hneg
  · linarith
  · have hxeq : xyArc d.x d.r d.a true (d.v true) 0 = R := by
      have := congrArg (fun z : DT.P => z 0) h0.symm; simpa [pole] using this
    rw [hpos, arc_finish] at hxeq
    simp only [xy0] at hxeq
    have hR : d.rightX = R := hxeq
    have hsp_sin : 0 < sin d.a := sin_pos_of_pos_of_lt_pi ha0 ha1
    refine ⟨hr, ha0, ha1, hR, ?_⟩
    simp only [DiskData.rightX] at hR
    nlinarith [mul_pos hr hsp_sin]
  · exfalso
    have hu_eq : d.u true = -radian d.a true :=
      le_antisymm (hneg ▸ d.order true) (d.lo true)
    have h1 := hsp.1
    rw [d.start true, hu_eq, arc_start] at h1
    simp [xy1] at h1

/-- 沿 `OpenChain p ss (pole R)` 归纳：`SplitGate p` 足以推出 `c.lastX < R`。 -/
theorem openChain_lastX_lt_of_splitGate {p q : Sites} {ss : List Step} {R : ℝ}
    (c : OpenChain p ss q) (hq : q = pole R) (hsp : SplitGate p) :
    c.lastX < R := by
  induction c with
  | single d _ _ _ =>
    subst hq
    exact (last_disk_x_lt_and_rightX_eq d hsp).2.2.2.2
  | cons d _ _ _ hspq _ ih =>
    exact ih hq hspq

/-- **强制内盘 1**：首盘（左端在 `pole L`）不可能上轨为零同时出口门是 `SplitGate`。 -/
theorem first_disk_cannot_upper_contact {L : ℝ} {q : Sites} (d : DiskData (pole L) q)
    (hsp : SplitGate q) (hzero : d.cost.rail true = 0) : False := by
  obtain ⟨hr, _, _⟩ := strict_disk_nondeg_of_stop d hsp
  have heq : d.v true = d.u true := by
    have : d.r * (d.v true - d.u true) = 0 := hzero
    linarith [(mul_eq_zero.mp this).resolve_left hr.ne']
  have h1 := hsp.1
  rw [d.stop true, heq, ← d.start true] at h1
  simp [pole] at h1

/-- **强制内盘 2**：末盘（右端在 `pole R`）不可能下轨为零同时入口门是 `SplitGate`。 -/
theorem last_disk_cannot_lower_contact {R : ℝ} {p : Sites} (d : DiskData p (pole R))
    (hsp : SplitGate p) (hzero : d.cost.rail false = 0) : False := by
  obtain ⟨hr, _, _⟩ := strict_disk_nondeg_of_start d hsp
  have heq : d.v false = d.u false := by
    have : d.r * (d.v false - d.u false) = 0 := hzero
    linarith [(mul_eq_zero.mp this).resolve_left hr.ne']
  have h2 := hsp.2
  rw [d.start false, ← heq, ← d.stop false] at h2
  simp [pole] at h2

/-! ## 第二部分：7 个冗余字段审计与最小等价结构 `OppositeContactChainMin` -/

/-- 冗余字段 1：`hpre_eq` 完全可由 `hmid_nil` 推出。 -/
theorem hpre_eq_redundant {ρ : ℝ} (C : OppositeContactChain ρ) :
    C.q₀ = C.p_in ∨ C.midPreChain.isSome := by
  cases h : C.midPreChain with
  | none => exact Or.inl (C.hmid_nil h).2
  | some _ => exact Or.inr rfl

lemma openChain_headX_gt_of_centersStrictAsc {p q : Sites} {ss : List Step} {x₀ : ℝ}
    (c : OpenChain p ss q) (h : c.CentersStrictAsc x₀) : x₀ < c.headX := by
  cases c with
  | single _ _ _ _ => exact h
  | cons _ _ _ _ _ _ => exact h.1

/-- 冗余字段 2：`hO₂_lt_post` 完全可由 `hpost_centers` 推出。 -/
theorem hO₂_lt_post_redundant {ρ : ℝ} (C : OppositeContactChain ρ) :
    C.G.O₂.1 < C.postChain.headX :=
  openChain_headX_gt_of_centersStrictAsc C.postChain C.hpost_centers

/-- 冗余字段 3–6：`hr₀, ha0₀, ha1₀, hd₀_x` 全部可由 `d₀` 与 `hsp₀` 推出。 -/
theorem first_fields_redundant {ρ : ℝ} (C : OppositeContactChain ρ) :
    0 < C.d₀.r ∧ 0 < C.d₀.a ∧ C.d₀.a < π ∧ 0 < C.d₀.x := by
  obtain ⟨hr, ha0, ha1, _, hx⟩ := first_disk_x_gt_and_leftX_eq C.d₀ C.hsp₀
  exact ⟨hr, ha0, ha1, hx⟩

/-- 冗余字段 7：`hpost_lastX_lt` 完全可由 `postChain` 与 `hpout_split` 推出。 -/
theorem hpost_lastX_lt_redundant {ρ : ℝ} (C : OppositeContactChain ρ) :
    C.postChain.lastX < C.G.D :=
  openChain_lastX_lt_of_splitGate C.postChain rfl C.hpout_split

/-- 剔除全部 7 个冗余字段（`hpre_eq`、`hO₂_lt_post`、`hr₀`、`ha0₀`、`ha1₀`、`hd₀_x`、
    `hpost_lastX_lt`）后的最小化结构 `OppositeContactChainMin`。 -/
structure OppositeContactChainMin (ρ : ℝ) where
  G : GeomOppositeContacts ρ
  q₀ : Sites
  d₀ : DiskData (pole 0) q₀
  hsp₀ : SplitGate q₀
  midPre : List Step
  p_in : Sites
  midPreChain : Option (OpenChain q₀ midPre p_in)
  post : List Step
  p_out : Sites
  postChain : OpenChain p_out post (pole G.D)
  hpin_true : p_in true = toP G.P₁
  hpin_false : p_in false = toP (G.O₁.1 + G.r₁ * cos (G.φ - G.a₁ - 2 * G.m₁),
                                 G.O₁.2 + G.r₁ * sin (G.φ - G.a₁ - 2 * G.m₁))
  hpout_true : p_out true = toP (G.O₂.1 - G.r₂ * cos (G.φ - G.a₂ - 2 * G.m₂),
                                 G.O₂.2 - G.r₂ * sin (G.φ - G.a₂ - 2 * G.m₂))
  hpout_false : p_out false = toP G.P₂
  hpin_split : SplitGate p_in
  hpout_split : SplitGate p_out
  hO₁_lt_O₂ : G.O₁.1 < G.O₂.1
  hpost_centers : postChain.CentersStrictAsc G.O₂.1
  hpost_cross : postChain.TailCrossStrictAsc
  hpin_lt_mid : atX p_in < atX (fun i : Bool => if i then toP G.P₁ else toP G.P₂)
  hmid_lt_pout : atX (fun i : Bool => if i then toP G.P₁ else toP G.P₂) < atX p_out
  hmid_centers : ∀ c, midPreChain = some c →
    c.CentersStrictAsc d₀.x ∧ c.GateCrossStrictAsc ∧ c.lastX < G.O₁.1
  hd₀_lt_O₁ : midPreChain = none → d₀.x < G.O₁.1
  hmid_nil : midPreChain = none → midPre = [] ∧ q₀ = p_in
  S_pre : ℝ
  S₀ : ℝ
  hpre_lab_t : finish (d₀.cost :: midPre) (flat 0) true = S_pre + G.ℓ_in₁
  hpre_lab_f : finish (d₀.cost :: midPre) (flat 0) false = S_pre - G.ℓ_in₁
  hprice₀ : price ((d₀.cost :: midPre) ++
    [⟨fun i => if i then 0 else 2 * (G.r₁ * G.m₁), 2⟩,
     ⟨fun i => if i then 2 * (G.r₂ * G.m₂) else 0, 2 * G.h₂⟩] ++ post) = S₀

/-- 无损还原回原 `DT.Lean17E.OppositeContactChain ρ`。 -/
def OppositeContactChainMin.toOppositeContactChain {ρ : ℝ} (C : OppositeContactChainMin ρ) :
    OppositeContactChain ρ :=
  let h0 := first_disk_x_gt_and_leftX_eq C.d₀ C.hsp₀
  { G := C.G
    q₀ := C.q₀
    d₀ := C.d₀
    hr₀ := h0.1
    ha0₀ := h0.2.1
    ha1₀ := h0.2.2.1
    hsp₀ := C.hsp₀
    hd₀_x := h0.2.2.2.2
    midPre := C.midPre
    p_in := C.p_in
    midPreChain := C.midPreChain
    hpre_eq := by
      cases h : C.midPreChain with
      | none => exact Or.inl (C.hmid_nil h).2
      | some _ => exact Or.inr rfl
    post := C.post
    p_out := C.p_out
    postChain := C.postChain
    hpin_true := C.hpin_true
    hpin_false := C.hpin_false
    hpout_true := C.hpout_true
    hpout_false := C.hpout_false
    hpin_split := C.hpin_split
    hpout_split := C.hpout_split
    hO₁_lt_O₂ := C.hO₁_lt_O₂
    hO₂_lt_post := openChain_headX_gt_of_centersStrictAsc C.postChain C.hpost_centers
    hpost_centers := C.hpost_centers
    hpost_cross := C.hpost_cross
    hpost_lastX_lt := openChain_lastX_lt_of_splitGate C.postChain rfl C.hpout_split
    hpin_lt_mid := C.hpin_lt_mid
    hmid_lt_pout := C.hmid_lt_pout
    hmid_centers := C.hmid_centers
    hd₀_lt_O₁ := C.hd₀_lt_O₁
    hmid_nil := C.hmid_nil
    S_pre := C.S_pre
    S₀ := C.S₀
    hpre_lab_t := C.hpre_lab_t
    hpre_lab_f := C.hpre_lab_f
    hprice₀ := C.hprice₀ }

def OppositeContactChainMin.ofOppositeContactChain {ρ : ℝ} (C : OppositeContactChain ρ) :
    OppositeContactChainMin ρ where
  G := C.G
  q₀ := C.q₀
  d₀ := C.d₀
  hsp₀ := C.hsp₀
  midPre := C.midPre
  p_in := C.p_in
  midPreChain := C.midPreChain
  post := C.post
  p_out := C.p_out
  postChain := C.postChain
  hpin_true := C.hpin_true
  hpin_false := C.hpin_false
  hpout_true := C.hpout_true
  hpout_false := C.hpout_false
  hpin_split := C.hpin_split
  hpout_split := C.hpout_split
  hO₁_lt_O₂ := C.hO₁_lt_O₂
  hpost_centers := C.hpost_centers
  hpost_cross := C.hpost_cross
  hpin_lt_mid := C.hpin_lt_mid
  hmid_lt_pout := C.hmid_lt_pout
  hmid_centers := C.hmid_centers
  hd₀_lt_O₁ := C.hd₀_lt_O₁
  hmid_nil := C.hmid_nil
  S_pre := C.S_pre
  S₀ := C.S₀
  hpre_lab_t := C.hpre_lab_t
  hpre_lab_f := C.hpre_lab_f
  hprice₀ := C.hprice₀

/-! ## 第三部分：根轴单调性（从 `StrictRun` 自动推出 `hL₁_nn` 与 `hR₂_le`） -/

/-- 圆周方程（展开坐标形式）：`xyArc x r a i t` 满足 `(px - x)² + (py + r cos a)² = r²`。 -/
lemma xyArc_circle_eq (x r a : ℝ) (i : Bool) (t : ℝ) :
    (xyArc x r a i t 0 - x) ^ 2 + (xyArc x r a i t 1 + r * cos a) ^ 2 = r ^ 2 := by
  have hc := circ x r a t i
  rw [dist_eq_norm, DT.norm2] at hc
  simp only [PiLp.sub_apply, xy0, xy1] at hc
  linarith

/-- 若两圆 `d₀`、`d₁` 共享 `SplitGate q` 且 `d₀.x < d₁.x`，则左轴截严格递增：`d₀.leftX < d₁.leftX`。 -/
theorem disk_leftX_lt_of_splitGate {p q r : Sites} (d₀ : DiskData p q) (d₁ : DiskData q r)
    (hsp : SplitGate q) (hlt : d₀.x < d₁.x) :
    d₀.leftX < d₁.leftX := by
  obtain ⟨hr₀, ha0₀, ha1₀⟩ := strict_disk_nondeg_of_stop d₀ hsp
  obtain ⟨hr₁, ha0₁, ha1₁⟩ := strict_disk_nondeg_of_start d₁ hsp
  have hAt : d₀.leftX < atX q := (inside_circle d₀.x d₀.r d₀.a d₀.hr d₀.ha d₀.bound hsp d₀.center_stop).1
  have hq0_t : (q true 0 - d₀.x) ^ 2 + (q true 1 + d₀.r * cos d₀.a) ^ 2 = d₀.r ^ 2 := by
    rw [d₀.stop true]; exact xyArc_circle_eq _ _ _ _ _
  have hq0_f : (q false 0 - d₀.x) ^ 2 + (q false 1 + d₀.r * cos d₀.a) ^ 2 = d₀.r ^ 2 := by
    rw [d₀.stop false]; exact xyArc_circle_eq _ _ _ _ _
  have hq1_t : (q true 0 - d₁.x) ^ 2 + (q true 1 + d₁.r * cos d₁.a) ^ 2 = d₁.r ^ 2 := by
    rw [d₁.start true]; exact xyArc_circle_eq _ _ _ _ _
  have hq1_f : (q false 0 - d₁.x) ^ 2 + (q false 1 + d₁.r * cos d₁.a) ^ 2 = d₁.r ^ 2 := by
    rw [d₁.start false]; exact xyArc_circle_eq _ _ _ _ _
  -- 根轴函数在两点 `q true`、`q false` 均为 0
  let Cconst : ℝ := (d₁.x ^ 2 + (d₁.r * cos d₁.a) ^ 2 - d₁.r ^ 2) -
    (d₀.x ^ 2 + (d₀.r * cos d₀.a) ^ 2 - d₀.r ^ 2)
  have hrad_t : 2 * (d₀.x - d₁.x) * q true 0 + 2 * (d₁.r * cos d₁.a - d₀.r * cos d₀.a) * q true 1 + Cconst = 0 := by
    dsimp only [Cconst]; linarith
  have hrad_f : 2 * (d₀.x - d₁.x) * q false 0 + 2 * (d₁.r * cos d₁.a - d₀.r * cos d₀.a) * q false 1 + Cconst = 0 := by
    dsimp only [Cconst]; linarith
  have hden : 0 < q true 1 - q false 1 := sub_pos.mpr (hsp.2.trans hsp.1)
  have hrad_at : 2 * (d₀.x - d₁.x) * atX q + Cconst = 0 := by
    have hcomb := add_eq_zero_iff_eq_neg.mp (show
      q true 1 * (2 * (d₀.x - d₁.x) * q false 0 + 2 * (d₁.r * cos d₁.a - d₀.r * cos d₀.a) * q false 1 + Cconst) -
      q false 1 * (2 * (d₀.x - d₁.x) * q true 0 + 2 * (d₁.r * cos d₁.a - d₀.r * cos d₀.a) * q true 1 + Cconst) = 0 by
      rw [hrad_t, hrad_f]; ring)
    have hval : (q true 1 - q false 1) * (2 * (d₀.x - d₁.x) * atX q + Cconst) = 0 := by
      unfold atX
      have hne := hden.ne'
      field_simp [hne]
      linarith
    exact (mul_eq_zero.mp hval).resolve_left hden.ne'
  -- 在 `t = d₀.leftX` 处计算 `(L₀ - x₁)² + y₁² - r₁² = 2 (x₀ - x₁) (L₀ - atX q) > 0`
  have hL0_on : (d₀.leftX - d₀.x) ^ 2 + (d₀.r * cos d₀.a) ^ 2 - d₀.r ^ 2 = 0 := by
    unfold DiskData.leftX
    linear_combination d₀.r ^ 2 * Real.sin_sq_add_cos_sq d₀.a
  have hpow : (d₀.leftX - d₁.x) ^ 2 + (d₁.r * cos d₁.a) ^ 2 - d₁.r ^ 2 =
      2 * (d₀.x - d₁.x) * (d₀.leftX - atX q) := by
    dsimp only [Cconst] at hrad_at
    linarith
  have hpow_pos : 0 < (d₀.leftX - d₁.x) ^ 2 + (d₁.r * cos d₁.a) ^ 2 - d₁.r ^ 2 := by
    rw [hpow]
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)
  have hL0_lt_x1 : d₀.leftX < d₁.x := by
    have hsin : 0 < d₀.r * sin d₀.a := mul_pos hr₀ (sin_pos_of_pos_of_lt_pi ha0₀ ha1₀)
    unfold DiskData.leftX; linarith
  have hsq : (d₁.r * sin d₁.a) ^ 2 < (d₁.x - d₀.leftX) ^ 2 := by
    have htr : (d₁.r * sin d₁.a) ^ 2 + (d₁.r * cos d₁.a) ^ 2 = d₁.r ^ 2 := by
      linear_combination d₁.r ^ 2 * Real.sin_sq_add_cos_sq d₁.a
    linarith
  have hsin1 : 0 < d₁.r * sin d₁.a := mul_pos hr₁ (sin_pos_of_pos_of_lt_pi ha0₁ ha1₁)
  have hlt' : d₁.r * sin d₁.a < d₁.x - d₀.leftX := by nlinarith
  change d₀.leftX < d₁.x - d₁.r * sin d₁.a; linarith

/-- 对偶：共享 `SplitGate q` 且 `d₀.x < d₁.x` 的两圆盘必有右轴截严格递增：`d₀.rightX < d₁.rightX`。 -/
theorem disk_rightX_lt_of_splitGate {p q r : Sites} (d₀ : DiskData p q) (d₁ : DiskData q r)
    (hsp : SplitGate q) (hlt : d₀.x < d₁.x) :
    d₀.rightX < d₁.rightX := by
  obtain ⟨hr₀, ha0₀, ha1₀⟩ := strict_disk_nondeg_of_stop d₀ hsp
  obtain ⟨hr₁, ha0₁, ha1₁⟩ := strict_disk_nondeg_of_start d₁ hsp
  have hAt : atX q < d₁.rightX := (inside_circle d₁.x d₁.r d₁.a d₁.hr d₁.ha d₁.bound hsp d₁.center_start).2
  have hq0_t : (q true 0 - d₀.x) ^ 2 + (q true 1 + d₀.r * cos d₀.a) ^ 2 = d₀.r ^ 2 := by
    rw [d₀.stop true]; exact xyArc_circle_eq _ _ _ _ _
  have hq0_f : (q false 0 - d₀.x) ^ 2 + (q false 1 + d₀.r * cos d₀.a) ^ 2 = d₀.r ^ 2 := by
    rw [d₀.stop false]; exact xyArc_circle_eq _ _ _ _ _
  have hq1_t : (q true 0 - d₁.x) ^ 2 + (q true 1 + d₁.r * cos d₁.a) ^ 2 = d₁.r ^ 2 := by
    rw [d₁.start true]; exact xyArc_circle_eq _ _ _ _ _
  have hq1_f : (q false 0 - d₁.x) ^ 2 + (q false 1 + d₁.r * cos d₁.a) ^ 2 = d₁.r ^ 2 := by
    rw [d₁.start false]; exact xyArc_circle_eq _ _ _ _ _
  let Cconst : ℝ := (d₁.x ^ 2 + (d₁.r * cos d₁.a) ^ 2 - d₁.r ^ 2) -
    (d₀.x ^ 2 + (d₀.r * cos d₀.a) ^ 2 - d₀.r ^ 2)
  have hrad_t : 2 * (d₀.x - d₁.x) * q true 0 + 2 * (d₁.r * cos d₁.a - d₀.r * cos d₀.a) * q true 1 + Cconst = 0 := by
    dsimp only [Cconst]; linarith
  have hrad_f : 2 * (d₀.x - d₁.x) * q false 0 + 2 * (d₁.r * cos d₁.a - d₀.r * cos d₀.a) * q false 1 + Cconst = 0 := by
    dsimp only [Cconst]; linarith
  have hden : 0 < q true 1 - q false 1 := sub_pos.mpr (hsp.2.trans hsp.1)
  have hrad_at : 2 * (d₀.x - d₁.x) * atX q + Cconst = 0 := by
    have hcomb := show
      q true 1 * (2 * (d₀.x - d₁.x) * q false 0 + 2 * (d₁.r * cos d₁.a - d₀.r * cos d₀.a) * q false 1 + Cconst) -
      q false 1 * (2 * (d₀.x - d₁.x) * q true 0 + 2 * (d₁.r * cos d₁.a - d₀.r * cos d₀.a) * q true 1 + Cconst) = 0 by
      rw [hrad_t, hrad_f]; ring
    have hval : (q true 1 - q false 1) * (2 * (d₀.x - d₁.x) * atX q + Cconst) = 0 := by
      unfold atX
      have hne := hden.ne'
      field_simp [hne]
      linarith
    exact (mul_eq_zero.mp hval).resolve_left hden.ne'
  have hR1_on : (d₁.rightX - d₁.x) ^ 2 + (d₁.r * cos d₁.a) ^ 2 - d₁.r ^ 2 = 0 := by
    unfold DiskData.rightX
    linear_combination d₁.r ^ 2 * Real.sin_sq_add_cos_sq d₁.a
  have hpow : (d₁.rightX - d₀.x) ^ 2 + (d₀.r * cos d₀.a) ^ 2 - d₀.r ^ 2 =
      2 * (d₁.x - d₀.x) * (d₁.rightX - atX q) := by
    dsimp only [Cconst] at hrad_at
    linarith
  have hpow_pos : 0 < (d₁.rightX - d₀.x) ^ 2 + (d₀.r * cos d₀.a) ^ 2 - d₀.r ^ 2 := by
    rw [hpow]; exact mul_pos (by linarith) (by linarith)
  have hx0_lt_R1 : d₀.x < d₁.rightX := by
    have hsin : 0 < d₁.r * sin d₁.a := mul_pos hr₁ (sin_pos_of_pos_of_lt_pi ha0₁ ha1₁)
    unfold DiskData.rightX; linarith
  have hsq : (d₀.r * sin d₀.a) ^ 2 < (d₁.rightX - d₀.x) ^ 2 := by
    have htr : (d₀.r * sin d₀.a) ^ 2 + (d₀.r * cos d₀.a) ^ 2 = d₀.r ^ 2 := by
      linear_combination d₀.r ^ 2 * Real.sin_sq_add_cos_sq d₀.a
    linarith
  have hsin0 : 0 < d₀.r * sin d₀.a := mul_pos hr₀ (sin_pos_of_pos_of_lt_pi ha0₀ ha1₀)
  have hlt' : d₀.r * sin d₀.a < d₁.rightX - d₀.x := by nlinarith
  change d₀.x + d₀.r * sin d₀.a < d₁.rightX; linarith

/-- 对任意 `OpenChain p ss (pole D)` 与左盘 `d_prev : DiskData prev p`（`SplitGate p`、`d_prev.x < headX`），
    `d_prev.rightX < D`（从而自动导出 `GeomOppositeContacts.hR₂_le`）。 -/
theorem rightX_lt_of_openChain {prev p q : Sites} {ss : List Step} {D : ℝ}
    (d_prev : DiskData prev p) (c : OpenChain p ss q) (hq : q = pole D)
    (hsp : SplitGate p) (hc : c.CentersStrictAsc d_prev.x) :
    d_prev.rightX < D := by
  induction c generalizing prev with
  | single d _ _ _ =>
    subst hq
    have h1 := disk_rightX_lt_of_splitGate d_prev d hsp hc
    have h2 := (last_disk_x_lt_and_rightX_eq d hsp).2.2.2.1
    linarith
  | cons d _ _ _ hspq rest ih =>
    have h1 := disk_rightX_lt_of_splitGate d_prev d hsp hc.1
    have h2 := ih d hq hspq hc.2
    linarith

/-! ## 第四部分：从真实相邻异号接触 `DiskData` 提取 `GeomOppositeContacts` 几何参数 -/

/-- 上半圆周 `xyArc x r a true t` 的标准极角表示为 `O + r (cos (π/2 - t), sin (π/2 - t))`。 -/
lemma xyArc_true_polar (x r a t : ℝ) :
    ofP (xyArc x r a true t) =
      (x + r * cos (π / 2 - t), -r * cos a + r * sin (π / 2 - t)) := by
  ext
  · simp [ofP, xyArc, radian, Real.cos_pi_div_two_sub]
  · simp [ofP, xyArc, radian, Real.sin_pi_div_two_sub]; ring

/-- 下半圆周 `xyArc x r a false t` 的标准极角表示为 `O + r (cos (t - π/2), sin (t - π/2))`。 -/
lemma xyArc_false_polar (x r a t : ℝ) :
    ofP (xyArc x r a false t) =
      (x + r * cos (t - π / 2), -r * cos a + r * sin (t - π / 2)) := by
  ext
  · simp [ofP, xyArc, radian, Real.cos_sub]
  · simp [ofP, xyArc, radian, Real.sin_sub, Real.cos_pi_sub]; ring

/-- 两极坐标点间弦长平方恒等式（供 `htoll_in`、`htoll_out` 快速闭合，避免大上下文 `nlinarith`）。 -/
private lemma chord_sq_polar (x y r α β s : ℝ) (h : α - β = -(2 * s)) :
    (x + r * cos β - (x + r * cos α)) ^ 2 + (y + r * sin β - (y + r * sin α)) ^ 2 =
      (2 * (r * sin s)) ^ 2 := by
  have hc : cos α * cos β + sin α * sin β = 1 - 2 * sin s ^ 2 := by
    rw [← Real.cos_sub, h, Real.cos_neg]
    have := Real.cos_two_mul' s
    linarith [Real.sin_sq_add_cos_sq s]
  linear_combination r ^ 2 * (Real.sin_sq_add_cos_sq α + Real.sin_sq_add_cos_sq β - 2 * hc)

private lemma chord_sq_polar_neg (x y r α β s : ℝ) (h : α - β = -(2 * s)) :
    (x - r * cos β - (x - r * cos α)) ^ 2 + (y - r * sin β - (y - r * sin α)) ^ 2 =
      (2 * (r * sin s)) ^ 2 := by
  have hc : cos α * cos β + sin α * sin β = 1 - 2 * sin s ^ 2 := by
    rw [← Real.cos_sub, h, Real.cos_neg]
    have := Real.cos_two_mul' s
    linarith [Real.sin_sq_add_cos_sq s]
  linear_combination r ^ 2 * (Real.sin_sq_add_cos_sq α + Real.sin_sq_add_cos_sq β - 2 * hc)

private lemma toll_of_polar_pos {p : Sites} {x y r α β s : ℝ}
    (h1 : p true = toP (x + r * cos β, y + r * sin β))
    (h2 : p false = toP (x + r * cos α, y + r * sin α))
    (hsub : α - β = -(2 * s)) (hr : 0 < r) (hs : 0 < sin s) :
    toll p = 2 * (r * sin s) := by
  have hsq : toll p ^ 2 = (2 * (r * sin s)) ^ 2 := by
    unfold toll
    rw [h1, h2, dist_toP, dist2_sq]
    have := chord_sq_polar x y r α β s hsub
    linarith
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (by norm_num) (mul_nonneg hr.le hs.le))).mp hsq

private lemma toll_of_polar_neg {p : Sites} {x y r α β s : ℝ}
    (h1 : p true = toP (x - r * cos α, y - r * sin α))
    (h2 : p false = toP (x - r * cos β, y - r * sin β))
    (hsub : α - β = -(2 * s)) (hr : 0 < r) (hs : 0 < sin s) :
    toll p = 2 * (r * sin s) := by
  have hsq : toll p ^ 2 = (2 * (r * sin s)) ^ 2 := by
    unfold toll
    rw [h1, h2, dist_toP, dist2_sq]
    have := chord_sq_polar_neg x y r α β s hsub
    linarith
  exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (by norm_num) (mul_nonneg hr.le hs.le))).mp hsq

/-- 从真实相邻异号接触盘 `d₁ : DiskData p_in g_mid`（`rail true = 0, rail false > 0`）与
    `d₂ : DiskData g_mid p_out`（`rail true > 0, rail false = 0`），当 `toll g_mid = 2` 时，
    精确构造 `GeomOppositeContacts` 与 `OppositeContactChain` 的全部几何字段。 -/
theorem opp_contact_geom_from_disks
    {p_in g_mid p_out : Sites}
    (d₁ : DiskData p_in g_mid) (d₂ : DiskData g_mid p_out)
    (hsp_in : SplitGate p_in) (hsp_mid : SplitGate g_mid) (hsp_out : SplitGate p_out)
    (h1_t : d₁.cost.rail true = 0) (h1_f : 0 < d₁.cost.rail false)
    (h2_t : 0 < d₂.cost.rail true) (h2_f : d₂.cost.rail false = 0)
    (hg_mid : toll g_mid = 2) :
    let O₁ : ℝ × ℝ := (d₁.x, -d₁.r * cos d₁.a)
    let O₂ : ℝ × ℝ := (d₂.x, -d₂.r * cos d₂.a)
    let φ : ℝ := (d₁.v false - d₁.v true) / 2
    let Mg : ℝ × ℝ := ((g_mid true 0 + g_mid false 0) / 2, (g_mid true 1 + g_mid false 1) / 2)
    let a₁ : ℝ := (π - (d₁.v true + d₁.v false)) / 2
    let m₁ : ℝ := (d₁.v false - d₁.u false) / 2
    let a₂ : ℝ := (π + (d₂.u true + d₂.u false)) / 2
    let m₂ : ℝ := (d₂.v true - d₂.u true) / 2
    (-(π / 2) < φ ∧ φ < π / 2) ∧
    (0 < a₁ ∧ 0 < m₁ ∧ a₁ + m₁ < π) ∧
    (0 < a₂ ∧ 0 < m₂ ∧ a₂ + m₂ < π) ∧
    d₁.r = 1 / sin a₁ ∧ d₂.r = 1 / sin a₂ ∧
    |O₁.2| < 1 / sin a₁ ∧ |O₂.2| < 1 / sin a₂ ∧
    (Mg.1 - sin φ, Mg.2 + cos φ) = (O₁.1 + (1 / sin a₁) * cos (φ + a₁), O₁.2 + (1 / sin a₁) * sin (φ + a₁)) ∧
    (Mg.1 + sin φ, Mg.2 - cos φ) = (O₂.1 - (1 / sin a₂) * cos (φ + a₂), O₂.2 - (1 / sin a₂) * sin (φ + a₂)) ∧
    0 < Mg.2 + cos φ ∧ Mg.2 - cos φ < 0 ∧
    p_in true = toP (Mg.1 - sin φ, Mg.2 + cos φ) ∧
    p_in false = toP (O₁.1 + (1 / sin a₁) * cos (φ - a₁ - 2 * m₁), O₁.2 + (1 / sin a₁) * sin (φ - a₁ - 2 * m₁)) ∧
    p_out true = toP (O₂.1 - (1 / sin a₂) * cos (φ - a₂ - 2 * m₂), O₂.2 - (1 / sin a₂) * sin (φ - a₂ - 2 * m₂)) ∧
    p_out false = toP (Mg.1 + sin φ, Mg.2 - cos φ) ∧
    d₁.cost = ⟨fun i => if i then 0 else 2 * ((1 / sin a₁) * m₁), 2⟩ ∧
    d₂.cost = ⟨fun i => if i then 2 * ((1 / sin a₂) * m₂) else 0, 2 * (sin (a₂ + m₂) / sin a₂)⟩ ∧
    toll p_in = 2 * (sin (a₁ + m₁) / sin a₁) ∧
    toll p_out = 2 * (sin (a₂ + m₂) / sin a₂) := by
  obtain ⟨hr₁, ha0₁, ha1₁⟩ := strict_disk_nondeg_of_stop d₁ hsp_mid
  obtain ⟨hr₂, ha0₂, ha1₂⟩ := strict_disk_nondeg_of_start d₂ hsp_mid
  -- 严格开区间角界
  have angle_strict_in : ∀ {x r a t : ℝ} {i : Bool}, 0 < r → 0 ≤ a → a ≤ π →
      -radian a i ≤ t → t ≤ radian a i →
      (if i then 0 < xyArc x r a i t 1 else xyArc x r a i t 1 < 0) →
      -radian a i < t ∧ t < radian a i := by
    intro x r a t i hr ha hb hlo hhi hy
    constructor
    · refine lt_of_le_of_ne hlo fun heq => ?_
      have : xyArc x r a i t 1 = 0 := by rw [← heq, arc_start]; rfl
      cases i <;> simp [this] at hy
    · refine lt_of_le_of_ne hhi fun heq => ?_
      have : xyArc x r a i t 1 = 0 := by rw [heq, arc_finish]; rfl
      cases i <;> simp [this] at hy
  have h1vt : -d₁.a < d₁.v true ∧ d₁.v true < d₁.a :=
    angle_strict_in hr₁ d₁.ha d₁.bound ((d₁.lo true).trans (d₁.order true)) (d₁.hi true)
      (by rw [← d₁.stop true]; exact hsp_mid.1)
  have h1vf : -(π - d₁.a) < d₁.v false ∧ d₁.v false < π - d₁.a :=
    angle_strict_in hr₁ d₁.ha d₁.bound ((d₁.lo false).trans (d₁.order false)) (d₁.hi false)
      (by rw [← d₁.stop false]; exact hsp_mid.2)
  have h1uf : -(π - d₁.a) < d₁.u false ∧ d₁.u false < π - d₁.a :=
    angle_strict_in hr₁ d₁.ha d₁.bound (d₁.lo false) ((d₁.order false).trans (d₁.hi false))
      (by rw [← d₁.start false]; exact hsp_in.2)
  have h2ut : -d₂.a < d₂.u true ∧ d₂.u true < d₂.a :=
    angle_strict_in hr₂ d₂.ha d₂.bound (d₂.lo true) ((d₂.order true).trans (d₂.hi true))
      (by rw [← d₂.start true]; exact hsp_mid.1)
  have h2vt : -d₂.a < d₂.v true ∧ d₂.v true < d₂.a :=
    angle_strict_in hr₂ d₂.ha d₂.bound ((d₂.lo true).trans (d₂.order true)) (d₂.hi true)
      (by rw [← d₂.stop true]; exact hsp_out.1)
  have h2uf : -(π - d₂.a) < d₂.u false ∧ d₂.u false < π - d₂.a :=
    angle_strict_in hr₂ d₂.ha d₂.bound (d₂.lo false) ((d₂.order false).trans (d₂.hi false))
      (by rw [← d₂.start false]; exact hsp_mid.2)
  -- 零轨导出端点重合
  have hu1_eq : d₁.u true = d₁.v true := by
    have : d₁.r * (d₁.v true - d₁.u true) = 0 := h1_t
    linarith [(mul_eq_zero.mp this).resolve_left hr₁.ne']
  have hv2_eq : d₂.v false = d₂.u false := by
    have : d₂.r * (d₂.v false - d₂.u false) = 0 := h2_f
    linarith [(mul_eq_zero.mp this).resolve_left hr₂.ne']
  -- 严格正轨
  have h1_df : 0 < d₁.v false - d₁.u false := by
    have : 0 < d₁.r * (d₁.v false - d₁.u false) := h1_f
    nlinarith
  have h2_dt : 0 < d₂.v true - d₂.u true := by
    have : 0 < d₂.r * (d₂.v true - d₂.u true) := h2_t
    nlinarith
  dsimp only
  set φ : ℝ := (d₁.v false - d₁.v true) / 2
  set Mg : ℝ × ℝ := ((g_mid true 0 + g_mid false 0) / 2, (g_mid true 1 + g_mid false 1) / 2)
  set a₁ : ℝ := (π - (d₁.v true + d₁.v false)) / 2
  set m₁ : ℝ := (d₁.v false - d₁.u false) / 2
  set a₂ : ℝ := (π + (d₂.u true + d₂.u false)) / 2
  set m₂ : ℝ := (d₂.v true - d₂.u true) / 2
  have hφ_lo : -(π / 2) < φ := by dsimp only [φ]; linarith
  have hφ_hi : φ < π / 2 := by dsimp only [φ]; linarith
  have ha₁_0 : 0 < a₁ := by dsimp only [a₁]; linarith
  have ha₁_pi : a₁ < π := by dsimp only [a₁]; linarith
  have hm₁_0 : 0 < m₁ := by dsimp only [m₁]; linarith
  have ham₁_pi : a₁ + m₁ < π := by dsimp only [a₁, m₁]; linarith
  have ha₂_0 : 0 < a₂ := by dsimp only [a₂]; linarith
  have ha₂_pi : a₂ < π := by dsimp only [a₂]; linarith
  have hm₂_0 : 0 < m₂ := by dsimp only [m₂]; linarith
  have ham₂_pi : a₂ + m₂ < π := by dsimp only [a₂, m₂]; linarith
  have hP1_pol1 : ofP (g_mid true) =
      (d₁.x + d₁.r * cos (φ + a₁), -d₁.r * cos d₁.a + d₁.r * sin (φ + a₁)) := by
    rw [d₁.stop true, xyArc_true_polar]
    have he : φ + a₁ = π / 2 - d₁.v true := by dsimp only [φ, a₁]; ring
    rw [he]
  have hP2_pol1 : ofP (g_mid false) =
      (d₁.x + d₁.r * cos (φ - a₁), -d₁.r * cos d₁.a + d₁.r * sin (φ - a₁)) := by
    rw [d₁.stop false, xyArc_false_polar]
    have he : φ - a₁ = d₁.v false - π / 2 := by dsimp only [φ, a₁]; ring
    rw [he]
  -- 弦长 `toll g_mid = 2` 给出 `d₁.r * sin a₁ = 1`
  have hsin1_pos : 0 < sin a₁ := sin_pos_of_pos_of_lt_pi ha₁_0 ha₁_pi
  have hr₁_sin : d₁.r * sin a₁ = 1 := by
    have hsq : toll g_mid ^ 2 = (2 * d₁.r * sin a₁) ^ 2 := by
      unfold toll; rw [dist_eq_norm, DT.norm2]
      have hx1 : g_mid true 0 = d₁.x + d₁.r * cos (φ + a₁) := congrArg Prod.fst hP1_pol1
      have hy1 : g_mid true 1 = -d₁.r * cos d₁.a + d₁.r * sin (φ + a₁) := congrArg Prod.snd hP1_pol1
      have hx2 : g_mid false 0 = d₁.x + d₁.r * cos (φ - a₁) := congrArg Prod.fst hP2_pol1
      have hy2 : g_mid false 1 = -d₁.r * cos d₁.a + d₁.r * sin (φ - a₁) := congrArg Prod.snd hP2_pol1
      simp only [PiLp.sub_apply, hx1, hy1, hx2, hy2]
      have hc : cos (φ + a₁) - cos (φ - a₁) = -2 * sin φ * sin a₁ := by
        rw [Real.cos_add, Real.cos_sub]; ring
      have hs : sin (φ + a₁) - sin (φ - a₁) = 2 * cos φ * sin a₁ := by
        rw [Real.sin_add, Real.sin_sub]; ring
      have hdx : d₁.x + d₁.r * cos (φ + a₁) - (d₁.x + d₁.r * cos (φ - a₁)) = -2 * d₁.r * sin a₁ * sin φ := by
        linear_combination d₁.r * hc
      have hdy : -d₁.r * cos d₁.a + d₁.r * sin (φ + a₁) - (-d₁.r * cos d₁.a + d₁.r * sin (φ - a₁)) =
          2 * d₁.r * sin a₁ * cos φ := by
        linear_combination d₁.r * hs
      rw [hdx, hdy]
      linear_combination (2 * d₁.r * sin a₁) ^ 2 * Real.sin_sq_add_cos_sq φ
    rw [hg_mid] at hsq
    nlinarith [mul_pos hr₁ hsin1_pos]
  have hr₁_eq : d₁.r = 1 / sin a₁ := (eq_div_iff hsin1_pos.ne').mpr hr₁_sin
  -- `g_mid` 的端点表达式
  have hP1_Mg : (g_mid true 0, g_mid true 1) = (Mg.1 - sin φ, Mg.2 + cos φ) := by
    have hx1 : g_mid true 0 = d₁.x + d₁.r * cos (φ + a₁) := congrArg Prod.fst hP1_pol1
    have hy1 : g_mid true 1 = -d₁.r * cos d₁.a + d₁.r * sin (φ + a₁) := congrArg Prod.snd hP1_pol1
    have hx2 : g_mid false 0 = d₁.x + d₁.r * cos (φ - a₁) := congrArg Prod.fst hP2_pol1
    have hy2 : g_mid false 1 = -d₁.r * cos d₁.a + d₁.r * sin (φ - a₁) := congrArg Prod.snd hP2_pol1
    have hc : cos (φ + a₁) - cos (φ - a₁) = -2 * sin φ * sin a₁ := by
      rw [Real.cos_add, Real.cos_sub]; ring
    have hs : sin (φ + a₁) - sin (φ - a₁) = 2 * cos φ * sin a₁ := by
      rw [Real.sin_add, Real.sin_sub]; ring
    ext <;> dsimp only [Mg]
    · linear_combination (hx1 - hx2) / 2 + (d₁.r * hc) / 2 - sin φ * hr₁_sin
    · linear_combination (hy1 - hy2) / 2 + (d₁.r * hs) / 2 + cos φ * hr₁_sin
  have hP2_Mg : (g_mid false 0, g_mid false 1) = (Mg.1 + sin φ, Mg.2 - cos φ) := by
    have hx1 := congrArg Prod.fst hP1_Mg
    have hy1 := congrArg Prod.snd hP1_Mg
    ext <;> dsimp only [Mg] at hx1 hy1 ⊢ <;> linarith
  -- 验证 `d₂` 的 `φ₂ = (d₂.u false - d₂.u true) / 2` 与 `φ` 相等
  set φ₂ : ℝ := (d₂.u false - d₂.u true) / 2
  have hφ₂_lo : -(π / 2) < φ₂ := by dsimp only [φ₂]; linarith
  have hφ₂_hi : φ₂ < π / 2 := by dsimp only [φ₂]; linarith
  have hP1_pol2 : ofP (g_mid true) =
      (d₂.x - d₂.r * cos (φ₂ - a₂), -d₂.r * cos d₂.a - d₂.r * sin (φ₂ - a₂)) := by
    rw [d₂.start true, xyArc_true_polar]
    have he : φ₂ - a₂ = (π / 2 - d₂.u true) - π := by dsimp only [φ₂, a₂]; ring
    rw [he, Real.cos_sub_pi, Real.sin_sub_pi]; ext <;> ring
  have hP2_pol2 : ofP (g_mid false) =
      (d₂.x - d₂.r * cos (φ₂ + a₂), -d₂.r * cos d₂.a - d₂.r * sin (φ₂ + a₂)) := by
    rw [d₂.start false, xyArc_false_polar]
    have he : φ₂ + a₂ = (d₂.u false - π / 2) + π := by dsimp only [φ₂, a₂]; ring
    rw [he, Real.cos_add_pi, Real.sin_add_pi]; ext <;> ring
  have hsin2_pos : 0 < sin a₂ := sin_pos_of_pos_of_lt_pi ha₂_0 ha₂_pi
  have hr₂_sin : d₂.r * sin a₂ = 1 := by
    have hsq : toll g_mid ^ 2 = (2 * d₂.r * sin a₂) ^ 2 := by
      unfold toll; rw [dist_eq_norm, DT.norm2]
      have hx1 : g_mid true 0 = d₂.x - d₂.r * cos (φ₂ - a₂) := congrArg Prod.fst hP1_pol2
      have hy1 : g_mid true 1 = -d₂.r * cos d₂.a - d₂.r * sin (φ₂ - a₂) := congrArg Prod.snd hP1_pol2
      have hx2 : g_mid false 0 = d₂.x - d₂.r * cos (φ₂ + a₂) := congrArg Prod.fst hP2_pol2
      have hy2 : g_mid false 1 = -d₂.r * cos d₂.a - d₂.r * sin (φ₂ + a₂) := congrArg Prod.snd hP2_pol2
      simp only [PiLp.sub_apply, hx1, hy1, hx2, hy2]
      have hc : cos (φ₂ + a₂) - cos (φ₂ - a₂) = -2 * sin φ₂ * sin a₂ := by
        rw [Real.cos_add, Real.cos_sub]; ring
      have hs : sin (φ₂ + a₂) - sin (φ₂ - a₂) = 2 * cos φ₂ * sin a₂ := by
        rw [Real.sin_add, Real.sin_sub]; ring
      have hdx : d₂.x - d₂.r * cos (φ₂ - a₂) - (d₂.x - d₂.r * cos (φ₂ + a₂)) = -2 * d₂.r * sin a₂ * sin φ₂ := by
        linear_combination d₂.r * hc
      have hdy : -d₂.r * cos d₂.a - d₂.r * sin (φ₂ - a₂) - (-d₂.r * cos d₂.a - d₂.r * sin (φ₂ + a₂)) =
          2 * d₂.r * sin a₂ * cos φ₂ := by
        linear_combination d₂.r * hs
      rw [hdx, hdy]
      linear_combination (2 * d₂.r * sin a₂) ^ 2 * Real.sin_sq_add_cos_sq φ₂
    rw [hg_mid] at hsq
    nlinarith [mul_pos hr₂ hsin2_pos]
  have hr₂_eq : d₂.r = 1 / sin a₂ := (eq_div_iff hsin2_pos.ne').mpr hr₂_sin
  have hφ_eq : φ₂ = φ := by
    have hs1 : -2 * sin φ = g_mid true 0 - g_mid false 0 := by
      have hx1 := congrArg Prod.fst hP1_Mg
      have hx2 := congrArg Prod.fst hP2_Mg
      linarith
    have hs2 : -2 * sin φ₂ = g_mid true 0 - g_mid false 0 := by
      have hx1 : g_mid true 0 = d₂.x - d₂.r * cos (φ₂ - a₂) := congrArg Prod.fst hP1_pol2
      have hx2 : g_mid false 0 = d₂.x - d₂.r * cos (φ₂ + a₂) := congrArg Prod.fst hP2_pol2
      have hc : cos (φ₂ + a₂) - cos (φ₂ - a₂) = -2 * sin φ₂ * sin a₂ := by
        rw [Real.cos_add, Real.cos_sub]; ring
      linear_combination -hx1 + hx2 - d₂.r * hc + 2 * sin φ₂ * hr₂_sin
    have hsin_eq : sin φ₂ = sin φ := by linarith
    exact Real.strictMonoOn_sin.injOn
      ⟨hφ₂_lo.le, hφ₂_hi.le⟩ ⟨hφ_lo.le, hφ_hi.le⟩ hsin_eq
  rw [hφ_eq] at hP1_pol2 hP2_pol2
  -- 严格跨轴
  have hcross1 : |-d₁.r * cos d₁.a| < 1 / sin a₁ := by
    rw [← hr₁_eq, abs_mul, abs_neg, abs_of_pos hr₁]
    have hca : |cos d₁.a| < 1 := abs_lt.mpr
      ⟨by have := strictAntiOn_cos ⟨ha0₁.le, ha1₁.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ ha1₁; simpa using this,
       by have := strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ha0₁.le, ha1₁.le⟩ ha0₁; simpa using this⟩
    simpa using mul_lt_mul_of_pos_left hca hr₁
  have hcross2 : |-d₂.r * cos d₂.a| < 1 / sin a₂ := by
    rw [← hr₂_eq, abs_mul, abs_neg, abs_of_pos hr₂]
    have hca : |cos d₂.a| < 1 := abs_lt.mpr
      ⟨by have := strictAntiOn_cos ⟨ha0₂.le, ha1₂.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ ha1₂; simpa using this,
       by have := strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ha0₂.le, ha1₂.le⟩ ha0₂; simpa using this⟩
    simpa using mul_lt_mul_of_pos_left hca hr₂
  -- `p_in`、`p_out` 精确极坐标与弦长 `toll`
  have hpin_t : p_in true = toP (Mg.1 - sin φ, Mg.2 + cos φ) := by
    have heq : p_in true = g_mid true := by rw [d₁.start true, hu1_eq, ← d₁.stop true]
    rw [heq, ← hP1_Mg]; exact (toP_ofP _).symm
  have hpin_f : p_in false = toP (d₁.x + (1 / sin a₁) * cos (φ - a₁ - 2 * m₁),
      -d₁.r * cos d₁.a + (1 / sin a₁) * sin (φ - a₁ - 2 * m₁)) := by
    rw [← hr₁_eq, ← toP_ofP (p_in false), d₁.start false, xyArc_false_polar]
    have he : φ - a₁ - 2 * m₁ = d₁.u false - π / 2 := by dsimp only [φ, a₁, m₁]; ring
    rw [he]
  have hpout_t : p_out true = toP (d₂.x - (1 / sin a₂) * cos (φ - a₂ - 2 * m₂),
      -d₂.r * cos d₂.a - (1 / sin a₂) * sin (φ - a₂ - 2 * m₂)) := by
    rw [← hr₂_eq, ← toP_ofP (p_out true), d₂.stop true, xyArc_true_polar]
    have he : φ - a₂ - 2 * m₂ = (π / 2 - d₂.v true) - π := by dsimp only [φ, φ₂, a₂, m₂] at hφ_eq ⊢; linarith
    rw [he, Real.cos_sub_pi, Real.sin_sub_pi]; congr 1; ext <;> ring
  have hpout_f : p_out false = toP (Mg.1 + sin φ, Mg.2 - cos φ) := by
    have heq : p_out false = g_mid false := by rw [d₂.stop false, hv2_eq, ← d₂.start false]
    rw [heq, ← hP2_Mg]; exact (toP_ofP _).symm
  have htoll_in : toll p_in = 2 * (sin (a₁ + m₁) / sin a₁) := by
    have hsin_am : 0 < sin (a₁ + m₁) := sin_pos_of_pos_of_lt_pi (by linarith) ham₁_pi
    have hx1 : Mg.1 - sin φ = d₁.x + d₁.r * cos (φ + a₁) :=
      (congrArg Prod.fst hP1_Mg).symm.trans (congrArg Prod.fst hP1_pol1)
    have hy1 : Mg.2 + cos φ = -d₁.r * cos d₁.a + d₁.r * sin (φ + a₁) :=
      (congrArg Prod.snd hP1_Mg).symm.trans (congrArg Prod.snd hP1_pol1)
    have hval : toll p_in = 2 * (d₁.r * sin (a₁ + m₁)) :=
      toll_of_polar_pos
        (by rw [hpin_t, hx1, hy1])
        (by rw [hpin_f, ← hr₁_eq])
        (by ring) hr₁ hsin_am
    rw [hval, hr₁_eq]; ring
  have htoll_out : toll p_out = 2 * (sin (a₂ + m₂) / sin a₂) := by
    have hsin_am : 0 < sin (a₂ + m₂) := sin_pos_of_pos_of_lt_pi (by linarith) ham₂_pi
    have hx2 : Mg.1 + sin φ = d₂.x - d₂.r * cos (φ + a₂) :=
      (congrArg Prod.fst hP2_Mg).symm.trans (congrArg Prod.fst hP2_pol2)
    have hy2 : Mg.2 - cos φ = -d₂.r * cos d₂.a - d₂.r * sin (φ + a₂) :=
      (congrArg Prod.snd hP2_Mg).symm.trans (congrArg Prod.snd hP2_pol2)
    have hval : toll p_out = 2 * (d₂.r * sin (a₂ + m₂)) :=
      toll_of_polar_neg
        (by rw [hpout_t, ← hr₂_eq])
        (by rw [hpout_f, hx2, hy2])
        (by ring) hr₂ hsin_am
    rw [hval, hr₂_eq]; ring
  have hs1 : d₁.cost = ⟨fun i => if i then 0 else 2 * ((1 / sin a₁) * m₁), 2⟩ := by
    cases h : d₁.cost with | mk rail gate =>
    have hgate : gate = 2 := by
      have := congrArg Step.gate h; dsimp only [DiskData.cost] at this; rw [← this, hg_mid]
    have hrail : rail = fun i => if i then 0 else 2 * ((1 / sin a₁) * m₁) := by
      funext i
      have hi := congrFun (congrArg Step.rail h) i
      cases i
      · simp only [Bool.false_eq_true, ite_false]
        dsimp only [DiskData.cost] at hi
        rw [← hi, ← hr₁_eq]; dsimp only [m₁]; ring
      · simp only [ite_true]; exact hi.symm.trans h1_t
    subst hgate; subst hrail; rfl
  have hs2 : d₂.cost = ⟨fun i => if i then 2 * ((1 / sin a₂) * m₂) else 0, 2 * (sin (a₂ + m₂) / sin a₂)⟩ := by
    cases h : d₂.cost with | mk rail gate =>
    have hgate : gate = 2 * (sin (a₂ + m₂) / sin a₂) := by
      have := congrArg Step.gate h; dsimp only [DiskData.cost] at this; rw [← this, htoll_out]
    have hrail : rail = fun i => if i then 2 * ((1 / sin a₂) * m₂) else 0 := by
      funext i
      have hi := congrFun (congrArg Step.rail h) i
      cases i
      · simp only [Bool.false_eq_true, ite_false]; exact hi.symm.trans h2_f
      · simp only [ite_true]
        dsimp only [DiskData.cost] at hi
        rw [← hi, ← hr₂_eq]; dsimp only [m₂]; ring
    subst hgate; subst hrail; rfl
  refine ⟨⟨hφ_lo, hφ_hi⟩, ⟨ha₁_0, hm₁_0, ham₁_pi⟩, ⟨ha₂_0, hm₂_0, ham₂_pi⟩,
    hr₁_eq, hr₂_eq, hcross1, hcross2, ?_, ?_, ?_, ?_,
    hpin_t, hpin_f, hpout_t, hpout_f, hs1, hs2, htoll_in, htoll_out⟩
  · rw [← hP1_Mg, ← hr₁_eq]; exact hP1_pol1
  · rw [← hP2_Mg, ← hr₂_eq]; exact hP2_pol2
  · have hy1 : g_mid true 1 = Mg.2 + cos φ := congrArg Prod.snd hP1_Mg
    exact lt_of_lt_of_eq hsp_mid.1 hy1
  · have hy2 : g_mid false 1 = Mg.2 - cos φ := congrArg Prod.snd hP2_Mg
    exact lt_of_eq_of_lt hy2.symm hsp_mid.2

/-! ## 第五部分：从真实 `StrictRun 0 xs D` 构造 `OppositeContactChain ρ` -/

/-- 将任意 `StrictTail x₀ p ss D`（且 `SplitGate p`）转化为 `OpenChain p ss (pole D)`，
    仅将末盘替换为 `d.resetRight`（`ss` 逐项不变），同时返回严格开条件。 -/
theorem strictTail_to_openChain {x₀ D : ℝ} {p : Sites} {ss : List Step}
    (ht : StrictTail x₀ p ss D) (hsp : SplitGate p) :
    ∃ c : OpenChain p ss (pole D),
      c.CentersStrictAsc x₀ ∧ c.TailCrossStrictAsc ∧ c.lastX < D := by
  induction ht with
  | last d hx hrx =>
    obtain ⟨hr, ha0, ha1⟩ := strict_disk_nondeg_of_start d hsp
    have hcost : d.resetRight.cost = d.resetRight.cost := rfl
    have hx_lt : d.x < d.rightX := by
      unfold DiskData.rightX; linarith [mul_pos hr (sin_pos_of_pos_of_lt_pi ha0 ha1)]
    exact ⟨OpenChain.single d.resetRight hr ha0 ha1, hx, hrx, hx_lt⟩
  | next d hx hspq hax rest ih =>
    obtain ⟨hr, ha0, ha1⟩ := strict_disk_nondeg_of_start d hsp
    obtain ⟨c, hcx, hcr, hlast⟩ := ih hspq
    exact ⟨OpenChain.cons d hr ha0 ha1 hspq c, ⟨hx, hcx⟩, ⟨hax, hcr⟩, hlast⟩

/-- 记录真实 `StrictRun 0 xs D` 的前缀 `midPre`、`d₁, d₂`、后缀 `post` 切分。
    `midPre = []` 对应四盘边界（`midPreChain = none`），`midPre ≠ []` 对应一般情形。 -/
inductive MidPreSplit : ℝ → Sites → List Step → Sites → Prop
| nil {x₀ : ℝ} {p : Sites} : MidPreSplit x₀ p [] p
| cons {x₀ : ℝ} {p q r : Sites} {ss : List Step} (d : DiskData p q) :
    x₀ < d.x → SplitGate q → atX p < atX q →
    MidPreSplit d.x q ss r → MidPreSplit x₀ p (d.cost :: ss) r

/-- 辅助：非空 `MidPreSplit` 转化为 `OpenChain q₀ midPre p_in`。 -/
theorem midPreSplit_to_openChain {x₀ : ℝ} {q₀ p_in : Sites} {midPre : List Step}
    (hs : MidPreSplit x₀ q₀ midPre p_in) (hsp₀ : SplitGate q₀) (hne : midPre ≠ []) :
    ∃ (c : OpenChain q₀ midPre p_in),
      c.CentersStrictAsc x₀ ∧ c.GateCrossStrictAsc := by
  induction hs with
  | nil => exact (hne rfl).elim
  | @cons x₀ p q r ss d hx hspq hax rest ih =>
    obtain ⟨hr, ha0, ha1⟩ := strict_disk_nondeg_of_start d hsp₀
    cases rest with
    | nil =>
      exact ⟨OpenChain.single d hr ha0 ha1, hx, hax⟩
    | cons d' hx' hspq' hax' rest' =>
      obtain ⟨c, hcx, hcr⟩ := ih hspq (by simp)
      exact ⟨OpenChain.cons d hr ha0 ha1 hspq c, ⟨hx, hcx⟩, ⟨hax, hcr⟩⟩

/-- 沿 `MidPreSplit` 传导 `leftX` 严格递增与 `lastX < x₁`（给 `lastX` 提供上界）。 -/
theorem midPreSplit_leftX_le {x₀ : ℝ} {q₀ p_in : Sites} {midPre : List Step}
    (hs : MidPreSplit x₀ q₀ midPre p_in) (hsp₀ : SplitGate q₀) :
    ∀ {prev : Sites} (d₀ : DiskData prev q₀), d₀.x = x₀ →
      (midPre = [] ∧ q₀ = p_in) ∨
      ∃ c : OpenChain q₀ midPre p_in,
        c.CentersStrictAsc d₀.x ∧ c.GateCrossStrictAsc := by
  intro prev d₀ hdx
  cases hs with
  | nil => exact Or.inl ⟨rfl, rfl⟩
  | @cons _ _ q _ ss d hx hspq hax rest =>
    right
    have hs' : MidPreSplit x₀ q₀ (d.cost :: ss) p_in :=
      MidPreSplit.cons d hx hspq hax rest
    obtain ⟨c, hcx, hcr⟩ := midPreSplit_to_openChain hs' hsp₀ (by simp)
    rw [← hdx] at hcx
    exact ⟨c, hcx, hcr⟩

/-- **真实 `StrictRun 0 xs D` 在一对相邻异号接触盘处的完整切分见证**。
    所有字段均来自原链自身（无额外 `OppositeContactChain` 冗余字段）：
    - `d₀ : DiskData (pole 0) q₀` 且 `d₀.leftX = 0`（对应 `StrictRun.first` 的首盘）；
    - `midPre` 为可选中间前缀（`[]` 即 `midPreChain = none` 四盘情形）；
    - `d₁, d₂` 为相邻异号接触盘（上/下轨分别归零，中门归一化 `toll g_mid = 2`）；
    - `post` 为非空后缀 `StrictTail d₂.x p_out post D`。 -/
structure StrictRunOppSplit (D : ℝ) (xs : List Step) where
  q₀ : Sites
  d₀ : DiskData (pole 0) q₀
  hsp₀ : SplitGate q₀
  hL₀ : d₀.leftX = 0
  midPre : List Step
  p_in : Sites
  g_mid : Sites
  p_out : Sites
  post : List Step
  hsplit_mid : MidPreSplit d₀.x q₀ midPre p_in
  hpin_split : SplitGate p_in
  hmid_split : SplitGate g_mid
  hpout_split : SplitGate p_out
  d₁ : DiskData p_in g_mid
  d₂ : DiskData g_mid p_out
  hmid_x_lt : ∀ {c : OpenChain q₀ midPre p_in}, c.lastX < d₁.x
  hd₀_lt_d₁ : midPre = [] → d₀.x < d₁.x
  hd₁_lt_d₂ : d₁.x < d₂.x
  hpin_lt_mid : atX p_in < atX g_mid
  hmid_lt_pout : atX g_mid < atX p_out
  htail_post : StrictTail d₂.x p_out post D
  h1_t : d₁.cost.rail true = 0
  h1_f : 0 < d₁.cost.rail false
  h2_t : 0 < d₂.cost.rail true
  h2_f : d₂.cost.rail false = 0
  hg_mid : toll g_mid = 2
  hxs_eq : xs = d₀.cost :: (midPre ++ [d₁.cost, d₂.cost] ++ post)

/-- 若 `StrictRunOppSplit D xs` 成立，则 `xs` 确实满足真实 `DT.Ladder.StrictRun 0 xs D`。 -/
theorem StrictRunOppSplit.toStrictRun {D : ℝ} {xs : List Step} (S : StrictRunOppSplit D xs) :
    StrictRun 0 xs D := by
  have htail_d2 : StrictTail S.d₁.x S.g_mid (S.d₂.cost :: S.post) D :=
    StrictTail.next S.d₂ S.hd₁_lt_d₂ S.hpout_split S.hmid_lt_pout S.htail_post
  have build_pre : ∀ {x₀ : ℝ} {q p : Sites} {mp : List Step},
      MidPreSplit x₀ q mp p → p = S.p_in → SplitGate q →
      (∀ {c : OpenChain q mp p}, c.lastX < S.d₁.x) →
      (mp = [] → x₀ < S.d₁.x) →
      StrictTail x₀ q (mp ++ [S.d₁.cost, S.d₂.cost] ++ S.post) D := by
    intro x₀ q p mp hms hp hspq hcl hnil
    induction hms with
    | nil =>
      subst hp
      simpa only [List.nil_append, List.cons_append] using
        StrictTail.next S.d₁ (hnil rfl) S.hmid_split S.hpin_lt_mid htail_d2
    | @cons x₀' q' r' t' ss' d hx hspr hax rest ih =>
      have hrest : StrictTail d.x r' (ss' ++ [S.d₁.cost, S.d₂.cost] ++ S.post) D := by
        apply ih hp hspr
        · intro c
          obtain ⟨hr, ha0, ha1⟩ := strict_disk_nondeg_of_start d hspq
          exact hcl (c := OpenChain.cons d hr ha0 ha1 hspr c)
        · intro hss
          cases rest with
          | nil =>
            obtain ⟨hr, ha0, ha1⟩ := strict_disk_nondeg_of_start d hspq
            exact hcl (c := OpenChain.single d hr ha0 ha1)
          | cons _ _ _ _ _ => simp at hss
      simpa only [List.cons_append] using StrictTail.next d hx hspr hax hrest
  obtain ⟨hr₀, ha0₀, ha1₀, _, hx₀⟩ := first_disk_x_gt_and_leftX_eq S.d₀ S.hsp₀
  have htail := build_pre S.hsplit_mid rfl S.hsp₀ S.hmid_x_lt S.hd₀_lt_d₁
  rw [S.hxs_eq]
  exact assemble_strictRun_full S.d₀ hr₀ ha0₀ ha1₀ hx₀ S.hsp₀ S.d₁ S.d₂ htail

/-- 辅助：沿 `MidPreSplit` 传导 `d₀.leftX < d₁.leftX`。 -/
theorem midPreSplit_leftX_lt_d₁ {prev q₀ p_in g_mid : Sites} {midPre : List Step}
    (d₀ : DiskData prev q₀) (d₁ : DiskData p_in g_mid)
    (hs : MidPreSplit d₀.x q₀ midPre p_in) (hsp₀ : SplitGate q₀)
    (hcl : ∀ {c : OpenChain q₀ midPre p_in}, c.lastX < d₁.x)
    (hnil : midPre = [] → d₀.x < d₁.x) :
    d₀.leftX < d₁.leftX := by
  have aux : ∀ {x₀ : ℝ} {q p : Sites} {mp : List Step} (hms : MidPreSplit x₀ q mp p),
      p = p_in →
      ∀ {prv : Sites} (dprev : DiskData prv q), dprev.x = x₀ → SplitGate q →
      (∀ {c : OpenChain q mp p}, c.lastX < d₁.x) →
      (mp = [] → x₀ < d₁.x) →
      dprev.leftX < d₁.leftX := by
    intro x₀ q p mp hms
    induction hms with
    | nil =>
      intro hp prv dprev hdx hspq _ hnil'
      subst hp
      exact disk_leftX_lt_of_splitGate dprev d₁ hspq (hdx.symm ▸ hnil' rfl)
    | @cons x₀' q' r' t' ss' d hx hspr hax rest ih =>
      intro hp prv dprev hdx hspq hcl' _
      have h1 := disk_leftX_lt_of_splitGate dprev d hspq (hdx.symm ▸ hx)
      have h2 := ih hp d rfl hspr
        (by intro c
            obtain ⟨hr, ha0, ha1⟩ := strict_disk_nondeg_of_start d hspq
            exact hcl' (c := OpenChain.cons d hr ha0 ha1 hspr c))
        (by intro hss
            cases rest with
            | nil =>
              obtain ⟨hr, ha0, ha1⟩ := strict_disk_nondeg_of_start d hspq
              exact hcl' (c := OpenChain.single d hr ha0 ha1)
            | cons _ _ _ _ _ => simp at hss)
      linarith
  exact aux hs rfl d₀ rfl hsp₀ hcl hnil

/-- **端到端主构造定理**：
    从任意真实 `StrictRunOppSplit D xs`（覆盖 `midPre = []` 四盘边界 `midPreChain = none`
    与 `midPre ≠ []` 一般情形），以及中门未饱和平衡标签条件与 `π/2 < ρ`，
    直接构造真正的 `C : DT.Lean17E.OppositeContactChain ρ`，且满足：
    - `C.xs₀ = xs`（原链精确匹配！）
    - `C.G.D = D`
    - `C.pre = S.d₀.cost :: S.midPre`、`C.post = S.post`
    - `C.midPreChain.isNone ↔ S.midPre = []`！ -/
theorem OppositeContactChain.ofStrictRun {ρ D : ℝ} {xs : List Step}
    (S : StrictRunOppSplit D xs)
    (hρ : π / 2 < ρ)
    (hD : 0 < D)
    -- 平衡标签条件（`advance` 在 `d₁`、`d₂` 未裁剪且中门严格松弛；由 P 组在极值链上供应）
    (hbal_unclip₁ :
      let p := finish (S.d₀.cost :: S.midPre) (flat 0)
      let ℓ_in := (p true - p false) / 2
      let ℓ := ℓ_in - S.d₁.cost.rail false / 2
      |ℓ| < 1)
    (hℓ_in₁_le :
      let p := finish (S.d₀.cost :: S.midPre) (flat 0)
      |(p true - p false) / 2| ≤ toll S.p_in / 2)
    (hℓ_out₂_le :
      let p := finish (S.d₀.cost :: S.midPre) (flat 0)
      let ℓ_in := (p true - p false) / 2
      let ℓ := ℓ_in - S.d₁.cost.rail false / 2
      |ℓ + S.d₂.cost.rail true / 2| ≤ toll S.p_out / 2) :
    ∃ C : OppositeContactChain ρ,
      C.xs₀ = xs ∧ C.G.D = D ∧ C.S₀ = price xs ∧
      C.pre = S.d₀.cost :: S.midPre ∧ C.post = S.post ∧
      (C.midPreChain.isNone ↔ S.midPre = []) := by
  classical
  -- 提取真实几何参数
  have hgeom := opp_contact_geom_from_disks S.d₁ S.d₂ S.hpin_split S.hmid_split S.hpout_split
    S.h1_t S.h1_f S.h2_t S.h2_f S.hg_mid
  dsimp only at hgeom
  obtain ⟨⟨hφ_lo, hφ_hi⟩, ⟨ha₁_0, hm₁_0, ham₁_pi⟩, ⟨ha₂_0, hm₂_0, ham₂_pi⟩,
    hr₁_eq, hr₂_eq, hcross1, hcross2, hP1_on, hP2_on, hP1_above, hP2_below,
    hpin_t, hpin_f, hpout_t, hpout_f, hs1_eq, hs2_eq, htoll_in, htoll_out⟩ := hgeom
  set O₁ : ℝ × ℝ := (S.d₁.x, -S.d₁.r * cos S.d₁.a)
  set O₂ : ℝ × ℝ := (S.d₂.x, -S.d₂.r * cos S.d₂.a)
  set φ : ℝ := (S.d₁.v false - S.d₁.v true) / 2
  set Mg : ℝ × ℝ := ((S.g_mid true 0 + S.g_mid false 0) / 2, (S.g_mid true 1 + S.g_mid false 1) / 2)
  set a₁ : ℝ := (π - (S.d₁.v true + S.d₁.v false)) / 2
  set m₁ : ℝ := (S.d₁.v false - S.d₁.u false) / 2
  set a₂ : ℝ := (π + (S.d₂.u true + S.d₂.u false)) / 2
  set m₂ : ℝ := (S.d₂.v true - S.d₂.u true) / 2
  -- 提取后缀 `OpenChain`
  obtain ⟨postC, hpost_cx, hpost_cr, hpost_last⟩ := strictTail_to_openChain S.htail_post S.hpout_split
  -- 用根轴单调性证明 `0 ≤ L₁` 与 `R₂ ≤ D`
  have hL₁_gt : 0 < S.d₁.leftX := by
    rw [← S.hL₀]
    exact midPreSplit_leftX_lt_d₁ S.d₀ S.d₁ S.hsplit_mid S.hsp₀ S.hmid_x_lt S.hd₀_lt_d₁
  have hL₁_nn : 0 ≤ O₁.1 - Real.sqrt ((1 / sin a₁) ^ 2 - O₁.2 ^ 2) := by
    have hsq : (1 / sin a₁) ^ 2 - O₁.2 ^ 2 = (S.d₁.r * sin S.d₁.a) ^ 2 := by
      rw [← hr₁_eq]; dsimp only [O₁]
      linear_combination -(S.d₁.r ^ 2) * Real.sin_sq_add_cos_sq S.d₁.a
    obtain ⟨hr₁, ha0₁, ha1₁⟩ := strict_disk_nondeg_of_stop S.d₁ S.hmid_split
    rw [hsq, Real.sqrt_sq (mul_nonneg hr₁.le (sin_nonneg_of_nonneg_of_le_pi ha0₁.le ha1₁.le))]
    exact hL₁_gt.le
  have hR₂_lt : S.d₂.rightX < D :=
    rightX_lt_of_openChain S.d₂ postC rfl S.hpout_split hpost_cx
  have hR₂_le : O₂.1 + Real.sqrt ((1 / sin a₂) ^ 2 - O₂.2 ^ 2) ≤ D := by
    have hsq : (1 / sin a₂) ^ 2 - O₂.2 ^ 2 = (S.d₂.r * sin S.d₂.a) ^ 2 := by
      rw [← hr₂_eq]; dsimp only [O₂]
      linear_combination -(S.d₂.r ^ 2) * Real.sin_sq_add_cos_sq S.d₂.a
    obtain ⟨hr₂, ha0₂, ha1₂⟩ := strict_disk_nondeg_of_start S.d₂ S.hmid_split
    rw [hsq, Real.sqrt_sq (mul_nonneg hr₂.le (sin_nonneg_of_nonneg_of_le_pi ha0₂.le ha1₂.le))]
    exact hR₂_lt.le
  -- 标签定义与平衡方程
  set p := finish (S.d₀.cost :: S.midPre) (flat 0)
  set S_pre : ℝ := (p true + p false) / 2
  set ℓ_in₁ : ℝ := (p true - p false) / 2
  set ℓ : ℝ := ℓ_in₁ - (1 / sin a₁) * m₁
  set ℓ_out₂ : ℝ := ℓ + (1 / sin a₂) * m₂
  have hM1 : (1 / sin a₁) * m₁ = S.d₁.cost.rail false / 2 := by
    rw [hs1_eq]; simp only [Bool.false_eq_true, ite_false]; ring
  have hM2 : (1 / sin a₂) * m₂ = S.d₂.cost.rail true / 2 := by
    rw [hs2_eq]; simp only [ite_true]; ring
  let G : GeomOppositeContacts ρ :=
    { D := D, φ := φ, Mg := Mg
      a₁ := a₁, m₁ := m₁, O₁ := O₁, ℓ := ℓ, ℓ_in₁ := ℓ_in₁
      a₂ := a₂, m₂ := m₂, O₂ := O₂, ℓ_out₂ := ℓ_out₂
      hD := hD, hρ := hρ, hφ_lo := hφ_lo, hφ_hi := hφ_hi
      ha₁ := ha₁_0, hm₁ := hm₁_0, ham₁ := ham₁_pi
      ha₂ := ha₂_0, hm₂ := hm₂_0, ham₂ := ham₂_pi
      hP₁_on := hP1_on, hP₂_on := hP2_on
      hO₁_cross := hcross1, hO₂_cross := hcross2
      hP₁_above := hP1_above, hP₂_below := hP2_below
      hL₁_nn := hL₁_nn, hR₂_le := hR₂_le
      hℓ_slack := by dsimp only [ℓ]; rw [hM1]; exact hbal_unclip₁
      hℓ_in₁ := by have := hℓ_in₁_le; rw [htoll_in] at this; linarith
      hℓ_out₂ := by
        have := hℓ_out₂_le; rw [htoll_out] at this
        dsimp only [ℓ_out₂, ℓ]; rw [hM1, hM2]; linarith
      hbal₁_eq := by dsimp only [ℓ]; ring
      hbal₂_eq := by dsimp only [ℓ_out₂]; ring }
  -- 构造 `midPreChain : Option (OpenChain S.q₀ S.midPre S.p_in)`
  have hmid_build : ∀ {x₀ : ℝ} {q p : Sites} {mp : List Step},
      MidPreSplit x₀ q mp p → SplitGate q →
      (∀ {c : OpenChain q mp p}, c.lastX < O₁.1) →
      ∃ mc : Option (OpenChain q mp p),
        (∀ c, mc = some c → c.CentersStrictAsc x₀ ∧ c.GateCrossStrictAsc ∧ c.lastX < O₁.1) ∧
        (mc = none → mp = [] ∧ q = p) ∧
        (mc.isNone ↔ mp = []) := by
    intro x₀ q p mp hms hspq hcl
    cases hms with
    | nil =>
      refine ⟨none, ?_, ?_, ?_⟩
      · intro _ h; cases h
      · intro _; exact ⟨rfl, rfl⟩
      · simp
    | @cons _ _ q' _ ss d hx hspr hax rest =>
      have hne : d.cost :: ss ≠ [] := by simp
      obtain ⟨c, hcx, hcr⟩ := midPreSplit_to_openChain (MidPreSplit.cons d hx hspr hax rest) hspq hne
      refine ⟨some c, ?_, ?_, ?_⟩
      · intro c' hc'; injection hc' with heq; subst heq; exact ⟨hcx, hcr, hcl (c := c)⟩
      · intro h; cases h
      · simp
  obtain ⟨mc, hmc_some, hmc_none, hmc_iff⟩ := hmid_build S.hsplit_mid S.hsp₀ S.hmid_x_lt
  have hg_mid_eq : (fun i : Bool => if i then toP G.P₁ else toP G.P₂) = S.g_mid := by
    funext i; cases i
    · change toP (Mg.1 + sin φ, Mg.2 - cos φ) = S.g_mid false
      have hr₂ := (strict_disk_nondeg_of_start S.d₂ S.hmid_split).1
      have heq : S.d₂.v false = S.d₂.u false := by
        have : S.d₂.r * (S.d₂.v false - S.d₂.u false) = 0 := S.h2_f
        linarith [(mul_eq_zero.mp this).resolve_left hr₂.ne']
      rw [← hpout_f, S.d₂.stop false, heq, ← S.d₂.start false]
    · change toP (Mg.1 - sin φ, Mg.2 + cos φ) = S.g_mid true
      have hr₁ := (strict_disk_nondeg_of_stop S.d₁ S.hmid_split).1
      have heq : S.d₁.v true = S.d₁.u true := by
        have : S.d₁.r * (S.d₁.v true - S.d₁.u true) = 0 := S.h1_t
        linarith [(mul_eq_zero.mp this).resolve_left hr₁.ne']
      rw [← hpin_t, S.d₁.start true, ← heq, ← S.d₁.stop true]
  let Cmin : OppositeContactChainMin ρ :=
    { G := G
      q₀ := S.q₀
      d₀ := S.d₀
      hsp₀ := S.hsp₀
      midPre := S.midPre
      p_in := S.p_in
      midPreChain := mc
      post := S.post
      p_out := S.p_out
      postChain := postC
      hpin_true := hpin_t
      hpin_false := hpin_f
      hpout_true := hpout_t
      hpout_false := hpout_f
      hpin_split := S.hpin_split
      hpout_split := S.hpout_split
      hO₁_lt_O₂ := S.hd₁_lt_d₂
      hpost_centers := hpost_cx
      hpost_cross := hpost_cr
      hpin_lt_mid := by rw [hg_mid_eq]; exact S.hpin_lt_mid
      hmid_lt_pout := by rw [hg_mid_eq]; exact S.hmid_lt_pout
      hmid_centers := hmc_some
      hd₀_lt_O₁ := fun h => S.hd₀_lt_d₁ (hmc_none h).1
      hmid_nil := hmc_none
      S_pre := S_pre
      S₀ := price xs
      hpre_lab_t := by dsimp only [S_pre, ℓ_in₁]; ring
      hpre_lab_f := by dsimp only [S_pre, ℓ_in₁]; ring
      hprice₀ := by
        have hxs_r : (S.d₀.cost :: S.midPre) ++
            [⟨fun i => if i then 0 else 2 * (G.r₁ * G.m₁), 2⟩,
             ⟨fun i => if i then 2 * (G.r₂ * G.m₂) else 0, 2 * G.h₂⟩] ++ S.post = xs := by
          have hs1' : (⟨fun i => if i then 0 else 2 * (G.r₁ * G.m₁), 2⟩ : Step) = S.d₁.cost := hs1_eq.symm
          have hs2' : (⟨fun i => if i then 2 * (G.r₂ * G.m₂) else 0, 2 * G.h₂⟩ : Step) = S.d₂.cost := hs2_eq.symm
          rw [hs1', hs2']
          exact S.hxs_eq.symm
        exact congrArg price hxs_r }
  let C := Cmin.toOppositeContactChain
  refine ⟨C, ?_, rfl, rfl, rfl, rfl, hmc_iff⟩
  change (S.d₀.cost :: S.midPre) ++ [⟨fun i => if i then 0 else 2 * ((1 / sin a₁) * m₁), 2⟩,
    ⟨fun i => if i then 2 * ((1 / sin a₂) * m₂) else 0, 2 * (sin (a₂ + m₂) / sin a₂)⟩] ++ S.post = xs
  have hs1' : (⟨fun i => if i then 0 else 2 * ((1 / sin a₁) * m₁), 2⟩ : Step) = S.d₁.cost := hs1_eq.symm
  have hs2' : (⟨fun i => if i then 2 * ((1 / sin a₂) * m₂) else 0, 2 * (sin (a₂ + m₂) / sin a₂)⟩ : Step) = S.d₂.cost := hs2_eq.symm
  rw [hs1', hs2']
  exact S.hxs_eq.symm

/-- 直接接入 `DT.Lean17E.OppositeContactChain.opposite_contacts_chain_max_impossible`：
    任何满足 `StrictRunOppSplit`、中门未饱和平衡条件且在同长度 `StrictRun` 族内达到
    尺度不变极大 `price ys ≤ ρ * D`（`price xs = ρ * D`、`π/2 < ρ`）的链均导矛盾。 -/
theorem ofStrictRun_max_impossible {ρ D : ℝ} {xs : List Step}
    (S : StrictRunOppSplit D xs)
    (hρ : π / 2 < ρ) (hD : 0 < D)
    (hbal_unclip₁ :
      let p := finish (S.d₀.cost :: S.midPre) (flat 0)
      |((p true - p false) / 2) - S.d₁.cost.rail false / 2| < 1)
    (hℓ_in₁_le :
      let p := finish (S.d₀.cost :: S.midPre) (flat 0)
      |(p true - p false) / 2| ≤ toll S.p_in / 2)
    (hℓ_out₂_le :
      let p := finish (S.d₀.cost :: S.midPre) (flat 0)
      |((p true - p false) / 2) - S.d₁.cost.rail false / 2 + S.d₂.cost.rail true / 2| ≤ toll S.p_out / 2)
    (hS₀ : price xs = ρ * D)
    (hmax : ∀ {D' : ℝ} {ys : List Step},
      0 < D' → StrictRun 0 ys D' → ys.length = xs.length → price ys ≤ ρ * D') :
    False := by
  obtain ⟨C, hxs, hD_eq, hC_S0, _, _, _⟩ :=
    OppositeContactChain.ofStrictRun S hρ hD hbal_unclip₁ hℓ_in₁_le hℓ_out₂_le
  have hS₀' : C.S₀ = ρ * C.G.D := by rw [hC_S0, hD_eq]; exact hS₀
  exact C.opposite_contacts_chain_max_impossible hS₀' fun hD' hrun hlen =>
    hmax hD' hrun (hlen.trans (congrArg List.length hxs))

/-! ## 第六部分：`#print axioms` 审计 -/

#print axioms strict_disk_nondeg_of_stop
#print axioms strict_disk_nondeg_of_start
#print axioms first_disk_x_gt_and_leftX_eq
#print axioms last_disk_x_lt_and_rightX_eq
#print axioms openChain_lastX_lt_of_splitGate
#print axioms first_disk_cannot_upper_contact
#print axioms last_disk_cannot_lower_contact
#print axioms hpre_eq_redundant
#print axioms hO₂_lt_post_redundant
#print axioms first_fields_redundant
#print axioms hpost_lastX_lt_redundant
#print axioms OppositeContactChainMin.toOppositeContactChain
#print axioms disk_leftX_lt_of_splitGate
#print axioms disk_rightX_lt_of_splitGate
#print axioms rightX_lt_of_openChain
#print axioms opp_contact_geom_from_disks
#print axioms strictTail_to_openChain
#print axioms StrictRunOppSplit.toStrictRun
#print axioms OppositeContactChain.ofStrictRun
#print axioms ofStrictRun_max_impossible

end DT.Lean18Q
