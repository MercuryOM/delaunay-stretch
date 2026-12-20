import Mixed22

/-!
# Lean23L：复制层内部端点连接、换盘端点标签一致性与真实隶属关系

本模块置于 `namespace DT.Lean23L`，独立验证 `Round23.md` 的 L 组任务：
1. 核实并证明 `Site` 等式（几何方向与任务陈述一致）：
   - `p.rep 1 (p.s.rail 1 p.H, p.u p.H) = p.exitSite`
   - `p.rep 1 (p.s.rail (-1) p.H, p.v p.H) = p.topSite`
   并桥接至 `Lean20M` 的 `glueSimilar` / `glueLabel` 工具与 `liftCopy p.built p.L`。
2. 证明 `p.turn` 的两个端点 `p.low`、`p.high` 的完整 `Site`（含标签）分别等于
   `p.botSite` 和 `p.exitSite`，并在所有复制层 `j : ℕ` 下与 `p.rep j`、`glueSimilar`/`glueLabel`
   迭代、`p.second`（及 `hCoreCurve`/`hTplCurve`）完全一致。
3. 给出全部关键端点在 `p.turn`、`p.second`、`p.rw0`、`p.rp0`、`p.rr0`、`p.rb`、`p.rt`、`p.ru`、
   `p.upper`、`p.lower`、`p.primary`、`p.outer`、`p.inner`、`p.head`、`p.unit` 及其各复制层中的
   真实隶属关系与位置重合推出完整 `Site`（标签）唯一的结论。
-/

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open scoped RealInnerProductSpace Classical

namespace DT.Lean23L
noncomputable section

variable (p : Plan)

/-! ## 1. `p.rep` 的代数性质与 `glueSimilar` / `glueLabel` / `liftCopy` 桥接 -/

/-- `p.rep 0` 为恒等映射。 -/
@[simp] theorem rep_zero (a : Site) : p.rep 0 a = a := by
  simp [Plan.rep, simIter_zero, labelIter_zero]

/-- `p.rep 1` 展开为 `(simStep p.E p.k, labelStep p.L p.k)`。 -/
@[simp] theorem rep_one (a : Site) :
    p.rep 1 a = (simStep p.E p.k a.1, labelStep p.L p.k a.2) := by
  simp [Plan.rep, simIter_succ, simIter_zero, labelIter_one]

/-- `p.rep` 的递推公式：`p.rep (j + 1) a = p.rep 1 (p.rep j a)`。 -/
theorem rep_succ (j : ℕ) (a : Site) : p.rep (j + 1) a = p.rep 1 (p.rep j a) := by
  rw [rep_one]
  simp [Plan.rep, simIter_succ, labelIter_succ]

/-- `p.rep` 的加法复合律：`p.rep (a + b) x = p.rep a (p.rep b x)`。 -/
theorem rep_add (a b : ℕ) (x : Site) : p.rep (a + b) x = p.rep a (p.rep b x) := by
  simp [Plan.rep, simIter_add, labelIter_add]

/-- `p.rep j` 的集合像复合律。 -/
theorem rep_image_add (a b : ℕ) (A : Part) :
    p.rep (a + b) '' A = p.rep a '' (p.rep b '' A) := by
  rw [image_image]
  congr 1
  funext x
  exact rep_add p a b x

/-- `p.rep j` 为单射（因 `0 < p.k`）。 -/
theorem rep_injective (j : ℕ) : Function.Injective (p.rep j) := by
  intro a b h
  have h1 : simIter p.E p.k j a.1 = simIter p.E p.k j b.1 := congrArg Prod.fst h
  have h2 : labelIter p.L p.k j a.2 = labelIter p.L p.k j b.2 := congrArg Prod.snd h
  have hk_pos : 0 < p.k := p.pars.hk_pos
  have ha1 : a.1 = b.1 := by
    have hd : dist (simIter p.E p.k j a.1) (simIter p.E p.k j b.1) = p.k ^ j * dist a.1 b.1 :=
      simIter_dist hk_pos.le j a.1 b.1
    rw [h1, dist_self] at hd
    have hpow : 0 < p.k ^ j := pow_pos hk_pos j
    exact dist_eq_zero.mp (by nlinarith)
  have ha2 : a.2 = b.2 := by
    unfold labelIter at h2
    have hpow : p.k ^ j ≠ 0 := (pow_pos hk_pos j).ne'
    have hsub : p.k ^ j * (a.2 - p.L) = p.k ^ j * (b.2 - p.L) := by linarith
    have : a.2 - p.L = b.2 - p.L := mul_left_cancel₀ hpow hsub
    linarith
  exact Prod.ext ha1 ha2

/-- `p.rep j` 的位置分量 `simIter` 本身单射。 -/
theorem simIter_inj (j : ℕ) : Function.Injective (simIter p.E p.k j) := by
  intro x y h
  have hk_pos : 0 < p.k := p.pars.hk_pos
  have hd : dist (simIter p.E p.k j x) (simIter p.E p.k j y) = p.k ^ j * dist x y :=
    simIter_dist hk_pos.le j x y
  rw [h, dist_self] at hd
  have hpow : 0 < p.k ^ j := pow_pos hk_pos j
  exact dist_eq_zero.mp (by nlinarith)

/-- `p.rep j` 与 `Layer20.liftCopy p.built p.L j` 逐点恒等。 -/
theorem rep_eq_liftCopy (j : ℕ) (a : Site) :
    p.rep j a = liftCopy p.built p.L j a := by
  rfl

/-- 由 `Lean20M` 的 `glueSimilar` 与 `glueLabel` 组成的单步换盘映射与 `p.rep 1` 逐点恒等。 -/
theorem rep_one_eq_glue (a : Site) :
    p.rep 1 a =
      ((glueSimilar p.T (p.s.rail (-1) p.H) p.k p.pars.hk_pos).f a.1,
       glueLabel (p.u p.G) (p.v p.H) p.k a.2) := by
  rw [rep_one]
  exact Prod.ext
    (ideal_glueSimilar_eq_simStep p.ideal a.1).symm
    (ideal_glueLabel_eq_labelStep p.ideal a.2).symm

/-- `j` 次迭代版本的换盘映射与 `p.rep j` 逐点恒等。 -/
theorem rep_eq_glue_iterate (j : ℕ) (a : Site) :
    p.rep j a =
      ((glueSimilar p.T (p.s.rail (-1) p.H) p.k p.pars.hk_pos).f^[j] a.1,
       (glueLabel (p.u p.G) (p.v p.H) p.k)^[j] a.2) := by
  unfold Plan.rep
  refine Prod.ext ?_ ?_
  · exact (glueSimilar_iterate_eq_simIter p.pars.hk_pos p.pars.hk_lt_one j a.1).symm
  · exact labelIter_eq_glueLabel_iterate p.pars.hk_lt_one.ne j a.2

/-! ## 2. 核心 Site 等式：换盘后上下轨 `H` 端点分别对应 `exitSite` 与 `topSite` -/

/-- 核心 `Site` 等式 1（几何方向已核实，与题目陈述一致）：
    上轨 `H` 端点经一次 `p.rep 1` 精确映射到 `p.exitSite = (p.W, p.hw)`。 -/
theorem rep_one_upperH_eq_exitSite :
    p.rep 1 (p.s.rail 1 p.H, p.u p.H) = p.exitSite := by
  have hR := ray_basepoints_agreement_of_ideal p.ideal
  rw [rep_one]
  exact Prod.ext hR.2.2.2.2.2.2.2.1.symm hR.2.2.2.2.2.2.2.2.1.symm

/-- 核心 `Site` 等式 2（几何方向已核实，与题目陈述一致）：
    下轨 `H` 端点经一次 `p.rep 1` 精确映射到 `p.topSite = (p.T, p.u p.G)`。 -/
theorem rep_one_lowerH_eq_topSite :
    p.rep 1 (p.s.rail (-1) p.H, p.v p.H) = p.topSite := by
  have hR := ray_basepoints_agreement_of_ideal p.ideal
  rw [rep_one]
  exact Prod.ext hR.2.2.2.2.1.symm hR.2.2.2.2.2.1.symm

/-- 用 `glueSimilar` / `glueLabel` 工具直接表述的两条核心 `Site` 等式。 -/
theorem glue_upperH_eq_exitSite :
    ((glueSimilar p.T (p.s.rail (-1) p.H) p.k p.pars.hk_pos).f (p.s.rail 1 p.H),
     glueLabel (p.u p.G) (p.v p.H) p.k (p.u p.H)) = p.exitSite :=
  (rep_one_eq_glue p (p.s.rail 1 p.H, p.u p.H)).symm.trans (rep_one_upperH_eq_exitSite p)

theorem glue_lowerH_eq_topSite :
    ((glueSimilar p.T (p.s.rail (-1) p.H) p.k p.pars.hk_pos).f (p.s.rail (-1) p.H),
     glueLabel (p.u p.G) (p.v p.H) p.k (p.v p.H)) = p.topSite :=
  (rep_one_eq_glue p (p.s.rail (-1) p.H, p.v p.H)).symm.trans (rep_one_lowerH_eq_topSite p)

/-- 任意复制层 `j : ℕ` 下，上轨 `H` 端点与 `exitSite` 的连接等式。 -/
theorem rep_succ_upperH_eq_rep_exitSite (j : ℕ) :
    p.rep (j + 1) (p.s.rail 1 p.H, p.u p.H) = p.rep j p.exitSite := by
  rw [rep_add, rep_one_upperH_eq_exitSite]

/-- 任意复制层 `j : ℕ` 下，下轨 `H` 端点与 `topSite` 的连接等式。 -/
theorem rep_succ_lowerH_eq_rep_topSite (j : ℕ) :
    p.rep (j + 1) (p.s.rail (-1) p.H, p.v p.H) = p.rep j p.topSite := by
  rw [rep_add, rep_one_lowerH_eq_topSite]

/-- `p.rep j` 作用于 `p.exitSite` 与 `p.topSite` 也可用 `glueSimilar`/`glueLabel` 的迭代表示。 -/
theorem glue_iter_upperH_eq_rep_exitSite (j : ℕ) :
    ((glueSimilar p.T (p.s.rail (-1) p.H) p.k p.pars.hk_pos).f^[j + 1] (p.s.rail 1 p.H),
     (glueLabel (p.u p.G) (p.v p.H) p.k)^[j + 1] (p.u p.H)) = p.rep j p.exitSite :=
  (rep_eq_glue_iterate p (j + 1) (p.s.rail 1 p.H, p.u p.H)).symm.trans
    (rep_succ_upperH_eq_rep_exitSite p j)

theorem glue_iter_lowerH_eq_rep_topSite (j : ℕ) :
    ((glueSimilar p.T (p.s.rail (-1) p.H) p.k p.pars.hk_pos).f^[j + 1] (p.s.rail (-1) p.H),
     (glueLabel (p.u p.G) (p.v p.H) p.k)^[j + 1] (p.v p.H)) = p.rep j p.topSite :=
  (rep_eq_glue_iterate p (j + 1) (p.s.rail (-1) p.H, p.v p.H)).symm.trans
    (rep_succ_lowerH_eq_rep_topSite p j)

/-! ## 3. `p.turn` 的两个端点完整 `Site` 等式与全复制层一致性 -/

/-- `p.turn` 左端点参数 `p.low` 在区间 `[p.low, p.high]` 内。 -/
theorem low_mem_turn_Icc : p.low ∈ Icc p.low p.high :=
  ⟨le_rfl, p.corners.1.le⟩

/-- `p.turn` 右端点参数 `p.high` 在区间 `[p.low, p.high]` 内。 -/
theorem high_mem_turn_Icc : p.high ∈ Icc p.low p.high :=
  ⟨p.corners.1.le, le_rfl⟩

/-- `p.turn` 参数化函数在 `p.low` 处的完整 `Site` 精确等于 `p.botSite`。 -/
theorem turn_low_eq_botSite :
    (switchArcPt p.O p.R p.low, switchArcLabel (p.v p.G) p.R p.G p.B p.low) = p.botSite := by
  refine Prod.ext p.low_eq ?_
  change p.v p.G + p.R * (p.low - (p.G - p.B)) = p.v p.G
  change p.v p.G + p.R * ((p.G - p.B) - (p.G - p.B)) = p.v p.G
  ring

/-- `p.turn` 参数化函数在 `p.high` 处的完整 `Site` 精确等于 `p.exitSite`。 -/
theorem turn_high_eq_exitSite :
    (switchArcPt p.O p.R p.high, switchArcLabel (p.v p.G) p.R p.G p.B p.high) = p.exitSite := by
  have hlen : p.high - p.low = 2 * (p.B - p.α) :=
    switch_arc_angle_len p.pars.hH_eq
  refine Prod.ext p.high_eq ?_
  change p.v p.G + p.R * (p.high - p.low) = p.v p.G + 2 * p.R * (p.B - p.α)
  rw [hlen]
  ring

/-- `p.face.atAngle` 表述的 `p.turn` 两端点完整 `Site` 等式。 -/
theorem turn_face_low_eq_botSite :
    (p.face.atAngle p.low, switchArcLabel (p.v p.G) p.R p.G p.B p.low) = p.botSite :=
  turn_low_eq_botSite p

theorem turn_face_high_eq_exitSite :
    (p.face.atAngle p.high, switchArcLabel (p.v p.G) p.R p.G p.B p.high) = p.exitSite :=
  turn_high_eq_exitSite p

/-- 任意复制层 `j : ℕ` 下，`p.rep j` 作用于 `p.turn` 左端点精确等于 `p.rep j p.botSite`。 -/
theorem rep_turn_low_eq_rep_botSite (j : ℕ) :
    p.rep j (switchArcPt p.O p.R p.low, switchArcLabel (p.v p.G) p.R p.G p.B p.low) =
      p.rep j p.botSite := by
  rw [turn_low_eq_botSite]

/-- 任意复制层 `j : ℕ` 下，`p.rep j` 作用于 `p.turn` 右端点精确等于 `p.rep j p.exitSite`，
    并同时等于 `p.rep (j + 1) (p.s.rail 1 p.H, p.u p.H)`。 -/
theorem rep_turn_high_eq_rep_exitSite (j : ℕ) :
    p.rep j (switchArcPt p.O p.R p.high, switchArcLabel (p.v p.G) p.R p.G p.B p.high) =
      p.rep j p.exitSite := by
  rw [turn_high_eq_exitSite]

theorem rep_turn_high_eq_rep_succ_upperH (j : ℕ) :
    p.rep j (switchArcPt p.O p.R p.high, switchArcLabel (p.v p.G) p.R p.G p.B p.high) =
      p.rep (j + 1) (p.s.rail 1 p.H, p.u p.H) := by
  rw [rep_turn_high_eq_rep_exitSite, rep_succ_upperH_eq_rep_exitSite]

/-- `p.turn` 上按位置唯一确定完整 `Site`：任意复制层 `j` 中，`p.rep j '' p.turn` 里
    凡与 `p.rep j p.botSite`（或 `p.rep j p.exitSite`）同位置的点，必有相同完整标签。 -/
theorem rep_turn_unique_at_botSite (j : ℕ) {x : Site}
    (hx : x ∈ p.rep j '' p.turn) (hpos : x.1 = (p.rep j p.botSite).1) :
    x = p.rep j p.botSite := by
  rcases hx with ⟨⟨a, l⟩, ha, rfl⟩
  rcases ha with ⟨θ, hθ, hpair⟩
  have hθ_eq : θ = p.low := by
    have hpt0 : simIter p.E p.k j a = simIter p.E p.k j p.bot := hpos
    have hpt1 : a = p.bot := simIter_inj p j hpt0
    have ha_eq : switchArcPt p.O p.R θ = a := congrArg Prod.fst hpair
    have hlow_eq : switchArcPt p.O p.R p.low = p.bot := p.low_eq
    have hinj : InjOn (switchArcPt p.O p.R) (Icc p.low p.high) :=
      switchArcPt_injOn p.rpos (by linarith [p.corners.2.1, p.corners.2.2])
    exact hinj hθ (low_mem_turn_Icc p) (by rw [ha_eq, hpt1, hlow_eq])
  subst hθ_eq
  rw [← hpair]
  exact rep_turn_low_eq_rep_botSite p j

theorem rep_turn_unique_at_exitSite (j : ℕ) {x : Site}
    (hx : x ∈ p.rep j '' p.turn) (hpos : x.1 = (p.rep j p.exitSite).1) :
    x = p.rep j p.exitSite := by
  rcases hx with ⟨⟨a, l⟩, ha, rfl⟩
  rcases ha with ⟨θ, hθ, hpair⟩
  have hθ_eq : θ = p.high := by
    have hpt0 : simIter p.E p.k j a = simIter p.E p.k j p.W := hpos
    have hpt1 : a = p.W := simIter_inj p j hpt0
    have ha_eq : switchArcPt p.O p.R θ = a := congrArg Prod.fst hpair
    have hhigh_eq : switchArcPt p.O p.R p.high = p.W := p.high_eq
    have hinj : InjOn (switchArcPt p.O p.R) (Icc p.low p.high) :=
      switchArcPt_injOn p.rpos (by linarith [p.corners.2.1, p.corners.2.2])
    exact hinj hθ (high_mem_turn_Icc p) (by rw [ha_eq, hpt1, hhigh_eq])
  subst hθ_eq
  rw [← hpair]
  exact rep_turn_high_eq_rep_exitSite p j

/-- `p.second` 上按位置唯一确定 `exitSite` 与 `topSite` 的完整标签（全复制层一致）。
    利用 `rail_top_ne_bot` 与 `strip_rail_injOn` 排除跨轨/同轨不同参数重合，绝不后验假设标签一致。 -/
theorem rep_second_unique_at_exitSite (j : ℕ) {x : Site}
    (hx : x ∈ p.rep j '' p.second) (hpos : x.1 = (p.rep j p.exitSite).1) :
    x = p.rep j p.exitSite := by
  have hsub : Icc p.H p.G ⊆ Icc p.s.lo p.s.hi := fun g hg =>
    ⟨p.pars.hlo.le.trans (p.pars.hXH.trans hg.1), hg.2.trans p.pars.hhi.le⟩
  rcases hx with ⟨y, hy, rfl⟩
  rcases hy with ⟨z, hz, rfl⟩
  rw [← rep_add, show j + 1 = j + 1 from rfl] at hpos ⊢
  rw [← rep_succ_upperH_eq_rep_exitSite p j] at hpos ⊢
  have hpos1 : z.1 = p.s.rail 1 p.H := by
    have : simIter p.E p.k (j + 1) z.1 = simIter p.E p.k (j + 1) (p.s.rail 1 p.H) := hpos
    exact simIter_inj p (j + 1) this
  rcases hz with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
  · have hg_eq : g = p.H :=
      strip_rail_injOn p.s (by norm_num) hsub hg ⟨le_rfl, p.pars.hHG⟩ hpos1
    subst hg_eq
    rfl
  · exact False.elim (rail_top_ne_bot p.s (hsub ⟨le_rfl, p.pars.hHG⟩) (hsub hg) hpos1.symm)

theorem rep_second_unique_at_topSite (j : ℕ) {x : Site}
    (hx : x ∈ p.rep j '' p.second) (hpos : x.1 = (p.rep j p.topSite).1) :
    x = p.rep j p.topSite := by
  have hsub : Icc p.H p.G ⊆ Icc p.s.lo p.s.hi := fun g hg =>
    ⟨p.pars.hlo.le.trans (p.pars.hXH.trans hg.1), hg.2.trans p.pars.hhi.le⟩
  rcases hx with ⟨y, hy, rfl⟩
  rcases hy with ⟨z, hz, rfl⟩
  rw [← rep_add] at hpos ⊢
  rw [← rep_succ_lowerH_eq_rep_topSite p j] at hpos ⊢
  have hpos1 : z.1 = p.s.rail (-1) p.H := by
    have : simIter p.E p.k (j + 1) z.1 = simIter p.E p.k (j + 1) (p.s.rail (-1) p.H) := hpos
    exact simIter_inj p (j + 1) this
  rcases hz with ⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩
  · exact False.elim (rail_top_ne_bot p.s (hsub hg) (hsub ⟨le_rfl, p.pars.hHG⟩) hpos1)
  · have hg_eq : g = p.H :=
      strip_rail_injOn p.s (by norm_num) hsub hg ⟨le_rfl, p.pars.hHG⟩ hpos1
    subst hg_eq
    rfl

/-- 与 `Lean20M` 的 `hCoreCurve` / `hTplCurve` 直接衔接的端点标签等式（零 `NonAccidentalCurveSep` 额外假设）。 -/
theorem turn_endpoints_match_lean20m_labels :
    let hT0 := hTplCurve p.s p.X p.G p.B
    let hC := hCoreCurve p.s p.X p.G p.B
    switchArcLabel (p.v p.G) p.R p.G p.B p.low = p.v p.G ∧
    switchArcLabel (p.v p.G) p.R p.G p.B p.high = labelStep p.L p.k (p.u p.H) ∧
    p.u p.G = labelStep p.L p.k (p.v p.H) ∧
    (∀ hsep : NonAccidentalCurveSep p.s p.X p.G p.B, ∀ hO0 : 0 < swO p.s p.G p.B 0,
      hT0 p.bot = switchArcLabel (p.v p.G) p.R p.G p.B p.low ∧
      hT0 p.W = switchArcLabel (p.v p.G) p.R p.G p.B p.high ∧
      hT0 p.T = labelStep p.L p.k (hT0 (p.s.rail (-1) p.H)) ∧
      hT0 p.W = labelStep p.L p.k (hT0 (p.s.rail 1 p.H)) ∧
      hC (p.s.rail 1 p.H) = p.u p.H ∧
      hC (p.s.rail (-1) p.H) = p.v p.H ∧
      hC (p.s.rail 1 p.H) = hT0 (p.s.rail 1 p.H) ∧
      hC (p.s.rail (-1) p.H) = hT0 (p.s.rail (-1) p.H)) := by
  intro hT0 hC
  have h1 : switchArcLabel (p.v p.G) p.R p.G p.B p.low = p.v p.G :=
    congrArg Prod.snd (turn_low_eq_botSite p)
  have h2 : switchArcLabel (p.v p.G) p.R p.G p.B p.high = labelStep p.L p.k (p.u p.H) := by
    have hsnd : switchArcLabel (p.v p.G) p.R p.G p.B p.high = p.hw :=
      congrArg Prod.snd (turn_high_eq_exitSite p)
    rw [hsnd]
    exact (congrArg Prod.snd (rep_one_upperH_eq_exitSite p)).symm.trans
      (by simp [rep_one])
  have h3 : p.u p.G = labelStep p.L p.k (p.v p.H) :=
    (congrArg Prod.snd (rep_one_lowerH_eq_topSite p)).symm.trans (by simp [rep_one])
  refine ⟨h1, h2, h3, fun hsep hO0 => ?_⟩
  have hCC := coreCurve_props p.ideal hsep
  have hTC := tplCurve_props p.ideal hsep hO0
  have hgl := tplCurve_first_copy_glue_agree p.ideal hsep hO0
  have hR := ray_basepoints_agreement_of_ideal p.ideal
  have hpb : simStep p.E p.k (p.s.rail (-1) p.H) = p.T := hR.2.2.2.2.1.symm
  have hpt : simStep p.E p.k (p.s.rail 1 p.H) = p.W := hR.2.2.2.2.2.2.2.1.symm
  have hbot : hT0 p.bot = p.v p.G := hTC.2.2.2.1 p.G ⟨p.pars.hHG, le_rfl⟩
  have htop : hT0 p.T = p.u p.G := hTC.2.2.1 p.G ⟨p.pars.hHG, le_rfl⟩
  have hH_t : hT0 (p.s.rail 1 p.H) = p.u p.H := hTC.2.2.1 p.H ⟨le_rfl, p.pars.hHG⟩
  have hH_b : hT0 (p.s.rail (-1) p.H) = p.v p.H := hTC.2.2.2.1 p.H ⟨le_rfl, p.pars.hHG⟩
  have hCH_t : hC (p.s.rail 1 p.H) = p.u p.H := hCC.2.2.2.1 p.H ⟨p.pars.hXH, le_rfl⟩
  have hCH_b : hC (p.s.rail (-1) p.H) = p.v p.H := hCC.2.2.2.2.1 p.H ⟨p.pars.hXH, le_rfl⟩
  have hW_eq : hT0 p.W = labelStep p.L p.k (hT0 (p.s.rail 1 p.H)) := by
    have h := hgl.2.2.2.2.2
    change hT0 (simStep p.E p.k (p.s.rail 1 p.H)) = labelStep p.L p.k (hT0 (p.s.rail 1 p.H)) at h
    rw [hpt] at h
    exact h
  have hT_eq : hT0 p.T = labelStep p.L p.k (hT0 (p.s.rail (-1) p.H)) := by
    have h := hgl.2.2.2.2.1
    change hT0 (simStep p.E p.k (p.s.rail (-1) p.H)) = labelStep p.L p.k (hT0 (p.s.rail (-1) p.H)) at h
    rw [hpb] at h
    exact h
  refine ⟨by rw [hbot, h1], by rw [hW_eq, hH_t, h2], hT_eq, hW_eq,
    hCH_t, hCH_b, by rw [hCH_t, hH_t], by rw [hCH_b, hH_b]⟩

/-! ## 4. 全部端点的真实隶属关系（零假设） -/

-- 4.1 基准层 `p.turn`、`p.upper`、`p.lower`、`p.second`、`p.unit`、`p.head`

theorem botSite_mem_turn : p.botSite ∈ p.turn :=
  ⟨p.low, low_mem_turn_Icc p, turn_low_eq_botSite p⟩

theorem exitSite_mem_turn : p.exitSite ∈ p.turn :=
  ⟨p.high, high_mem_turn_Icc p, turn_high_eq_exitSite p⟩

theorem botSite_mem_unit : p.botSite ∈ p.unit :=
  Or.inl (Or.inl (Or.inl (botSite_mem_turn p)))

theorem exitSite_mem_unit : p.exitSite ∈ p.unit :=
  Or.inl (Or.inl (Or.inl (exitSite_mem_turn p)))

theorem topSite_mem_unit : p.topSite ∈ p.unit :=
  Or.inl (Or.inl (Or.inr rfl))

theorem upperH_mem_upper_H : (p.s.rail 1 p.H, p.u p.H) ∈ p.upper p.H :=
  ⟨p.H, ⟨le_rfl, p.pars.hHG⟩, rfl⟩

theorem lowerH_mem_lower_H : (p.s.rail (-1) p.H, p.v p.H) ∈ p.lower p.H :=
  ⟨p.H, ⟨le_rfl, p.pars.hHG⟩, rfl⟩

theorem upperH_mem_upper_negX : (p.s.rail 1 p.H, p.u p.H) ∈ p.upper (-p.X) :=
  ⟨p.H, ⟨p.pars.hXH, p.pars.hHG⟩, rfl⟩

theorem lowerH_mem_lower_negX : (p.s.rail (-1) p.H, p.v p.H) ∈ p.lower (-p.X) :=
  ⟨p.H, ⟨p.pars.hXH, p.pars.hHG⟩, rfl⟩

theorem topSite_mem_upper_negX : p.topSite ∈ p.upper (-p.X) :=
  ⟨p.G, ⟨p.pars.hXG, le_rfl⟩, rfl⟩

theorem botSite_mem_lower_negX : p.botSite ∈ p.lower (-p.X) :=
  ⟨p.G, ⟨p.pars.hXG, le_rfl⟩, rfl⟩

theorem upperH_mem_head : (p.s.rail 1 p.H, p.u p.H) ∈ p.head :=
  Or.inl (Or.inl (Or.inr (upperH_mem_upper_negX p)))

theorem lowerH_mem_head : (p.s.rail (-1) p.H, p.v p.H) ∈ p.head :=
  Or.inl (Or.inr (lowerH_mem_lower_negX p))

theorem topSite_mem_head : p.topSite ∈ p.head :=
  Or.inl (Or.inl (Or.inr (topSite_mem_upper_negX p)))

theorem botSite_mem_head : p.botSite ∈ p.head :=
  Or.inl (Or.inr (botSite_mem_lower_negX p))

theorem exitSite_mem_second : p.exitSite ∈ p.second :=
  ⟨(p.s.rail 1 p.H, p.u p.H), Or.inl (upperH_mem_upper_H p), rep_one_upperH_eq_exitSite p⟩

theorem topSite_mem_second : p.topSite ∈ p.second :=
  ⟨(p.s.rail (-1) p.H, p.v p.H), Or.inr (lowerH_mem_lower_H p), rep_one_lowerH_eq_topSite p⟩

-- 4.2 保护射线基点隶属

theorem botSite_mem_rb : p.botSite ∈ p.rb :=
  Or.inl rfl

theorem topSite_mem_rt : p.topSite ∈ p.rt :=
  Or.inl rfl

theorem rep_one_botSite_mem_ru : p.rep 1 p.botSite ∈ p.ru :=
  Or.inl rfl

theorem rep_one_botSite_mem_head : p.rep 1 p.botSite ∈ p.head :=
  Or.inr (Or.inr (rep_one_botSite_mem_ru p))

theorem exitSite_mem_rw0 : p.exitSite ∈ p.rw0 :=
  Or.inl rfl

theorem rep_one_topSite_mem_rp0 : p.rep 1 p.topSite ∈ p.rp0 :=
  Or.inl rfl

theorem rep_two_botSite_mem_rr0 : p.rep 2 p.botSite ∈ p.rr0 :=
  Or.inl rfl

theorem rep_one_topSite_mem_inner : p.rep 1 p.topSite ∈ p.inner :=
  Or.inl (Or.inl (Or.inr (rep_one_topSite_mem_rp0 p)))

theorem rep_two_botSite_mem_inner : p.rep 2 p.botSite ∈ p.inner :=
  Or.inl (Or.inr (rep_two_botSite_mem_rr0 p))

theorem rep_one_topSite_mem_unit : p.rep 1 p.topSite ∈ p.unit :=
  Or.inr (rep_one_topSite_mem_inner p)

theorem rep_two_botSite_mem_unit : p.rep 2 p.botSite ∈ p.unit :=
  Or.inr (rep_two_botSite_mem_inner p)

-- 4.3 任意复制层 `j : ℕ` 的真实隶属关系

theorem rep_botSite_mem_rep_turn (j : ℕ) : p.rep j p.botSite ∈ p.rep j '' p.turn :=
  ⟨p.botSite, botSite_mem_turn p, rfl⟩

theorem rep_exitSite_mem_rep_turn (j : ℕ) : p.rep j p.exitSite ∈ p.rep j '' p.turn :=
  ⟨p.exitSite, exitSite_mem_turn p, rfl⟩

theorem rep_exitSite_mem_rep_second (j : ℕ) : p.rep j p.exitSite ∈ p.rep j '' p.second :=
  ⟨p.exitSite, exitSite_mem_second p, rfl⟩

theorem rep_exitSite_mem_rep_rw0 (j : ℕ) : p.rep j p.exitSite ∈ p.rep j '' p.rw0 :=
  ⟨p.exitSite, exitSite_mem_rw0 p, rfl⟩

theorem rep_topSite_mem_rep_second (j : ℕ) : p.rep j p.topSite ∈ p.rep j '' p.second :=
  ⟨p.topSite, topSite_mem_second p, rfl⟩

theorem rep_topSite_mem_rep_singleton (j : ℕ) : p.rep j p.topSite ∈ p.rep j '' {p.topSite} :=
  ⟨p.topSite, rfl, rfl⟩

theorem rep_botSite_mem_rep_unit (j : ℕ) : p.rep j p.botSite ∈ p.rep j '' p.unit :=
  ⟨p.botSite, botSite_mem_unit p, rfl⟩

theorem rep_exitSite_mem_rep_unit (j : ℕ) : p.rep j p.exitSite ∈ p.rep j '' p.unit :=
  ⟨p.exitSite, exitSite_mem_unit p, rfl⟩

theorem rep_topSite_mem_rep_unit (j : ℕ) : p.rep j p.topSite ∈ p.rep j '' p.unit :=
  ⟨p.topSite, topSite_mem_unit p, rfl⟩

theorem rep_succ_upperH_mem_rep_turn_and_second (j : ℕ) :
    p.rep (j + 1) (p.s.rail 1 p.H, p.u p.H) ∈
      (p.rep j '' p.turn) ∩ (p.rep j '' p.second) ∩ (p.rep j '' p.rw0) := by
  rw [rep_succ_upperH_eq_rep_exitSite]
  exact ⟨⟨rep_exitSite_mem_rep_turn p j, rep_exitSite_mem_rep_second p j⟩,
    rep_exitSite_mem_rep_rw0 p j⟩

theorem rep_succ_lowerH_mem_rep_singleton_and_second (j : ℕ) :
    p.rep (j + 1) (p.s.rail (-1) p.H, p.v p.H) ∈
      (p.rep j '' {p.topSite}) ∩ (p.rep j '' p.second) := by
  rw [rep_succ_lowerH_eq_rep_topSite]
  exact ⟨rep_topSite_mem_rep_singleton p j, rep_topSite_mem_rep_second p j⟩

theorem rep_succ_topSite_mem_rep_rp0_and_unit (j : ℕ) :
    p.rep (j + 1) p.topSite ∈ (p.rep j '' p.rp0) ∩ (p.rep j '' p.unit) := by
  rw [rep_add]
  exact ⟨⟨p.rep 1 p.topSite, rep_one_topSite_mem_rp0 p, rfl⟩,
    ⟨p.rep 1 p.topSite, rep_one_topSite_mem_unit p, rfl⟩⟩

theorem rep_add_two_botSite_mem_rep_rr0_and_unit (j : ℕ) :
    p.rep (j + 2) p.botSite ∈ (p.rep j '' p.rr0) ∩ (p.rep j '' p.unit) := by
  rw [rep_add]
  exact ⟨⟨p.rep 2 p.botSite, rep_two_botSite_mem_rr0 p, rfl⟩,
    ⟨p.rep 2 p.botSite, rep_two_botSite_mem_unit p, rfl⟩⟩

/-! ## 5. 总装汇总定理：全复制层内部端点连接与隶属 -/

/-- L 组核心汇总定理：对任意 `p : Plan`（无任何额外假设），一次性给出：
    1. 两条核心换盘 `Site` 等式（方向已核实）；
    2. `p.turn` 两个端点的完整 `Site` 等式（含标签）及其与 `p.rep j` 的全复制层一致；
    3. 全部关键端点的真实隶属关系。 -/
theorem endpoint_connections_summary :
    -- 1. 换盘 Site 等式
    p.rep 1 (p.s.rail 1 p.H, p.u p.H) = p.exitSite ∧
    p.rep 1 (p.s.rail (-1) p.H, p.v p.H) = p.topSite ∧
    -- 2. p.turn 两端点完整 Site 等式
    (switchArcPt p.O p.R p.low, switchArcLabel (p.v p.G) p.R p.G p.B p.low) = p.botSite ∧
    (switchArcPt p.O p.R p.high, switchArcLabel (p.v p.G) p.R p.G p.B p.high) = p.exitSite ∧
    -- 3. 基准层真实隶属关系
    p.botSite ∈ p.turn ∩ p.unit ∩ p.lower (-p.X) ∩ p.rb ∩ p.head ∧
    p.exitSite ∈ p.turn ∩ p.second ∩ p.rw0 ∩ p.unit ∧
    p.topSite ∈ ({p.topSite} : Part) ∩ p.second ∩ p.unit ∩ p.upper (-p.X) ∩ p.rt ∩ p.head ∧
    (p.s.rail 1 p.H, p.u p.H) ∈ p.upper p.H ∩ p.upper (-p.X) ∩ p.head ∧
    (p.s.rail (-1) p.H, p.v p.H) ∈ p.lower p.H ∩ p.lower (-p.X) ∩ p.head ∧
    -- 4. 所有复制层 j : ℕ 下的连接与真实隶属
    (∀ j : ℕ,
      p.rep j (switchArcPt p.O p.R p.low, switchArcLabel (p.v p.G) p.R p.G p.B p.low) =
        p.rep j p.botSite ∧
      p.rep j (switchArcPt p.O p.R p.high, switchArcLabel (p.v p.G) p.R p.G p.B p.high) =
        p.rep j p.exitSite ∧
      p.rep (j + 1) (p.s.rail 1 p.H, p.u p.H) = p.rep j p.exitSite ∧
      p.rep (j + 1) (p.s.rail (-1) p.H, p.v p.H) = p.rep j p.topSite ∧
      p.rep j p.botSite ∈ (p.rep j '' p.turn) ∩ (p.rep j '' p.unit) ∧
      p.rep j p.exitSite ∈ (p.rep j '' p.turn) ∩ (p.rep j '' p.second) ∩ (p.rep j '' p.rw0) ∩ (p.rep j '' p.unit) ∧
      p.rep j p.topSite ∈ (p.rep j '' {p.topSite}) ∩ (p.rep j '' p.second) ∩ (p.rep j '' p.unit) ∧
      p.rep (j + 1) p.topSite ∈ (p.rep (j + 1) '' p.unit) ∩ (p.rep j '' p.rp0) ∩ (p.rep j '' p.unit) ∧
      p.rep (j + 2) p.botSite ∈ (p.rep (j + 2) '' p.unit) ∩ (p.rep j '' p.rr0) ∩ (p.rep j '' p.unit)) := by
  refine ⟨rep_one_upperH_eq_exitSite p, rep_one_lowerH_eq_topSite p,
    turn_low_eq_botSite p, turn_high_eq_exitSite p,
    ⟨⟨⟨⟨botSite_mem_turn p, botSite_mem_unit p⟩, botSite_mem_lower_negX p⟩, botSite_mem_rb p⟩, botSite_mem_head p⟩,
    ⟨⟨⟨exitSite_mem_turn p, exitSite_mem_second p⟩, exitSite_mem_rw0 p⟩, exitSite_mem_unit p⟩,
    ⟨⟨⟨⟨⟨rfl, topSite_mem_second p⟩, topSite_mem_unit p⟩, topSite_mem_upper_negX p⟩, topSite_mem_rt p⟩, topSite_mem_head p⟩,
    ⟨⟨upperH_mem_upper_H p, upperH_mem_upper_negX p⟩, upperH_mem_head p⟩,
    ⟨⟨lowerH_mem_lower_H p, lowerH_mem_lower_negX p⟩, lowerH_mem_head p⟩,
    fun j => ⟨rep_turn_low_eq_rep_botSite p j, rep_turn_high_eq_rep_exitSite p j,
      rep_succ_upperH_eq_rep_exitSite p j, rep_succ_lowerH_eq_rep_topSite p j,
      ⟨rep_botSite_mem_rep_turn p j, rep_botSite_mem_rep_unit p j⟩,
      ⟨⟨⟨rep_exitSite_mem_rep_turn p j, rep_exitSite_mem_rep_second p j⟩, rep_exitSite_mem_rep_rw0 p j⟩, rep_exitSite_mem_rep_unit p j⟩,
      ⟨⟨rep_topSite_mem_rep_singleton p j, rep_topSite_mem_rep_second p j⟩, rep_topSite_mem_rep_unit p j⟩,
      ⟨⟨rep_topSite_mem_rep_unit p (j + 1), (rep_succ_topSite_mem_rep_rp0_and_unit p j).1⟩, (rep_succ_topSite_mem_rep_rp0_and_unit p j).2⟩,
      ⟨⟨rep_botSite_mem_rep_unit p (j + 2), (rep_add_two_botSite_mem_rep_rr0_and_unit p j).1⟩, (rep_add_two_botSite_mem_rep_rr0_and_unit p j).2⟩⟩⟩

/-- 在任意复制层 `j` 中，`p.rep j '' p.turn` 与 `p.rep j '' p.second` 在 `p.rep j p.exitSite` 处
    若同位置则必完整 `Site` 相等（且均等于 `p.rep j p.exitSite`）；
    同时 `p.rep j '' p.turn` 在 `p.rep j p.botSite` 处、`p.rep j '' p.second` 在 `p.rep j p.topSite` 处亦唯一。 -/
theorem rep_cross_piece_label_agree (j : ℕ) :
    (∀ x ∈ p.rep j '' p.turn, ∀ y ∈ p.rep j '' p.second,
      x.1 = (p.rep j p.exitSite).1 → y.1 = (p.rep j p.exitSite).1 → x = y) ∧
    (∀ x ∈ p.rep j '' p.turn, x.1 = (p.rep j p.botSite).1 → x = p.rep j p.botSite) ∧
    (∀ y ∈ p.rep j '' p.second, y.1 = (p.rep j p.topSite).1 → y = p.rep j p.topSite) := by
  refine ⟨fun x hx y hy h1 h2 => ?_, fun x hx h => rep_turn_unique_at_botSite p j hx h,
    fun y hy h => rep_second_unique_at_topSite p j hy h⟩
  rw [rep_turn_unique_at_exitSite p j hx h1, rep_second_unique_at_exitSite p j hy h2]

/-! ## 公理审计 -/

#print axioms rep_one_eq_glue
#print axioms rep_eq_glue_iterate
#print axioms rep_one_upperH_eq_exitSite
#print axioms rep_one_lowerH_eq_topSite
#print axioms glue_upperH_eq_exitSite
#print axioms glue_lowerH_eq_topSite
#print axioms rep_succ_upperH_eq_rep_exitSite
#print axioms rep_succ_lowerH_eq_rep_topSite
#print axioms glue_iter_upperH_eq_rep_exitSite
#print axioms glue_iter_lowerH_eq_rep_topSite
#print axioms turn_low_eq_botSite
#print axioms turn_high_eq_exitSite
#print axioms rep_turn_low_eq_rep_botSite
#print axioms rep_turn_high_eq_rep_exitSite
#print axioms rep_turn_high_eq_rep_succ_upperH
#print axioms rep_turn_unique_at_botSite
#print axioms rep_turn_unique_at_exitSite
#print axioms rep_second_unique_at_exitSite
#print axioms rep_second_unique_at_topSite
#print axioms turn_endpoints_match_lean20m_labels
#print axioms endpoint_connections_summary
#print axioms rep_cross_piece_label_agree

end
end DT.Lean23L
