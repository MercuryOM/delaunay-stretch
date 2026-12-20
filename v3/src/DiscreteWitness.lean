import Cxt0Corner
import FiniteRayApprox

open Filter Topology Metric Set
open scoped RealInnerProductSpace Classical

namespace DT
noncomputable section

/-!
# Lean11D: 严格 `Four` 的四点扰动稳定性、有限见证同时逼近、紧参数域统一版本与 `cxt0` 57 圆弧点应用

本模块严格分为六个部分，且**不重复定义**已有模块中的 `Four`、`inc`、`turn_lim`、`four_symm`、
`inc_unit_circle`、`unit_circle_four`、`cxt0_unit_circle_four`、`dyadicGrid`、`SiteApprox` 等引理：
1. **严格四点见证 `FourWitness`、连续性与显式定量四点扰动稳定性**（同时给出拓扑开性与显式构造半径 `δ`）；
2. **有限见证同时逼近**（区分逐点收敛 `Sample` 弱前提与一致逼近 `SiteApprox` 强前提，并导出点态与有限查询集离散 `Four`）；
3. **紧参数域统一版本**（单见证、可变见证、有限紧盒覆盖，均给出统一扰动半径 `δ > 0` 与统一层数 `N`）；
4. **点态余量 vs 统一余量的严格区分 & 退化端点反例**（证明在 `v = 0` 上 `Four` 为假、`v → 0⁺` 时余量趋零且不存在跨过 `v → 0⁺` 的一般不保圆统一扰动半径，并区分有限射线截断在角点 `(1, 0)` 处的非一致性，杜绝偷用紧性）；
5. **保单位圆扰动的统一稳定性**（利用 `‖a'‖² = 1` 消除退化一阶项，在不偷用紧性的前提下合法跨越 `v → 0⁺`）；
6. **`cxt0` 的 57 个圆弧点显式形式化与三层离散化应用**（57 个精确二进制有理参数、互异性、`n ≥ 17` 精确二进包含、任意保圆采样网统一逼近、以及一般不保圆采样网在远离 `v = 0` 紧子域 vs 触碰 `v = 0` 盒上的分层应用）。
-/

/-! ## 第一部分：严格 `FourWitness`、连续性与四点扰动稳定性 -/

/-- 严格四点见证谓词：`a` 在 `p → q` 严格左侧，`b` 在 `p → q` 严格右侧，且 `inc p q a b < 0`。 -/
def FourWitness (p q a b : P) : Prop :=
  0 < turn p q a ∧ turn p q b < 0 ∧ inc p q a b < 0

/-- 严格四点余量：`min(turn p q a, -turn p q b, -inc p q a b)`。 -/
def fourMargin (p q a b : P) : ℝ :=
  min (turn p q a) (min (-turn p q b) (-inc p q a b))

theorem fourWitness_iff_margin_pos {p q a b : P} :
    FourWitness p q a b ↔ 0 < fourMargin p q a b := by
  unfold FourWitness fourMargin
  simp only [lt_min_iff, Left.neg_pos_iff]

theorem four_iff_exists_witness {K : Set P} {p q : P} :
    Four K p q ↔ ∃ a ∈ K, ∃ b ∈ K, FourWitness p q a b :=
  Iff.rfl

theorem FourWitness.toFour {K : Set P} {p q a b : P}
    (ha : a ∈ K) (hb : b ∈ K) (h : FourWitness p q a b) : Four K p q :=
  ⟨a, ha, b, hb, h.1, h.2.1, h.2.2⟩

theorem FourWitness.symm {p q a b : P} (h : FourWitness q p a b) : FourWitness p q b a := by
  refine ⟨?_, ?_, ?_⟩
  · have : turn p q b = -turn q p b := by unfold turn; ring
    linarith [h.2.1]
  · have : turn p q a = -turn q p a := by unfold turn; ring
    linarith [h.1]
  · have : inc p q b a = inc q p a b := by
      unfold inc turn
      rw [norm2, norm2, norm2, norm2]
      ring
    linarith [h.2.2]

/-- 有限层 `Mesh` 排边推论：若 `Four (T.sites : Set P) p q`，则 `(p, q)` 不可能是 `T` 的 Delaunay 边。 -/
theorem not_edge_of_four_sites {T : Mesh} {p q : P} (h : Four (T.sites : Set P) p q) :
    ¬ T.edge p q := by
  intro hedge
  obtain ⟨s, v, supp⟩ := finite_support hedge
  exact excludes_four supp h

/-! ### 坐标连续性、定量差界与显式四点扰动半径 -/

private lemma continuous_coord (i : Fin 2) : Continuous (fun r : P => r i) :=
  PiLp.continuous_apply 2 (fun _ => ℝ) i

theorem continuous_turn : Continuous (fun x : P × P × P => turn x.1 x.2.1 x.2.2) := by
  unfold turn
  have c10 : Continuous (fun x : P × P × P => x.1 0) := (continuous_coord 0).comp continuous_fst
  have c11 : Continuous (fun x : P × P × P => x.1 1) := (continuous_coord 1).comp continuous_fst
  have c20 : Continuous (fun x : P × P × P => x.2.1 0) :=
    (continuous_coord 0).comp (continuous_fst.comp continuous_snd)
  have c21 : Continuous (fun x : P × P × P => x.2.1 1) :=
    (continuous_coord 1).comp (continuous_fst.comp continuous_snd)
  have c30 : Continuous (fun x : P × P × P => x.2.2 0) :=
    (continuous_coord 0).comp (continuous_snd.comp continuous_snd)
  have c31 : Continuous (fun x : P × P × P => x.2.2 1) :=
    (continuous_coord 1).comp (continuous_snd.comp continuous_snd)
  exact ((c20.sub c10).mul (c31.sub c11)).sub ((c21.sub c11).mul (c30.sub c10))

theorem continuous_inc :
    Continuous (fun x : P × P × P × P => inc x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold inc
  have hp : Continuous (fun x : P × P × P × P => x.1) := continuous_fst
  have hq : Continuous (fun x : P × P × P × P => x.2.1) := continuous_fst.comp continuous_snd
  have ha : Continuous (fun x : P × P × P × P => x.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hb : Continuous (fun x : P × P × P × P => x.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have ht_pqa : Continuous (fun x : P × P × P × P => turn x.1 x.2.1 x.2.2.1) :=
    continuous_turn.comp (hp.prodMk (hq.prodMk ha))
  have ht_pqb : Continuous (fun x : P × P × P × P => turn x.1 x.2.1 x.2.2.2) :=
    continuous_turn.comp (hp.prodMk (hq.prodMk hb))
  have ht_pab : Continuous (fun x : P × P × P × P => turn x.1 x.2.2.1 x.2.2.2) :=
    continuous_turn.comp (hp.prodMk (ha.prodMk hb))
  have hnp : Continuous (fun x : P × P × P × P => ‖x.1‖ ^ 2) := hp.norm.pow 2
  have hnq : Continuous (fun x : P × P × P × P => ‖x.2.1‖ ^ 2) := hq.norm.pow 2
  have hna : Continuous (fun x : P × P × P × P => ‖x.2.2.1‖ ^ 2) := ha.norm.pow 2
  have hnb : Continuous (fun x : P × P × P × P => ‖x.2.2.2‖ ^ 2) := hb.norm.pow 2
  exact ((ht_pqa.mul (hnb.sub hnp)).sub (ht_pqb.mul (hna.sub hnp))).add
    (ht_pab.mul (hnq.sub hnp))

theorem continuous_fourMargin :
    Continuous (fun x : P × P × P × P => fourMargin x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold fourMargin
  have hp : Continuous (fun x : P × P × P × P => x.1) := continuous_fst
  have hq : Continuous (fun x : P × P × P × P => x.2.1) := continuous_fst.comp continuous_snd
  have ha : Continuous (fun x : P × P × P × P => x.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hb : Continuous (fun x : P × P × P × P => x.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have ht_pqa : Continuous (fun x : P × P × P × P => turn x.1 x.2.1 x.2.2.1) :=
    continuous_turn.comp (hp.prodMk (hq.prodMk ha))
  have ht_pqb : Continuous (fun x : P × P × P × P => turn x.1 x.2.1 x.2.2.2) :=
    continuous_turn.comp (hp.prodMk (hq.prodMk hb))
  exact ht_pqa.min (ht_pqb.neg.min continuous_inc.neg)

/-- `inc` 的序列极限引理（与 `Shortcut.turn_lim` 对偶）。 -/
theorem inc_lim {xp xq xa xb : ℕ → P} {p q a b : P}
    (hp : Tendsto xp atTop (𝓝 p)) (hq : Tendsto xq atTop (𝓝 q))
    (ha : Tendsto xa atTop (𝓝 a)) (hb : Tendsto xb atTop (𝓝 b)) :
    Tendsto (fun n => inc (xp n) (xq n) (xa n) (xb n)) atTop (𝓝 (inc p q a b)) := by
  unfold inc
  have ht1 := turn_lim hp hq ha
  have ht2 := turn_lim hp hq hb
  have ht3 := turn_lim hp ha hb
  have hnp : Tendsto (fun n => ‖xp n‖ ^ 2) atTop (𝓝 (‖p‖ ^ 2)) := hp.norm.pow 2
  have hnq : Tendsto (fun n => ‖xq n‖ ^ 2) atTop (𝓝 (‖q‖ ^ 2)) := hq.norm.pow 2
  have hna : Tendsto (fun n => ‖xa n‖ ^ 2) atTop (𝓝 (‖a‖ ^ 2)) := ha.norm.pow 2
  have hnb : Tendsto (fun n => ‖xb n‖ ^ 2) atTop (𝓝 (‖b‖ ^ 2)) := hb.norm.pow 2
  exact ((ht1.mul (hnb.sub hnp)).sub (ht2.mul (hna.sub hnp))).add (ht3.mul (hnq.sub hnp))

/-- 严格四点见证集合在 `P⁴` 中为开集。 -/
theorem isOpen_fourWitness :
    IsOpen {x : P × P × P × P | FourWitness x.1 x.2.1 x.2.2.1 x.2.2.2} := by
  have heq : {x : P × P × P × P | FourWitness x.1 x.2.1 x.2.2.1 x.2.2.2} =
      (fun x : P × P × P × P => fourMargin x.1 x.2.1 x.2.2.1 x.2.2.2) ⁻¹' Ioi 0 := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_Ioi, fourWitness_iff_margin_pos]
  rw [heq]
  exact isOpen_Ioi.preimage continuous_fourMargin

private lemma abs_apply_le_norm (x : P) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  have hsq : ‖x‖ ^ 2 = x 0 * x 0 + x 1 * x 1 := norm2 x
  fin_cases i
  · change |x 0| ≤ ‖x‖
    have h1 : |x 0| ^ 2 ≤ ‖x‖ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (x 1)]
    nlinarith [abs_nonneg (x 0), norm_nonneg x]
  · change |x 1| ≤ ‖x‖
    have h1 : |x 1| ^ 2 ≤ ‖x‖ ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (x 0)]
    nlinarith [abs_nonneg (x 1), norm_nonneg x]

private lemma abs_sub_apply_le_dist (x y : P) (i : Fin 2) : |x i - y i| ≤ dist x y := by
  have h := abs_apply_le_norm (x - y) i
  simpa [dist_eq_norm, PiLp.sub_apply] using h

private lemma norm_le_of_dist_le {x x0 : P} {R δ : ℝ} (h0 : ‖x0‖ ≤ R) (hd : dist x x0 ≤ δ) :
    ‖x‖ ≤ R + δ := by
  have h1 : ‖x‖ - ‖x0‖ ≤ ‖x - x0‖ := norm_sub_norm_le x x0
  rw [← dist_eq_norm] at h1
  linarith

private lemma abs_mul_sub_mul_le (a' b' a b : ℝ) :
    |a' * b' - a * b| ≤ |a' - a| * |b'| + |a| * |b' - b| := by
  have hid : a' * b' - a * b = (a' - a) * b' + a * (b' - b) := by ring
  rw [hid]
  calc
    |(a' - a) * b' + a * (b' - b)| ≤ |(a' - a) * b'| + |a * (b' - b)| := abs_add_le _ _
    _ = |a' - a| * |b'| + |a| * |b' - b| := by rw [abs_mul, abs_mul]

/-- `turn` 的显式定量上界：当三点范数均不超过 `R` 时，`|turn p q a| ≤ 8 * R ^ 2`。 -/
theorem abs_turn_le {p q a : P} {R : ℝ}
    (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) (ha : ‖a‖ ≤ R) :
    |turn p q a| ≤ 8 * R ^ 2 := by
  have hR : 0 ≤ R := (norm_nonneg p).trans hp
  have hqp0 : |q 0 - p 0| ≤ 2 * R :=
    (abs_sub _ _).trans (by linarith [abs_apply_le_norm q 0, abs_apply_le_norm p 0])
  have hqp1 : |q 1 - p 1| ≤ 2 * R :=
    (abs_sub _ _).trans (by linarith [abs_apply_le_norm q 1, abs_apply_le_norm p 1])
  have hap0 : |a 0 - p 0| ≤ 2 * R :=
    (abs_sub _ _).trans (by linarith [abs_apply_le_norm a 0, abs_apply_le_norm p 0])
  have hap1 : |a 1 - p 1| ≤ 2 * R :=
    (abs_sub _ _).trans (by linarith [abs_apply_le_norm a 1, abs_apply_le_norm p 1])
  unfold turn
  have h1 : |(q 0 - p 0) * (a 1 - p 1)| ≤ (2 * R) * (2 * R) := by
    rw [abs_mul]; exact mul_le_mul hqp0 hap1 (abs_nonneg _) (by positivity)
  have h2 : |(q 1 - p 1) * (a 0 - p 0)| ≤ (2 * R) * (2 * R) := by
    rw [abs_mul]; exact mul_le_mul hqp1 hap0 (abs_nonneg _) (by positivity)
  have h3 := abs_sub ((q 0 - p 0) * (a 1 - p 1)) ((q 1 - p 1) * (a 0 - p 0))
  linarith

/-- `turn` 在三点同时扰动下的显式 Lipschitz 差界。 -/
theorem abs_turn_sub_le {p q a p' q' a' : P} {R δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) (ha : ‖a‖ ≤ R)
    (hdp : dist p' p ≤ δ) (hdq : dist q' q ≤ δ) (hda : dist a' a ≤ δ) :
    |turn p' q' a' - turn p q a| ≤ 16 * (R + 1) * δ := by
  have hR : 0 ≤ R := (norm_nonneg p).trans hp
  have hp' : ‖p'‖ ≤ R + 1 := (norm_le_of_dist_le hp hdp).trans (by linarith)
  have ha' : ‖a'‖ ≤ R + 1 := (norm_le_of_dist_le ha hda).trans (by linarith)
  have hu0 : |q 0 - p 0| ≤ 2 * R :=
    (abs_sub _ _).trans (by linarith [abs_apply_le_norm q 0, abs_apply_le_norm p 0])
  have hu1 : |q 1 - p 1| ≤ 2 * R :=
    (abs_sub _ _).trans (by linarith [abs_apply_le_norm q 1, abs_apply_le_norm p 1])
  have hv0' : |a' 0 - p' 0| ≤ 2 * (R + 1) :=
    (abs_sub _ _).trans (by linarith [abs_apply_le_norm a' 0, abs_apply_le_norm p' 0])
  have hv1' : |a' 1 - p' 1| ≤ 2 * (R + 1) :=
    (abs_sub _ _).trans (by linarith [abs_apply_le_norm a' 1, abs_apply_le_norm p' 1])
  have hdu0 : |(q' 0 - p' 0) - (q 0 - p 0)| ≤ 2 * δ := by
    have : (q' 0 - p' 0) - (q 0 - p 0) = (q' 0 - q 0) - (p' 0 - p 0) := by ring
    rw [this]
    exact (abs_sub _ _).trans (by linarith [abs_sub_apply_le_dist q' q 0, abs_sub_apply_le_dist p' p 0])
  have hdu1 : |(q' 1 - p' 1) - (q 1 - p 1)| ≤ 2 * δ := by
    have : (q' 1 - p' 1) - (q 1 - p 1) = (q' 1 - q 1) - (p' 1 - p 1) := by ring
    rw [this]
    exact (abs_sub _ _).trans (by linarith [abs_sub_apply_le_dist q' q 1, abs_sub_apply_le_dist p' p 1])
  have hdv0 : |(a' 0 - p' 0) - (a 0 - p 0)| ≤ 2 * δ := by
    have : (a' 0 - p' 0) - (a 0 - p 0) = (a' 0 - a 0) - (p' 0 - p 0) := by ring
    rw [this]
    exact (abs_sub _ _).trans (by linarith [abs_sub_apply_le_dist a' a 0, abs_sub_apply_le_dist p' p 0])
  have hdv1 : |(a' 1 - p' 1) - (a 1 - p 1)| ≤ 2 * δ := by
    have : (a' 1 - p' 1) - (a 1 - p 1) = (a' 1 - a 1) - (p' 1 - p 1) := by ring
    rw [this]
    exact (abs_sub _ _).trans (by linarith [abs_sub_apply_le_dist a' a 1, abs_sub_apply_le_dist p' p 1])
  have hterm1 : |(q' 0 - p' 0) * (a' 1 - p' 1) - (q 0 - p 0) * (a 1 - p 1)| ≤
      8 * (R + 1) * δ := by
    have hm := abs_mul_sub_mul_le (q' 0 - p' 0) (a' 1 - p' 1) (q 0 - p 0) (a 1 - p 1)
    have hA : |(q' 0 - p' 0) - (q 0 - p 0)| * |a' 1 - p' 1| ≤ (2 * δ) * (2 * (R + 1)) :=
      mul_le_mul hdu0 hv1' (abs_nonneg _) (by positivity)
    have hB : |q 0 - p 0| * |(a' 1 - p' 1) - (a 1 - p 1)| ≤ (2 * R) * (2 * δ) :=
      mul_le_mul hu0 hdv1 (abs_nonneg _) (by positivity)
    linarith
  have hterm2 : |(q' 1 - p' 1) * (a' 0 - p' 0) - (q 1 - p 1) * (a 0 - p 0)| ≤
      8 * (R + 1) * δ := by
    have hm := abs_mul_sub_mul_le (q' 1 - p' 1) (a' 0 - p' 0) (q 1 - p 1) (a 0 - p 0)
    have hA : |(q' 1 - p' 1) - (q 1 - p 1)| * |a' 0 - p' 0| ≤ (2 * δ) * (2 * (R + 1)) :=
      mul_le_mul hdu1 hv0' (abs_nonneg _) (by positivity)
    have hB : |q 1 - p 1| * |(a' 0 - p' 0) - (a 0 - p 0)| ≤ (2 * R) * (2 * δ) :=
      mul_le_mul hu1 hdv0 (abs_nonneg _) (by positivity)
    linarith
  have hrew : turn p' q' a' - turn p q a =
      ((q' 0 - p' 0) * (a' 1 - p' 1) - (q 0 - p 0) * (a 1 - p 1)) -
      ((q' 1 - p' 1) * (a' 0 - p' 0) - (q 1 - p 1) * (a 0 - p 0)) := by
    unfold turn; ring
  rw [hrew]
  exact (abs_sub _ _).trans (by linarith)

private lemma abs_norm_sq_sub_le {x x' : P} {R δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hx : ‖x‖ ≤ R) (hd : dist x' x ≤ δ) :
    |‖x'‖ ^ 2 - ‖x‖ ^ 2| ≤ 2 * (R + 1) * δ := by
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  have hx' : ‖x'‖ ≤ R + 1 := (norm_le_of_dist_le hx hd).trans (by linarith)
  have hdiff : |‖x'‖ - ‖x‖| ≤ δ := by
    have h1 : |‖x'‖ - ‖x‖| ≤ dist x' x := by
      simpa [dist_eq_norm] using abs_norm_sub_norm_le x' x
    exact h1.trans hd
  have hsum : 0 ≤ ‖x'‖ + ‖x‖ := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hfac : |‖x'‖ ^ 2 - ‖x‖ ^ 2| = |‖x'‖ - ‖x‖| * (‖x'‖ + ‖x‖) := by
    rw [show ‖x'‖ ^ 2 - ‖x‖ ^ 2 = (‖x'‖ - ‖x‖) * (‖x'‖ + ‖x‖) by ring, abs_mul,
      abs_of_nonneg hsum]
  rw [hfac]
  calc
    |‖x'‖ - ‖x‖| * (‖x'‖ + ‖x‖) ≤ δ * (2 * (R + 1)) :=
      mul_le_mul hdiff (by linarith) hsum hδ0
    _ = 2 * (R + 1) * δ := by ring

private lemma abs_norm_sq_diff_le {x y : P} {M : ℝ} (hM : 0 ≤ M) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ M ^ 2 := by
  have hx2 : ‖x‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg x]
  have hy2 : ‖y‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg y]
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖]

private lemma abs_mul_sub_mul_bound {R δ t t' d d' : ℝ} (hR : 0 ≤ R) (hδ0 : 0 ≤ δ)
    (ht : |t| ≤ 8 * R ^ 2) (hdt : |t' - t| ≤ 16 * (R + 1) * δ)
    (hd' : |d'| ≤ (R + 1) ^ 2) (hdd : |d' - d| ≤ 4 * (R + 1) * δ) :
    |t' * d' - t * d| ≤ 48 * (R + 1) ^ 3 * δ := by
  have hm := abs_mul_sub_mul_le t' d' t d
  have hA : |t' - t| * |d'| ≤ (16 * (R + 1) * δ) * (R + 1) ^ 2 :=
    mul_le_mul hdt hd' (abs_nonneg _) (by positivity)
  have hB : |t| * |d' - d| ≤ (8 * R ^ 2) * (4 * (R + 1) * δ) :=
    mul_le_mul ht hdd (abs_nonneg _) (by positivity)
  have hR2 : R ^ 2 ≤ (R + 1) ^ 2 := by nlinarith
  have hB' : (8 * R ^ 2) * (4 * (R + 1) * δ) ≤ 32 * (R + 1) ^ 3 * δ := by
    have hpos : 0 ≤ 32 * (R + 1) * δ := by positivity
    have := mul_le_mul_of_nonneg_right hR2 hpos
    linarith
  linarith

/-- `inc` 在四点同时扰动下的显式 Lipschitz 差界。 -/
theorem abs_inc_sub_le {p q a b p' q' a' b' : P} {R δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R)
    (hdp : dist p' p ≤ δ) (hdq : dist q' q ≤ δ) (hda : dist a' a ≤ δ) (hdb : dist b' b ≤ δ) :
    |inc p' q' a' b' - inc p q a b| ≤ 144 * (R + 1) ^ 3 * δ := by
  have hR : 0 ≤ R := (norm_nonneg p).trans hp
  have hp' : ‖p'‖ ≤ R + 1 := (norm_le_of_dist_le hp hdp).trans (by linarith)
  have hq' : ‖q'‖ ≤ R + 1 := (norm_le_of_dist_le hq hdq).trans (by linarith)
  have ha' : ‖a'‖ ≤ R + 1 := (norm_le_of_dist_le ha hda).trans (by linarith)
  have hb' : ‖b'‖ ≤ R + 1 := (norm_le_of_dist_le hb hdb).trans (by linarith)
  have hnp : |‖p'‖ ^ 2 - ‖p‖ ^ 2| ≤ 2 * (R + 1) * δ := abs_norm_sq_sub_le hδ0 hδ1 hp hdp
  have hnq : |‖q'‖ ^ 2 - ‖q‖ ^ 2| ≤ 2 * (R + 1) * δ := abs_norm_sq_sub_le hδ0 hδ1 hq hdq
  have hna : |‖a'‖ ^ 2 - ‖a‖ ^ 2| ≤ 2 * (R + 1) * δ := abs_norm_sq_sub_le hδ0 hδ1 ha hda
  have hnb : |‖b'‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * (R + 1) * δ := abs_norm_sq_sub_le hδ0 hδ1 hb hdb
  have hDb_diff : |(‖b'‖ ^ 2 - ‖p'‖ ^ 2) - (‖b‖ ^ 2 - ‖p‖ ^ 2)| ≤ 4 * (R + 1) * δ := by
    have : (‖b'‖ ^ 2 - ‖p'‖ ^ 2) - (‖b‖ ^ 2 - ‖p‖ ^ 2) =
        (‖b'‖ ^ 2 - ‖b‖ ^ 2) - (‖p'‖ ^ 2 - ‖p‖ ^ 2) := by ring
    rw [this]; exact (abs_sub _ _).trans (by linarith)
  have hDa_diff : |(‖a'‖ ^ 2 - ‖p'‖ ^ 2) - (‖a‖ ^ 2 - ‖p‖ ^ 2)| ≤ 4 * (R + 1) * δ := by
    have : (‖a'‖ ^ 2 - ‖p'‖ ^ 2) - (‖a‖ ^ 2 - ‖p‖ ^ 2) =
        (‖a'‖ ^ 2 - ‖a‖ ^ 2) - (‖p'‖ ^ 2 - ‖p‖ ^ 2) := by ring
    rw [this]; exact (abs_sub _ _).trans (by linarith)
  have hDq_diff : |(‖q'‖ ^ 2 - ‖p'‖ ^ 2) - (‖q‖ ^ 2 - ‖p‖ ^ 2)| ≤ 4 * (R + 1) * δ := by
    have : (‖q'‖ ^ 2 - ‖p'‖ ^ 2) - (‖q‖ ^ 2 - ‖p‖ ^ 2) =
        (‖q'‖ ^ 2 - ‖q‖ ^ 2) - (‖p'‖ ^ 2 - ‖p‖ ^ 2) := by ring
    rw [this]; exact (abs_sub _ _).trans (by linarith)
  set d1 : ℝ := turn p' q' a' * (‖b'‖ ^ 2 - ‖p'‖ ^ 2) - turn p q a * (‖b‖ ^ 2 - ‖p‖ ^ 2)
  set d2 : ℝ := turn p' q' b' * (‖a'‖ ^ 2 - ‖p'‖ ^ 2) - turn p q b * (‖a‖ ^ 2 - ‖p‖ ^ 2)
  set d3 : ℝ := turn p' a' b' * (‖q'‖ ^ 2 - ‖p'‖ ^ 2) - turn p a b * (‖q‖ ^ 2 - ‖p‖ ^ 2)
  have h1 : |d1| ≤ 48 * (R + 1) ^ 3 * δ :=
    abs_mul_sub_mul_bound hR hδ0 (abs_turn_le hp hq ha)
      (abs_turn_sub_le hδ0 hδ1 hp hq ha hdp hdq hda)
      (abs_norm_sq_diff_le (by linarith) hb' hp') hDb_diff
  have h2 : |d2| ≤ 48 * (R + 1) ^ 3 * δ :=
    abs_mul_sub_mul_bound hR hδ0 (abs_turn_le hp hq hb)
      (abs_turn_sub_le hδ0 hδ1 hp hq hb hdp hdq hdb)
      (abs_norm_sq_diff_le (by linarith) ha' hp') hDa_diff
  have h3 : |d3| ≤ 48 * (R + 1) ^ 3 * δ :=
    abs_mul_sub_mul_bound hR hδ0 (abs_turn_le hp ha hb)
      (abs_turn_sub_le hδ0 hδ1 hp ha hb hdp hda hdb)
      (abs_norm_sq_diff_le (by linarith) hq' hp') hDq_diff
  have hrew : inc p' q' a' b' - inc p q a b = d1 - d2 + d3 := by
    simp only [d1, d2, d3, inc]; ring
  rw [hrew]
  calc
    |d1 - d2 + d3| ≤ |d1 - d2| + |d3| := abs_add_le _ _
    _ ≤ |d1| + |d2| + |d3| := add_le_add_left (abs_sub d1 d2) |d3|
    _ ≤ 144 * (R + 1) ^ 3 * δ := by linarith

/-- **显式定量四点扰动稳定定理**：给定四点范数上界 `R` 与严格正余量 `fourMargin p q a b > 0`，
    令 `δ = min 1 (fourMargin p q a b / (145 * (R + 1) ^ 3))`，则一切不超过 `δ` 的四点同时扰动
    均严格保持 `FourWitness`。 -/
theorem fourWitness_explicit_radius {p q a b : P} {R : ℝ}
    (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R)
    (h : FourWitness p q a b) :
    let δ : ℝ := min 1 (fourMargin p q a b / (145 * (R + 1) ^ 3))
    0 < δ ∧ ∀ p' q' a' b' : P,
      dist p' p ≤ δ → dist q' q ≤ δ → dist a' a ≤ δ → dist b' b ≤ δ →
      FourWitness p' q' a' b' := by
  intro δ
  have hR : 0 ≤ R := (norm_nonneg p).trans hp
  have hm : 0 < fourMargin p q a b := fourWitness_iff_margin_pos.mp h
  have hden : 0 < 145 * (R + 1) ^ 3 := by positivity
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hm hden)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_div : δ ≤ fourMargin p q a b / (145 * (R + 1) ^ 3) := min_le_right _ _
  have h145 : 145 * (R + 1) ^ 3 * δ ≤ fourMargin p q a b := by
    have := (le_div_iff₀ hden).mp hδ_div
    linarith
  have hm1 : fourMargin p q a b ≤ turn p q a := min_le_left _ _
  have hm2 : fourMargin p q a b ≤ -turn p q b := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : fourMargin p q a b ≤ -inc p q a b := (min_le_right _ _).trans (min_le_right _ _)
  have hR1 : (1 : ℝ) ≤ R + 1 := by linarith
  have hpow : (R + 1) ≤ (R + 1) ^ 3 := by
    have hdiff : (R + 1) ^ 3 - (R + 1) = (R + 1) * R * (R + 2) := by ring
    have hnn : 0 ≤ (R + 1) * R * (R + 2) := by positivity
    linarith
  refine ⟨hδ_pos, fun p' q' a' b' hdp hdq hda hdb => ?_⟩
  have ht1 := abs_turn_sub_le hδ_pos.le hδ1 hp hq ha hdp hdq hda
  have ht2 := abs_turn_sub_le hδ_pos.le hδ1 hp hq hb hdp hdq hdb
  have hi := abs_inc_sub_le hδ_pos.le hδ1 hp hq ha hb hdp hdq hda hdb
  have h16 : 16 * (R + 1) * δ < fourMargin p q a b := by nlinarith
  have h144 : 144 * (R + 1) ^ 3 * δ < fourMargin p q a b := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · linarith [(abs_le.mp ht1).1]
  · linarith [(abs_le.mp ht2).2]
  · linarith [(abs_le.mp hi).2]

/-- **四点扰动稳定定理（标准存在版）**：严格 `FourWitness p q a b` 在四点同时扰动下稳定。 -/
theorem fourWitness_stable_four_point {p q a b : P} (h : FourWitness p q a b) :
    ∃ δ > 0, ∀ p' q' a' b' : P,
      dist p' p < δ → dist q' q < δ → dist a' a < δ → dist b' b < δ →
      FourWitness p' q' a' b' := by
  set R : ℝ := max ‖p‖ (max ‖q‖ (max ‖a‖ ‖b‖))
  have hp : ‖p‖ ≤ R := le_max_left _ _
  have hq : ‖q‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have ha : ‖a‖ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hb : ‖b‖ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  obtain ⟨hδ, hstab⟩ := fourWitness_explicit_radius hp hq ha hb h
  exact ⟨_, hδ, fun p' q' a' b' hdp hdq hda hdb =>
    hstab p' q' a' b' hdp.le hdq.le hda.le hdb.le⟩

/-- 仅扰动见证点 `(a, b)` 的特化稳定定理。 -/
theorem fourWitness_stable_witnesses {p q a b : P} (h : FourWitness p q a b) :
    ∃ δ > 0, ∀ a' b' : P, dist a' a < δ → dist b' b < δ → FourWitness p q a' b' := by
  obtain ⟨δ, hδ, hstab⟩ := fourWitness_stable_four_point h
  exact ⟨δ, hδ, fun a' b' ha hb =>
    hstab p q a' b' (by simpa [dist_self] using hδ) (by simpa [dist_self] using hδ) ha hb⟩

/-- 点态 `Four K p q` 在端点与见证集同时逼近下的稳定性。 -/
theorem four_stable_under_approx {K : Set P} {p q : P} (h : Four K p q) :
    ∃ δ > 0, ∀ (K' : Set P) (p' q' : P),
      dist p' p < δ → dist q' q < δ →
      (∀ w ∈ K, ∃ w' ∈ K', dist w' w < δ) →
      Four K' p' q' := by
  rcases h with ⟨a, ha, b, hb, h1, h2, h3⟩
  obtain ⟨δ, hδ, hstab⟩ := fourWitness_stable_four_point ⟨h1, h2, h3⟩
  refine ⟨δ, hδ, fun K' p' q' hdp hdq happrox => ?_⟩
  obtain ⟨a', ha', hda⟩ := happrox a ha
  obtain ⟨b', hb', hdb⟩ := happrox b hb
  exact (hstab p' q' a' b' hdp hdq hda hdb).toFour ha' hb'

/-! ## 第二部分：有限见证同时逼近 -/

/-- **有限见证同时逼近（弱前提：逐点收敛序列）**：
    给定任意有限见证集合 `W : Finset P`，只要每个见证点 `w ∈ W` 均有收敛逼近序列落在 `S n` 中，
    则对任意 `δ > 0`，存在**统一**层数阈值 `N`，使对所有 `n ≥ N` 和所有 `w ∈ W`，
    同时存在 `w' ∈ S n` 满足 `dist w' w < δ`。 -/
theorem finite_witness_simultaneous_approx_of_pointwise
    {S : ℕ → Set P} {W : Finset P}
    (hconv : ∀ w ∈ W, ∃ seq : ℕ → P, (∀ n, seq n ∈ S n) ∧ Tendsto seq atTop (𝓝 w))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ w ∈ W, ∃ w' ∈ S n, dist w' w < δ := by
  have hex : ∀ w : P, ∃ N : ℕ, w ∈ W → ∀ n ≥ N, ∃ w' ∈ S n, dist w' w < δ := by
    intro w
    by_cases hw : w ∈ W
    · obtain ⟨seq, hmem, hlim⟩ := hconv w hw
      have hev : ∀ᶠ n in atTop, dist (seq n) w < δ :=
        (tendsto_iff_dist_tendsto_zero.mp hlim).eventually (gt_mem_nhds hδ)
      obtain ⟨N, hN⟩ := hev.exists_forall_of_atTop
      exact ⟨N, fun _ n hn => ⟨seq n, hmem n, hN n hn⟩⟩
    · exact ⟨0, fun h => (hw h).elim⟩
  choose N_fn hN_fn using hex
  refine ⟨W.sup N_fn, fun n hn w hw => ?_⟩
  exact hN_fn w hw n (le_trans (Finset.le_sup hw) hn)

/-- **有限见证同时逼近（接入 `Limit.Sample`）**：
    只要 `Sample T K` 且 `W ⊆ K` 有限，即可同时以任意精度 `δ > 0` 在 `(T n).sites` 中逼近全体 `W`。 -/
theorem finite_witness_simultaneous_approx_of_sample
    {T : ℕ → Mesh} {K : Set P} (hsamp : Sample T K)
    {W : Finset P} (hW : (W : Set P) ⊆ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ w ∈ W, ∃ w' ∈ (T n).sites, dist w' w < δ := by
  obtain ⟨N, hN⟩ := finite_witness_simultaneous_approx_of_pointwise
    (S := fun n => ((T n).sites : Set P)) (W := W)
    (fun w hw => hsamp w (hW hw)) hδ
  exact ⟨N, fun n hn w hw => by simpa using hN n hn w hw⟩

/-- **有限见证同时逼近（接入 `SiteApprox K`）**：
    给定一致点集逼近 `A : SiteApprox K`，对任意 `δ > 0` 存在显式阈值 `N`（无需 `W` 有限即可全集一致逼近，
    对有限集 `W ⊆ K` 自动给出同时逼近）。 -/
theorem siteApprox_simultaneous_approx {K : Set P} (A : SiteApprox K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ w ∈ K, ∃ w' ∈ A.sites n, dist w' w < δ := by
  obtain ⟨N, hN⟩ := (A.tendsto_err.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
  refine ⟨N, fun n hn w hw => ?_⟩
  obtain ⟨w', hw', hd⟩ := A.approx n w hw
  rw [dist_comm] at hd
  exact ⟨w', hw', lt_of_le_of_lt hd (hN n hn)⟩

/-- **点态有限离散 `Four`（`SiteApprox` 版）**：
    对单个点对 `(p, q)`，若 `Four K p q`，则存在**点态** `δ > 0` 与**点态** `N`，
    使对所有 `n ≥ N` 及 `dist p' p < δ, dist q' q < δ`，有 `Four (A.sites n : Set P) p' q'`。 -/
theorem four_eventually_pointwise_of_siteApprox {K : Set P} (A : SiteApprox K) {p q : P}
    (h : Four K p q) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p' q' : P,
      dist p' p < δ → dist q' q < δ → Four (A.sites n : Set P) p' q' := by
  obtain ⟨δ, hδ, hstab⟩ := four_stable_under_approx h
  obtain ⟨N, hN⟩ := siteApprox_simultaneous_approx A hδ
  refine ⟨δ, hδ, N, fun n hn p' q' hdp hdq => ?_⟩
  exact hstab (A.sites n : Set P) p' q' hdp hdq (fun w hw => by simpa using hN n hn w hw)

/-- **点态有限离散 `Four`（`Sample` 版）**：
    仅需逐点收敛 `Sample T K`，即可对单个点对 `(p, q)` 导出点态 `δ > 0` 与 `N`。 -/
theorem four_eventually_pointwise_of_sample {T : ℕ → Mesh} {K : Set P}
    (hsamp : Sample T K) {p q : P} (h : Four K p q) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ p' q' : P,
      dist p' p < δ → dist q' q < δ → Four ((T n).sites : Set P) p' q' := by
  rcases h with ⟨a, ha, b, hb, h1, h2, h3⟩
  obtain ⟨δ, hδ, hstab⟩ := fourWitness_stable_four_point ⟨h1, h2, h3⟩
  have hW : (({a, b} : Finset P) : Set P) ⊆ K := by
    intro w hw
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl <;> assumption
  obtain ⟨N, hN⟩ := finite_witness_simultaneous_approx_of_sample hsamp hW hδ
  refine ⟨δ, hδ, N, fun n hn p' q' hdp hdq => ?_⟩
  obtain ⟨a', ha', hda⟩ := hN n hn a (by simp)
  obtain ⟨b', hb', hdb⟩ := hN n hn b (by simp)
  exact (hstab p' q' a' b' hdp hdq hda hdb).toFour ha' hb'

/-- **有限查询对集合的同时离散 `Four`**：
    对有限多个查询对 `Q : Finset (P × P)`，若每对均满足 `Four K p q`，则在 `Sample T K` 下
    存在单一统一层数 `N` 与统一扰动半径 `δ > 0` 同时覆盖全部查询对。 -/
theorem finite_pairs_simultaneous_four_of_sample {T : ℕ → Mesh} {K : Set P}
    (hsamp : Sample T K) {Q : Finset (P × P)} (hQ : ∀ pq ∈ Q, Four K pq.1 pq.2) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ pq ∈ Q, ∀ p' q' : P,
      dist p' pq.1 < δ → dist q' pq.2 < δ → Four ((T n).sites : Set P) p' q' := by
  by_cases hne : Q.Nonempty
  · have hex : ∀ pq : P × P, ∃ δN : ℝ × ℕ,
        0 < δN.1 ∧ (pq ∈ Q → ∀ n ≥ δN.2, ∀ p' q' : P,
          dist p' pq.1 < δN.1 → dist q' pq.2 < δN.1 → Four ((T n).sites : Set P) p' q') := by
      intro pq
      by_cases hmem : pq ∈ Q
      · obtain ⟨δ, hδ, N, hN⟩ := four_eventually_pointwise_of_sample hsamp (hQ pq hmem)
        exact ⟨(δ, N), hδ, fun _ => hN⟩
      · exact ⟨(1, 0), zero_lt_one, fun h => (hmem h).elim⟩
    choose f hf_pos hf_prop using hex
    set δ := Q.inf' hne (fun pq => (f pq).1)
    set N := Q.sup (fun pq => (f pq).2)
    have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr (fun pq _ => hf_pos pq)
    refine ⟨δ, hδ, N, fun n hn pq hpq p' q' hdp hdq => ?_⟩
    have hδ_le : δ ≤ (f pq).1 := Finset.inf'_le (f := fun x => (f x).1) hpq
    have hN_le : (f pq).2 ≤ N := Finset.le_sup (f := fun x => (f x).2) hpq
    exact hf_prop pq hpq n (hN_le.trans hn) p' q' (lt_of_lt_of_le hdp hδ_le) (lt_of_lt_of_le hdq hδ_le)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨1, zero_lt_one, 0, fun _ _ _ h => (Finset.notMem_empty _ h).elim⟩

/-! ## 第三部分：紧参数域统一版本 -/

private lemma continuousOn_turn_const {Θ : Type*} [TopologicalSpace Θ]
    {D : Set Θ} {P₁ P₂ : Θ → P} (hP₁ : ContinuousOn P₁ D) (hP₂ : ContinuousOn P₂ D) (c : P) :
    ContinuousOn (fun θ => turn (P₁ θ) (P₂ θ) c) D := by
  unfold turn
  have c10 : ContinuousOn (fun θ => P₁ θ 0) D := (continuous_coord 0).comp_continuousOn hP₁
  have c11 : ContinuousOn (fun θ => P₁ θ 1) D := (continuous_coord 1).comp_continuousOn hP₁
  have c20 : ContinuousOn (fun θ => P₂ θ 0) D := (continuous_coord 0).comp_continuousOn hP₂
  have c21 : ContinuousOn (fun θ => P₂ θ 1) D := (continuous_coord 1).comp_continuousOn hP₂
  exact ((c20.sub c10).mul (continuousOn_const.sub c11)).sub
    ((c21.sub c11).mul (continuousOn_const.sub c10))

private lemma continuousOn_turn_pair_const {Θ : Type*} [TopologicalSpace Θ]
    {D : Set Θ} {P₁ : Θ → P} (hP₁ : ContinuousOn P₁ D) (a b : P) :
    ContinuousOn (fun θ => turn (P₁ θ) a b) D := by
  unfold turn
  have c10 : ContinuousOn (fun θ => P₁ θ 0) D := (continuous_coord 0).comp_continuousOn hP₁
  have c11 : ContinuousOn (fun θ => P₁ θ 1) D := (continuous_coord 1).comp_continuousOn hP₁
  exact ((continuousOn_const.sub c10).mul (continuousOn_const.sub c11)).sub
    ((continuousOn_const.sub c11).mul (continuousOn_const.sub c10))

private lemma continuousOn_inc_const {Θ : Type*} [TopologicalSpace Θ]
    {D : Set Θ} {P₁ P₂ : Θ → P} (hP₁ : ContinuousOn P₁ D) (hP₂ : ContinuousOn P₂ D) (a b : P) :
    ContinuousOn (fun θ => inc (P₁ θ) (P₂ θ) a b) D := by
  unfold inc
  have ht1 := continuousOn_turn_const hP₁ hP₂ a
  have ht2 := continuousOn_turn_const hP₁ hP₂ b
  have ht3 := continuousOn_turn_pair_const hP₁ a b
  have hnp : ContinuousOn (fun θ => ‖P₁ θ‖ ^ 2) D := hP₁.norm.pow 2
  have hnq : ContinuousOn (fun θ => ‖P₂ θ‖ ^ 2) D := hP₂.norm.pow 2
  exact ((ht1.mul (continuousOn_const.sub hnp)).sub (ht2.mul (continuousOn_const.sub hnp))).add
    (ht3.mul (hnq.sub hnp))

/-- **紧参数域统一正余量定理**：
    在非空紧参数域 `D` 上，若连续曲线 `P₁, P₂` 对固定见证 `(a, b)` 处处满足 `FourWitness`，
    则存在严格正的**统一余量下界** `m₀ > 0`。 -/
theorem compact_uniform_fourMargin {Θ : Type*} [TopologicalSpace Θ]
    {D : Set Θ} (hD : IsCompact D) (hne : D.Nonempty)
    {P₁ P₂ : Θ → P} (hP₁ : ContinuousOn P₁ D) (hP₂ : ContinuousOn P₂ D)
    {a b : P} (hfour : ∀ θ ∈ D, FourWitness (P₁ θ) (P₂ θ) a b) :
    ∃ m₀ > 0, ∀ θ ∈ D, m₀ ≤ fourMargin (P₁ θ) (P₂ θ) a b := by
  have hcont : ContinuousOn (fun θ => fourMargin (P₁ θ) (P₂ θ) a b) D := by
    intro θ hθ
    exact (continuousOn_turn_const hP₁ hP₂ a θ hθ).min
      ((continuousOn_turn_const hP₁ hP₂ b θ hθ).neg.min
        (continuousOn_inc_const hP₁ hP₂ a b θ hθ).neg)
  obtain ⟨θ₀, hθ₀, hmin⟩ := hD.exists_isMinOn hne hcont
  refine ⟨fourMargin (P₁ θ₀) (P₂ θ₀) a b, fourWitness_iff_margin_pos.mp (hfour θ₀ hθ₀), ?_⟩
  intro θ hθ
  exact hmin hθ

/-- **紧参数域统一四点扰动定理（可变见证通用版）**：
    设 `D` 为紧参数域，`P₁, P₂` 在 `D` 上连续，且对每个 `θ ∈ D` 存在 `K` 中的严格四点见证
    （不要求见证随 `θ` 连续变化！）。则可以同时抽出：
    1. 一个**有限**见证对集合 `W : Finset (P × P)`（全部落在 `K × K` 中）；
    2. 一个**统一**扰动半径 `δ > 0`；
    使得对每个 `θ ∈ D`，存在某个 `(a, b) ∈ W`，对一切满足
    `dist p' (P₁ θ) < δ ∧ dist q' (P₂ θ) < δ ∧ dist a' a < δ ∧ dist b' b < δ`
    的四点均统一成立 `FourWitness p' q' a' b'`。 -/
theorem compact_uniform_four_family {Θ : Type*} [TopologicalSpace Θ]
    {D : Set Θ} (hD : IsCompact D)
    {P₁ P₂ : Θ → P} (hP₁ : ContinuousOn P₁ D) (hP₂ : ContinuousOn P₂ D)
    {K : Set P} (hfour : ∀ θ ∈ D, Four K (P₁ θ) (P₂ θ)) :
    ∃ (W : Finset (P × P)) (δ : ℝ),
      0 < δ ∧
      (∀ ab ∈ W, ab.1 ∈ K ∧ ab.2 ∈ K) ∧
      ∀ θ ∈ D, ∃ ab ∈ W, ∀ p' q' a' b' : P,
        dist p' (P₁ θ) < δ → dist q' (P₂ θ) < δ →
        dist a' ab.1 < δ → dist b' ab.2 < δ →
        FourWitness p' q' a' b' := by
  by_cases hne : D.Nonempty
  · have hloc : ∀ θ : D, ∃ (a b : P) (δ : ℝ) (U : Set Θ),
        a ∈ K ∧ b ∈ K ∧ 0 < δ ∧ IsOpen U ∧ (θ : Θ) ∈ U ∧
        (∀ φ ∈ U ∩ D, dist (P₁ φ) (P₁ θ) < δ / 2 ∧ dist (P₂ φ) (P₂ θ) < δ / 2) ∧
        (∀ p' q' a' b' : P,
          dist p' (P₁ θ) < δ → dist q' (P₂ θ) < δ →
          dist a' a < δ → dist b' b < δ →
          FourWitness p' q' a' b') := by
      rintro ⟨θ, hθ⟩
      rcases hfour θ hθ with ⟨a, ha, b, hb, h1, h2, h3⟩
      obtain ⟨δ, hδ, hstab⟩ := fourWitness_stable_four_point ⟨h1, h2, h3⟩
      have hδ2 : 0 < δ / 2 := half_pos hδ
      have hnhds1 : ∀ᶠ φ in 𝓝[D] θ, dist (P₁ φ) (P₁ θ) < δ / 2 :=
        (hP₁ θ hθ).eventually (Metric.ball_mem_nhds (P₁ θ) hδ2)
      have hnhds2 : ∀ᶠ φ in 𝓝[D] θ, dist (P₂ φ) (P₂ θ) < δ / 2 :=
        (hP₂ θ hθ).eventually (Metric.ball_mem_nhds (P₂ θ) hδ2)
      obtain ⟨V, hVsub, hVopen, hθV⟩ :=
        mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hnhds1.and hnhds2))
      refine ⟨a, b, δ, V, ha, hb, hδ, hVopen, hθV, fun φ hφ => hVsub hφ.1 hφ.2, hstab⟩
    choose a_fn b_fn δ_fn U_fn ha_fn hb_fn hδ_fn hU_open hθ_U hU_close hstab_fn using hloc
    obtain ⟨t, ht_cov⟩ := hD.elim_finite_subcover U_fn hU_open (fun θ hθ =>
      mem_iUnion.mpr ⟨⟨θ, hθ⟩, hθ_U ⟨θ, hθ⟩⟩)
    have ht_ne : t.Nonempty := by
      rcases hne with ⟨θ₀, hθ₀⟩
      obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht_cov hθ₀)
      exact ⟨i, hi⟩
    set W : Finset (P × P) := t.image (fun i => (a_fn i, b_fn i))
    set δ : ℝ := t.inf' ht_ne (fun i => δ_fn i / 2)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr (fun i _ => half_pos (hδ_fn i))
    refine ⟨W, δ, hδ_pos, ?_, ?_⟩
    · intro ab hab
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hab
      exact ⟨ha_fn i, hb_fn i⟩
    · intro θ hθ
      obtain ⟨i, hi, hθU⟩ := mem_iUnion₂.mp (ht_cov hθ)
      refine ⟨(a_fn i, b_fn i), Finset.mem_image.mpr ⟨i, hi, rfl⟩, fun p' q' a' b' hdp hdq hda hdb => ?_⟩
      have hδ_le : δ ≤ δ_fn i / 2 := Finset.inf'_le (f := fun j => δ_fn j / 2) hi
      have hclose := hU_close i θ ⟨hθU, hθ⟩
      have hp' : dist p' (P₁ i) < δ_fn i := by
        have htri := dist_triangle p' (P₁ θ) (P₁ i)
        linarith [hclose.1]
      have hq' : dist q' (P₂ i) < δ_fn i := by
        have htri := dist_triangle q' (P₂ θ) (P₂ i)
        linarith [hclose.2]
      have ha' : dist a' (a_fn i) < δ_fn i :=
        lt_of_lt_of_le hda (hδ_le.trans (by linarith [hδ_fn i]))
      have hb' : dist b' (b_fn i) < δ_fn i :=
        lt_of_lt_of_le hdb (hδ_le.trans (by linarith [hδ_fn i]))
      exact hstab_fn i p' q' a' b' hp' hq' ha' hb'
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨∅, 1, zero_lt_one, fun _ h => (Finset.notMem_empty _ h).elim,
      fun _ h => (mem_empty_iff_false _ |>.mp h).elim⟩

/-- **紧参数域统一四点扰动定理（固定见证 `(a, b)` 版）**：
    适用于单个闭盒（如远离退化边界的 `unit_circle_cZ` 闭盒或 `four_ray` 闭盒）。 -/
theorem compact_uniform_four_fixed {Θ : Type*} [TopologicalSpace Θ]
    {D : Set Θ} (hD : IsCompact D)
    {P₁ P₂ : Θ → P} (hP₁ : ContinuousOn P₁ D) (hP₂ : ContinuousOn P₂ D)
    {a b : P} (hfour : ∀ θ ∈ D, FourWitness (P₁ θ) (P₂ θ) a b) :
    ∃ δ > 0, ∀ θ ∈ D, ∀ p' q' a' b' : P,
      dist p' (P₁ θ) < δ → dist q' (P₂ θ) < δ →
      dist a' a < δ → dist b' b < δ →
      FourWitness p' q' a' b' := by
  by_cases hne : D.Nonempty
  · have hloc : ∀ θ : D, ∃ (δ : ℝ) (U : Set Θ),
        0 < δ ∧ IsOpen U ∧ (θ : Θ) ∈ U ∧
        (∀ φ ∈ U ∩ D, dist (P₁ φ) (P₁ θ) < δ / 2 ∧ dist (P₂ φ) (P₂ θ) < δ / 2) ∧
        (∀ p' q' a' b' : P,
          dist p' (P₁ θ) < δ → dist q' (P₂ θ) < δ →
          dist a' a < δ → dist b' b < δ →
          FourWitness p' q' a' b') := by
      rintro ⟨θ, hθ⟩
      obtain ⟨δ, hδ, hstab⟩ := fourWitness_stable_four_point (hfour θ hθ)
      have hδ2 : 0 < δ / 2 := half_pos hδ
      have hnhds1 : ∀ᶠ φ in 𝓝[D] θ, dist (P₁ φ) (P₁ θ) < δ / 2 :=
        (hP₁ θ hθ).eventually (Metric.ball_mem_nhds (P₁ θ) hδ2)
      have hnhds2 : ∀ᶠ φ in 𝓝[D] θ, dist (P₂ φ) (P₂ θ) < δ / 2 :=
        (hP₂ θ hθ).eventually (Metric.ball_mem_nhds (P₂ θ) hδ2)
      obtain ⟨V, hVsub, hVopen, hθV⟩ :=
        mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp (hnhds1.and hnhds2))
      exact ⟨δ, V, hδ, hVopen, hθV, fun φ hφ => hVsub hφ.1 hφ.2, hstab⟩
    choose δ_fn U_fn hδ_fn hU_open hθ_U hU_close hstab_fn using hloc
    obtain ⟨t, ht_cov⟩ := hD.elim_finite_subcover U_fn hU_open (fun θ hθ =>
      mem_iUnion.mpr ⟨⟨θ, hθ⟩, hθ_U ⟨θ, hθ⟩⟩)
    have ht_ne : t.Nonempty := by
      rcases hne with ⟨θ₀, hθ₀⟩
      obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (ht_cov hθ₀)
      exact ⟨i, hi⟩
    set δ : ℝ := t.inf' ht_ne (fun i => δ_fn i / 2)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr (fun i _ => half_pos (hδ_fn i))
    refine ⟨δ, hδ_pos, fun θ hθ p' q' a' b' hdp hdq hda hdb => ?_⟩
    obtain ⟨i, hi, hθU⟩ := mem_iUnion₂.mp (ht_cov hθ)
    have hδ_le : δ ≤ δ_fn i / 2 := Finset.inf'_le (f := fun j => δ_fn j / 2) hi
    have hclose := hU_close i θ ⟨hθU, hθ⟩
    have hp' : dist p' (P₁ i) < δ_fn i := by
      have htri := dist_triangle p' (P₁ θ) (P₁ i)
      linarith [hclose.1]
    have hq' : dist q' (P₂ i) < δ_fn i := by
      have htri := dist_triangle q' (P₂ θ) (P₂ i)
      linarith [hclose.2]
    have ha' : dist a' a < δ_fn i := lt_of_lt_of_le hda (hδ_le.trans (by linarith [hδ_fn i]))
    have hb' : dist b' b < δ_fn i := lt_of_lt_of_le hdb (hδ_le.trans (by linarith [hδ_fn i]))
    exact hstab_fn i p' q' a' b' hp' hq' ha' hb'
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨1, zero_lt_one, fun _ h => (mem_empty_iff_false _ |>.mp h).elim⟩

/-- **紧参数域统一离散 `Four`（仅需 `Sample T K`）**：
    在紧参数域 `D` 上，只要连续曲线 `P₁, P₂` 处处满足 `Four K (P₁ θ) (P₂ θ)` 且 `Sample T K`，
    则存在**统一**扰动半径 `δ > 0` 与**统一**层数 `N`，使得对所有 `n ≥ N`、所有 `θ ∈ D`
    以及所有 `dist p' (P₁ θ) < δ, dist q' (P₂ θ) < δ`，同时成立 `Four ((T n).sites : Set P) p' q'`。 -/
theorem compact_uniform_four_of_sample {Θ : Type*} [TopologicalSpace Θ]
    {D : Set Θ} (hD : IsCompact D)
    {P₁ P₂ : Θ → P} (hP₁ : ContinuousOn P₁ D) (hP₂ : ContinuousOn P₂ D)
    {T : ℕ → Mesh} {K : Set P} (hsamp : Sample T K)
    (hfour : ∀ θ ∈ D, Four K (P₁ θ) (P₂ θ)) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ θ ∈ D, ∀ p' q' : P,
      dist p' (P₁ θ) < δ → dist q' (P₂ θ) < δ →
      Four ((T n).sites : Set P) p' q' := by
  obtain ⟨W, δ, hδ, hWK, hstab⟩ := compact_uniform_four_family hD hP₁ hP₂ hfour
  let Wpts : Finset P := W.image Prod.fst ∪ W.image Prod.snd
  have hWpts : (Wpts : Set P) ⊆ K := by
    intro w hw
    simp only [Wpts, Finset.coe_union, Finset.coe_image, mem_union, mem_image,
      Finset.mem_coe] at hw
    rcases hw with ⟨ab, hab, rfl⟩ | ⟨ab, hab, rfl⟩
    · exact (hWK ab hab).1
    · exact (hWK ab hab).2
  obtain ⟨N, hN⟩ := finite_witness_simultaneous_approx_of_sample hsamp hWpts hδ
  refine ⟨δ, hδ, N, fun n hn θ hθ p' q' hdp hdq => ?_⟩
  obtain ⟨ab, hab, hfw⟩ := hstab θ hθ
  have ha_mem : ab.1 ∈ Wpts := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨ab, hab, rfl⟩)
  have hb_mem : ab.2 ∈ Wpts := Finset.mem_union_right _ (Finset.mem_image.mpr ⟨ab, hab, rfl⟩)
  obtain ⟨a', ha', hda⟩ := hN n hn ab.1 ha_mem
  obtain ⟨b', hb', hdb⟩ := hN n hn ab.2 hb_mem
  exact (hfw p' q' a' b' hdp hdq hda hdb).toFour ha' hb'

/-- **紧参数域统一离散 `Four`（`SiteApprox K` 版）**。 -/
theorem compact_uniform_four_of_siteApprox {Θ : Type*} [TopologicalSpace Θ]
    {D : Set Θ} (hD : IsCompact D)
    {P₁ P₂ : Θ → P} (hP₁ : ContinuousOn P₁ D) (hP₂ : ContinuousOn P₂ D)
    {K : Set P} (A : SiteApprox K)
    (hfour : ∀ θ ∈ D, Four K (P₁ θ) (P₂ θ)) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ θ ∈ D, ∀ p' q' : P,
      dist p' (P₁ θ) < δ → dist q' (P₂ θ) < δ →
      Four (A.sites n : Set P) p' q' := by
  obtain ⟨W, δ, hδ, hWK, hstab⟩ := compact_uniform_four_family hD hP₁ hP₂ hfour
  obtain ⟨N, hN⟩ := siteApprox_simultaneous_approx A hδ
  refine ⟨δ, hδ, N, fun n hn θ hθ p' q' hdp hdq => ?_⟩
  obtain ⟨ab, hab, hfw⟩ := hstab θ hθ
  obtain ⟨a', ha', hda⟩ := hN n hn ab.1 (hWK ab hab).1
  obtain ⟨b', hb', hdb⟩ := hN n hn ab.2 (hWK ab hab).2
  exact (hfw p' q' a' b' hdp hdq hda hdb).toFour ha' hb'

/-- **有限紧盒覆盖的全局统一离散 `Four`**：
    将有限个紧子域 `D_k`（例如 `cxt0` 中 2,032 个远离 `v = 0` 的 `unit_circle_cZ` 闭盒或 774 个 `four_ray` 闭盒）
    合并为单一紧域，给出全局统一的 `δ > 0` 与 `N`。 -/
theorem finite_compact_cover_uniform_four {Θ ι : Type*} [TopologicalSpace Θ]
    {I : Finset ι} {D : ι → Set Θ} (hD : ∀ i ∈ I, IsCompact (D i))
    {P₁ P₂ : Θ → P} (hP₁ : ContinuousOn P₁ (⋃ i ∈ I, D i))
    (hP₂ : ContinuousOn P₂ (⋃ i ∈ I, D i))
    {K : Set P} (A : SiteApprox K)
    {a b : ι → P}
    (ha : ∀ i ∈ I, a i ∈ K) (hb : ∀ i ∈ I, b i ∈ K)
    (hfour : ∀ i ∈ I, ∀ θ ∈ D i, FourWitness (P₁ θ) (P₂ θ) (a i) (b i)) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i ∈ I, ∀ θ ∈ D i, ∀ p' q' : P,
      dist p' (P₁ θ) < δ → dist q' (P₂ θ) < δ →
      Four (A.sites n : Set P) p' q' := by
  have hU : IsCompact (⋃ i ∈ I, D i) := I.isCompact_biUnion hD
  have hfourU : ∀ θ ∈ ⋃ i ∈ I, D i, Four K (P₁ θ) (P₂ θ) := by
    intro θ hθ
    obtain ⟨i, hi, hθi⟩ := mem_iUnion₂.mp hθ
    exact (hfour i hi θ hθi).toFour (ha i hi) (hb i hi)
  obtain ⟨δ, hδ, N, hN⟩ := compact_uniform_four_of_siteApprox hU hP₁ hP₂ A hfourU
  exact ⟨δ, hδ, N, fun n hn i hi θ hθi p' q' hdp hdq =>
    hN n hn θ (mem_iUnion₂.mpr ⟨i, hi, hθi⟩) p' q' hdp hdq⟩

/-! ## 第四部分：点态余量 vs 统一余量的严格区分 & 退化端点反例（不得偷用紧性！） -/

/-- **退化边界不可证定理（`v = 0` 底边）**：
    当 `p, q` 均在单位圆上（例如 `p = c(u), q = C = t0(0)`），且点集 `K` 位于单位圆外或圆周上
    （即单位圆内部为空：`∀ z ∈ K, 1 ≤ ‖z‖²`），则 `Four K p q` **数学上为假**。 -/
theorem not_four_on_empty_unit_circle {K : Set P} {p q : P}
    (hp : ‖p‖ ^ 2 = 1) (hq : ‖q‖ ^ 2 = 1)
    (hempty : ∀ z ∈ K, 1 ≤ ‖z‖ ^ 2) :
    ¬ Four K p q := by
  rintro ⟨a, ha, b, hb, h1, h2, h3⟩
  have ha1 : 0 ≤ ‖a‖ ^ 2 - 1 := sub_nonneg.mpr (hempty a ha)
  have hb1 : 0 ≤ ‖b‖ ^ 2 - 1 := sub_nonneg.mpr (hempty b hb)
  have hinc : inc p q a b =
      turn p q a * (‖b‖ ^ 2 - 1) - turn p q b * (‖a‖ ^ 2 - 1) := by
    unfold inc
    rw [hp, hq]
    ring
  have ht1 : 0 ≤ turn p q a * (‖b‖ ^ 2 - 1) := mul_nonneg h1.le hb1
  have ht2 : turn p q b * (‖a‖ ^ 2 - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2.le ha1
  linarith

/-- **反例 1（点态余量处处为正，但靠近退化端点 `t → 0⁺` 无统一正余量下界）**：
    设 `p, o, a, b` 在单位圆上，`V` 指向圆外（`0 < ⟪o, V⟫`），且在退化端点 `o` 处三定向严格非零
    （`turn p o a > 0, turn p o b < 0, turn p a b < 0`）。则：
    1. 存在 `t₀ > 0` 使对所有 `t ∈ (0, t₀]`，点态严格余量 `fourMargin p (o + t • V) a b > 0`；
    2. 然而当 `t → 0⁺` 时，`inc p (o + t • V) a b → 0`，故对任意 `t₁ > 0` **不存在**统一正下界 `m₀ > 0`
       满足 `∀ t ∈ (0, t₁], m₀ ≤ fourMargin p (o + t • V) a b`。 -/
theorem unit_circle_pointwise_pos_but_no_uniform_margin {p o V a b : P}
    (hp : ‖p‖ ^ 2 = 1) (ho : ‖o‖ ^ 2 = 1) (ha : ‖a‖ ^ 2 = 1) (hb : ‖b‖ ^ 2 = 1)
    (hdot : 0 < ⟪o, V⟫)
    (hleft0 : 0 < turn p o a) (hright0 : turn p o b < 0) (horient : turn p a b < 0) :
    (∃ t₀ : ℝ, 0 < t₀ ∧ ∀ t ∈ Ioc 0 t₀, 0 < fourMargin p (o + t • V) a b) ∧
    (∀ t₁ : ℝ, 0 < t₁ → ¬ ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ t ∈ Ioc 0 t₁, m₀ ≤ fourMargin p (o + t • V) a b) := by
  have hq_cont : Continuous (fun t : ℝ => o + t • V) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h1_cont : Continuous (fun t : ℝ => turn p (o + t • V) a) :=
    continuousOn_univ.mp (continuousOn_turn_const continuousOn_const hq_cont.continuousOn a)
  have h2_cont : Continuous (fun t : ℝ => turn p (o + t • V) b) :=
    continuousOn_univ.mp (continuousOn_turn_const continuousOn_const hq_cont.continuousOn b)
  constructor
  · have h1_ev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < turn p (o + t • V) a :=
      (h1_cont.tendsto 0).eventually (Ioi_mem_nhds (by simpa using hleft0))
    have h2_ev : ∀ᶠ t in 𝓝 (0 : ℝ), turn p (o + t • V) b < 0 :=
      (h2_cont.tendsto 0).eventually (Iio_mem_nhds (by simpa using hright0))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (h1_ev.and h2_ev)
    refine ⟨ε / 2, half_pos hε, fun t ht => ?_⟩
    have hdist : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]
      linarith [ht.2]
    have hsigns := hball hdist
    have hq_out : 1 < ‖o + t • V‖ ^ 2 := norm_sq_gt_one_of_inner_pos ho ht.1 hdot
    have hinc_neg : inc p (o + t • V) a b < 0 := by
      rw [inc_unit_circle hp ha hb]
      exact mul_neg_of_neg_of_pos horient (by linarith)
    exact fourWitness_iff_margin_pos.mp ⟨hsigns.1, hsigns.2, hinc_neg⟩
  · intro t₁ ht₁ ⟨m₀, hm₀, hunif⟩
    have hinc_cont : Continuous (fun t : ℝ => -inc p (o + t • V) a b) :=
      (continuousOn_univ.mp (continuousOn_inc_const continuousOn_const hq_cont.continuousOn a b)).neg
    have hinc_lim : Tendsto (fun t : ℝ => -inc p (o + t • V) a b) (𝓝 0) (𝓝 0) := by
      have h0 : -inc p (o + (0 : ℝ) • V) a b = 0 := by
        simp only [zero_smul, add_zero, inc_unit_circle hp ha hb, ho, sub_self, mul_zero, neg_zero]
      have ht := hinc_cont.tendsto 0
      rwa [h0] at ht
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hinc_lim.eventually (Iio_mem_nhds hm₀))
    set t : ℝ := min t₁ (ε / 2)
    have ht_pos : 0 < t := lt_min ht₁ (half_pos hε)
    have ht_mem : t ∈ Ioc 0 t₁ := ⟨ht_pos, min_le_left _ _⟩
    have hdist : dist t 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      have : t ≤ ε / 2 := min_le_right _ _
      linarith
    have hlt : -inc p (o + t • V) a b < m₀ := hball hdist
    have hge : m₀ ≤ -inc p (o + t • V) a b :=
      (hunif t ht_mem).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith

/-- **反例 2（靠近退化端点 `t → 0⁺` 时，不存在一般不保圆统一扰动半径 `δ > 0`）**：
    只要 `p, o, a, b` 在单位圆上且 `turn p o b < 0`，则对**任意** `δ > 0` 与**任意** `t₁ > 0`，
    都存在 `t ∈ (0, t₁]` 与满足 `dist a' a < δ` 且落于单位圆外部（`1 < ‖a'‖²`）的外扩扰动点
    `a' = (1 + ρ) • a`，使得 `0 < inc p (o + t • V) a' b`，从而 `¬ FourWitness p (o + t • V) a' b`。
    这严格证明：在 `c × t0` 触碰 `v = 0` 的 42 个叶盒上，**不得偷用紧性**宣称存在统一不保圆扰动半径！ -/
theorem no_uniform_general_perturb_near_v0 {p o V a b : P}
    (hp : ‖p‖ ^ 2 = 1) (ho : ‖o‖ ^ 2 = 1) (ha : ‖a‖ ^ 2 = 1) (hb : ‖b‖ ^ 2 = 1)
    (hright0 : turn p o b < 0) :
    ∀ δ : ℝ, 0 < δ → ∀ t₁ : ℝ, 0 < t₁ →
      ∃ t ∈ Ioc 0 t₁, ∃ a' : P,
        dist a' a < δ ∧ 1 < ‖a'‖ ^ 2 ∧ 0 < inc p (o + t • V) a' b ∧
        ¬ FourWitness p (o + t • V) a' b := by
  intro δ hδ t₁ ht₁
  have hna : ‖a‖ = 1 := by nlinarith [norm_nonneg a]
  set ρ : ℝ := δ / 2
  have hρ_pos : 0 < ρ := half_pos hδ
  have hρ_lt : ρ < δ := by dsimp only [ρ]; linarith
  set a' : P := (1 + ρ) • a
  have hdist_a' : dist a' a < δ := by
    rw [dist_eq_norm]
    have hsub : a' - a = ρ • a := by simp only [a', add_smul, one_smul]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, hna, mul_one]
    exact hρ_lt
  have hna'_gt : 1 < ‖a'‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith), mul_pow, ha, mul_one]
    nlinarith
  have hinc0_pos : 0 < inc p o a' b := by
    have hinc0 : inc p o a' b = (-turn p o b) * (‖a'‖ ^ 2 - 1) := by
      unfold inc
      rw [hp, ho, hb]
      ring
    rw [hinc0]
    exact mul_pos (by linarith) (by linarith)
  have hq_cont : Continuous (fun t : ℝ => o + t • V) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hinc_cont : Continuous (fun t : ℝ => inc p (o + t • V) a' b) :=
    continuousOn_univ.mp (continuousOn_inc_const continuousOn_const hq_cont.continuousOn a' b)
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < inc p (o + t • V) a' b :=
    (hinc_cont.tendsto 0).eventually (Ioi_mem_nhds (by simpa using hinc0_pos))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set t : ℝ := min t₁ (ε / 2)
  have ht_pos : 0 < t := lt_min ht₁ (half_pos hε)
  have hdist_t : dist t 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    have : t ≤ ε / 2 := min_le_right _ _
    linarith
  have hpos_t : 0 < inc p (o + t • V) a' b := hball hdist_t
  refine ⟨t, ⟨ht_pos, min_le_left _ _⟩, a', hdist_a', hna'_gt, hpos_t, ?_⟩
  intro hfw
  linarith [hfw.2.2]

/-- **反例 3（有限射线截断在退化角点处无统一层数）**：
    对固定有限截断层 `n`，标准 `1/1.18` 几何射线截断 `R.trunc n` 中的所有非基点距基点至少 `rad * (1/1.18)^n > 0`；
    故当 `max s t` 足够小时，固定有限层 `n` 中没有任何射线点能落入 `wide_c_wedge` 所需的 `[0.22 * max s t, 0.30 * max s t]` 带，
    必须严格区分“对每点 `(s, t)` 的点态截断层 `N(s, t)`”与“在远离角点紧域 `max s t ≥ η > 0` 上的统一截断层 `N(η)`”。 -/
theorem ray_trunc_min_pos_dist {base dir : P} {rad : ℝ}
    (hrad : 0 < rad) (hdir : ‖dir‖ = 1) (n : ℕ) :
    ∀ w ∈ (GeoRay.ofDecay118 base dir rad hrad.le).trunc n,
      w = base ∨ rad * (1 / 1.18 : ℝ) ^ n ≤ dist w base := by
  intro w hw
  rw [GeoRay.trunc, Finset.mem_insert] at hw
  rcases hw with rfl | hw
  · exact Or.inl rfl
  · right
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    have hi_lt : i < n := Finset.mem_range.mp hi
    change rad * (1 / 1.18 : ℝ) ^ n ≤
      dist ((GeoRay.ofDecay118 base dir rad hrad.le).pt i)
        (GeoRay.ofDecay118 base dir rad hrad.le).base
    rw [GeoRay.dist_pt_base]
    simp only [GeoRay.ofDecay118, hdir, mul_one]
    have hpow : (1 / 1.18 : ℝ) ^ n ≤ (1 / 1.18 : ℝ) ^ i :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hi_lt.le
    exact mul_le_mul_of_nonneg_left hpow hrad.le

/-! ## 第五部分：保单位圆扰动的统一稳定性（合法跨越 `v → 0⁺` 的严格途径） -/

/-- 保单位圆三定向严格谓词（不含在 `v = 0` 处退化的 `‖q‖² - 1` 因子）。 -/
def UnitCircleTurnWitness (p q a b : P) : Prop :=
  0 < turn p q a ∧ turn p q b < 0 ∧ turn p a b < 0

/-- 三定向余量：`min(turn p q a, -turn p q b, -turn p a b)`。 -/
def unitCircleTurnMargin (p q a b : P) : ℝ :=
  min (turn p q a) (min (-turn p q b) (-turn p a b))

theorem unitCircleTurnWitness_iff_margin_pos {p q a b : P} :
    UnitCircleTurnWitness p q a b ↔ 0 < unitCircleTurnMargin p q a b := by
  unfold UnitCircleTurnWitness unitCircleTurnMargin
  simp only [lt_min_iff, Left.neg_pos_iff]

theorem continuous_unitCircleTurnMargin :
    Continuous (fun x : P × P × P × P => unitCircleTurnMargin x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  unfold unitCircleTurnMargin
  have hp : Continuous (fun x : P × P × P × P => x.1) := continuous_fst
  have hq : Continuous (fun x : P × P × P × P => x.2.1) := continuous_fst.comp continuous_snd
  have ha : Continuous (fun x : P × P × P × P => x.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp continuous_snd)
  have hb : Continuous (fun x : P × P × P × P => x.2.2.2) :=
    continuous_snd.comp (continuous_snd.comp continuous_snd)
  have ht1 := continuous_turn.comp (hp.prodMk (hq.prodMk ha))
  have ht2 := continuous_turn.comp (hp.prodMk (hq.prodMk hb))
  have ht3 := continuous_turn.comp (hp.prodMk (ha.prodMk hb))
  exact ht1.min (ht2.neg.min ht3.neg)

/-- 显式定量保圆三定向扰动界（无需 `1 < ‖q‖²` 有统一正下界！）。 -/
theorem unitCircleTurnWitness_explicit_radius {p q a b : P} {R : ℝ}
    (hp : ‖p‖ ≤ R) (hq : ‖q‖ ≤ R) (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R)
    (h : UnitCircleTurnWitness p q a b) :
    let δ : ℝ := min 1 (unitCircleTurnMargin p q a b / (17 * (R + 1)))
    0 < δ ∧ ∀ p' q' a' b' : P,
      dist p' p ≤ δ → dist q' q ≤ δ → dist a' a ≤ δ → dist b' b ≤ δ →
      UnitCircleTurnWitness p' q' a' b' := by
  intro δ
  have hR : 0 ≤ R := (norm_nonneg p).trans hp
  have hm : 0 < unitCircleTurnMargin p q a b := unitCircleTurnWitness_iff_margin_pos.mp h
  have hden : 0 < 17 * (R + 1) := by positivity
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hm hden)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ_div : δ ≤ unitCircleTurnMargin p q a b / (17 * (R + 1)) := min_le_right _ _
  have h17 : 17 * (R + 1) * δ ≤ unitCircleTurnMargin p q a b := by
    have := (le_div_iff₀ hden).mp hδ_div
    linarith
  have hm1 : unitCircleTurnMargin p q a b ≤ turn p q a := min_le_left _ _
  have hm2 : unitCircleTurnMargin p q a b ≤ -turn p q b := (min_le_right _ _).trans (min_le_left _ _)
  have hm3 : unitCircleTurnMargin p q a b ≤ -turn p a b := (min_le_right _ _).trans (min_le_right _ _)
  have h16 : 16 * (R + 1) * δ < unitCircleTurnMargin p q a b := by nlinarith
  refine ⟨hδ_pos, fun p' q' a' b' hdp hdq hda hdb => ?_⟩
  have ht1 := abs_turn_sub_le hδ_pos.le hδ1 hp hq ha hdp hdq hda
  have ht2 := abs_turn_sub_le hδ_pos.le hδ1 hp hq hb hdp hdq hdb
  have ht3 := abs_turn_sub_le hδ_pos.le hδ1 hp ha hb hdp hda hdb
  refine ⟨?_, ?_, ?_⟩
  · linarith [(abs_le.mp ht1).1]
  · linarith [(abs_le.mp ht2).2]
  · linarith [(abs_le.mp ht3).2]

/-- **保单位圆紧域统一扰动定理（合法跨越 `v = 0` 退化底边）**：
    若闭盒 `D`（**可以包含 `v = 0`**！）为紧集，`P₁, P₂` 在 `D` 上连续且满足
    `‖P₁ θ‖² = 1` 与 `UnitCircleTurnWitness (P₁ θ) (P₂ θ) a b`，则存在**统一半径 `δ > 0`**，
    使得对 `D` 中任意满足 `1 < ‖P₂ θ‖²`（即 `v > 0`）的点，以及任意**保持在单位圆上**的见证逼近
    `a', b'`（`‖a'‖² = 1, ‖b'‖² = 1, dist a' a < δ, dist b' b < δ`），
    **统一成立** `FourWitness (P₁ θ) (P₂ θ) a' b'`！ -/
theorem compact_uniform_on_circle_perturb {Θ : Type*} [TopologicalSpace Θ]
    {D : Set Θ} (hD : IsCompact D)
    {P₁ P₂ : Θ → P} (hP₁ : ContinuousOn P₁ D) (hP₂ : ContinuousOn P₂ D)
    (hP₁_circ : ∀ θ ∈ D, ‖P₁ θ‖ ^ 2 = 1)
    {a b : P} (hturn : ∀ θ ∈ D, UnitCircleTurnWitness (P₁ θ) (P₂ θ) a b) :
    ∃ δ > 0, ∀ θ ∈ D, 1 < ‖P₂ θ‖ ^ 2 →
      ∀ a' b' : P, ‖a'‖ ^ 2 = 1 → ‖b'‖ ^ 2 = 1 →
      dist a' a < δ → dist b' b < δ →
      FourWitness (P₁ θ) (P₂ θ) a' b' := by
  by_cases hne : D.Nonempty
  · have hcont : ContinuousOn (fun θ => unitCircleTurnMargin (P₁ θ) (P₂ θ) a b) D := by
      intro θ hθ
      exact (continuousOn_turn_const hP₁ hP₂ a θ hθ).min
        ((continuousOn_turn_const hP₁ hP₂ b θ hθ).neg.min
          (continuousOn_turn_pair_const hP₁ a b θ hθ).neg)
    obtain ⟨θ₀, hθ₀, hmin⟩ := hD.exists_isMinOn hne hcont
    set m₀ : ℝ := unitCircleTurnMargin (P₁ θ₀) (P₂ θ₀) a b
    have hm₀ : 0 < m₀ := unitCircleTurnWitness_iff_margin_pos.mp (hturn θ₀ hθ₀)
    have hP₂_bdd : ∃ M : ℝ, ∀ θ ∈ D, ‖P₂ θ‖ ≤ M := by
      obtain ⟨θ₁, hθ₁, hmax⟩ := hD.exists_isMaxOn hne hP₂.norm
      exact ⟨‖P₂ θ₁‖, fun θ hθ => hmax hθ⟩
    obtain ⟨M₂, hM₂⟩ := hP₂_bdd
    set R : ℝ := max 1 (max M₂ (max ‖a‖ ‖b‖))
    have hR_nonneg : 0 ≤ R := le_trans zero_le_one (le_max_left _ _)
    have hden : 0 < 17 * (R + 1) := by positivity
    set δ : ℝ := min 1 (m₀ / (17 * (R + 1)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hm₀ hden)
    refine ⟨δ, hδ_pos, fun θ hθ hq_out a' b' ha' hb' hda hdb => ?_⟩
    have hpR : ‖P₁ θ‖ ≤ R := by
      have h1 : ‖P₁ θ‖ = 1 := by nlinarith [hP₁_circ θ hθ, norm_nonneg (P₁ θ)]
      rw [h1]; exact le_max_left _ _
    have hqR : ‖P₂ θ‖ ≤ R := (hM₂ θ hθ).trans ((le_max_left _ _).trans (le_max_right _ _))
    have haR : ‖a‖ ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hbR : ‖b‖ ≤ R := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    obtain ⟨_, hstab⟩ := unitCircleTurnWitness_explicit_radius hpR hqR haR hbR (hturn θ hθ)
    have hm_le : m₀ ≤ unitCircleTurnMargin (P₁ θ) (P₂ θ) a b := hmin hθ
    have hδ_le : δ ≤ min 1 (unitCircleTurnMargin (P₁ θ) (P₂ θ) a b / (17 * (R + 1))) :=
      min_le_min_left 1 (div_le_div_of_nonneg_right hm_le hden.le)
    have htw := hstab (P₁ θ) (P₂ θ) a' b'
      (by simpa [dist_self] using hδ_pos.le.trans hδ_le)
      (by simpa [dist_self] using hδ_pos.le.trans hδ_le)
      (hda.le.trans hδ_le) (hdb.le.trans hδ_le)
    refine ⟨htw.1, htw.2.1, ?_⟩
    rw [inc_unit_circle (hP₁_circ θ hθ) ha' hb']
    exact mul_neg_of_neg_of_pos htw.2.2 (by linarith)
  · rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨1, zero_lt_one, fun _ h => (mem_empty_iff_false _ |>.mp h).elim⟩

/-! ## 第六部分：应用至 `cxt0` 的 57 个圆弧见证点 -/

/-- `Lean10A/cxt0_cert.json` 中全部 57 个圆弧见证参数在统一分母 `2^17 = 131072` 下的精确分子表（严格递增）。 -/
def cxt0ArcNumsArr : Array ℕ :=
  #[ 65312,  72768,  80000,  83616,  87232,  90848,  94464,  96272,  97856,  98080,
     99888, 101696, 103504, 105312, 107120, 108024, 108928, 109832, 110060, 110736,
    111640, 112544, 113448, 114128, 114352, 114806, 115256, 115484, 116160, 116162,
    116612, 116840, 117064, 117516, 117518, 117968, 118420, 118872, 118874, 119213,
    119324, 119552, 119776, 120228, 120680, 120906, 121132, 121358, 121584, 121810,
    122036, 122262, 122488, 122714, 122940, 123166, 123392 ]

theorem cxt0ArcNumsArr_size : cxt0ArcNumsArr.size = 57 := rfl

/-- 第 `i : Fin 57` 个圆弧见证参数在分母 `2^17 = 131072` 下的精确分子。 -/
def cxt0ArcNum17 (i : Fin 57) : ℕ :=
  cxt0ArcNumsArr[i.val]'(by rw [cxt0ArcNumsArr_size]; exact i.isLt)

/-- 第 `i : Fin 57` 个精确二进制有理圆弧参数 `u_wit i = cxt0ArcNum17 i / 2^17`。 -/
def cxt0ArcParam (i : Fin 57) : ℝ :=
  (cxt0ArcNum17 i : ℝ) / (2 : ℝ) ^ 17

/-- `cxt0` 的第 `i : Fin 57` 个圆弧见证点 `c(u_wit i)`。 -/
def cxt0ArcPoint (X : ℝ) (i : Fin 57) : P :=
  cArc X (cxt0ArcParam i)

/-- `cxt0` 的全部 57 个圆弧见证点组成的有限点集。 -/
def cxt0ArcFinset (X : ℝ) : Finset P :=
  Finset.univ.image (cxt0ArcPoint X)

private lemma cxt0ArcNum17_step :
    ∀ k : Fin 56, cxt0ArcNum17 ⟨k.val, by omega⟩ < cxt0ArcNum17 ⟨k.val + 1, by omega⟩ := by
  intro k
  fin_cases k <;> decide

/-- 57 个圆弧参数分子严格递增。 -/
theorem cxt0ArcNum17_strictMono : StrictMono cxt0ArcNum17 := by
  have hnat : ∀ (a b : ℕ) (ha : a < 57) (hb : b < 57), a < b →
      cxt0ArcNum17 ⟨a, ha⟩ < cxt0ArcNum17 ⟨b, hb⟩ := by
    intro a b ha hb hab
    induction b with
    | zero => omega
    | succ k ih =>
      by_cases h : a = k
      · subst h
        exact cxt0ArcNum17_step ⟨a, by omega⟩
      · have hak : a < k := by omega
        exact lt_trans (ih (by omega) hak) (cxt0ArcNum17_step ⟨k, by omega⟩)
  intro i j hij
  exact hnat i.val j.val i.isLt j.isLt hij

theorem cxt0ArcNum17_bounds (i : Fin 57) :
    65312 ≤ cxt0ArcNum17 i ∧ cxt0ArcNum17 i ≤ 123392 := by
  constructor
  · have h0 : (⟨0, by omega⟩ : Fin 57) ≤ i := Fin.zero_le i
    have hle := cxt0ArcNum17_strictMono.monotone h0
    simpa [cxt0ArcNum17, cxt0ArcNumsArr] using hle
  · have h56 : i ≤ (⟨56, by omega⟩ : Fin 57) := by
      change i.val ≤ 56; omega
    have hle := cxt0ArcNum17_strictMono.monotone h56
    simpa [cxt0ArcNum17, cxt0ArcNumsArr] using hle

theorem cxt0ArcParam_strictMono : StrictMono cxt0ArcParam := by
  intro i j hij
  unfold cxt0ArcParam
  exact div_lt_div_of_pos_right (Nat.cast_lt.mpr (cxt0ArcNum17_strictMono hij)) (by positivity)

theorem cxt0ArcParam_bounds (i : Fin 57) :
    (2041 : ℝ) / 4096 ≤ cxt0ArcParam i ∧ cxt0ArcParam i ≤ (241 : ℝ) / 256 := by
  obtain ⟨hlo, hhi⟩ := cxt0ArcNum17_bounds i
  have hlo' : (65312 : ℝ) ≤ (cxt0ArcNum17 i : ℝ) := by exact_mod_cast hlo
  have hhi' : (cxt0ArcNum17 i : ℝ) ≤ (123392 : ℝ) := by exact_mod_cast hhi
  unfold cxt0ArcParam
  constructor <;> linarith

theorem cxt0ArcParam_mem_Ioo (i : Fin 57) : cxt0ArcParam i ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hlo, hhi⟩ := cxt0ArcParam_bounds i
  exact ⟨by linarith, by linarith⟩

theorem cxt0ArcPoint_norm_sq (X : ℝ) (i : Fin 57) : ‖cxt0ArcPoint X i‖ ^ 2 = 1 :=
  norm_cArc_sq X (cxt0ArcParam i)

/-- **精确二进网格成员性**：对一切 `n ≥ 17`，57 个圆弧见证参数全部精确落在 `dyadicGrid 0 1 n` 中。 -/
theorem cxt0ArcParam_mem_dyadicGrid (i : Fin 57) {n : ℕ} (hn : 17 ≤ n) :
    cxt0ArcParam i ∈ dyadicGrid 0 1 n := by
  have h17 : cxt0ArcParam i ∈ dyadicGrid 0 1 17 := by
    obtain ⟨_, hhi⟩ := cxt0ArcNum17_bounds i
    refine Finset.mem_image.mpr ⟨cxt0ArcNum17 i, Finset.mem_range.mpr (by omega), ?_⟩
    unfold dyadicPt cxt0ArcParam
    ring
  exact dyadicGrid_mono 0 1 hn h17

/-- **57 个圆弧见证点精确落于 `n ≥ 17` 的二进圆弧采样集**。 -/
theorem cxt0ArcFinset_subset_dyadicArc (X : ℝ) {n : ℕ} (hn : 17 ≤ n) :
    cxt0ArcFinset X ⊆ (dyadicGrid 0 1 n).image (cArc X) := by
  intro p hp
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  exact Finset.mem_image.mpr ⟨cxt0ArcParam i, cxt0ArcParam_mem_dyadicGrid i hn, rfl⟩

/-- 圆弧参数化 `cArc X` 在 `[0, 1]` 上的单射性（当 `0 < X ≤ 0.74`，因为 `2X < π`）。 -/
theorem cArc_injOn_Icc {X : ℝ} (hX_pos : 0 < X) (hX_hi : X ≤ 0.74) :
    InjOn (cArc X) (Icc 0 1) := by
  intro u hu v hv heq
  have hy : (cArc X u) 1 = (cArc X v) 1 := congrArg (fun r : P => r 1) heq
  simp only [cArc, Matrix.cons_val_one, Real.sin_pi_div_two_sub] at hy
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have hu_mem : 2 * X * u ∈ Icc 0 Real.pi := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
  have hv_mem : 2 * X * v ∈ Icc 0 Real.pi := ⟨by nlinarith [hv.1], by nlinarith [hv.2]⟩
  have h2eq : 2 * X * u = 2 * X * v := Real.injOn_cos hu_mem hv_mem hy
  have h2X : 2 * X ≠ 0 := by linarith
  exact mul_left_cancel₀ h2X h2eq

/-- 当 `0 < X ≤ 0.74` 时，`cxt0ArcFinset X` 确为 57 个互异平面点。 -/
theorem cxt0ArcFinset_card {X : ℝ} (hX_pos : 0 < X) (hX_hi : X ≤ 0.74) :
    (cxt0ArcFinset X).card = 57 := by
  unfold cxt0ArcFinset
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have hu := cxt0ArcParam_mem_Ioo i
    have hv := cxt0ArcParam_mem_Ioo j
    have heq := cArc_injOn_Icc hX_pos hX_hi ⟨hu.1.le, hu.2.le⟩ ⟨hv.1.le, hv.2.le⟩ hij
    exact cxt0ArcParam_strictMono.injective heq

/-- 圆弧 `cArc X` 关于参数 `u` 连续。 -/
theorem continuous_cArc (X : ℝ) : Continuous (cArc X) := by
  have h0 : Continuous (fun u : ℝ => cArc X u 0) := by
    change Continuous (fun u : ℝ => Real.cos (Real.pi / 2 - 2 * X * u))
    exact Real.continuous_cos.comp (continuous_const.sub (continuous_const.mul continuous_id))
  have h1 : Continuous (fun u : ℝ => cArc X u 1) := by
    change Continuous (fun u : ℝ => Real.sin (Real.pi / 2 - 2 * X * u))
    exact Real.continuous_sin.comp (continuous_const.sub (continuous_const.mul continuous_id))
  have heq : cArc X = fun u => WithLp.toLp 2 (fun i : Fin 2 => cArc X u i) := by
    funext u
    apply PiLp.ext
    intro i
    rfl
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i
  · exact h0
  · exact h1

/-! ### `cxt0` 57 圆弧点的三层离散化应用定理 -/

/-- **应用 1（精确二进网格 `n ≥ 17` 零误差继承）**：
    只要第 `n` 层有限站点集包含 `zCorner` 与 `(dyadicGrid 0 1 n).image (cArc X)`，
    则对一切 `n ≥ 17`、全部 57 个圆弧见证索引 `i : Fin 57` 以及任意 `t > 0`（无论多靠近退化底边 `v = 0`！），
    `cxt0_unit_circle_four` 自动在有限站点集 `S n` 上零扰动成立。 -/
theorem cxt0_57_exact_dyadic_four {S : ℕ → Finset P} {V : P} {X u t : ℝ} (i : Fin 57)
    (hsub : ∀ n, (dyadicGrid 0 1 n).image (cArc X) ⊆ S n)
    (hz : ∀ n, zCorner ∈ S n)
    (ht : 0 < t) (hdot : 0 < ⟪cCorner X, V⟫)
    (hleft : 0 < turn (cArc X u) (cCorner X + t • V) (cxt0ArcPoint X i))
    (hright : turn (cArc X u) (cCorner X + t • V) zCorner < 0)
    (horient : turn (cArc X u) (cxt0ArcPoint X i) zCorner < 0) :
    ∀ n ≥ 17, Four (S n : Set P) (cArc X u) (cCorner X + t • V) := by
  intro n hn
  have haK : cArc X (cxt0ArcParam i) ∈ (S n : Set P) := by
    have hmem : cxt0ArcPoint X i ∈ cxt0ArcFinset X := Finset.mem_image_of_mem _ (Finset.mem_univ i)
    exact Finset.mem_coe.mpr (hsub n (cxt0ArcFinset_subset_dyadicArc X hn hmem))
  have hzK : zCorner ∈ (S n : Set P) := Finset.mem_coe.mpr (hz n)
  exact cxt0_unit_circle_four haK hzK ht hdot hleft hright horient

/-- **应用 2（任意保圆弧离散采样网在含 `v = 0` 闭盒上的统一逼近）**：
    即使采样点集 `arcSites n` 不是精确二进网格（不要求精确命中 `2^17` 分点），只要：
    1. 所有采样点均保持在单位圆上（`∀ a' ∈ arcSites n, ‖a'‖² = 1`）；
    2. 对 57 个圆弧点有趋零逼近（`∀ i, ∃ a' ∈ arcSites n, dist a' (cxt0ArcPoint X i) ≤ ε n` 且 `ε n → 0`）；
    3. 对有限个紧闭盒 `D k ⊆ ℝ × ℝ`（**可包含触碰 `v = 0` 的 42 个退化底边盒！**），每盒用某个
       `idx k : Fin 57` 与 `zCorner` 在整个闭盒 `D k` 上满足 `UnitCircleTurnWitness`；
    则存在**单一统一层数 `N`**（不依赖 `v > 0` 多小！），使对所有 `n ≥ N`、所有盒 `k ∈ I`
    以及所有满足 `1 < ‖γ v‖²` 的 `(u, v) ∈ D k`，同时成立
    `Four (insert zCorner (arcSites n) : Set P) (cArc X u) (γ v)`！ -/
theorem cxt0_57_on_circle_uniform_four {ι : Type*} {I : Finset ι}
    {D : ι → Set (ℝ × ℝ)} (hD : ∀ k ∈ I, IsCompact (D k))
    {X : ℝ} {γ : ℝ → P}
    (hγ : ∀ k ∈ I, ContinuousOn (fun uv : ℝ × ℝ => γ uv.2) (D k))
    (idx : ι → Fin 57)
    (hturn : ∀ k ∈ I, ∀ uv ∈ D k,
      UnitCircleTurnWitness (cArc X uv.1) (γ uv.2) (cxt0ArcPoint X (idx k)) zCorner)
    {arcSites : ℕ → Finset P} {ε : ℕ → ℝ}
    (hon_circ : ∀ n, ∀ a' ∈ arcSites n, ‖a'‖ ^ 2 = 1)
    (happrox : ∀ n, ∀ i : Fin 57, ∃ a' ∈ arcSites n, dist a' (cxt0ArcPoint X i) ≤ ε n)
    (hε : Tendsto ε atTop (𝓝 0)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k ∈ I, ∀ uv ∈ D k, 1 < ‖γ uv.2‖ ^ 2 →
      Four ((insert zCorner (arcSites n) : Finset P) : Set P) (cArc X uv.1) (γ uv.2) := by
  have hP1 : ∀ k ∈ I, ContinuousOn (fun uv : ℝ × ℝ => cArc X uv.1) (D k) := fun _ _ =>
    ((continuous_cArc X).comp continuous_fst).continuousOn
  have hbox : ∀ k : ι, ∃ δ > 0, k ∈ I →
      ∀ uv ∈ D k, 1 < ‖γ uv.2‖ ^ 2 →
        ∀ a' b' : P, ‖a'‖ ^ 2 = 1 → ‖b'‖ ^ 2 = 1 →
        dist a' (cxt0ArcPoint X (idx k)) < δ → dist b' zCorner < δ →
        FourWitness (cArc X uv.1) (γ uv.2) a' b' := by
    intro k
    by_cases hk : k ∈ I
    · obtain ⟨δ, hδ, hstab⟩ := compact_uniform_on_circle_perturb (hD k hk) (hP1 k hk) (hγ k hk)
        (fun uv _ => norm_cArc_sq X uv.1) (hturn k hk)
      exact ⟨δ, hδ, fun _ => hstab⟩
    · exact ⟨1, zero_lt_one, fun h => (hk h).elim⟩
  choose δ_fn hδ_pos hδ_prop using hbox
  by_cases hne : I.Nonempty
  · set δ : ℝ := I.inf' hne δ_fn
    have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr (fun k _ => hδ_pos k)
    obtain ⟨N, hN⟩ := (hε.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
    refine ⟨N, fun n hn k hk uv huv hq_out => ?_⟩
    obtain ⟨a', ha', hda⟩ := happrox n (idx k)
    have hδ_le : δ ≤ δ_fn k := Finset.inf'_le (f := δ_fn) hk
    have hda_lt : dist a' (cxt0ArcPoint X (idx k)) < δ_fn k :=
      lt_of_le_of_lt hda (lt_of_lt_of_le (hN n hn) hδ_le)
    have hdb_lt : dist zCorner zCorner < δ_fn k := by simpa [dist_self] using hδ_pos k
    have hfw := hδ_prop k hk uv huv hq_out a' zCorner (hon_circ n a' ha') norm_zCorner_sq
      hda_lt hdb_lt
    exact hfw.toFour (Finset.mem_coe.mpr (Finset.mem_insert_of_mem ha'))
      (Finset.mem_coe.mpr (Finset.mem_insert_self _ _))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨0, fun _ _ _ h => (Finset.notMem_empty _ h).elim⟩

/-- **应用 3a（一般不保圆 `SiteApprox K` 在远离 `v = 0` 的紧闭盒族上的统一离散化）**：
    对 `cxt0_cert.json` 中全部严格远离 `v = 0` 的紧闭盒（例如 2,032 个满足 `v₀ ≥ 1/256` 的
    `unit_circle_cZ` 闭盒），即使 `A : SiteApprox K` **不保持采样点在单位圆上**，
    只要 `cxt0ArcFinset X ⊆ K` 且 `zCorner ∈ K`，依然存在**全局统一扰动半径 `δ > 0`** 与
    **全局统一层数 `N`**，使对所有 `n ≥ N`、所有盒内点 `(u, v)` 及所有 `δ`-邻近端点 `p', q'`，
    同时成立 `Four (A.sites n : Set P) p' q'`！ -/
theorem cxt0_57_general_compact_uniform_four {ι : Type*} {I : Finset ι}
    {D : ι → Set (ℝ × ℝ)} (hD : ∀ k ∈ I, IsCompact (D k))
    {X : ℝ} {γ : ℝ → P}
    (hγ : ContinuousOn (fun uv : ℝ × ℝ => γ uv.2) (⋃ k ∈ I, D k))
    {K : Set P} (A : SiteApprox K)
    (h57K : (cxt0ArcFinset X : Set P) ⊆ K) (hzK : zCorner ∈ K)
    (idx : ι → Fin 57)
    (hout : ∀ k ∈ I, ∀ uv ∈ D k, 1 < ‖γ uv.2‖ ^ 2)
    (hturn : ∀ k ∈ I, ∀ uv ∈ D k,
      UnitCircleTurnWitness (cArc X uv.1) (γ uv.2) (cxt0ArcPoint X (idx k)) zCorner) :
    ∃ δ > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ k ∈ I, ∀ uv ∈ D k, ∀ p' q' : P,
      dist p' (cArc X uv.1) < δ → dist q' (γ uv.2) < δ →
      Four (A.sites n : Set P) p' q' := by
  have hP1 : ContinuousOn (fun uv : ℝ × ℝ => cArc X uv.1) (⋃ k ∈ I, D k) :=
    ((continuous_cArc X).comp continuous_fst).continuousOn
  have haK : ∀ k ∈ I, cxt0ArcPoint X (idx k) ∈ K := fun k _ =>
    h57K (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ (idx k))))
  have hfour : ∀ k ∈ I, ∀ uv ∈ D k,
      FourWitness (cArc X uv.1) (γ uv.2) (cxt0ArcPoint X (idx k)) zCorner := by
    intro k hk uv huv
    have htw := hturn k hk uv huv
    refine ⟨htw.1, htw.2.1, ?_⟩
    rw [inc_unit_circle (norm_cArc_sq X uv.1) (cxt0ArcPoint_norm_sq X (idx k)) norm_zCorner_sq]
    exact mul_neg_of_neg_of_pos htw.2.2 (by linarith [hout k hk uv huv])
  exact finite_compact_cover_uniform_four hD hP1 hγ A haK (fun _ _ => hzK) hfour

/-- **应用 3b（在触碰 `v = 0` 的 42 个叶盒上特化反例：禁止对不保圆扰动偷用紧性）**：
    对 `cxt0` 的任意 57 个圆弧点 `cxt0ArcPoint X i`，在退化端点 `C = cCorner X` 处，
    只要 `turn (cArc X u) (cCorner X) zCorner < 0`，则对任意 `δ > 0` 与任意 `t₁ > 0`，
    均存在 `t ∈ (0, t₁]` 与满足 `dist a' (cxt0ArcPoint X i) < δ` 且位于单位圆外（`1 < ‖a'‖²`）的扰动点 `a'`，
    使 `0 < inc (cArc X u) (cCorner X + t • V) a' zCorner`，严格破坏 `FourWitness`！ -/
theorem cxt0_57_no_uniform_general_perturb_near_v0 {X u : ℝ} {V : P} (i : Fin 57)
    (hright0 : turn (cArc X u) (cCorner X) zCorner < 0) :
    ∀ δ : ℝ, 0 < δ → ∀ t₁ : ℝ, 0 < t₁ →
      ∃ t ∈ Ioc 0 t₁, ∃ a' : P,
        dist a' (cxt0ArcPoint X i) < δ ∧ 1 < ‖a'‖ ^ 2 ∧
        0 < inc (cArc X u) (cCorner X + t • V) a' zCorner ∧
        ¬ FourWitness (cArc X u) (cCorner X + t • V) a' zCorner :=
  no_uniform_general_perturb_near_v0
    (norm_cArc_sq X u) (norm_cCorner_sq X) (cxt0ArcPoint_norm_sq X i) norm_zCorner_sq hright0

/-! ## 公理检查（全量 `#print axioms`） -/

#print axioms fourWitness_iff_margin_pos
#print axioms FourWitness.symm
#print axioms not_edge_of_four_sites
#print axioms continuous_turn
#print axioms continuous_inc
#print axioms continuous_fourMargin
#print axioms inc_lim
#print axioms isOpen_fourWitness
#print axioms abs_turn_le
#print axioms abs_turn_sub_le
#print axioms abs_inc_sub_le
#print axioms fourWitness_explicit_radius
#print axioms fourWitness_stable_four_point
#print axioms fourWitness_stable_witnesses
#print axioms four_stable_under_approx
#print axioms finite_witness_simultaneous_approx_of_pointwise
#print axioms finite_witness_simultaneous_approx_of_sample
#print axioms siteApprox_simultaneous_approx
#print axioms four_eventually_pointwise_of_siteApprox
#print axioms four_eventually_pointwise_of_sample
#print axioms finite_pairs_simultaneous_four_of_sample
#print axioms compact_uniform_fourMargin
#print axioms compact_uniform_four_family
#print axioms compact_uniform_four_fixed
#print axioms compact_uniform_four_of_sample
#print axioms compact_uniform_four_of_siteApprox
#print axioms finite_compact_cover_uniform_four
#print axioms not_four_on_empty_unit_circle
#print axioms unit_circle_pointwise_pos_but_no_uniform_margin
#print axioms no_uniform_general_perturb_near_v0
#print axioms ray_trunc_min_pos_dist
#print axioms unitCircleTurnWitness_explicit_radius
#print axioms compact_uniform_on_circle_perturb
#print axioms cxt0ArcNum17_strictMono
#print axioms cxt0ArcNum17_bounds
#print axioms cxt0ArcParam_strictMono
#print axioms cxt0ArcParam_bounds
#print axioms cxt0ArcParam_mem_Ioo
#print axioms cxt0ArcPoint_norm_sq
#print axioms cxt0ArcParam_mem_dyadicGrid
#print axioms cxt0ArcFinset_subset_dyadicArc
#print axioms cArc_injOn_Icc
#print axioms cxt0ArcFinset_card
#print axioms continuous_cArc
#print axioms cxt0_57_exact_dyadic_four
#print axioms cxt0_57_on_circle_uniform_four
#print axioms cxt0_57_general_compact_uniform_four
#print axioms cxt0_57_no_uniform_general_perturb_near_v0

end
end DT
