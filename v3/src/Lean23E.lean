import Mixed22

open Real Set Filter Topology DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open scoped RealInnerProductSpace Classical

namespace DT.Lean23E

/-! ## 0. 可计算整数缩放表与分块判定 -/

def checkRange (zs : List ℤ) (lo hi : ℕ) : Bool :=
  (List.range (hi - lo)).all fun k =>
    let i := lo + k
    let a := zs.getD i 0
    let b := zs.getD (i + 1) 0
    Nat.ble a.natAbs (10 ^ 18) &&
    (if Nat.blt i 45 then Nat.ble (118 * a - 100 * b).natAbs (18 * 10 ^ 18) else true)

lemma checkRange_spec {zs : List ℤ} {lo hi : ℕ} (h : checkRange zs lo hi = true)
    {i : ℕ} (hlo : lo ≤ i) (hhi : i < hi) :
    |zs.getD i 0| ≤ (10 ^ 18 : ℤ) ∧
    (i < 45 → |118 * zs.getD i 0 - 100 * zs.getD (i + 1) 0| ≤ 18 * (10 ^ 18 : ℤ)) := by
  have hk : i - lo ∈ List.range (hi - lo) := List.mem_range.mpr (by omega)
  have hmem := List.all_eq_true.mp h (i - lo) hk
  have heq : lo + (i - lo) = i := by omega
  simp only [heq, Bool.and_eq_true, Nat.ble_eq] at hmem
  refine ⟨?_, fun h45 => ?_⟩
  · have hnat : ((zs.getD i 0).natAbs : ℤ) ≤ ((10 ^ 18 : ℕ) : ℤ) := by exact_mod_cast hmem.1
    rw [← Int.abs_eq_natAbs] at hnat
    simpa using hnat
  · have hblt : Nat.blt i 45 = true := by simpa [Nat.blt_eq] using h45
    have h2 : (118 * zs.getD i 0 - 100 * zs.getD (i + 1) 0).natAbs ≤ 18 * 10 ^ 18 := by
      simpa [hblt, Nat.ble_eq] using hmem.2
    have hnat : ((118 * zs.getD i 0 - 100 * zs.getD (i + 1) 0).natAbs : ℤ) ≤ ((18 * 10 ^ 18 : ℕ) : ℤ) := by
      exact_mod_cast h2
    rw [← Int.abs_eq_natAbs] at hnat
    simpa using hnat

noncomputable section

/-! ## 1. 通用保护射线同列距离控制与 `Tiles` 定理 -/

/-- `guardRayPt` 任意两下标 `i ≤ j` 的精确距离。 -/
lemma guardRayPt_dist_pair (q : P) (θ : ℝ) {w ρ : ℝ} (hw : 0 < w) (hρ : 1 < ρ)
    {i j : ℕ} (hij : i ≤ j) :
    dist (guardRayPt q θ w ρ i) (guardRayPt q θ w ρ j) = w * ((ρ ^ i)⁻¹ - (ρ ^ j)⁻¹) := by
  have hρ_pos : 0 < ρ := by linarith
  have hdiff_nn : 0 ≤ (ρ ^ i)⁻¹ - (ρ ^ j)⁻¹ := by
    apply sub_nonneg.mpr
    exact inv_anti₀ (pow_pos hρ_pos i) (pow_le_pow_right₀ hρ.le hij)
  unfold guardRayPt
  rw [dist_eq_norm, show q + (w * (ρ ^ i)⁻¹) • unitVec θ - (q + (w * (ρ ^ j)⁻¹) • unitVec θ) =
      (w * ((ρ ^ i)⁻¹ - (ρ ^ j)⁻¹)) • unitVec θ by module]
  rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw.le hdiff_nn)]

/-- 利用相邻步不等式 `|ρ * σ i - σ (i + 1)| ≤ ρ - 1` 归纳控制任意下标对 `i ≤ j`。 -/
lemma ray_ratio_step {ρ : ℝ} (hρ : 1 < ρ) {σ : ℕ → ℝ}
    (hadj : ∀ i, |ρ * σ i - σ (i + 1)| ≤ ρ - 1) {i j : ℕ} (hij : i ≤ j) :
    |(ρ ^ j)⁻¹ * σ j - (ρ ^ i)⁻¹ * σ i| ≤ (ρ ^ i)⁻¹ - (ρ ^ j)⁻¹ := by
  have hρ_pos : 0 < ρ := by linarith
  induction j, hij using Nat.le_induction with
  | base =>
    simp
  | succ k hik ih =>
    have hstep_pos : 0 < (ρ ^ (k + 1))⁻¹ := inv_pos.mpr (pow_pos hρ_pos (k + 1))
    have hsplit : (ρ ^ (k + 1))⁻¹ * σ (k + 1) - (ρ ^ i)⁻¹ * σ i =
        ((ρ ^ k)⁻¹ * σ k - (ρ ^ i)⁻¹ * σ i) +
        ((ρ ^ (k + 1))⁻¹ * (σ (k + 1) - ρ * σ k)) := by
      rw [pow_succ, mul_inv_rev]
      field_simp [hρ_pos.ne']
      ring
    have hterm : |(ρ ^ (k + 1))⁻¹ * (σ (k + 1) - ρ * σ k)| ≤ (ρ ^ k)⁻¹ - (ρ ^ (k + 1))⁻¹ := by
      rw [abs_mul, abs_of_pos hstep_pos, abs_sub_comm]
      have hmul := mul_le_mul_of_nonneg_left (hadj k) hstep_pos.le
      refine hmul.trans_eq ?_
      rw [pow_succ, mul_inv_rev]
      field_simp [hρ_pos.ne']
    calc
      |(ρ ^ (k + 1))⁻¹ * σ (k + 1) - (ρ ^ i)⁻¹ * σ i|
          ≤ |(ρ ^ k)⁻¹ * σ k - (ρ ^ i)⁻¹ * σ i| +
            |(ρ ^ (k + 1))⁻¹ * (σ (k + 1) - ρ * σ k)| := by
            rw [hsplit]
            exact abs_add_le _ _
      _ ≤ ((ρ ^ i)⁻¹ - (ρ ^ k)⁻¹) + ((ρ ^ k)⁻¹ - (ρ ^ (k + 1))⁻¹) :=
            add_le_add ih hterm
      _ = (ρ ^ i)⁻¹ - (ρ ^ (k + 1))⁻¹ := by ring

/-- 良好斜率条件：有界 `|σ i| ≤ 1` 且满足公比 `1.18` 的相邻不等式。 -/
structure GoodSlope (σ : ℕ → ℝ) : Prop where
  abs_le : ∀ i, |σ i| ≤ 1
  adj_le : ∀ i, |1.18 * σ i - σ (i + 1)| ≤ 0.18

/-- 任意满足 `GoodSlope` 的射线 `ray q θ w σ` 上任意两点的标签差不超过欧氏距离。 -/
theorem ray_abs_label_sub_le_dist (q : Site) (θ : ℝ) {w : ℝ} (hw : 0 < w)
    {σ : ℕ → ℝ} (hσ : GoodSlope σ)
    {x y : Site} (hx : x ∈ ray q θ w σ) (hy : y ∈ ray q θ w σ) :
    |y.2 - x.2| ≤ dist x.1 y.1 := by
  have hρ : (1 : ℝ) < 1.18 := by norm_num
  have hbase : ∀ i : ℕ, |(guard q θ w σ i).2 - q.2| ≤ dist q.1 (guard q θ w σ i).1 := by
    intro i
    rw [dist_comm]
    change |q.2 + w * ((1.18 : ℝ) ^ i)⁻¹ * σ i - q.2| ≤ dist (guardRayPt q.1 θ w 1.18 i) q.1
    rw [guardRayPt_dist q.1 θ hw hρ i, add_sub_cancel_left, abs_mul, abs_of_pos]
    · exact mul_le_of_le_one_right
        (mul_nonneg hw.le (inv_nonneg.mpr (pow_nonneg (by norm_num) i))) (hσ.abs_le i)
    · exact mul_pos hw (inv_pos.mpr (pow_pos (by norm_num) i))
  have hpair_le : ∀ {i j : ℕ}, i ≤ j →
      |(guard q θ w σ j).2 - (guard q θ w σ i).2| ≤
      dist (guard q θ w σ i).1 (guard q θ w σ j).1 := by
    intro i j hij
    change |q.2 + w * ((1.18 : ℝ) ^ j)⁻¹ * σ j - (q.2 + w * ((1.18 : ℝ) ^ i)⁻¹ * σ i)| ≤
      dist (guardRayPt q.1 θ w 1.18 i) (guardRayPt q.1 θ w 1.18 j)
    rw [guardRayPt_dist_pair q.1 θ hw hρ hij]
    have hrew : q.2 + w * ((1.18 : ℝ) ^ j)⁻¹ * σ j - (q.2 + w * ((1.18 : ℝ) ^ i)⁻¹ * σ i) =
        w * (((1.18 : ℝ) ^ j)⁻¹ * σ j - ((1.18 : ℝ) ^ i)⁻¹ * σ i) := by ring
    rw [hrew, abs_mul, abs_of_pos hw]
    exact mul_le_mul_of_nonneg_left
      (ray_ratio_step hρ (by intro k; simpa [show (1.18 : ℝ) - 1 = 0.18 by norm_num] using hσ.adj_le k) hij)
      hw.le
  rcases hx with rfl | ⟨i, rfl⟩
  · rcases hy with rfl | ⟨j, rfl⟩
    · simp
    · exact hbase j
  · rcases hy with rfl | ⟨j, rfl⟩
    · rw [abs_sub_comm, dist_comm]
      exact hbase i
    · rcases le_total i j with hij | hji
      · exact hpair_le hij
      · rw [abs_sub_comm, dist_comm]
        exact hpair_le hji

/-- 标签差不超过距离时，对任意 `D, W` 均无违规，直接得到 `Agrees`。 -/
lemma agrees_of_abs_sub_le_dist (D : RealConfigJointData) (W : Set P) {x y : Site}
    (h : |y.2 - x.2| ≤ dist x.1 y.1) : Agrees D W x y := by
  intro _ _ _ hlt
  linarith

/-- 同列任意两点满足 `|y.2 - x.2| ≤ dist x.1 y.1` 时，对任意 `D, W` 皆 `Tiles`。 -/
lemma tiles_of_abs_sub_le_dist (D : RealConfigJointData) (W : Set P) {A : Part}
    (h : ∀ x ∈ A, ∀ y ∈ A, |y.2 - x.2| ≤ dist x.1 y.1) : Tiles D W A A :=
  fun _ hx _ hy => agrees_of_abs_sub_le_dist D W (h _ hx _ hy)

/-- 任意满足 `GoodSlope` 的射线同列对任意 `D, W` 皆 `Tiles`。 -/
theorem ray_tiles (D : RealConfigJointData) (W : Set P) (q : Site) (θ : ℝ) {w : ℝ} (hw : 0 < w)
    {σ : ℕ → ℝ} (hσ : GoodSlope σ) : Tiles D W (ray q θ w σ) (ray q θ w σ) :=
  tiles_of_abs_sub_le_dist D W fun _ hx _ hy => ray_abs_label_sub_le_dist q θ hw hσ hx hy

/-- 相似复制 `p.rep j` 保持 `|y.2 - x.2| ≤ dist x.1 y.1`。 -/
lemma rep_abs_label_sub_le_dist (p : Plan) (j : ℕ) {x y : Site}
    (h : |y.2 - x.2| ≤ dist x.1 y.1) :
    |(p.rep j y).2 - (p.rep j x).2| ≤ dist (p.rep j x).1 (p.rep j y).1 := by
  have hk_pos : 0 ≤ p.k := p.ideal.k.1.le
  have hkpow : 0 ≤ p.k ^ j := pow_nonneg hk_pos j
  change |labelIter p.L p.k j y.2 - labelIter p.L p.k j x.2| ≤
    dist (simIter p.E p.k j x.1) (simIter p.E p.k j y.1)
  rw [simIter_dist hk_pos j x.1 y.1]
  have hrew : labelIter p.L p.k j y.2 - labelIter p.L p.k j x.2 = p.k ^ j * (y.2 - x.2) := by
    unfold labelIter; ring
  rw [hrew, abs_mul, abs_of_nonneg hkpow]
  exact mul_le_mul_of_nonneg_left h hkpow

/-- 任意满足 `GoodSlope` 的射线在任意复制层 `p.rep j` 下同列仍对任意 `D, W` 皆 `Tiles`。 -/
theorem rep_ray_tiles (p : Plan) (j : ℕ) (D : RealConfigJointData) (W : Set P)
    (q : Site) (θ : ℝ) {w : ℝ} (hw : 0 < w) {σ : ℕ → ℝ} (hσ : GoodSlope σ) :
    Tiles D W (p.rep j '' ray q θ w σ) (p.rep j '' ray q θ w σ) := by
  refine tiles_of_abs_sub_le_dist D W ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact rep_abs_label_sub_le_dist p j (ray_abs_label_sub_le_dist q θ hw hσ hx hy)

/-! ## 2. 零斜率与整数缩放列表的通用判定工具 -/

theorem goodSlope_zero : GoodSlope (fun _ => 0) where
  abs_le := by intro i; norm_num
  adj_le := by intro i; norm_num

def scaledReal (z : ℤ) : ℝ := (z : ℝ) / ((10 ^ 18 : ℤ) : ℝ)

lemma forall2_append {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) :
    List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hr _ ih => exact List.Forall₂.cons hr ih

lemma forall2_getD {rs : List ℝ} {zs : List ℤ}
    (h : List.Forall₂ (fun r z => r = scaledReal z) rs zs) {i : ℕ} (hi : i < rs.length) :
    rs.getD i 0 = scaledReal (zs.getD i 0) := by
  induction h generalizing i with
  | nil => simp at hi
  | cons hr _ ih =>
    cases i with
    | zero => simpa using hr
    | succ k =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hi
      simpa using ih hi

lemma scaled_abs_le_one {z : ℤ} (h : |z| ≤ (10 ^ 18 : ℤ)) : |scaledReal z| ≤ 1 := by
  have hd : (0 : ℝ) < ((10 ^ 18 : ℤ) : ℝ) := by norm_num
  unfold scaledReal
  rw [abs_div, abs_of_pos hd, div_le_one hd]
  have h' : ((|z| : ℤ) : ℝ) ≤ ((10 ^ 18 : ℤ) : ℝ) := by exact_mod_cast h
  simpa [Int.cast_abs] using h'

lemma scaled_adj_le {a b : ℤ} (h : |118 * a - 100 * b| ≤ 18 * (10 ^ 18 : ℤ)) :
    |1.18 * scaledReal a - scaledReal b| ≤ 0.18 := by
  have hd : (0 : ℝ) < ((10 ^ 18 : ℤ) : ℝ) := by norm_num
  have hrew : 1.18 * scaledReal a - scaledReal b =
      (((118 * a - 100 * b : ℤ) : ℝ)) / (100 * ((10 ^ 18 : ℤ) : ℝ)) := by
    unfold scaledReal
    push_cast
    field_simp [hd.ne']
    ring
  rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 100 * ((10 ^ 18 : ℤ) : ℝ))]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 100 * ((10 ^ 18 : ℤ) : ℝ))]
  have h' : |((118 * a - 100 * b : ℤ) : ℝ)| ≤ 0.18 * (100 * ((10 ^ 18 : ℤ) : ℝ)) := by
    have hcast : ((|118 * a - 100 * b| : ℤ) : ℝ) ≤ ((18 * (10 ^ 18 : ℤ) : ℤ) : ℝ) :=
      (Int.cast_le (R := ℝ)).mpr h
    rw [Int.cast_abs] at hcast
    exact hcast.trans_eq (by norm_num)
  exact h'

lemma goodSlope_of_table {σ : ℕ → ℝ} {zs : List ℤ}
    (heq : ∀ i < 46, σ i = scaledReal (zs.getD i 0))
    (htail : ∀ i ≥ 45, σ i = σ 45)
    (habs : ∀ i < 46, |zs.getD i 0| ≤ (10 ^ 18 : ℤ))
    (hadj : ∀ i < 45, |118 * zs.getD i 0 - 100 * zs.getD (i + 1) 0| ≤ 18 * (10 ^ 18 : ℤ)) :
    GoodSlope σ := by
  have hbound : ∀ i, |σ i| ≤ 1 := by
    intro i
    by_cases hi : i < 45
    · rw [heq i (by omega)]
      exact scaled_abs_le_one (habs i (by omega))
    · rw [htail i (by omega), heq 45 (by omega)]
      exact scaled_abs_le_one (habs 45 (by omega))
  refine ⟨hbound, ?_⟩
  intro i
  by_cases hi : i < 45
  · rw [heq i (by omega), heq (i + 1) (by omega)]
    exact scaled_adj_le (hadj i hi)
  · rw [htail i (by omega), htail (i + 1) (by omega)]
    have h45 := hbound 45
    have hsub : 1.18 * σ 45 - σ 45 = 0.18 * σ 45 := by ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.18)]
    linarith

lemma goodSlope_of_list {rs : List ℝ} {zs : List ℤ}
    (hrel : List.Forall₂ (fun r z => r = scaledReal z) rs zs)
    (hlen : zs.length = 46)
    (habs : ∀ i < 46, |zs.getD i 0| ≤ (10 ^ 18 : ℤ))
    (hadj : ∀ i < 45, |118 * zs.getD i 0 - 100 * zs.getD (i + 1) 0| ≤ 18 * (10 ^ 18 : ℤ)) :
    GoodSlope (fun n => rs.getD (min n 45) 0) := by
  have hrlen : rs.length = 46 := hrel.length_eq.trans hlen
  refine goodSlope_of_table ?_ ?_ habs hadj
  · intro i hi
    simp only [Nat.min_eq_left (by omega : i ≤ 45)]
    exact forall2_getD hrel (by omega)
  · intro i hi
    simp only [Nat.min_eq_right hi, Nat.min_self]

/-! ## 3. 七组 `Slopes20` 系数表的分块精确核验 -/

/-! ### `coeffC` -/
def intscoeffC_0 : List ℤ := [110140958397222700, 309897634004658100, 317228753654759500, 314769243005078000, 312673886113442770, 310890200204016750, 309372860263378460, 308082840039596200, 306986620715362000, 306055474081685040]
def intscoeffC_1 : List ℤ := [305264821207456070, 304593664291223800, 304024087258915550, 303540819538606500, 303130856960168950, 302783133669462750, 302488239166175600, 302238174951532430, 302026145732756900, 301846380631103300]
def intscoeffC_2 : List ℤ := [301693980331522840, 301564786588365940, 301455270949312800, 301362439953719200, 301283754439175160, 301217060896836250, 301160533165169100, 301112622634890750, 301072016449545340, 301037601525259100]
def intscoeffC_3 : List ℤ := [301008434250973730, 300983714724894900, 300962764899393300, 300945010039305740, 300929962992315100, 300917210859760140, 300906404478406940, 175138254188711500, 300889482980063600, 288149547632502060]
def intscoeffC_4 : List ℤ := [288149547632502060, 288149547632502060, 288149547632502060, 288149547632502060, 288149547632502060, 288149547632502060]
def intscoeffC : List ℤ := intscoeffC_0 ++ intscoeffC_1 ++ intscoeffC_2 ++ intscoeffC_3 ++ intscoeffC_4

private lemma relcoeffC_0 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.1101409583972227, 0.3098976340046581, 0.3172287536547595, 0.314769243005078, 0.31267388611344277, 0.31089020020401675, 0.30937286026337846, 0.3080828400395962, 0.306986620715362, 0.30605547408168504]
      intscoeffC_0 := by
  unfold intscoeffC_0
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffC_1 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.30526482120745607, 0.3045936642912238, 0.30402408725891555, 0.3035408195386065, 0.30313085696016895, 0.30278313366946275, 0.3024882391661756, 0.30223817495153243, 0.3020261457327569, 0.3018463806311033]
      intscoeffC_1 := by
  unfold intscoeffC_1
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffC_2 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.30169398033152284, 0.30156478658836594, 0.3014552709493128, 0.3013624399537192, 0.30128375443917516, 0.30121706089683625, 0.3011605331651691, 0.30111262263489075, 0.30107201644954534, 0.3010376015252591]
      intscoeffC_2 := by
  unfold intscoeffC_2
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffC_3 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.30100843425097373, 0.3009837147248949, 0.3009627648993933, 0.30094501003930574, 0.3009299629923151, 0.30091721085976014, 0.30090640447840694, 0.1751382541887115, 0.3008894829800636, 0.28814954763250206]
      intscoeffC_3 := by
  unfold intscoeffC_3
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffC_4 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.28814954763250206, 0.28814954763250206, 0.28814954763250206, 0.28814954763250206, 0.28814954763250206, 0.28814954763250206]
      intscoeffC_4 := by
  unfold intscoeffC_4
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffC :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      ([0.1101409583972227, 0.3098976340046581, 0.3172287536547595, 0.314769243005078, 0.31267388611344277, 0.31089020020401675, 0.30937286026337846, 0.3080828400395962, 0.306986620715362, 0.30605547408168504, 0.30526482120745607, 0.3045936642912238, 0.30402408725891555, 0.3035408195386065, 0.30313085696016895, 0.30278313366946275, 0.3024882391661756, 0.30223817495153243, 0.3020261457327569, 0.3018463806311033, 0.30169398033152284, 0.30156478658836594, 0.3014552709493128, 0.3013624399537192, 0.30128375443917516, 0.30121706089683625, 0.3011605331651691, 0.30111262263489075, 0.30107201644954534, 0.3010376015252591, 0.30100843425097373, 0.3009837147248949, 0.3009627648993933, 0.30094501003930574, 0.3009299629923151, 0.30091721085976014, 0.30090640447840694, 0.1751382541887115, 0.3008894829800636, 0.28814954763250206, 0.28814954763250206, 0.28814954763250206, 0.28814954763250206, 0.28814954763250206, 0.28814954763250206, 0.28814954763250206] : List ℝ)
      intscoeffC := by
  unfold intscoeffC
  exact forall2_append (forall2_append (forall2_append (forall2_append relcoeffC_0 relcoeffC_1) relcoeffC_2) relcoeffC_3) relcoeffC_4

private lemma chkcoeffC_0 : checkRange intscoeffC 0 10 = true := by decide
private lemma chkcoeffC_1 : checkRange intscoeffC 10 20 = true := by decide
private lemma chkcoeffC_2 : checkRange intscoeffC 20 30 = true := by decide
private lemma chkcoeffC_3 : checkRange intscoeffC 30 40 = true := by decide
private lemma chkcoeffC_4 : checkRange intscoeffC 40 46 = true := by decide
theorem goodSlope_coeffC : GoodSlope coeffC := by
  unfold coeffC
  have hlen : intscoeffC.length = 46 := by decide
  have hall : ∀ i < 46, |intscoeffC.getD i 0| ≤ (10 ^ 18 : ℤ) ∧
      (i < 45 → |118 * intscoeffC.getD i 0 - 100 * intscoeffC.getD (i + 1) 0| ≤ 18 * (10 ^ 18 : ℤ)) := by
    intro i hi
    by_cases h0 : i < 10
    · exact checkRange_spec chkcoeffC_0 (by omega) h0
    by_cases h1 : i < 20
    · exact checkRange_spec chkcoeffC_1 (by omega) h1
    by_cases h2 : i < 30
    · exact checkRange_spec chkcoeffC_2 (by omega) h2
    by_cases h3 : i < 40
    · exact checkRange_spec chkcoeffC_3 (by omega) h3
    · exact checkRange_spec chkcoeffC_4 (by omega) hi
  exact goodSlope_of_list relcoeffC hlen (fun i hi => (hall i hi).1) (fun i hi => (hall i (by omega)).2 hi)

/-! ### `coeffB` -/
def intscoeffB_0 : List ℤ := [137903822475306080, 342657813616794370, 364551143091863400, 361808399598044200, 359466101644322900, 357468071110922160, 355765373274118700, 354315564166430100, 353081961510609050, 352032958359851660]
def intscoeffB_1 : List ℤ := [351141390337568860, 350383961550679100, 349740730029709500, 349194651220659200, 348731175971419600, 348337898914932600, 348004252466941440, 347721241690918400, 347481215387601350, 347277669051282100]
def intscoeffB_2 : List ℤ := [347105075669170700, 346958740782108200, 346834678279137050, 346729504744678000, 346640348892321800, 346564774670227000, 346500715289811630, 346446418201002200, 346400396862176940, 346361390802286600]
def intscoeffB_3 : List ℤ := [346328331282224950, 346300311955922540, 346276565385691800, 346256439655133700, 346239383007105550, 346224927545757000, 346212676666659840, 228599655370137040, 346193495277032900, 333034543718767950]
def intscoeffB_4 : List ℤ := [333034543718767950, 333034543718767950, 333034543718767950, 333034543718767950, 333034543718767950, 333034543718767950]
def intscoeffB : List ℤ := intscoeffB_0 ++ intscoeffB_1 ++ intscoeffB_2 ++ intscoeffB_3 ++ intscoeffB_4

private lemma relcoeffB_0 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.13790382247530608, 0.34265781361679437, 0.3645511430918634, 0.3618083995980442, 0.3594661016443229, 0.35746807111092216, 0.3557653732741187, 0.3543155641664301, 0.35308196151060905, 0.35203295835985166]
      intscoeffB_0 := by
  unfold intscoeffB_0
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffB_1 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.35114139033756886, 0.3503839615506791, 0.3497407300297095, 0.3491946512206592, 0.3487311759714196, 0.3483378989149326, 0.34800425246694144, 0.3477212416909184, 0.34748121538760135, 0.3472776690512821]
      intscoeffB_1 := by
  unfold intscoeffB_1
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffB_2 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.3471050756691707, 0.3469587407821082, 0.34683467827913705, 0.346729504744678, 0.3466403488923218, 0.346564774670227, 0.34650071528981163, 0.3464464182010022, 0.34640039686217694, 0.3463613908022866]
      intscoeffB_2 := by
  unfold intscoeffB_2
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffB_3 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.34632833128222495, 0.34630031195592254, 0.3462765653856918, 0.3462564396551337, 0.34623938300710555, 0.346224927545757, 0.34621267666665984, 0.22859965537013704, 0.3461934952770329, 0.33303454371876795]
      intscoeffB_3 := by
  unfold intscoeffB_3
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffB_4 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.33303454371876795, 0.33303454371876795, 0.33303454371876795, 0.33303454371876795, 0.33303454371876795, 0.33303454371876795]
      intscoeffB_4 := by
  unfold intscoeffB_4
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffB :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      ([0.13790382247530608, 0.34265781361679437, 0.3645511430918634, 0.3618083995980442, 0.3594661016443229, 0.35746807111092216, 0.3557653732741187, 0.3543155641664301, 0.35308196151060905, 0.35203295835985166, 0.35114139033756886, 0.3503839615506791, 0.3497407300297095, 0.3491946512206592, 0.3487311759714196, 0.3483378989149326, 0.34800425246694144, 0.3477212416909184, 0.34748121538760135, 0.3472776690512821, 0.3471050756691707, 0.3469587407821082, 0.34683467827913705, 0.346729504744678, 0.3466403488923218, 0.346564774670227, 0.34650071528981163, 0.3464464182010022, 0.34640039686217694, 0.3463613908022866, 0.34632833128222495, 0.34630031195592254, 0.3462765653856918, 0.3462564396551337, 0.34623938300710555, 0.346224927545757, 0.34621267666665984, 0.22859965537013704, 0.3461934952770329, 0.33303454371876795, 0.33303454371876795, 0.33303454371876795, 0.33303454371876795, 0.33303454371876795, 0.33303454371876795, 0.33303454371876795] : List ℝ)
      intscoeffB := by
  unfold intscoeffB
  exact forall2_append (forall2_append (forall2_append (forall2_append relcoeffB_0 relcoeffB_1) relcoeffB_2) relcoeffB_3) relcoeffB_4

private lemma chkcoeffB_0 : checkRange intscoeffB 0 10 = true := by decide
private lemma chkcoeffB_1 : checkRange intscoeffB 10 20 = true := by decide
private lemma chkcoeffB_2 : checkRange intscoeffB 20 30 = true := by decide
private lemma chkcoeffB_3 : checkRange intscoeffB 30 40 = true := by decide
private lemma chkcoeffB_4 : checkRange intscoeffB 40 46 = true := by decide
theorem goodSlope_coeffB : GoodSlope coeffB := by
  unfold coeffB
  have hlen : intscoeffB.length = 46 := by decide
  have hall : ∀ i < 46, |intscoeffB.getD i 0| ≤ (10 ^ 18 : ℤ) ∧
      (i < 45 → |118 * intscoeffB.getD i 0 - 100 * intscoeffB.getD (i + 1) 0| ≤ 18 * (10 ^ 18 : ℤ)) := by
    intro i hi
    by_cases h0 : i < 10
    · exact checkRange_spec chkcoeffB_0 (by omega) h0
    by_cases h1 : i < 20
    · exact checkRange_spec chkcoeffB_1 (by omega) h1
    by_cases h2 : i < 30
    · exact checkRange_spec chkcoeffB_2 (by omega) h2
    by_cases h3 : i < 40
    · exact checkRange_spec chkcoeffB_3 (by omega) h3
    · exact checkRange_spec chkcoeffB_4 (by omega) hi
  exact goodSlope_of_list relcoeffB hlen (fun i hi => (hall i hi).1) (fun i hi => (hall i (by omega)).2 hi)

/-! ### `coeffT` -/
def intscoeffT_0 : List ℤ := [(-253729137173142200), (-125402174287101130), (-193786526563485220), (-249177225644858450), (-114097823165000360), 45295871761231500, 65356824329332240, 65574035611160800, 66353197029148800, 67528845730514930]
def intscoeffT_1 : List ℤ := [68964482913374200, 70550094287760020, 72199338330258520, 73846560469061390, 75443769729162360, 76957694956632380, 78367017022637490, 79659850219637240, 80831521179348250, 81882669053069690]
def intscoeffT_2 : List ℤ := [82817668643005670, 83643360347803080, 84368058253635530, 85000800270200270, 85550801413339040, 86027072028716540, 86438165800790220, 86792026834453290, 87095910054447680, 87356353976054800]
def intscoeffT_3 : List ℤ := [87579189531144980, 87769572353703300, 87932029176875190, 88070511760361940, 88188453502354160, 88288825630253950, 88374190903811590, (-75649757829454500), 88508405610494070, 77793889494220880]
def intscoeffT_4 : List ℤ := [77793889494220880, 77793889494220880, 77793889494220880, 77793889494220880, 77793889494220880, 77793889494220880]
def intscoeffT : List ℤ := intscoeffT_0 ++ intscoeffT_1 ++ intscoeffT_2 ++ intscoeffT_3 ++ intscoeffT_4

private lemma relcoeffT_0 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [(-0.2537291371731422), (-0.12540217428710113), (-0.19378652656348522), (-0.24917722564485845), (-0.11409782316500036), 0.0452958717612315, 0.06535682432933224, 0.0655740356111608, 0.0663531970291488, 0.06752884573051493]
      intscoeffT_0 := by
  unfold intscoeffT_0
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffT_1 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.0689644829133742, 0.07055009428776002, 0.07219933833025852, 0.07384656046906139, 0.07544376972916236, 0.07695769495663238, 0.07836701702263749, 0.07965985021963724, 0.08083152117934825, 0.08188266905306969]
      intscoeffT_1 := by
  unfold intscoeffT_1
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffT_2 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.08281766864300567, 0.08364336034780308, 0.08436805825363553, 0.08500080027020027, 0.08555080141333904, 0.08602707202871654, 0.08643816580079022, 0.08679202683445329, 0.08709591005444768, 0.0873563539760548]
      intscoeffT_2 := by
  unfold intscoeffT_2
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffT_3 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.08757918953114498, 0.0877695723537033, 0.08793202917687519, 0.08807051176036194, 0.08818845350235416, 0.08828882563025395, 0.08837419090381159, (-0.0756497578294545), 0.08850840561049407, 0.07779388949422088]
      intscoeffT_3 := by
  unfold intscoeffT_3
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffT_4 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.07779388949422088, 0.07779388949422088, 0.07779388949422088, 0.07779388949422088, 0.07779388949422088, 0.07779388949422088]
      intscoeffT_4 := by
  unfold intscoeffT_4
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffT :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      ([(-0.2537291371731422), (-0.12540217428710113), (-0.19378652656348522), (-0.24917722564485845), (-0.11409782316500036), 0.0452958717612315, 0.06535682432933224, 0.0655740356111608, 0.0663531970291488, 0.06752884573051493, 0.0689644829133742, 0.07055009428776002, 0.07219933833025852, 0.07384656046906139, 0.07544376972916236, 0.07695769495663238, 0.07836701702263749, 0.07965985021963724, 0.08083152117934825, 0.08188266905306969, 0.08281766864300567, 0.08364336034780308, 0.08436805825363553, 0.08500080027020027, 0.08555080141333904, 0.08602707202871654, 0.08643816580079022, 0.08679202683445329, 0.08709591005444768, 0.0873563539760548, 0.08757918953114498, 0.0877695723537033, 0.08793202917687519, 0.08807051176036194, 0.08818845350235416, 0.08828882563025395, 0.08837419090381159, (-0.0756497578294545), 0.08850840561049407, 0.07779388949422088, 0.07779388949422088, 0.07779388949422088, 0.07779388949422088, 0.07779388949422088, 0.07779388949422088, 0.07779388949422088] : List ℝ)
      intscoeffT := by
  unfold intscoeffT
  exact forall2_append (forall2_append (forall2_append (forall2_append relcoeffT_0 relcoeffT_1) relcoeffT_2) relcoeffT_3) relcoeffT_4

private lemma chkcoeffT_0 : checkRange intscoeffT 0 10 = true := by decide
private lemma chkcoeffT_1 : checkRange intscoeffT 10 20 = true := by decide
private lemma chkcoeffT_2 : checkRange intscoeffT 20 30 = true := by decide
private lemma chkcoeffT_3 : checkRange intscoeffT 30 40 = true := by decide
private lemma chkcoeffT_4 : checkRange intscoeffT 40 46 = true := by decide
theorem goodSlope_coeffT : GoodSlope coeffT := by
  unfold coeffT
  have hlen : intscoeffT.length = 46 := by decide
  have hall : ∀ i < 46, |intscoeffT.getD i 0| ≤ (10 ^ 18 : ℤ) ∧
      (i < 45 → |118 * intscoeffT.getD i 0 - 100 * intscoeffT.getD (i + 1) 0| ≤ 18 * (10 ^ 18 : ℤ)) := by
    intro i hi
    by_cases h0 : i < 10
    · exact checkRange_spec chkcoeffT_0 (by omega) h0
    by_cases h1 : i < 20
    · exact checkRange_spec chkcoeffT_1 (by omega) h1
    by_cases h2 : i < 30
    · exact checkRange_spec chkcoeffT_2 (by omega) h2
    by_cases h3 : i < 40
    · exact checkRange_spec chkcoeffT_3 (by omega) h3
    · exact checkRange_spec chkcoeffT_4 (by omega) hi
  exact goodSlope_of_list relcoeffT hlen (fun i hi => (hall i hi).1) (fun i hi => (hall i (by omega)).2 hi)

/-! ### `coeffU` -/
def intscoeffU_0 : List ℤ := [87465508822204760, 283140603506168800, 351333559130594600, 350547192142791060, 349879331791385300, 349312305360506060, 348831023284705800, 348422616335766160, 348076119597427300, 347782198357385200]
def intscoeffU_1 : List ℤ := [347532911181905770, 347321506095009600, 347142245144107740, 346990254269549400, 346861394659017000, 346752152956844860, 346659547496600050, 346581048303378270, 346514509263267430, 346458109916603800]
def intscoeffU_2 : List ℤ := [346410306471235100, 346369789763602400, 346335449732507240, 346306345292011700, 346281678545022000, 346260773110456830, 346243055668291940, 346228040138165440, 346215314583014400, 346204529627461200]
def intscoeffU_3 : List ℤ := [346195389877879960, 346187644143163500, 346181079474314370, 346175516354562840, 346170801737500030, 346166806424213550, 346163420940493900, 346160550960275650, 346158118695102000, 333023440261762000]
def intscoeffU_4 : List ℤ := [333023440261762000, 333023440261762000, 333023440261762000, 333023440261762000, 333023440261762000, 333023440261762000]
def intscoeffU : List ℤ := intscoeffU_0 ++ intscoeffU_1 ++ intscoeffU_2 ++ intscoeffU_3 ++ intscoeffU_4

private lemma relcoeffU_0 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.08746550882220476, 0.2831406035061688, 0.3513335591305946, 0.35054719214279106, 0.3498793317913853, 0.34931230536050606, 0.3488310232847058, 0.34842261633576616, 0.3480761195974273, 0.3477821983573852]
      intscoeffU_0 := by
  unfold intscoeffU_0
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffU_1 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.34753291118190577, 0.3473215060950096, 0.34714224514410774, 0.3469902542695494, 0.346861394659017, 0.34675215295684486, 0.34665954749660005, 0.34658104830337827, 0.34651450926326743, 0.3464581099166038]
      intscoeffU_1 := by
  unfold intscoeffU_1
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffU_2 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.3464103064712351, 0.3463697897636024, 0.34633544973250724, 0.3463063452920117, 0.346281678545022, 0.34626077311045683, 0.34624305566829194, 0.34622804013816544, 0.3462153145830144, 0.3462045296274612]
      intscoeffU_2 := by
  unfold intscoeffU_2
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffU_3 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.34619538987787996, 0.3461876441431635, 0.34618107947431437, 0.34617551635456284, 0.34617080173750003, 0.34616680642421355, 0.3461634209404939, 0.34616055096027565, 0.346158118695102, 0.333023440261762]
      intscoeffU_3 := by
  unfold intscoeffU_3
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffU_4 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.333023440261762, 0.333023440261762, 0.333023440261762, 0.333023440261762, 0.333023440261762, 0.333023440261762]
      intscoeffU_4 := by
  unfold intscoeffU_4
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffU :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      ([0.08746550882220476, 0.2831406035061688, 0.3513335591305946, 0.35054719214279106, 0.3498793317913853, 0.34931230536050606, 0.3488310232847058, 0.34842261633576616, 0.3480761195974273, 0.3477821983573852, 0.34753291118190577, 0.3473215060950096, 0.34714224514410774, 0.3469902542695494, 0.346861394659017, 0.34675215295684486, 0.34665954749660005, 0.34658104830337827, 0.34651450926326743, 0.3464581099166038, 0.3464103064712351, 0.3463697897636024, 0.34633544973250724, 0.3463063452920117, 0.346281678545022, 0.34626077311045683, 0.34624305566829194, 0.34622804013816544, 0.3462153145830144, 0.3462045296274612, 0.34619538987787996, 0.3461876441431635, 0.34618107947431437, 0.34617551635456284, 0.34617080173750003, 0.34616680642421355, 0.3461634209404939, 0.34616055096027565, 0.346158118695102, 0.333023440261762, 0.333023440261762, 0.333023440261762, 0.333023440261762, 0.333023440261762, 0.333023440261762, 0.333023440261762] : List ℝ)
      intscoeffU := by
  unfold intscoeffU
  exact forall2_append (forall2_append (forall2_append (forall2_append relcoeffU_0 relcoeffU_1) relcoeffU_2) relcoeffU_3) relcoeffU_4

private lemma chkcoeffU_0 : checkRange intscoeffU 0 10 = true := by decide
private lemma chkcoeffU_1 : checkRange intscoeffU 10 20 = true := by decide
private lemma chkcoeffU_2 : checkRange intscoeffU 20 30 = true := by decide
private lemma chkcoeffU_3 : checkRange intscoeffU 30 40 = true := by decide
private lemma chkcoeffU_4 : checkRange intscoeffU 40 46 = true := by decide
theorem goodSlope_coeffU : GoodSlope coeffU := by
  unfold coeffU
  have hlen : intscoeffU.length = 46 := by decide
  have hall : ∀ i < 46, |intscoeffU.getD i 0| ≤ (10 ^ 18 : ℤ) ∧
      (i < 45 → |118 * intscoeffU.getD i 0 - 100 * intscoeffU.getD (i + 1) 0| ≤ 18 * (10 ^ 18 : ℤ)) := by
    intro i hi
    by_cases h0 : i < 10
    · exact checkRange_spec chkcoeffU_0 (by omega) h0
    by_cases h1 : i < 20
    · exact checkRange_spec chkcoeffU_1 (by omega) h1
    by_cases h2 : i < 30
    · exact checkRange_spec chkcoeffU_2 (by omega) h2
    by_cases h3 : i < 40
    · exact checkRange_spec chkcoeffU_3 (by omega) h3
    · exact checkRange_spec chkcoeffU_4 (by omega) hi
  exact goodSlope_of_list relcoeffU hlen (fun i hi => (hall i hi).1) (fun i hi => (hall i (by omega)).2 hi)

/-! ### `coeffW0` -/
def intscoeffW0_0 : List ℤ := [(-199173409687798840), (-55093320351248906), 47936862294134790, 47903163768251200, 47874603325943400, 47850398848919735, 47829884996416897, 47812500978077585, 47797769506787970, 47785282396928240]
def intscoeffW0_1 : List ℤ := [47774701932973780, 47765735410887120, 47758132479913510, 47751688009876656, 47746239616414430, 47741601709969994, 47737691531351720, 47734362886141800, 47731555445719140, 47729164978548810]
def intscoeffW0_2 : List ℤ := [47727144605532464, 47725429119443790, 47723980310214580, 47722741425762850, 47721707003789500, 47720823857200945, 47720076166780490, 47719412433779834, 47718877897449094, 47718445740130950]
def intscoeffW0_3 : List ℤ := [47718061464697044, 47717655217668430, 47717453133886210, 47717193536803020, 47716991286583960, 47716679949502086, 47716496388841010, 47716435416656620, 47716470279870464, 37324651212497520]
def intscoeffW0_4 : List ℤ := [37324651212497520, 37324651212497520, 37324651212497520, 37324651212497520, 37324651212497520, 37324651212497520]
def intscoeffW0 : List ℤ := intscoeffW0_0 ++ intscoeffW0_1 ++ intscoeffW0_2 ++ intscoeffW0_3 ++ intscoeffW0_4

private lemma relcoeffW0_0 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [(-0.19917340968779884), (-0.055093320351248906), 0.04793686229413479, 0.0479031637682512, 0.0478746033259434, 0.047850398848919735, 0.047829884996416897, 0.047812500978077585, 0.04779776950678797, 0.04778528239692824]
      intscoeffW0_0 := by
  unfold intscoeffW0_0
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffW0_1 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.04777470193297378, 0.04776573541088712, 0.04775813247991351, 0.047751688009876656, 0.04774623961641443, 0.047741601709969994, 0.04773769153135172, 0.0477343628861418, 0.04773155544571914, 0.04772916497854881]
      intscoeffW0_1 := by
  unfold intscoeffW0_1
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffW0_2 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.047727144605532464, 0.04772542911944379, 0.04772398031021458, 0.04772274142576285, 0.0477217070037895, 0.047720823857200945, 0.04772007616678049, 0.047719412433779834, 0.047718877897449094, 0.04771844574013095]
      intscoeffW0_2 := by
  unfold intscoeffW0_2
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffW0_3 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.047718061464697044, 0.04771765521766843, 0.04771745313388621, 0.04771719353680302, 0.04771699128658396, 0.047716679949502086, 0.04771649638884101, 0.04771643541665662, 0.047716470279870464, 0.03732465121249752]
      intscoeffW0_3 := by
  unfold intscoeffW0_3
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffW0_4 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.03732465121249752, 0.03732465121249752, 0.03732465121249752, 0.03732465121249752, 0.03732465121249752, 0.03732465121249752]
      intscoeffW0_4 := by
  unfold intscoeffW0_4
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffW0 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      ([(-0.19917340968779884), (-0.055093320351248906), 0.04793686229413479, 0.0479031637682512, 0.0478746033259434, 0.047850398848919735, 0.047829884996416897, 0.047812500978077585, 0.04779776950678797, 0.04778528239692824, 0.04777470193297378, 0.04776573541088712, 0.04775813247991351, 0.047751688009876656, 0.04774623961641443, 0.047741601709969994, 0.04773769153135172, 0.0477343628861418, 0.04773155544571914, 0.04772916497854881, 0.047727144605532464, 0.04772542911944379, 0.04772398031021458, 0.04772274142576285, 0.0477217070037895, 0.047720823857200945, 0.04772007616678049, 0.047719412433779834, 0.047718877897449094, 0.04771844574013095, 0.047718061464697044, 0.04771765521766843, 0.04771745313388621, 0.04771719353680302, 0.04771699128658396, 0.047716679949502086, 0.04771649638884101, 0.04771643541665662, 0.047716470279870464, 0.03732465121249752, 0.03732465121249752, 0.03732465121249752, 0.03732465121249752, 0.03732465121249752, 0.03732465121249752, 0.03732465121249752] : List ℝ)
      intscoeffW0 := by
  unfold intscoeffW0
  exact forall2_append (forall2_append (forall2_append (forall2_append relcoeffW0_0 relcoeffW0_1) relcoeffW0_2) relcoeffW0_3) relcoeffW0_4

private lemma chkcoeffW0_0 : checkRange intscoeffW0 0 10 = true := by decide
private lemma chkcoeffW0_1 : checkRange intscoeffW0 10 20 = true := by decide
private lemma chkcoeffW0_2 : checkRange intscoeffW0 20 30 = true := by decide
private lemma chkcoeffW0_3 : checkRange intscoeffW0 30 40 = true := by decide
private lemma chkcoeffW0_4 : checkRange intscoeffW0 40 46 = true := by decide
theorem goodSlope_coeffW0 : GoodSlope coeffW0 := by
  unfold coeffW0
  have hlen : intscoeffW0.length = 46 := by decide
  have hall : ∀ i < 46, |intscoeffW0.getD i 0| ≤ (10 ^ 18 : ℤ) ∧
      (i < 45 → |118 * intscoeffW0.getD i 0 - 100 * intscoeffW0.getD (i + 1) 0| ≤ 18 * (10 ^ 18 : ℤ)) := by
    intro i hi
    by_cases h0 : i < 10
    · exact checkRange_spec chkcoeffW0_0 (by omega) h0
    by_cases h1 : i < 20
    · exact checkRange_spec chkcoeffW0_1 (by omega) h1
    by_cases h2 : i < 30
    · exact checkRange_spec chkcoeffW0_2 (by omega) h2
    by_cases h3 : i < 40
    · exact checkRange_spec chkcoeffW0_3 (by omega) h3
    · exact checkRange_spec chkcoeffW0_4 (by omega) hi
  exact goodSlope_of_list relcoeffW0 hlen (fun i hi => (hall i hi).1) (fun i hi => (hall i (by omega)).2 hi)

/-! ### `coeffP0` -/
def intscoeffP0_0 : List ℤ := [(-362984185839437760), (-296326227330903470), (-169733645154692640), (-169060307470619340), (-168474920648763400), (-167967926595563900), (-167530248412243820), (-167153452555282700), (-166829833843116950), (-166552445071251200)]
def intscoeffP0_1 : List ℤ := [(-166315088438746680), (-166112282029701190), (-165939211058860250), (-165791671158926850), (-165666008512994960), (-165559060515654280), (-165468098721388760), (-165390776059546360), (-165325077895644200), (-165269278772398220)]
def intscoeffP0_2 : List ℤ := [(-165221902973345500), (-165181690285960400), (-165147566099130200), (-165118614239892660), (-165094055153125340), (-165073225314470750), (-165055560643526670), (-165040581771467200), (-165027881610577850), (-165017114184583060)]
def intscoeffP0_3 : List ℤ := [(-165007985725239610), (-165000247877209880), (-164993688200123750), (-164988128130194100), (-164983415351901340), (-164979420848860470), (-164976035245131500), (-292289862201999800), (-164970734176757620), (-173410754994285180)]
def intscoeffP0_4 : List ℤ := [(-173410754994285180), (-173410754994285180), (-173410754994285180), (-173410754994285180), (-173410754994285180), (-173410754994285180)]
def intscoeffP0 : List ℤ := intscoeffP0_0 ++ intscoeffP0_1 ++ intscoeffP0_2 ++ intscoeffP0_3 ++ intscoeffP0_4

private lemma relcoeffP0_0 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [(-0.36298418583943776), (-0.29632622733090347), (-0.16973364515469264), (-0.16906030747061934), (-0.1684749206487634), (-0.1679679265955639), (-0.16753024841224382), (-0.1671534525552827), (-0.16682983384311695), (-0.1665524450712512)]
      intscoeffP0_0 := by
  unfold intscoeffP0_0
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffP0_1 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [(-0.16631508843874668), (-0.16611228202970119), (-0.16593921105886025), (-0.16579167115892685), (-0.16566600851299496), (-0.16555906051565428), (-0.16546809872138876), (-0.16539077605954636), (-0.1653250778956442), (-0.16526927877239822)]
      intscoeffP0_1 := by
  unfold intscoeffP0_1
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffP0_2 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [(-0.1652219029733455), (-0.1651816902859604), (-0.1651475660991302), (-0.16511861423989266), (-0.16509405515312534), (-0.16507322531447075), (-0.16505556064352667), (-0.1650405817714672), (-0.16502788161057785), (-0.16501711418458306)]
      intscoeffP0_2 := by
  unfold intscoeffP0_2
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffP0_3 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [(-0.16500798572523961), (-0.16500024787720988), (-0.16499368820012375), (-0.1649881281301941), (-0.16498341535190134), (-0.16497942084886047), (-0.1649760352451315), (-0.2922898622019998), (-0.16497073417675762), (-0.17341075499428518)]
      intscoeffP0_3 := by
  unfold intscoeffP0_3
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffP0_4 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [(-0.17341075499428518), (-0.17341075499428518), (-0.17341075499428518), (-0.17341075499428518), (-0.17341075499428518), (-0.17341075499428518)]
      intscoeffP0_4 := by
  unfold intscoeffP0_4
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffP0 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      ([(-0.36298418583943776), (-0.29632622733090347), (-0.16973364515469264), (-0.16906030747061934), (-0.1684749206487634), (-0.1679679265955639), (-0.16753024841224382), (-0.1671534525552827), (-0.16682983384311695), (-0.1665524450712512), (-0.16631508843874668), (-0.16611228202970119), (-0.16593921105886025), (-0.16579167115892685), (-0.16566600851299496), (-0.16555906051565428), (-0.16546809872138876), (-0.16539077605954636), (-0.1653250778956442), (-0.16526927877239822), (-0.1652219029733455), (-0.1651816902859604), (-0.1651475660991302), (-0.16511861423989266), (-0.16509405515312534), (-0.16507322531447075), (-0.16505556064352667), (-0.1650405817714672), (-0.16502788161057785), (-0.16501711418458306), (-0.16500798572523961), (-0.16500024787720988), (-0.16499368820012375), (-0.1649881281301941), (-0.16498341535190134), (-0.16497942084886047), (-0.1649760352451315), (-0.2922898622019998), (-0.16497073417675762), (-0.17341075499428518), (-0.17341075499428518), (-0.17341075499428518), (-0.17341075499428518), (-0.17341075499428518), (-0.17341075499428518), (-0.17341075499428518)] : List ℝ)
      intscoeffP0 := by
  unfold intscoeffP0
  exact forall2_append (forall2_append (forall2_append (forall2_append relcoeffP0_0 relcoeffP0_1) relcoeffP0_2) relcoeffP0_3) relcoeffP0_4

private lemma chkcoeffP0_0 : checkRange intscoeffP0 0 10 = true := by decide
private lemma chkcoeffP0_1 : checkRange intscoeffP0 10 20 = true := by decide
private lemma chkcoeffP0_2 : checkRange intscoeffP0 20 30 = true := by decide
private lemma chkcoeffP0_3 : checkRange intscoeffP0 30 40 = true := by decide
private lemma chkcoeffP0_4 : checkRange intscoeffP0 40 46 = true := by decide
theorem goodSlope_coeffP0 : GoodSlope coeffP0 := by
  unfold coeffP0
  have hlen : intscoeffP0.length = 46 := by decide
  have hall : ∀ i < 46, |intscoeffP0.getD i 0| ≤ (10 ^ 18 : ℤ) ∧
      (i < 45 → |118 * intscoeffP0.getD i 0 - 100 * intscoeffP0.getD (i + 1) 0| ≤ 18 * (10 ^ 18 : ℤ)) := by
    intro i hi
    by_cases h0 : i < 10
    · exact checkRange_spec chkcoeffP0_0 (by omega) h0
    by_cases h1 : i < 20
    · exact checkRange_spec chkcoeffP0_1 (by omega) h1
    by_cases h2 : i < 30
    · exact checkRange_spec chkcoeffP0_2 (by omega) h2
    by_cases h3 : i < 40
    · exact checkRange_spec chkcoeffP0_3 (by omega) h3
    · exact checkRange_spec chkcoeffP0_4 (by omega) hi
  exact goodSlope_of_list relcoeffP0 hlen (fun i hi => (hall i hi).1) (fun i hi => (hall i (by omega)).2 hi)

/-! ### `coeffR0` -/
def intscoeffR0_0 : List ℤ := [(-79000331050068760), 86710912459815240, 282250179795611070, 350547192124579350, 349879331876811800, 349312305335461370, 348831023383406300, 348422616327462740, 348076119590576600, 347782198350833800]
def intscoeffR0_1 : List ℤ := [347532911348664300, 347321506009495630, 347142245167733840, 346990254240951760, 346861394776185800, 346752153186635300, 346659547780617100, 346581048588595950, 346514509814565200, 346458109668903560]
def intscoeffR0_2 : List ℤ := [346410307407390260, 346369789824471400, 346335450299917700, 346306345733892900, 346281679645834840, 346260773107251560, 346243055994247200, 346228041009461250, 346215314245075300, 346204533467555500]
def intscoeffR0_3 : List ℤ := [346195389140728800, 346187645926048060, 346181084075338260, 346175512773394500, 346170805437106100, 346166807676220600, 346163421590647100, 346160566134673400, 346158127161836750, 333023478122777770]
def intscoeffR0_4 : List ℤ := [333023478122777770, 333023478122777770, 333023478122777770, 333023478122777770, 333023478122777770, 333023478122777770]
def intscoeffR0 : List ℤ := intscoeffR0_0 ++ intscoeffR0_1 ++ intscoeffR0_2 ++ intscoeffR0_3 ++ intscoeffR0_4

private lemma relcoeffR0_0 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [(-0.07900033105006876), 0.08671091245981524, 0.28225017979561107, 0.35054719212457935, 0.3498793318768118, 0.34931230533546137, 0.3488310233834063, 0.34842261632746274, 0.3480761195905766, 0.3477821983508338]
      intscoeffR0_0 := by
  unfold intscoeffR0_0
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffR0_1 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.3475329113486643, 0.34732150600949563, 0.34714224516773384, 0.34699025424095176, 0.3468613947761858, 0.3467521531866353, 0.3466595477806171, 0.34658104858859595, 0.3465145098145652, 0.34645810966890356]
      intscoeffR0_1 := by
  unfold intscoeffR0_1
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffR0_2 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.34641030740739026, 0.3463697898244714, 0.3463354502999177, 0.3463063457338929, 0.34628167964583484, 0.34626077310725156, 0.3462430559942472, 0.34622804100946125, 0.3462153142450753, 0.3462045334675555]
      intscoeffR0_2 := by
  unfold intscoeffR0_2
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffR0_3 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.3461953891407288, 0.34618764592604806, 0.34618108407533826, 0.3461755127733945, 0.3461708054371061, 0.3461668076762206, 0.3461634215906471, 0.3461605661346734, 0.34615812716183675, 0.33302347812277777]
      intscoeffR0_3 := by
  unfold intscoeffR0_3
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffR0_4 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      [0.33302347812277777, 0.33302347812277777, 0.33302347812277777, 0.33302347812277777, 0.33302347812277777, 0.33302347812277777]
      intscoeffR0_4 := by
  unfold intscoeffR0_4
  repeat' first | exact List.Forall₂.nil | (apply List.Forall₂.cons; · norm_num [scaledReal])
private lemma relcoeffR0 :
    List.Forall₂ (fun (r : ℝ) (z : ℤ) => r = scaledReal z)
      ([(-0.07900033105006876), 0.08671091245981524, 0.28225017979561107, 0.35054719212457935, 0.3498793318768118, 0.34931230533546137, 0.3488310233834063, 0.34842261632746274, 0.3480761195905766, 0.3477821983508338, 0.3475329113486643, 0.34732150600949563, 0.34714224516773384, 0.34699025424095176, 0.3468613947761858, 0.3467521531866353, 0.3466595477806171, 0.34658104858859595, 0.3465145098145652, 0.34645810966890356, 0.34641030740739026, 0.3463697898244714, 0.3463354502999177, 0.3463063457338929, 0.34628167964583484, 0.34626077310725156, 0.3462430559942472, 0.34622804100946125, 0.3462153142450753, 0.3462045334675555, 0.3461953891407288, 0.34618764592604806, 0.34618108407533826, 0.3461755127733945, 0.3461708054371061, 0.3461668076762206, 0.3461634215906471, 0.3461605661346734, 0.34615812716183675, 0.33302347812277777, 0.33302347812277777, 0.33302347812277777, 0.33302347812277777, 0.33302347812277777, 0.33302347812277777, 0.33302347812277777] : List ℝ)
      intscoeffR0 := by
  unfold intscoeffR0
  exact forall2_append (forall2_append (forall2_append (forall2_append relcoeffR0_0 relcoeffR0_1) relcoeffR0_2) relcoeffR0_3) relcoeffR0_4

private lemma chkcoeffR0_0 : checkRange intscoeffR0 0 10 = true := by decide
private lemma chkcoeffR0_1 : checkRange intscoeffR0 10 20 = true := by decide
private lemma chkcoeffR0_2 : checkRange intscoeffR0 20 30 = true := by decide
private lemma chkcoeffR0_3 : checkRange intscoeffR0 30 40 = true := by decide
private lemma chkcoeffR0_4 : checkRange intscoeffR0 40 46 = true := by decide
theorem goodSlope_coeffR0 : GoodSlope coeffR0 := by
  unfold coeffR0
  have hlen : intscoeffR0.length = 46 := by decide
  have hall : ∀ i < 46, |intscoeffR0.getD i 0| ≤ (10 ^ 18 : ℤ) ∧
      (i < 45 → |118 * intscoeffR0.getD i 0 - 100 * intscoeffR0.getD (i + 1) 0| ≤ 18 * (10 ^ 18 : ℤ)) := by
    intro i hi
    by_cases h0 : i < 10
    · exact checkRange_spec chkcoeffR0_0 (by omega) h0
    by_cases h1 : i < 20
    · exact checkRange_spec chkcoeffR0_1 (by omega) h1
    by_cases h2 : i < 30
    · exact checkRange_spec chkcoeffR0_2 (by omega) h2
    by_cases h3 : i < 40
    · exact checkRange_spec chkcoeffR0_3 (by omega) h3
    · exact checkRange_spec chkcoeffR0_4 (by omega) hi
  exact goodSlope_of_list relcoeffR0 hlen (fun i hi => (hall i hi).1) (fun i hi => (hall i (by omega)).2 hi)

/-! ## 4. 全部 8 类斜率同列距离不等式与 `Tiles` 汇总 -/

theorem abs_sub_le_dist_zero (q : Site) (θ : ℝ) {w : ℝ} (hw : 0 < w)
    {x y : Site} (hx : x ∈ ray q θ w (fun _ => 0)) (hy : y ∈ ray q θ w (fun _ => 0)) :
    |y.2 - x.2| ≤ dist x.1 y.1 :=
  ray_abs_label_sub_le_dist q θ hw goodSlope_zero hx hy

theorem tiles_zero (D : RealConfigJointData) (W : Set P) (q : Site) (θ : ℝ) {w : ℝ} (hw : 0 < w) :
    Tiles D W (ray q θ w (fun _ => 0)) (ray q θ w (fun _ => 0)) :=
  ray_tiles D W q θ hw goodSlope_zero

theorem abs_sub_le_dist_coeffC (q : Site) (θ : ℝ) {w : ℝ} (hw : 0 < w)
    {x y : Site} (hx : x ∈ ray q θ w coeffC) (hy : y ∈ ray q θ w coeffC) :
    |y.2 - x.2| ≤ dist x.1 y.1 :=
  ray_abs_label_sub_le_dist q θ hw goodSlope_coeffC hx hy

theorem tiles_coeffC (D : RealConfigJointData) (W : Set P) (q : Site) (θ : ℝ) {w : ℝ} (hw : 0 < w) :
    Tiles D W (ray q θ w coeffC) (ray q θ w coeffC) :=
  ray_tiles D W q θ hw goodSlope_coeffC

theorem abs_sub_le_dist_coeffB (q : Site) (θ : ℝ) {w : ℝ} (hw : 0 < w)
    {x y : Site} (hx : x ∈ ray q θ w coeffB) (hy : y ∈ ray q θ w coeffB) :
    |y.2 - x.2| ≤ dist x.1 y.1 :=
  ray_abs_label_sub_le_dist q θ hw goodSlope_coeffB hx hy

theorem tiles_coeffB (D : RealConfigJointData) (W : Set P) (q : Site) (θ : ℝ) {w : ℝ} (hw : 0 < w) :
    Tiles D W (ray q θ w coeffB) (ray q θ w coeffB) :=
  ray_tiles D W q θ hw goodSlope_coeffB

theorem abs_sub_le_dist_coeffT (q : Site) (θ : ℝ) {w : ℝ} (hw : 0 < w)
    {x y : Site} (hx : x ∈ ray q θ w coeffT) (hy : y ∈ ray q θ w coeffT) :
    |y.2 - x.2| ≤ dist x.1 y.1 :=
  ray_abs_label_sub_le_dist q θ hw goodSlope_coeffT hx hy

theorem tiles_coeffT (D : RealConfigJointData) (W : Set P) (q : Site) (θ : ℝ) {w : ℝ} (hw : 0 < w) :
    Tiles D W (ray q θ w coeffT) (ray q θ w coeffT) :=
  ray_tiles D W q θ hw goodSlope_coeffT

theorem abs_sub_le_dist_coeffU (q : Site) (θ : ℝ) {w : ℝ} (hw : 0 < w)
    {x y : Site} (hx : x ∈ ray q θ w coeffU) (hy : y ∈ ray q θ w coeffU) :
    |y.2 - x.2| ≤ dist x.1 y.1 :=
  ray_abs_label_sub_le_dist q θ hw goodSlope_coeffU hx hy

theorem tiles_coeffU (D : RealConfigJointData) (W : Set P) (q : Site) (θ : ℝ) {w : ℝ} (hw : 0 < w) :
    Tiles D W (ray q θ w coeffU) (ray q θ w coeffU) :=
  ray_tiles D W q θ hw goodSlope_coeffU

theorem abs_sub_le_dist_coeffW0 (q : Site) (θ : ℝ) {w : ℝ} (hw : 0 < w)
    {x y : Site} (hx : x ∈ ray q θ w coeffW0) (hy : y ∈ ray q θ w coeffW0) :
    |y.2 - x.2| ≤ dist x.1 y.1 :=
  ray_abs_label_sub_le_dist q θ hw goodSlope_coeffW0 hx hy

theorem tiles_coeffW0 (D : RealConfigJointData) (W : Set P) (q : Site) (θ : ℝ) {w : ℝ} (hw : 0 < w) :
    Tiles D W (ray q θ w coeffW0) (ray q θ w coeffW0) :=
  ray_tiles D W q θ hw goodSlope_coeffW0

theorem abs_sub_le_dist_coeffP0 (q : Site) (θ : ℝ) {w : ℝ} (hw : 0 < w)
    {x y : Site} (hx : x ∈ ray q θ w coeffP0) (hy : y ∈ ray q θ w coeffP0) :
    |y.2 - x.2| ≤ dist x.1 y.1 :=
  ray_abs_label_sub_le_dist q θ hw goodSlope_coeffP0 hx hy

theorem tiles_coeffP0 (D : RealConfigJointData) (W : Set P) (q : Site) (θ : ℝ) {w : ℝ} (hw : 0 < w) :
    Tiles D W (ray q θ w coeffP0) (ray q θ w coeffP0) :=
  ray_tiles D W q θ hw goodSlope_coeffP0

theorem abs_sub_le_dist_coeffR0 (q : Site) (θ : ℝ) {w : ℝ} (hw : 0 < w)
    {x y : Site} (hx : x ∈ ray q θ w coeffR0) (hy : y ∈ ray q θ w coeffR0) :
    |y.2 - x.2| ≤ dist x.1 y.1 :=
  ray_abs_label_sub_le_dist q θ hw goodSlope_coeffR0 hx hy

theorem tiles_coeffR0 (D : RealConfigJointData) (W : Set P) (q : Site) (θ : ℝ) {w : ℝ} (hw : 0 < w) :
    Tiles D W (ray q θ w coeffR0) (ray q θ w coeffR0) :=
  ray_tiles D W q θ hw goodSlope_coeffR0

/-! ## 5. `Plan` 中 8 条真实射线及其复制层的同列 `Tiles` 推论 -/

lemma plan_m_pos (p : Plan) : 0 < p.m := by
  linarith [(layout p).numbers.ml]

lemma plan_k_pos (p : Plan) : 0 < p.k :=
  p.ideal.k.1

theorem plan_rz_tiles (D : RealConfigJointData) (W : Set P) : Tiles D W Plan.rz Plan.rz :=
  tiles_zero D W _ _ (by norm_num)

theorem plan_rc_tiles (p : Plan) (D : RealConfigJointData) (W : Set P) : Tiles D W p.rc p.rc :=
  tiles_coeffC D W _ _ (by norm_num)

theorem plan_rb_tiles (p : Plan) (D : RealConfigJointData) (W : Set P) : Tiles D W p.rb p.rb :=
  tiles_coeffB D W _ _ (by norm_num)

theorem plan_rt_tiles (p : Plan) (D : RealConfigJointData) (W : Set P) : Tiles D W p.rt p.rt :=
  tiles_coeffT D W _ _ (by norm_num)

theorem plan_ru_tiles (p : Plan) (D : RealConfigJointData) (W : Set P) : Tiles D W p.ru p.ru :=
  tiles_coeffU D W _ _ (div_pos (mul_pos (by norm_num) (plan_m_pos p)) (plan_k_pos p))

theorem plan_rw0_tiles (p : Plan) (D : RealConfigJointData) (W : Set P) : Tiles D W p.rw0 p.rw0 :=
  tiles_coeffW0 D W _ _ (mul_pos (by norm_num) (plan_m_pos p))

theorem plan_rp0_tiles (p : Plan) (D : RealConfigJointData) (W : Set P) : Tiles D W p.rp0 p.rp0 :=
  tiles_coeffP0 D W _ _ (mul_pos (by norm_num) (plan_m_pos p))

theorem plan_rr0_tiles (p : Plan) (D : RealConfigJointData) (W : Set P) : Tiles D W p.rr0 p.rr0 :=
  tiles_coeffR0 D W _ _ (mul_pos (by norm_num) (plan_m_pos p))

theorem plan_rep_rz_tiles (p : Plan) (j : ℕ) (D : RealConfigJointData) (W : Set P) :
    Tiles D W (p.rep j '' Plan.rz) (p.rep j '' Plan.rz) :=
  rep_ray_tiles p j D W _ _ (by norm_num) goodSlope_zero

theorem plan_rep_rc_tiles (p : Plan) (j : ℕ) (D : RealConfigJointData) (W : Set P) :
    Tiles D W (p.rep j '' p.rc) (p.rep j '' p.rc) :=
  rep_ray_tiles p j D W _ _ (by norm_num) goodSlope_coeffC

theorem plan_rep_rb_tiles (p : Plan) (j : ℕ) (D : RealConfigJointData) (W : Set P) :
    Tiles D W (p.rep j '' p.rb) (p.rep j '' p.rb) :=
  rep_ray_tiles p j D W _ _ (by norm_num) goodSlope_coeffB

theorem plan_rep_rt_tiles (p : Plan) (j : ℕ) (D : RealConfigJointData) (W : Set P) :
    Tiles D W (p.rep j '' p.rt) (p.rep j '' p.rt) :=
  rep_ray_tiles p j D W _ _ (by norm_num) goodSlope_coeffT

theorem plan_rep_ru_tiles (p : Plan) (j : ℕ) (D : RealConfigJointData) (W : Set P) :
    Tiles D W (p.rep j '' p.ru) (p.rep j '' p.ru) :=
  rep_ray_tiles p j D W _ _ (div_pos (mul_pos (by norm_num) (plan_m_pos p)) (plan_k_pos p)) goodSlope_coeffU

theorem plan_rep_rw0_tiles (p : Plan) (j : ℕ) (D : RealConfigJointData) (W : Set P) :
    Tiles D W (p.rep j '' p.rw0) (p.rep j '' p.rw0) :=
  rep_ray_tiles p j D W _ _ (mul_pos (by norm_num) (plan_m_pos p)) goodSlope_coeffW0

theorem plan_rep_rp0_tiles (p : Plan) (j : ℕ) (D : RealConfigJointData) (W : Set P) :
    Tiles D W (p.rep j '' p.rp0) (p.rep j '' p.rp0) :=
  rep_ray_tiles p j D W _ _ (mul_pos (by norm_num) (plan_m_pos p)) goodSlope_coeffP0

theorem plan_rep_rr0_tiles (p : Plan) (j : ℕ) (D : RealConfigJointData) (W : Set P) :
    Tiles D W (p.rep j '' p.rr0) (p.rep j '' p.rr0) :=
  rep_ray_tiles p j D W _ _ (mul_pos (by norm_num) (plan_m_pos p)) goodSlope_coeffR0

/-- `Plan` 的全部 8 条保护射线（任意复制层 `j`、`D`、`W`）统一推论。 -/
theorem plan_built_all_rays_tiles (p : Plan) (W : Set P) (j : ℕ) :
    Tiles p.built W Plan.rz Plan.rz ∧
    Tiles p.built W p.rc p.rc ∧
    Tiles p.built W p.rb p.rb ∧
    Tiles p.built W p.rt p.rt ∧
    Tiles p.built W p.ru p.ru ∧
    Tiles p.built W p.rw0 p.rw0 ∧
    Tiles p.built W p.rp0 p.rp0 ∧
    Tiles p.built W p.rr0 p.rr0 ∧
    Tiles p.built W (p.rep j '' p.rw0) (p.rep j '' p.rw0) ∧
    Tiles p.built W (p.rep j '' p.rp0) (p.rep j '' p.rp0) ∧
    Tiles p.built W (p.rep j '' p.rr0) (p.rep j '' p.rr0) :=
  ⟨plan_rz_tiles _ _, plan_rc_tiles _ _ _, plan_rb_tiles _ _ _, plan_rt_tiles _ _ _,
   plan_ru_tiles _ _ _, plan_rw0_tiles _ _ _, plan_rp0_tiles _ _ _, plan_rr0_tiles _ _ _,
   plan_rep_rw0_tiles _ _ _ _, plan_rep_rp0_tiles _ _ _ _, plan_rep_rr0_tiles _ _ _ _⟩

/-! ## 6. 公理核验 -/
#print axioms ray_abs_label_sub_le_dist
#print axioms ray_tiles
#print axioms rep_ray_tiles
#print axioms goodSlope_zero
#print axioms goodSlope_coeffC
#print axioms goodSlope_coeffB
#print axioms goodSlope_coeffT
#print axioms goodSlope_coeffU
#print axioms goodSlope_coeffW0
#print axioms goodSlope_coeffP0
#print axioms goodSlope_coeffR0
#print axioms plan_built_all_rays_tiles

end
end DT.Lean23E
