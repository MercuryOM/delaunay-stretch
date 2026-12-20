import Lean16E_Variation
import Strict
import Ladder

/-!
# Lean17E：将 `Lean16E_Variation` 局部逆函数实现为原链相邻圆的合法变分 (`DT.Lean17E`)

本模块在 `DT.Lean16E`（`Lean16E_Variation.lean`）与 `DT.Ladder`（`Strict.lean` / `Ladder.lean`）基础上，
不修改任何上游文件，独立完成以下形式化工作：

1. **二维保定向刚体变换与精确端点归一化 `normMap`**：
   - `rotAround`、`transBy`、`rigidCS`、`normMap` 均精确保距（无 `o(ε)`）；
   - `normMap u v` 将 `(u, v)` 精确拉回 `((0, 0), (dist2 u v, 0))`，
     并由 `normAngle u v = arcsin ((v.2 - u.2) / dist2 u v)` 写成 `rigidCS (cos (-ψ)) (sin (-ψ)) t`，
     在 `(u, v) = ((0, 0), (D, 0))`（`D > 0`）处精确退化为恒等映射（`ψ = 0, t = (0, 0)`）。

2. **由 `(h, k, u)` 精确构造接触圆盘几何参数 `(rGeom, aGeom)`**：
   - 直接复用 `DT.Lean15K.radFn` 定义 `rGeom := radFn`，`aGeom h k u := arccos ((h - k cos u) / chordHalf h k u)`；
   - 证毕 `rGeom > 0`、`0 < aGeom`、`aGeom + u < π`、`rGeom * sin aGeom = k`、
     `rGeom * sin (aGeom + u) = h`、`rGeom * u = meanCostFn h k u`，
     以及基点 `(hGeom a m, 1, m)` 处精确还原 `1 / sin a` 与 `a`。

3. **圆周极角提取与真实 `DT.Ladder.DiskData` 构造**：
   - `upperAngle` / `lowerAngle`、`lowerAngle_diff_eq_two_mul` / `upperAngle_diff_eq_two_mul`；
   - 构造 `mkDiskLeft`、`mkDiskRight`（接触盘）与 `mkDiskLeftOpen`、`mkDiskRightOpen`（单侧开轨盘），
     精确证毕两轨弧长：`0` 与 `2rm`、`2rm` 与 `0`、`ε` 与 `2rm - ε`、`2rm - ε` 与 `ε`；
   - 证明任意保定向刚体变换在小转角下将已有 `OpenChain` 搬运为**完全相同 `List Step`
     （前缀/后缀所有弧长、门半长、半径均不变）**的合法 `OpenChain`。

4. **四类局部变分（`base`、`k`、`open₁`、`open₂`）在原链相邻圆上的合法实现**：
   - 直接嵌入 `DT.Lean16E.dm₁, dm₂, km₁, km₂` 与单侧开轨旋转；
   - 证毕变分后两端点距 **精确等于** `G.D_base`、`G.D_k`、`G.D_open₁`、`G.D_open₂`；
   - 逐项验证全部开条件在 `𝓝 0`（单侧开轨在 `𝓝[>] 0`）上保持：
     - `D' > 0`、两活动盘角区间合法、中门严格松弛 `|ℓ'| < k'`；
     - 全部内部门严格穿轴 `SplitGate`、全部圆严格跨轴 `|O.2| < r`；
     - 全部圆心横坐标严格递增、全部穿轴点严格递增；
     - 未动边界：首盘左端点 `d₀.leftX = 0`、末盘右端点 `d_last.rightX = D'`、
       `pre` 与 `post` 全部 `Step` / 半径 / 标签不变、链长保持 `xs.length`；
     - 精确 `price`：`S₀ - 2ε`、`S₀`、`S₀ - ε`、`S₀ - ε`；
     - 输出真实 `DT.Ladder.StrictRun 0 (C.pre ++ [s₁', s₂'] ++ C.post) (D' ε)`！

5. **消除 `DT.Lean16E.opposite_contacts_local_max_impossible` 的全部四条极大值假设**：
   - `opposite_contacts_chain_max_impossible`：由原链尺度不变极值性导出 `hmax_base, hmax_k, hmax_open₁, hmax_open₂`，
     直接调用 `DT.Lean16E.opposite_contacts_local_max_impossible` 导出 `False`。

所有定理零 `sorry`/`admit`/`native_decide`/自定义公理，仅依赖 `[propext, Classical.choice, Quot.sound]`。
-/

namespace DT.Lean17E

open Real Filter Topology
open DelaunayLean.Section6
open DT.UpperRedTeam
open DT.Lean15K
open DT.Lean16E
open DT.Ladder

/-! ## 第一部分：二维保定向刚体变换与精确归一化映射 `normMap` -/

/-- 将 `ℝ × ℝ` 转换为 `DT.P` -/
noncomputable def toP (q : ℝ × ℝ) : DT.P := xy q.1 q.2

/-- 将 `DT.P` 转换为 `ℝ × ℝ` -/
noncomputable def ofP (q : DT.P) : ℝ × ℝ := (q 0, q 1)

@[simp] lemma ofP_toP (q : ℝ × ℝ) : ofP (toP q) = q := rfl

@[simp] lemma toP_ofP (q : DT.P) : toP (ofP q) = q := by
  apply PiLp.ext; intro i; fin_cases i <;> rfl

@[simp] lemma toP_zero (q : ℝ × ℝ) : toP q 0 = q.1 := rfl
@[simp] lemma toP_one (q : ℝ × ℝ) : toP q 1 = q.2 := rfl

lemma toP_pole (x : ℝ) : toP (x, 0) = pole x true := by
  apply PiLp.ext; intro i; fin_cases i <;> rfl

lemma dist_toP (p q : ℝ × ℝ) : dist (toP p) (toP q) = dist2 p q := by
  rw [dist_eq_norm]
  have hsq : ‖toP p - toP q‖ ^ 2 = (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
    rw [DT.norm2]
    simp only [PiLp.sub_apply, toP_zero, toP_one]
    ring
  unfold dist2
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

lemma toll_toP_pair (p q : ℝ × ℝ) :
    toll (fun i : Bool => if i then toP p else toP q) = dist2 p q := by
  simp [toll, dist_toP]

lemma dist2_comm (p q : ℝ × ℝ) : dist2 p q = dist2 q p := by
  unfold dist2; congr 1; ring

lemma dist2_self (p : ℝ × ℝ) : dist2 p p = 0 := by
  simp [dist2]

lemma dist2_sq (p q : ℝ × ℝ) : dist2 p q ^ 2 = (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- 绕中心 `c` 逆时针旋转 `θ` 的刚体变换 -/
noncomputable def rotAround (c : ℝ × ℝ) (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let v := rot2 θ (p.1 - c.1, p.2 - c.2)
  (c.1 + v.1, c.2 + v.2)

/-- 平移变换 -/
def transBy (t : ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 + t.1, p.2 + t.2)

/-- 由方向余弦/正弦 `(c, s)` 与平移 `t` 给出的保定向二维刚体变换 -/
def rigidCS (c s : ℝ) (t : ℝ × ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (t.1 + c * p.1 - s * p.2, t.2 + s * p.1 + c * p.2)

lemma dist2_rigidCS {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (t p q : ℝ × ℝ) :
    dist2 (rigidCS c s t p) (rigidCS c s t q) = dist2 p q := by
  unfold dist2 rigidCS; congr 1
  linear_combination ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) * hcs

lemma dist2_rotAround (O : ℝ × ℝ) (θ : ℝ) (p q : ℝ × ℝ) :
    dist2 (rotAround O θ p) (rotAround O θ q) = dist2 p q := by
  unfold rotAround rot2 dist2; congr 1
  linear_combination ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) * Real.sin_sq_add_cos_sq θ

lemma dist2_transBy (t p q : ℝ × ℝ) :
    dist2 (transBy t p) (transBy t q) = dist2 p q := by
  unfold dist2 transBy; congr 1; dsimp only; ring

lemma rotAround_eq_rigidCS (c : ℝ × ℝ) (θ : ℝ) (p : ℝ × ℝ) :
    rotAround c θ p = rigidCS (cos θ) (sin θ)
      (c.1 - cos θ * c.1 + sin θ * c.2, c.2 - sin θ * c.1 - cos θ * c.2) p := by
  simp only [rotAround, rot2, rigidCS]; ext <;> ring

lemma transBy_rotAround_eq_rigidCS (t c : ℝ × ℝ) (θ : ℝ) (p : ℝ × ℝ) :
    transBy t (rotAround c θ p) = rigidCS (cos θ) (sin θ)
      (t.1 + c.1 - cos θ * c.1 + sin θ * c.2, t.2 + c.2 - sin θ * c.1 - cos θ * c.2) p := by
  simp only [transBy, rotAround, rot2, rigidCS]; ext <;> ring

lemma rigidCS_comp_angle (ψ₁ ψ₂ : ℝ) (t₁ t₂ p : ℝ × ℝ) :
    rigidCS (cos ψ₁) (sin ψ₁) t₁ (rigidCS (cos ψ₂) (sin ψ₂) t₂ p) =
      rigidCS (cos (ψ₁ + ψ₂)) (sin (ψ₁ + ψ₂))
        (t₁.1 + cos ψ₁ * t₂.1 - sin ψ₁ * t₂.2, t₁.2 + sin ψ₁ * t₂.1 + cos ψ₁ * t₂.2) p := by
  simp only [rigidCS, Real.cos_add, Real.sin_add]; ext <;> ring

/-- 归一化方向角 `ψ = arcsin ((v.2 - u.2) / dist2 u v)` -/
noncomputable def normAngle (u v : ℝ × ℝ) : ℝ :=
  Real.arcsin ((v.2 - u.2) / dist2 u v)

/-- 归一化平移向量 -/
noncomputable def normTrans (u v : ℝ × ℝ) : ℝ × ℝ :=
  let c := (v.1 - u.1) / dist2 u v
  let s := (v.2 - u.2) / dist2 u v
  (-c * u.1 - s * u.2, s * u.1 - c * u.2)

/-- 将两端点 `(u, v)` 精确归一化为 `((0, 0), (dist2 u v, 0))` 的保定向刚体映射 -/
noncomputable def normMap (u v p : ℝ × ℝ) : ℝ × ℝ :=
  let D := dist2 u v
  let c := (v.1 - u.1) / D
  let s := (v.2 - u.2) / D
  (c * (p.1 - u.1) + s * (p.2 - u.2), -s * (p.1 - u.1) + c * (p.2 - u.2))

lemma normMap_cs_sq {u v : ℝ × ℝ} (hD : 0 < dist2 u v) :
    ((v.1 - u.1) / dist2 u v) ^ 2 + ((v.2 - u.2) / dist2 u v) ^ 2 = 1 := by
  have hsq := dist2_sq u v
  field_simp [hD.ne']; exact hsq.symm

lemma sin_normAngle {u v : ℝ × ℝ} (hD : 0 < dist2 u v) :
    sin (normAngle u v) = (v.2 - u.2) / dist2 u v := by
  have hcs := normMap_cs_sq hD
  have hle : ((v.2 - u.2) / dist2 u v) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((v.1 - u.1) / dist2 u v)]
  have hb := abs_le.mp (show |(v.2 - u.2) / dist2 u v| ≤ 1 by nlinarith [sq_abs ((v.2 - u.2) / dist2 u v)])
  exact Real.sin_arcsin hb.1 hb.2

lemma cos_normAngle {u v : ℝ × ℝ} (hD : 0 < dist2 u v) (hdx : 0 ≤ v.1 - u.1) :
    cos (normAngle u v) = (v.1 - u.1) / dist2 u v := by
  have hcs := normMap_cs_sq hD
  unfold normAngle
  rw [Real.cos_arcsin]
  have hdiff : 1 - ((v.2 - u.2) / dist2 u v) ^ 2 = ((v.1 - u.1) / dist2 u v) ^ 2 := by linarith
  rw [hdiff, Real.sqrt_sq (div_nonneg hdx hD.le)]

lemma normMap_eq_rigidCS_angle {u v : ℝ × ℝ} (hD : 0 < dist2 u v) (hdx : 0 ≤ v.1 - u.1) (p : ℝ × ℝ) :
    normMap u v p = rigidCS (cos (-normAngle u v)) (sin (-normAngle u v)) (normTrans u v) p := by
  rw [Real.cos_neg, Real.sin_neg, cos_normAngle hD hdx, sin_normAngle hD]
  simp only [normMap, normTrans, rigidCS]; ext <;> ring

lemma dist2_normMap {u v : ℝ × ℝ} (hD : 0 < dist2 u v) (p q : ℝ × ℝ) :
    dist2 (normMap u v p) (normMap u v q) = dist2 p q := by
  have hcs : ((v.1 - u.1) / dist2 u v) ^ 2 + (-((v.2 - u.2) / dist2 u v)) ^ 2 = 1 := by
    simpa only [neg_sq] using normMap_cs_sq hD
  have heq : ∀ x, normMap u v x =
      rigidCS ((v.1 - u.1) / dist2 u v) (-((v.2 - u.2) / dist2 u v)) (normTrans u v) x := by
    intro x; simp only [normMap, normTrans, rigidCS]; ext <;> ring
  rw [heq p, heq q]
  exact dist2_rigidCS hcs _ p q

lemma normMap_left (u v : ℝ × ℝ) : normMap u v u = (0, 0) := by
  simp [normMap]

lemma normMap_right {u v : ℝ × ℝ} (hD : 0 < dist2 u v) :
    normMap u v v = (dist2 u v, 0) := by
  have hsq : (v.1 - u.1) ^ 2 + (v.2 - u.2) ^ 2 = dist2 u v ^ 2 := (dist2_sq u v).symm
  simp only [normMap]; ext
  · field_simp [hD.ne']; linarith
  · field_simp [hD.ne']; ring

lemma normMap_polar {u v O : ℝ × ℝ} {r α sgn : ℝ} (hD : 0 < dist2 u v) (hdx : 0 ≤ v.1 - u.1) :
    normMap u v (O.1 + sgn * r * cos α, O.2 + sgn * r * sin α) =
      ((normMap u v O).1 + sgn * r * cos (α - normAngle u v),
       (normMap u v O).2 + sgn * r * sin (α - normAngle u v)) := by
  rw [normMap_eq_rigidCS_angle hD hdx, normMap_eq_rigidCS_angle hD hdx]
  simp only [rigidCS, Real.cos_neg, Real.sin_neg, Real.cos_sub, Real.sin_sub]
  ext <;> ring

lemma normAngle_base {D : ℝ} : normAngle (0, 0) (D, 0) = 0 := by
  simp [normAngle]

lemma normTrans_base {D : ℝ} : normTrans (0, 0) (D, 0) = (0, 0) := by
  simp [normTrans]

lemma normMap_base_id {D : ℝ} (hD : 0 < D) (p : ℝ × ℝ) :
    normMap (0, 0) (D, 0) p = p := by
  have hdist : dist2 (0, 0) (D, 0) = D := by simp [dist2, Real.sqrt_sq hD.le]
  simp only [normMap, hdist, sub_zero, zero_div, zero_mul, neg_zero, add_zero, zero_add]
  rw [div_self hD.ne']
  exact Prod.ext (one_mul p.1) (one_mul p.2)

lemma continuousAt_dist2 {u v : ℝ → ℝ × ℝ} {x : ℝ}
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) :
    ContinuousAt (fun t => dist2 (u t) (v t)) x :=
  Real.continuous_sqrt.continuousAt.comp (((hv.fst.sub hu.fst).pow 2).add ((hv.snd.sub hu.snd).pow 2))

lemma continuousAt_normAngle {u v : ℝ → ℝ × ℝ} {x : ℝ}
    (hD : 0 < dist2 (u x) (v x))
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) :
    ContinuousAt (fun t => normAngle (u t) (v t)) x :=
  Real.continuous_arcsin.continuousAt.comp
    ((hv.snd.sub hu.snd).div (continuousAt_dist2 hu hv) hD.ne')

lemma continuousAt_normTrans {u v : ℝ → ℝ × ℝ} {x : ℝ}
    (hD : 0 < dist2 (u x) (v x))
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) :
    ContinuousAt (fun t => normTrans (u t) (v t)) x := by
  have hdist := continuousAt_dist2 hu hv
  have hc := (hv.fst.sub hu.fst).div hdist hD.ne'
  have hs := (hv.snd.sub hu.snd).div hdist hD.ne'
  exact ((hc.neg.mul hu.fst).sub (hs.mul hu.snd)).prodMk ((hs.mul hu.fst).sub (hc.mul hu.snd))

lemma continuousAt_normMap {u v p : ℝ → ℝ × ℝ} {x : ℝ}
    (hD : 0 < dist2 (u x) (v x))
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) (hp : ContinuousAt p x) :
    ContinuousAt (fun t => normMap (u t) (v t) (p t)) x := by
  have hdist := continuousAt_dist2 hu hv
  have hc := (hv.fst.sub hu.fst).div hdist hD.ne'
  have hs := (hv.snd.sub hu.snd).div hdist hD.ne'
  have hx := hp.fst.sub hu.fst
  have hy := hp.snd.sub hu.snd
  exact ((hc.mul hx).add (hs.mul hy)).prodMk ((hs.neg.mul hx).add (hc.mul hy))

lemma continuousAt_rotAround {c p : ℝ → ℝ × ℝ} {θ : ℝ → ℝ} {x : ℝ}
    (hc : ContinuousAt c x) (hθ : ContinuousAt θ x) (hp : ContinuousAt p x) :
    ContinuousAt (fun t => rotAround (c t) (θ t) (p t)) x := by
  have hcos : ContinuousAt (fun t => cos (θ t)) x := Real.continuous_cos.continuousAt.comp hθ
  have hsin : ContinuousAt (fun t => sin (θ t)) x := Real.continuous_sin.continuousAt.comp hθ
  have hdx := hp.fst.sub hc.fst
  have hdy := hp.snd.sub hc.snd
  exact (hc.fst.add ((hcos.mul hdx).sub (hsin.mul hdy))).prodMk
    (hc.snd.add ((hsin.mul hdx).add (hcos.mul hdy)))

lemma atX_toP_pair (p q : ℝ × ℝ) :
    atX (fun i : Bool => if i then toP p else toP q) = (p.2 * q.1 - q.2 * p.1) / (p.2 - q.2) := by
  simp [atX]

lemma continuousAt_atX_pair {p q : ℝ → ℝ × ℝ} {x : ℝ}
    (hp : ContinuousAt p x) (hq : ContinuousAt q x)
    (hpy : 0 < (p x).2) (hqy : (q x).2 < 0) :
    ContinuousAt (fun t => atX (fun i : Bool => if i then toP (p t) else toP (q t))) x := by
  have heq : (fun t => atX (fun i : Bool => if i then toP (p t) else toP (q t))) =
      fun t => ((p t).2 * (q t).1 - (q t).2 * (p t).1) / ((p t).2 - (q t).2) := by
    funext t; exact atX_toP_pair (p t) (q t)
  rw [heq]
  exact ((hp.snd.mul hq.fst).sub (hq.snd.mul hp.fst)).div (hp.snd.sub hq.snd) (by linarith)

/-- 圆盘严格跨轴时的 `xyArc` 半角 `α = arccos (-cy / r) ∈ (0, π)` -/
noncomputable def diskHalfAngle (O : ℝ × ℝ) (r : ℝ) : ℝ :=
  Real.arccos (-O.2 / r)

lemma diskHalfAngle_pos {O : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hcross : |O.2| < r) :
    0 < diskHalfAngle O r := by
  unfold diskHalfAngle
  apply Real.arccos_pos.mpr
  rw [div_lt_one hr]; linarith [(abs_lt.mp hcross).1]

lemma diskHalfAngle_lt_pi {O : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hcross : |O.2| < r) :
    diskHalfAngle O r < π := by
  unfold diskHalfAngle
  apply Real.arccos_lt_pi.mpr
  rw [lt_div_iff₀ hr]; linarith [(abs_lt.mp hcross).2]

lemma neg_r_mul_cos_diskHalfAngle {O : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hcross : |O.2| < r) :
    -r * cos (diskHalfAngle O r) = O.2 := by
  unfold diskHalfAngle
  have hle : -1 ≤ -O.2 / r ∧ -O.2 / r ≤ 1 :=
    ⟨by rw [le_div_iff₀ hr]; linarith [(abs_lt.mp hcross).2],
     by rw [div_le_one hr]; linarith [(abs_lt.mp hcross).1]⟩
  rw [Real.cos_arccos hle.1 hle.2]; field_simp [hr.ne']

lemma r_mul_sin_diskHalfAngle {O : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (_hcross : |O.2| < r) :
    r * sin (diskHalfAngle O r) = Real.sqrt (r ^ 2 - O.2 ^ 2) := by
  unfold diskHalfAngle
  rw [Real.sin_arccos]
  have heq : r ^ 2 - O.2 ^ 2 = r ^ 2 * (1 - (-O.2 / r) ^ 2) := by field_simp [hr.ne']
  rw [heq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]

lemma continuousAt_rightX_disk {O : ℝ → ℝ × ℝ} {r : ℝ → ℝ} {x : ℝ}
    (hO : ContinuousAt O x) (hrc : ContinuousAt r x) :
    ContinuousAt (fun t => (O t).1 + Real.sqrt (r t ^ 2 - (O t).2 ^ 2)) x :=
  hO.fst.add (Real.continuous_sqrt.continuousAt.comp ((hrc.pow 2).sub (hO.snd.pow 2)))

lemma continuousAt_leftX_disk {O : ℝ → ℝ × ℝ} {r : ℝ → ℝ} {x : ℝ}
    (hO : ContinuousAt O x) (hrc : ContinuousAt r x) :
    ContinuousAt (fun t => (O t).1 - Real.sqrt (r t ^ 2 - (O t).2 ^ 2)) x :=
  hO.fst.sub (Real.continuous_sqrt.continuousAt.comp ((hrc.pow 2).sub (hO.snd.pow 2)))

/-! ## 第二部分：由 `(h, k, u)` 精确构造接触圆盘几何参数 `(rGeom, aGeom)` -/

/-- 半弦长 `√(h² + k² - 2 h k cos u)` -/
noncomputable def chordHalf (h k u : ℝ) : ℝ :=
  Real.sqrt (h ^ 2 + k ^ 2 - 2 * h * k * cos u)

/-- 接触圆盘半径 `r(h, k, u) = radFn h k u` -/
noncomputable def rGeom (h k u : ℝ) : ℝ := radFn h k u

/-- 接触圆盘出口半角 `a(h, k, u) = arccos ((h - k cos u) / chordHalf h k u)` -/
noncomputable def aGeom (h k u : ℝ) : ℝ :=
  Real.arccos ((h - k * cos u) / chordHalf h k u)

section GeomParams

variable {h k u : ℝ}

lemma chordHalf_pos (hh : 0 < h) (hk : 0 < k) (hu0 : 0 < u) (hu1 : u < π) :
    0 < chordHalf h k u :=
  Real.sqrt_pos.mpr (radSq_pos hh hk hu0 hu1)

lemma chordHalf_sq (hh : 0 < h) (hk : 0 < k) (hu0 : 0 < u) (hu1 : u < π) :
    chordHalf h k u ^ 2 = h ^ 2 + k ^ 2 - 2 * h * k * cos u :=
  Real.sq_sqrt (radSq_pos hh hk hu0 hu1).le

lemma rGeom_eq_chordHalf_div_sin : rGeom h k u = chordHalf h k u / sin u := rfl

lemma rGeom_pos (hh : 0 < h) (hk : 0 < k) (hu0 : 0 < u) (hu1 : u < π) :
    0 < rGeom h k u :=
  div_pos (chordHalf_pos hh hk hu0 hu1) (sin_pos_of_pos_of_lt_pi hu0 hu1)

lemma rGeom_mul_u_eq_meanCostFn : rGeom h k u * u = meanCostFn h k u := rfl

lemma cos_aGeom_abs_lt_one (hh : 0 < h) (hk : 0 < k) (hu0 : 0 < u) (hu1 : u < π) :
    |(h - k * cos u) / chordHalf h k u| < 1 := by
  have hrad := chordHalf_pos hh hk hu0 hu1
  have hsu := sin_pos_of_pos_of_lt_pi hu0 hu1
  rw [abs_div, abs_of_pos hrad, div_lt_one hrad]
  have hsq : (h - k * cos u) ^ 2 < chordHalf h k u ^ 2 := by
    rw [chordHalf_sq hh hk hu0 hu1]
    have hsc := Real.sin_sq_add_cos_sq u
    have hpos : 0 < (k * sin u) ^ 2 := by positivity
    nlinarith
  nlinarith [sq_abs (h - k * cos u)]

lemma aGeom_pos (hh : 0 < h) (hk : 0 < k) (hu0 : 0 < u) (hu1 : u < π) :
    0 < aGeom h k u :=
  Real.arccos_pos.mpr (abs_lt.mp (cos_aGeom_abs_lt_one hh hk hu0 hu1)).2

lemma aGeom_lt_pi (hh : 0 < h) (hk : 0 < k) (hu0 : 0 < u) (hu1 : u < π) :
    aGeom h k u < π :=
  Real.arccos_lt_pi.mpr (abs_lt.mp (cos_aGeom_abs_lt_one hh hk hu0 hu1)).1

lemma cos_aGeom (hh : 0 < h) (hk : 0 < k) (hu0 : 0 < u) (hu1 : u < π) :
    cos (aGeom h k u) = (h - k * cos u) / chordHalf h k u := by
  have hb := abs_lt.mp (cos_aGeom_abs_lt_one hh hk hu0 hu1)
  exact Real.cos_arccos hb.1.le hb.2.le

lemma sin_aGeom (hh : 0 < h) (hk : 0 < k) (hu0 : 0 < u) (hu1 : u < π) :
    sin (aGeom h k u) = k * sin u / chordHalf h k u := by
  have hrad := chordHalf_pos hh hk hu0 hu1
  have hsu := sin_pos_of_pos_of_lt_pi hu0 hu1
  unfold aGeom
  rw [Real.sin_arccos]
  have hdiff : 1 - ((h - k * cos u) / chordHalf h k u) ^ 2 = (k * sin u / chordHalf h k u) ^ 2 := by
    field_simp [hrad.ne']
    have hq := chordHalf_sq hh hk hu0 hu1
    have hsc := Real.sin_sq_add_cos_sq u
    nlinarith
  rw [hdiff, Real.sqrt_sq (div_nonneg (mul_nonneg hk.le hsu.le) hrad.le)]

lemma rGeom_mul_sin_a (hh : 0 < h) (hk : 0 < k) (hu0 : 0 < u) (hu1 : u < π) :
    rGeom h k u * sin (aGeom h k u) = k := by
  have hrad := chordHalf_pos hh hk hu0 hu1
  have hsu := sin_pos_of_pos_of_lt_pi hu0 hu1
  rw [rGeom_eq_chordHalf_div_sin, sin_aGeom hh hk hu0 hu1]
  field_simp [hrad.ne', hsu.ne']

lemma sin_aGeom_add (hh : 0 < h) (hk : 0 < k) (hu0 : 0 < u) (hu1 : u < π) :
    sin (aGeom h k u + u) = h * sin u / chordHalf h k u := by
  have hrad := chordHalf_pos hh hk hu0 hu1
  rw [Real.sin_add, sin_aGeom hh hk hu0 hu1, cos_aGeom hh hk hu0 hu1]
  field_simp [hrad.ne']; ring

lemma rGeom_mul_sin_au (hh : 0 < h) (hk : 0 < k) (hu0 : 0 < u) (hu1 : u < π) :
    rGeom h k u * sin (aGeom h k u + u) = h := by
  have hrad := chordHalf_pos hh hk hu0 hu1
  have hsu := sin_pos_of_pos_of_lt_pi hu0 hu1
  rw [rGeom_eq_chordHalf_div_sin, sin_aGeom_add hh hk hu0 hu1]
  field_simp [hrad.ne', hsu.ne']

lemma aGeom_add_lt_pi (hh : 0 < h) (hk : 0 < k) (hu0 : 0 < u) (hu1 : u < π) :
    aGeom h k u + u < π := by
  have hsp : 0 < sin (aGeom h k u + u) := by
    rw [sin_aGeom_add hh hk hu0 hu1]
    exact div_pos (mul_pos hh (sin_pos_of_pos_of_lt_pi hu0 hu1)) (chordHalf_pos hh hk hu0 hu1)
  by_contra hge; push Not at hge
  have ha1 := aGeom_lt_pi hh hk hu0 hu1
  have hnn : 0 ≤ sin (aGeom h k u + u - π) :=
    sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  rw [sin_sub_pi] at hnn; linarith

lemma chordHalf_at_hGeom {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a + m < π) :
    chordHalf (hGeom a m) 1 m = sin m / sin a := by
  have hsa := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsm := sin_pos_of_pos_of_lt_pi hm (by linarith)
  unfold chordHalf hGeom
  have hsq : (sin (a + m) / sin a) ^ 2 + 1 ^ 2 - 2 * (sin (a + m) / sin a) * 1 * cos m =
      (sin m / sin a) ^ 2 := by
    field_simp [hsa.ne']
    have hnum : sin (a + m) ^ 2 + sin a ^ 2 - 2 * sin (a + m) * sin a * cos m = sin m ^ 2 := by
      have hc := Real.cos_sub (a + m) a
      rw [show (a + m) - a = m by ring] at hc
      have hsc := Real.sin_sq_add_cos_sq (a + m)
      have hsca := Real.sin_sq_add_cos_sq a
      have hscm := Real.sin_sq_add_cos_sq m
      rw [Real.sin_add]
      have h1 : (sin a * cos m + cos a * sin m) ^ 2 + sin a ^ 2 -
          2 * (sin a * cos m + cos a * sin m) * sin a * cos m =
          sin a ^ 2 * (1 - cos m ^ 2) + cos a ^ 2 * sin m ^ 2 := by ring
      rw [h1]
      linear_combination sin a ^ 2 * hscm.symm + sin m ^ 2 * hsca
    linarith [hnum]
  rw [hsq, Real.sqrt_sq (div_nonneg hsm.le hsa.le)]

lemma rGeom_at_hGeom {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a + m < π) :
    rGeom (hGeom a m) 1 m = 1 / sin a := by
  have hsa := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsm := sin_pos_of_pos_of_lt_pi hm (by linarith)
  rw [rGeom_eq_chordHalf_div_sin, chordHalf_at_hGeom ha hm ham]
  field_simp [hsa.ne', hsm.ne']

lemma aGeom_at_hGeom {a m : ℝ} (ha : 0 < a) (hm : 0 < m) (ham : a + m < π) :
    aGeom (hGeom a m) 1 m = a := by
  have hsa := sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hsm := sin_pos_of_pos_of_lt_pi hm (by linarith)
  unfold aGeom
  rw [chordHalf_at_hGeom ha hm ham, hGeom]
  have hfrac : (sin (a + m) / sin a - 1 * cos m) / (sin m / sin a) = cos a := by
    field_simp [hsa.ne', hsm.ne']; rw [Real.sin_add]; ring
  rw [hfrac, Real.arccos_cos ha.le (by linarith)]

lemma continuousAt_chordHalf {k u : ℝ → ℝ} {h x : ℝ}
    (hkc : ContinuousAt k x) (huc : ContinuousAt u x) :
    ContinuousAt (fun t => chordHalf h (k t) (u t)) x := by
  have h1 : ContinuousAt (fun t => h ^ 2 + k t ^ 2) x := continuousAt_const.add (hkc.pow 2)
  have h2 : ContinuousAt (fun t => 2 * h * k t * cos (u t)) x :=
    (continuousAt_const.mul hkc).mul (Real.continuous_cos.continuousAt.comp huc)
  exact Real.continuous_sqrt.continuousAt.comp (h1.sub h2)

lemma continuousAt_rGeom {k u : ℝ → ℝ} {h x : ℝ}
    (hu0 : 0 < u x) (hu1 : u x < π)
    (hkc : ContinuousAt k x) (huc : ContinuousAt u x) :
    ContinuousAt (fun t => rGeom h (k t) (u t)) x :=
  (continuousAt_chordHalf hkc huc).div (Real.continuous_sin.continuousAt.comp huc)
    (sin_pos_of_pos_of_lt_pi hu0 hu1).ne'

lemma continuousAt_aGeom {k u : ℝ → ℝ} {h x : ℝ}
    (hh : 0 < h) (hk0 : 0 < k x) (hu0 : 0 < u x) (hu1 : u x < π)
    (hkc : ContinuousAt k x) (huc : ContinuousAt u x) :
    ContinuousAt (fun t => aGeom h (k t) (u t)) x := by
  have hnum : ContinuousAt (fun t => h - k t * cos (u t)) x :=
    continuousAt_const.sub (hkc.mul (Real.continuous_cos.continuousAt.comp huc))
  exact Real.continuous_arccos.continuousAt.comp
    (hnum.div (continuousAt_chordHalf hkc huc) (chordHalf_pos hh hk0 hu0 hu1).ne')

end GeomParams

/-! ## 第三部分：圆周极角提取、`xyArc` 匹配与真实 `DiskData` 构造 -/

/-- `(-π, π)` 上 `sin` 与 `cos` 同时相等则角相等 -/
lemma eq_of_sin_cos_eq_Ioo {u v : ℝ}
    (hu : u ∈ Set.Ioo (-π) π) (hv : v ∈ Set.Ioo (-π) π)
    (hs : sin u = sin v) (hc : cos u = cos v) : u = v := by
  have habs : |u| = |v| :=
    strictAntiOn_cos.injOn
      ⟨abs_nonneg u, (abs_lt.mpr hu).le⟩
      ⟨abs_nonneg v, (abs_lt.mpr hv).le⟩
      (by rwa [cos_abs, cos_abs])
  have sin_zero_eq : ∀ {w : ℝ}, w ∈ Set.Ioo (-π) π → sin w = 0 → w = 0 := fun {w} hw hz => by
    rcases lt_trichotomy w 0 with hlt | heq | hgt
    · have := sin_pos_of_pos_of_lt_pi (neg_pos.mpr hlt) (by linarith [hw.1])
      rw [sin_neg] at this; linarith
    · exact heq
    · have := sin_pos_of_pos_of_lt_pi hgt hw.2; linarith
  rcases eq_or_eq_neg_of_abs_eq habs with h | h
  · by_cases hv0 : 0 ≤ v
    · rwa [abs_of_nonneg hv0] at h
    · have hneg : u = -v := by rwa [abs_of_neg (lt_of_not_ge hv0)] at h
      have hsu : sin u = -sin v := by rw [hneg, sin_neg]
      have hu0 : u = 0 := sin_zero_eq hu (by linarith [hs, hsu])
      have h0 : v = 0 := by linarith
      exact hu0.trans h0.symm
  · by_cases hv0 : v ≤ 0
    · rwa [abs_of_nonpos hv0, neg_neg] at h
    · have hneg : u = -v := by rwa [abs_of_pos (lt_of_not_ge hv0)] at h
      have hsu : sin u = -sin v := by rw [hneg, sin_neg]
      have hu0 : u = 0 := sin_zero_eq hu (by linarith [hs, hsu])
      have h0 : v = 0 := by linarith
      exact hu0.trans h0.symm

noncomputable def upperAngle (O : ℝ × ℝ) (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.arccos ((p.2 - O.2) / r) * (if 0 ≤ p.1 - O.1 then 1 else -1)

noncomputable def lowerAngle (O : ℝ × ℝ) (r : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.arccos (-(p.2 - O.2) / r) * (if 0 ≤ p.1 - O.1 then 1 else -1)

lemma circle_coord_le_one {O p : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hon : (p.1 - O.1) ^ 2 + (p.2 - O.2) ^ 2 = r ^ 2) :
    -1 ≤ (p.2 - O.2) / r ∧ (p.2 - O.2) / r ≤ 1 := by
  have hsq : (p.2 - O.2) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (p.1 - O.1)]
  have habs : |p.2 - O.2| ≤ r := by nlinarith [sq_abs (p.2 - O.2)]
  exact ⟨by rw [le_div_iff₀ hr]; linarith [(abs_le.mp habs).1],
    by rw [div_le_one hr]; linarith [(abs_le.mp habs).2]⟩

lemma cos_upperAngle {O p : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hon : (p.1 - O.1) ^ 2 + (p.2 - O.2) ^ 2 = r ^ 2) :
    cos (upperAngle O r p) = (p.2 - O.2) / r := by
  have hb := circle_coord_le_one hr hon
  unfold upperAngle; split_ifs
  · rw [mul_one, Real.cos_arccos hb.1 hb.2]
  · rw [mul_neg_one, Real.cos_neg, Real.cos_arccos hb.1 hb.2]

lemma sin_upperAngle {O p : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hon : (p.1 - O.1) ^ 2 + (p.2 - O.2) ^ 2 = r ^ 2) :
    sin (upperAngle O r p) = (p.1 - O.1) / r := by
  have hdiff : 1 - ((p.2 - O.2) / r) ^ 2 = ((p.1 - O.1) / r) ^ 2 := by
    field_simp [hr.ne']; linarith
  have hsr : Real.sqrt (1 - ((p.2 - O.2) / r) ^ 2) = |p.1 - O.1| / r := by
    rw [hdiff, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr]
  unfold upperAngle; split_ifs with h
  · rw [mul_one, Real.sin_arccos, hsr, abs_of_nonneg h]
  · rw [mul_neg_one, Real.sin_neg, Real.sin_arccos, hsr, abs_of_neg (lt_of_not_ge h)]; ring

lemma cos_lowerAngle {O p : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hon : (p.1 - O.1) ^ 2 + (p.2 - O.2) ^ 2 = r ^ 2) :
    cos (lowerAngle O r p) = -(p.2 - O.2) / r := by
  have hb := circle_coord_le_one hr hon
  have hb' : -1 ≤ -(p.2 - O.2) / r ∧ -(p.2 - O.2) / r ≤ 1 :=
    ⟨by rw [neg_div]; linarith [hb.2], by rw [neg_div]; linarith [hb.1]⟩
  unfold lowerAngle; split_ifs
  · rw [mul_one, Real.cos_arccos hb'.1 hb'.2]
  · rw [mul_neg_one, Real.cos_neg, Real.cos_arccos hb'.1 hb'.2]

lemma sin_lowerAngle {O p : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hon : (p.1 - O.1) ^ 2 + (p.2 - O.2) ^ 2 = r ^ 2) :
    sin (lowerAngle O r p) = (p.1 - O.1) / r := by
  have hdiff : 1 - (-(p.2 - O.2) / r) ^ 2 = ((p.1 - O.1) / r) ^ 2 := by
    field_simp [hr.ne']; linarith
  have hsr : Real.sqrt (1 - (-(p.2 - O.2) / r) ^ 2) = |p.1 - O.1| / r := by
    rw [hdiff, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr]
  unfold lowerAngle; split_ifs with h
  · rw [mul_one, Real.sin_arccos, hsr, abs_of_nonneg h]
  · rw [mul_neg_one, Real.sin_neg, Real.sin_arccos, hsr, abs_of_neg (lt_of_not_ge h)]; ring

lemma upperAngle_bounds_of_pos {O p : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hcross : |O.2| < r)
    (hon : (p.1 - O.1) ^ 2 + (p.2 - O.2) ^ 2 = r ^ 2) (hy : 0 < p.2) :
    -diskHalfAngle O r < upperAngle O r p ∧ upperAngle O r p < diskHalfAngle O r := by
  have hlt : cos (diskHalfAngle O r) < cos (upperAngle O r p) := by
    rw [cos_upperAngle hr hon]
    have h1 := neg_r_mul_cos_diskHalfAngle hr hcross
    have h2 : cos (diskHalfAngle O r) = -O.2 / r := by field_simp [hr.ne'] at h1 ⊢; linarith
    rw [h2]; exact div_lt_div_of_pos_right (by linarith) hr
  have habs_u : |upperAngle O r p| ≤ π := by
    unfold upperAngle
    have h0 := Real.arccos_nonneg ((p.2 - O.2) / r)
    have h1 := Real.arccos_le_pi ((p.2 - O.2) / r)
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hlt_abs : |upperAngle O r p| < diskHalfAngle O r := by
    by_contra hge; push Not at hge
    have hle : cos |upperAngle O r p| ≤ cos (diskHalfAngle O r) :=
      strictAntiOn_cos.antitoneOn
        ⟨(diskHalfAngle_pos hr hcross).le, (diskHalfAngle_lt_pi hr hcross).le⟩
        ⟨abs_nonneg _, habs_u⟩ hge
    rw [cos_abs] at hle; linarith
  exact abs_lt.mp hlt_abs

lemma lowerAngle_bounds_of_neg {O p : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hcross : |O.2| < r)
    (hon : (p.1 - O.1) ^ 2 + (p.2 - O.2) ^ 2 = r ^ 2) (hy : p.2 < 0) :
    -(π - diskHalfAngle O r) < lowerAngle O r p ∧ lowerAngle O r p < π - diskHalfAngle O r := by
  have hlt : cos (π - diskHalfAngle O r) < cos (lowerAngle O r p) := by
    rw [cos_lowerAngle hr hon, Real.cos_pi_sub]
    have h1 := neg_r_mul_cos_diskHalfAngle hr hcross
    have h2 : cos (diskHalfAngle O r) = -O.2 / r := by field_simp [hr.ne'] at h1 ⊢; linarith
    rw [h2, show -(-O.2 / r) = O.2 / r by ring]
    exact div_lt_div_of_pos_right (by linarith) hr
  have habs_l : |lowerAngle O r p| ≤ π := by
    unfold lowerAngle
    have h0 := Real.arccos_nonneg (-(p.2 - O.2) / r)
    have h1 := Real.arccos_le_pi (-(p.2 - O.2) / r)
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hlt_abs : |lowerAngle O r p| < π - diskHalfAngle O r := by
    by_contra hge; push Not at hge
    have hle : cos |lowerAngle O r p| ≤ cos (π - diskHalfAngle O r) :=
      strictAntiOn_cos.antitoneOn
        ⟨by linarith [diskHalfAngle_lt_pi hr hcross], by linarith [diskHalfAngle_pos hr hcross]⟩
        ⟨abs_nonneg _, habs_l⟩ hge
    rw [cos_abs] at hle; linarith
  exact abs_lt.mp hlt_abs

lemma xyArc_upperAngle {O p : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hcross : |O.2| < r)
    (hon : (p.1 - O.1) ^ 2 + (p.2 - O.2) ^ 2 = r ^ 2) :
    xyArc O.1 r (diskHalfAngle O r) true (upperAngle O r p) = toP p := by
  have hca := neg_r_mul_cos_diskHalfAngle hr hcross
  apply PiLp.ext; intro i; fin_cases i
  · change O.1 + r * sin (upperAngle O r p) = p.1
    rw [sin_upperAngle hr hon]; field_simp [hr.ne']; ring
  · change (if true then (1 : ℝ) else -1) * r * (cos (upperAngle O r p) - cos (radian (diskHalfAngle O r) true)) = p.2
    simp only [ite_true, one_mul, radian, cos_upperAngle hr hon]; field_simp [hr.ne']; linarith

lemma xyArc_lowerAngle {O p : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (hcross : |O.2| < r)
    (hon : (p.1 - O.1) ^ 2 + (p.2 - O.2) ^ 2 = r ^ 2) :
    xyArc O.1 r (diskHalfAngle O r) false (lowerAngle O r p) = toP p := by
  have hca := neg_r_mul_cos_diskHalfAngle hr hcross
  apply PiLp.ext; intro i; fin_cases i
  · change O.1 + r * sin (lowerAngle O r p) = p.1
    rw [sin_lowerAngle hr hon]; field_simp [hr.ne']; ring
  · change (if false then (1 : ℝ) else -1) * r * (cos (lowerAngle O r p) - cos (radian (diskHalfAngle O r) false)) = p.2
    simp only [Bool.false_eq_true, ite_false, radian, cos_pi_sub, cos_lowerAngle hr hon]
    field_simp [hr.ne']; linarith

/-- 辅助：圆周上两极角 `α, β ∈ (-π, π)` 满足 `sin (β - α) = sin δ, cos (β - α) = cos δ`（`0 < δ < 2π`），
    则 `β - α = δ ∨ β - α = δ - 2π`。 -/
private lemma diff_eq_or_sub_two_pi {α β δ : ℝ}
    (hα : α ∈ Set.Ioo (-π) π) (hβ : β ∈ Set.Ioo (-π) π)
    (hδ0 : 0 < δ) (hδ1 : δ < 2 * π)
    (hs : sin (β - α) = sin δ) (hc : cos (β - α) = cos δ) :
    β - α = δ ∨ β - α = δ - 2 * π := by
  by_cases hpos : 0 < β - α
  · left
    have heq := eq_of_sin_cos_eq_Ioo (u := (β - α) - π) (v := δ - π)
      ⟨by linarith, by linarith [hα.1, hβ.2]⟩ ⟨by linarith, by linarith⟩
      (by rw [sin_sub_pi, sin_sub_pi, hs]) (by rw [cos_sub_pi, cos_sub_pi, hc])
    linarith
  · push Not at hpos
    rcases hpos.eq_or_lt with hz | hneg
    · exfalso
      rw [hz, cos_zero] at hc
      have hgt : -1 < cos (δ - π) := by
        have hlt := strictAntiOn_cos (a := |δ - π|) (b := π)
          ⟨abs_nonneg _, (abs_lt.mpr ⟨by linarith, by linarith⟩).le⟩
          ⟨Real.pi_pos.le, le_rfl⟩ (abs_lt.mpr ⟨by linarith, by linarith⟩)
        simpa [cos_abs, cos_pi] using hlt
      rw [cos_sub_pi] at hgt; linarith
    · right
      have heq := eq_of_sin_cos_eq_Ioo (u := (β - α) + π) (v := δ - π)
        ⟨by linarith [hα.2, hβ.1], by linarith⟩ ⟨by linarith, by linarith⟩
        (by rw [sin_add_pi, sin_sub_pi, hs]) (by rw [cos_add_pi, cos_sub_pi, hc])
      linarith

lemma lowerAngle_diff_eq_two_mul {O Q P₂ P₁ : ℝ × ℝ} {r φ a m : ℝ}
    (hr : 0 < r) (hcross : |O.2| < r)
    (ha : 0 < a) (hm : 0 < m) (ham : a + m < π)
    (hQ : Q = (O.1 + r * cos (φ - a - 2 * m), O.2 + r * sin (φ - a - 2 * m)))
    (hP₂ : P₂ = (O.1 + r * cos (φ - a), O.2 + r * sin (φ - a)))
    (hP₁ : P₁ = (O.1 + r * cos (φ + a), O.2 + r * sin (φ + a)))
    (hQy : Q.2 < 0) (hP₂y : P₂.2 < 0) (hP₁y : 0 < P₁.2) :
    lowerAngle O r P₂ - lowerAngle O r Q = 2 * m := by
  have honQ : (Q.1 - O.1) ^ 2 + (Q.2 - O.2) ^ 2 = r ^ 2 := by
    rw [hQ]; dsimp only; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a - 2 * m)
  have hon₂ : (P₂.1 - O.1) ^ 2 + (P₂.2 - O.2) ^ 2 = r ^ 2 := by
    rw [hP₂]; dsimp only; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a)
  have hβQ := lowerAngle_bounds_of_neg hr hcross honQ hQy
  have hβ₂ := lowerAngle_bounds_of_neg hr hcross hon₂ hP₂y
  set βQ := lowerAngle O r Q; set β₂ := lowerAngle O r P₂
  have hsQ : sin βQ = cos (φ - a - 2 * m) := by rw [sin_lowerAngle hr honQ, hQ]; dsimp only; field_simp [hr.ne']; ring
  have hcQ : cos βQ = -sin (φ - a - 2 * m) := by rw [cos_lowerAngle hr honQ, hQ]; dsimp only; field_simp [hr.ne']; ring
  have hs₂ : sin β₂ = cos (φ - a) := by rw [sin_lowerAngle hr hon₂, hP₂]; dsimp only; field_simp [hr.ne']; ring
  have hc₂ : cos β₂ = -sin (φ - a) := by rw [cos_lowerAngle hr hon₂, hP₂]; dsimp only; field_simp [hr.ne']; ring
  have hsin_d : sin (β₂ - βQ) = sin (2 * m) := by
    rw [Real.sin_sub, hs₂, hcQ, hc₂, hsQ]
    have h := Real.sin_sub (φ - a) (φ - a - 2 * m)
    rw [show (φ - a) - (φ - a - 2 * m) = 2 * m by ring] at h; linarith
  have hcos_d : cos (β₂ - βQ) = cos (2 * m) := by
    rw [Real.cos_sub, hc₂, hcQ, hs₂, hsQ]
    have h := Real.cos_sub (φ - a) (φ - a - 2 * m)
    rw [show (φ - a) - (φ - a - 2 * m) = 2 * m by ring] at h; linarith
  have hαp := diskHalfAngle_pos hr hcross
  rcases diff_eq_or_sub_two_pi
    ⟨by linarith [hβQ.1], by linarith [hβQ.2]⟩
    ⟨by linarith [hβ₂.1], by linarith [hβ₂.2]⟩
    (by linarith) (by linarith) hsin_d hcos_d with hok | hbad
  · exact hok
  · exfalso
    have habs : |β₂ + 2 * a| < π - diskHalfAngle O r :=
      abs_lt.mpr ⟨by linarith [hβ₂.1], by linarith [hβQ.2, ham, hbad]⟩
    have hclt : cos (π - diskHalfAngle O r) < cos (β₂ + 2 * a) := by
      have := strictAntiOn_cos ⟨abs_nonneg _, by linarith [habs]⟩
        ⟨by linarith [diskHalfAngle_lt_pi hr hcross], by linarith⟩ habs
      rwa [cos_abs] at this
    have hct : cos (β₂ + 2 * a) = -sin (φ + a) := by
      rw [Real.cos_add, hc₂, hs₂]
      have h := Real.sin_add (φ - a) (2 * a)
      rw [show (φ - a) + 2 * a = φ + a by ring] at h; linarith
    have hca := neg_r_mul_cos_diskHalfAngle hr hcross
    have hcα : cos (π - diskHalfAngle O r) = O.2 / r := by
      rw [Real.cos_pi_sub]; field_simp [hr.ne'] at hca ⊢; linarith
    rw [hcα, hct] at hclt
    have hmul := mul_lt_mul_of_pos_left hclt hr
    have h1 : r * (O.2 / r) = O.2 := by field_simp [hr.ne']
    have hP₁y' : P₁.2 = O.2 + r * sin (φ + a) := by rw [hP₁]
    linarith

lemma upperAngle_diff_eq_two_mul {O P₁ Pout P₂ : ℝ × ℝ} {r φ a m : ℝ}
    (hr : 0 < r) (hcross : |O.2| < r)
    (ha : 0 < a) (hm : 0 < m) (ham : a + m < π)
    (hP₁ : P₁ = (O.1 - r * cos (φ - a), O.2 - r * sin (φ - a)))
    (hPout : Pout = (O.1 - r * cos (φ - a - 2 * m), O.2 - r * sin (φ - a - 2 * m)))
    (hP₂ : P₂ = (O.1 - r * cos (φ + a), O.2 - r * sin (φ + a)))
    (hP₁y : 0 < P₁.2) (hPouty : 0 < Pout.2) (hP₂y : P₂.2 < 0) :
    upperAngle O r Pout - upperAngle O r P₁ = 2 * m := by
  have hon₁ : (P₁.1 - O.1) ^ 2 + (P₁.2 - O.2) ^ 2 = r ^ 2 := by
    rw [hP₁]; dsimp only; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a)
  have honP : (Pout.1 - O.1) ^ 2 + (Pout.2 - O.2) ^ 2 = r ^ 2 := by
    rw [hPout]; dsimp only; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a - 2 * m)
  have hα₁ := upperAngle_bounds_of_pos hr hcross hon₁ hP₁y
  have hαP := upperAngle_bounds_of_pos hr hcross honP hPouty
  set α₁ := upperAngle O r P₁; set αP := upperAngle O r Pout
  have hs₁ : sin α₁ = -cos (φ - a) := by rw [sin_upperAngle hr hon₁, hP₁]; dsimp only; field_simp [hr.ne']; ring
  have hc₁ : cos α₁ = -sin (φ - a) := by rw [cos_upperAngle hr hon₁, hP₁]; dsimp only; field_simp [hr.ne']; ring
  have hsP : sin αP = -cos (φ - a - 2 * m) := by rw [sin_upperAngle hr honP, hPout]; dsimp only; field_simp [hr.ne']; ring
  have hcP : cos αP = -sin (φ - a - 2 * m) := by rw [cos_upperAngle hr honP, hPout]; dsimp only; field_simp [hr.ne']; ring
  have hsin_d : sin (αP - α₁) = sin (2 * m) := by
    rw [Real.sin_sub, hsP, hc₁, hcP, hs₁]
    have h := Real.sin_sub (φ - a) (φ - a - 2 * m)
    rw [show (φ - a) - (φ - a - 2 * m) = 2 * m by ring] at h; linarith
  have hcos_d : cos (αP - α₁) = cos (2 * m) := by
    rw [Real.cos_sub, hcP, hc₁, hsP, hs₁]
    have h := Real.cos_sub (φ - a) (φ - a - 2 * m)
    rw [show (φ - a) - (φ - a - 2 * m) = 2 * m by ring] at h; linarith
  have hαl := diskHalfAngle_lt_pi hr hcross
  rcases diff_eq_or_sub_two_pi
    ⟨by linarith [hα₁.1], by linarith [hα₁.2]⟩
    ⟨by linarith [hαP.1], by linarith [hαP.2]⟩
    (by linarith) (by linarith) hsin_d hcos_d with hok | hbad
  · exact hok
  · exfalso
    have habs : |α₁ - 2 * a| < diskHalfAngle O r :=
      abs_lt.mpr ⟨by linarith [hαP.1, ham, hbad], by linarith [hα₁.2]⟩
    have hclt : cos (diskHalfAngle O r) < cos (α₁ - 2 * a) := by
      have := strictAntiOn_cos ⟨abs_nonneg _, by linarith [habs]⟩
        ⟨(diskHalfAngle_pos hr hcross).le, hαl.le⟩ habs
      rwa [cos_abs] at this
    have hct : cos (α₁ - 2 * a) = -sin (φ + a) := by
      rw [Real.cos_sub, hc₁, hs₁]
      have h := Real.sin_add (φ - a) (2 * a)
      rw [show (φ - a) + 2 * a = φ + a by ring] at h; linarith
    have hca := neg_r_mul_cos_diskHalfAngle hr hcross
    have hcα : cos (diskHalfAngle O r) = -O.2 / r := by field_simp [hr.ne'] at hca ⊢; linarith
    rw [hcα, hct] at hclt
    have hmul := mul_lt_mul_of_pos_left hclt hr
    have h1 : r * (-O.2 / r) = -O.2 := by field_simp [hr.ne']
    have hP₂y' : P₂.2 = O.2 - r * sin (φ + a) := by rw [hP₂]
    linarith

lemma upperAngle_diff_small_pos {O Pin P₁ P₂ : ℝ × ℝ} {r φ a δ : ℝ}
    (hr : 0 < r) (hcross : |O.2| < r)
    (ha : 0 < a) (hδ0 : 0 < δ) (hδ1 : δ < π)
    (hPin : Pin = (O.1 + r * cos (φ + a + δ), O.2 + r * sin (φ + a + δ)))
    (hP₁ : P₁ = (O.1 + r * cos (φ + a), O.2 + r * sin (φ + a)))
    (hP₂ : P₂ = (O.1 + r * cos (φ - a), O.2 + r * sin (φ - a)))
    (hPiny : 0 < Pin.2) (hP₁y : 0 < P₁.2) (hP₂y : P₂.2 < 0)
    (ha_small : 2 * a < 2 * π - δ) :
    upperAngle O r P₁ - upperAngle O r Pin = δ := by
  have honIn : (Pin.1 - O.1) ^ 2 + (Pin.2 - O.2) ^ 2 = r ^ 2 := by
    rw [hPin]; dsimp only; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a + δ)
  have hon₁ : (P₁.1 - O.1) ^ 2 + (P₁.2 - O.2) ^ 2 = r ^ 2 := by
    rw [hP₁]; dsimp only; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a)
  have hαIn := upperAngle_bounds_of_pos hr hcross honIn hPiny
  have hα₁ := upperAngle_bounds_of_pos hr hcross hon₁ hP₁y
  set αIn := upperAngle O r Pin; set α₁ := upperAngle O r P₁
  have hsIn : sin αIn = cos (φ + a + δ) := by rw [sin_upperAngle hr honIn, hPin]; dsimp only; field_simp [hr.ne']; ring
  have hcIn : cos αIn = sin (φ + a + δ) := by rw [cos_upperAngle hr honIn, hPin]; dsimp only; field_simp [hr.ne']; ring
  have hs₁ : sin α₁ = cos (φ + a) := by rw [sin_upperAngle hr hon₁, hP₁]; dsimp only; field_simp [hr.ne']; ring
  have hc₁ : cos α₁ = sin (φ + a) := by rw [cos_upperAngle hr hon₁, hP₁]; dsimp only; field_simp [hr.ne']; ring
  have hsin_d : sin (α₁ - αIn) = sin δ := by
    rw [Real.sin_sub, hs₁, hcIn, hc₁, hsIn]
    have h := Real.sin_sub (φ + a + δ) (φ + a)
    rw [show (φ + a + δ) - (φ + a) = δ by ring] at h; linarith
  have hcos_d : cos (α₁ - αIn) = cos δ := by
    rw [Real.cos_sub, hc₁, hcIn, hs₁, hsIn]
    have h := Real.cos_sub (φ + a + δ) (φ + a)
    rw [show (φ + a + δ) - (φ + a) = δ by ring] at h; linarith
  have hαl := diskHalfAngle_lt_pi hr hcross
  rcases diff_eq_or_sub_two_pi
    ⟨by linarith [hαIn.1], by linarith [hαIn.2]⟩
    ⟨by linarith [hα₁.1], by linarith [hα₁.2]⟩
    hδ0 (by linarith) hsin_d hcos_d with hok | hbad
  · exact hok
  · exfalso
    have habs : |α₁ + 2 * a| < diskHalfAngle O r :=
      abs_lt.mpr ⟨by linarith [hα₁.1], by linarith [hαIn.2, hbad, ha_small]⟩
    have hclt : cos (diskHalfAngle O r) < cos (α₁ + 2 * a) := by
      have := strictAntiOn_cos ⟨abs_nonneg _, by linarith [habs]⟩
        ⟨(diskHalfAngle_pos hr hcross).le, hαl.le⟩ habs
      rwa [cos_abs] at this
    have hct : cos (α₁ + 2 * a) = sin (φ - a) := by
      rw [Real.cos_add, hc₁, hs₁]
      have h := Real.sin_sub (φ + a) (2 * a)
      rw [show (φ + a) - 2 * a = φ - a by ring] at h; linarith
    have hca := neg_r_mul_cos_diskHalfAngle hr hcross
    have hcα : cos (diskHalfAngle O r) = -O.2 / r := by field_simp [hr.ne'] at hca ⊢; linarith
    rw [hcα, hct] at hclt
    have hmul := mul_lt_mul_of_pos_left hclt hr
    have h1 : r * (-O.2 / r) = -O.2 := by field_simp [hr.ne']
    have hP₂y' : P₂.2 = O.2 + r * sin (φ - a) := by rw [hP₂]
    linarith

lemma lowerAngle_diff_small_pos {O P₂ Qout P₁ : ℝ × ℝ} {r φ a δ : ℝ}
    (hr : 0 < r) (hcross : |O.2| < r)
    (ha : 0 < a) (hδ0 : 0 < δ) (hδ1 : δ < π)
    (hP₂ : P₂ = (O.1 - r * cos (φ + a), O.2 - r * sin (φ + a)))
    (hQout : Qout = (O.1 - r * cos (φ + a + δ), O.2 - r * sin (φ + a + δ)))
    (hP₁ : P₁ = (O.1 - r * cos (φ - a), O.2 - r * sin (φ - a)))
    (hP₂y : P₂.2 < 0) (hQouty : Qout.2 < 0) (hP₁y : 0 < P₁.2)
    (ha_small : 2 * a < 2 * π - δ) :
    lowerAngle O r Qout - lowerAngle O r P₂ = δ := by
  have hon₂ : (P₂.1 - O.1) ^ 2 + (P₂.2 - O.2) ^ 2 = r ^ 2 := by
    rw [hP₂]; dsimp only; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a)
  have honQ : (Qout.1 - O.1) ^ 2 + (Qout.2 - O.2) ^ 2 = r ^ 2 := by
    rw [hQout]; dsimp only; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a + δ)
  have hβ₂ := lowerAngle_bounds_of_neg hr hcross hon₂ hP₂y
  have hβQ := lowerAngle_bounds_of_neg hr hcross honQ hQouty
  set β₂ := lowerAngle O r P₂; set βQ := lowerAngle O r Qout
  have hs₂ : sin β₂ = -cos (φ + a) := by rw [sin_lowerAngle hr hon₂, hP₂]; dsimp only; field_simp [hr.ne']; ring
  have hc₂ : cos β₂ = sin (φ + a) := by rw [cos_lowerAngle hr hon₂, hP₂]; dsimp only; field_simp [hr.ne']; ring
  have hsQ : sin βQ = -cos (φ + a + δ) := by rw [sin_lowerAngle hr honQ, hQout]; dsimp only; field_simp [hr.ne']; ring
  have hcQ : cos βQ = sin (φ + a + δ) := by rw [cos_lowerAngle hr honQ, hQout]; dsimp only; field_simp [hr.ne']; ring
  have hsin_d : sin (βQ - β₂) = sin δ := by
    rw [Real.sin_sub, hsQ, hc₂, hcQ, hs₂]
    have h := Real.sin_sub (φ + a + δ) (φ + a)
    rw [show (φ + a + δ) - (φ + a) = δ by ring] at h; linarith
  have hcos_d : cos (βQ - β₂) = cos δ := by
    rw [Real.cos_sub, hcQ, hc₂, hsQ, hs₂]
    have h := Real.cos_sub (φ + a + δ) (φ + a)
    rw [show (φ + a + δ) - (φ + a) = δ by ring] at h; linarith
  have hαp := diskHalfAngle_pos hr hcross
  rcases diff_eq_or_sub_two_pi
    ⟨by linarith [hβ₂.1], by linarith [hβ₂.2]⟩
    ⟨by linarith [hβQ.1], by linarith [hβQ.2]⟩
    hδ0 (by linarith) hsin_d hcos_d with hok | hbad
  · exact hok
  · exfalso
    have habs : |β₂ - 2 * a| < π - diskHalfAngle O r :=
      abs_lt.mpr ⟨by linarith [hβQ.1, hbad, ha_small], by linarith [hβ₂.2]⟩
    have hclt : cos (π - diskHalfAngle O r) < cos (β₂ - 2 * a) := by
      have := strictAntiOn_cos ⟨abs_nonneg _, by linarith [habs]⟩
        ⟨by linarith [diskHalfAngle_lt_pi hr hcross], by linarith⟩ habs
      rwa [cos_abs] at this
    have hct : cos (β₂ - 2 * a) = sin (φ - a) := by
      rw [Real.cos_sub, hc₂, hs₂]
      have h := Real.sin_sub (φ + a) (2 * a)
      rw [show (φ + a) - 2 * a = φ - a by ring] at h; linarith
    have hca := neg_r_mul_cos_diskHalfAngle hr hcross
    have hcα : cos (π - diskHalfAngle O r) = O.2 / r := by
      rw [Real.cos_pi_sub]; field_simp [hr.ne'] at hca ⊢; linarith
    rw [hcα, hct] at hclt
    have hmul := mul_lt_mul_of_pos_left hclt hr
    have h1 : r * (O.2 / r) = O.2 := by field_simp [hr.ne']
    have hP₁y' : P₁.2 = O.2 - r * sin (φ - a) := by rw [hP₁]
    linarith

/-- 左接触盘 `DiskData`（上轨 `0`、下轨 `2 r m`） -/
noncomputable def mkDiskLeft (O : ℝ × ℝ) (r φ a m : ℝ) (P₁ P₂ Qin : ℝ × ℝ)
    (hr : 0 < r) (hcross : |O.2| < r) (ha : 0 < a) (hm : 0 < m) (ham : a + m < π)
    (hP₁ : P₁ = (O.1 + r * cos (φ + a), O.2 + r * sin (φ + a)))
    (hP₂ : P₂ = (O.1 + r * cos (φ - a), O.2 + r * sin (φ - a)))
    (hQin : Qin = (O.1 + r * cos (φ - a - 2 * m), O.2 + r * sin (φ - a - 2 * m)))
    (hP₁y : 0 < P₁.2) (hP₂y : P₂.2 < 0) (hQiny : Qin.2 < 0) :
    DiskData (fun i : Bool => if i then toP P₁ else toP Qin)
             (fun i : Bool => if i then toP P₁ else toP P₂) where
  x := O.1; r := r; a := diskHalfAngle O r
  hr := hr.le; ha := (diskHalfAngle_pos hr hcross).le; bound := (diskHalfAngle_lt_pi hr hcross).le
  u := fun i => if i then upperAngle O r P₁ else lowerAngle O r Qin
  v := fun i => if i then upperAngle O r P₁ else lowerAngle O r P₂
  lo := fun i => by
    cases i
    · exact (lowerAngle_bounds_of_neg hr hcross (by rw [hQin]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a - 2 * m)) hQiny).1.le
    · exact (upperAngle_bounds_of_pos hr hcross (by rw [hP₁]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a)) hP₁y).1.le
  order := fun i => by
    cases i
    · change lowerAngle O r Qin ≤ lowerAngle O r P₂
      linarith [lowerAngle_diff_eq_two_mul hr hcross ha hm ham hQin hP₂ hP₁ hQiny hP₂y hP₁y]
    · exact le_rfl
  hi := fun i => by
    cases i
    · exact (lowerAngle_bounds_of_neg hr hcross (by rw [hP₂]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a)) hP₂y).2.le
    · exact (upperAngle_bounds_of_pos hr hcross (by rw [hP₁]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a)) hP₁y).2.le
  start := fun i => by
    cases i
    · exact (xyArc_lowerAngle hr hcross (by rw [hQin]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a - 2 * m))).symm
    · exact (xyArc_upperAngle hr hcross (by rw [hP₁]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a))).symm
  stop := fun i => by
    cases i
    · exact (xyArc_lowerAngle hr hcross (by rw [hP₂]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a))).symm
    · exact (xyArc_upperAngle hr hcross (by rw [hP₁]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a))).symm

lemma mkDiskLeft_cost_rail {O P₁ P₂ Qin : ℝ × ℝ} {r φ a m : ℝ}
    (hr : 0 < r) (hcross : |O.2| < r) (ha : 0 < a) (hm : 0 < m) (ham : a + m < π)
    (hP₁ : P₁ = (O.1 + r * cos (φ + a), O.2 + r * sin (φ + a)))
    (hP₂ : P₂ = (O.1 + r * cos (φ - a), O.2 + r * sin (φ - a)))
    (hQin : Qin = (O.1 + r * cos (φ - a - 2 * m), O.2 + r * sin (φ - a - 2 * m)))
    (hP₁y : 0 < P₁.2) (hP₂y : P₂.2 < 0) (hQiny : Qin.2 < 0) :
    let d := mkDiskLeft O r φ a m P₁ P₂ Qin hr hcross ha hm ham hP₁ hP₂ hQin hP₁y hP₂y hQiny
    d.cost.rail true = 0 ∧ d.cost.rail false = 2 * (r * m) := by
  refine ⟨by simp [mkDiskLeft, DiskData.cost], ?_⟩
  simp only [mkDiskLeft, DiskData.cost, Bool.false_eq_true, ite_false]
  rw [lowerAngle_diff_eq_two_mul hr hcross ha hm ham hQin hP₂ hP₁ hQiny hP₂y hP₁y]; ring

/-- 右接触盘 `DiskData`（下轨 `0`、上轨 `2 r m`） -/
noncomputable def mkDiskRight (O : ℝ × ℝ) (r φ a m : ℝ) (P₁ P₂ Pout : ℝ × ℝ)
    (hr : 0 < r) (hcross : |O.2| < r) (ha : 0 < a) (hm : 0 < m) (ham : a + m < π)
    (hP₁ : P₁ = (O.1 - r * cos (φ - a), O.2 - r * sin (φ - a)))
    (hP₂ : P₂ = (O.1 - r * cos (φ + a), O.2 - r * sin (φ + a)))
    (hPout : Pout = (O.1 - r * cos (φ - a - 2 * m), O.2 - r * sin (φ - a - 2 * m)))
    (hP₁y : 0 < P₁.2) (hP₂y : P₂.2 < 0) (hPouty : 0 < Pout.2) :
    DiskData (fun i : Bool => if i then toP P₁ else toP P₂)
             (fun i : Bool => if i then toP Pout else toP P₂) where
  x := O.1; r := r; a := diskHalfAngle O r
  hr := hr.le; ha := (diskHalfAngle_pos hr hcross).le; bound := (diskHalfAngle_lt_pi hr hcross).le
  u := fun i => if i then upperAngle O r P₁ else lowerAngle O r P₂
  v := fun i => if i then upperAngle O r Pout else lowerAngle O r P₂
  lo := fun i => by
    cases i
    · exact (lowerAngle_bounds_of_neg hr hcross (by rw [hP₂]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a)) hP₂y).1.le
    · exact (upperAngle_bounds_of_pos hr hcross (by rw [hP₁]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a)) hP₁y).1.le
  order := fun i => by
    cases i
    · exact le_rfl
    · change upperAngle O r P₁ ≤ upperAngle O r Pout
      linarith [upperAngle_diff_eq_two_mul hr hcross ha hm ham hP₁ hPout hP₂ hP₁y hPouty hP₂y]
  hi := fun i => by
    cases i
    · exact (lowerAngle_bounds_of_neg hr hcross (by rw [hP₂]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a)) hP₂y).2.le
    · exact (upperAngle_bounds_of_pos hr hcross (by rw [hPout]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a - 2 * m)) hPouty).2.le
  start := fun i => by
    cases i
    · exact (xyArc_lowerAngle hr hcross (by rw [hP₂]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a))).symm
    · exact (xyArc_upperAngle hr hcross (by rw [hP₁]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a))).symm
  stop := fun i => by
    cases i
    · exact (xyArc_lowerAngle hr hcross (by rw [hP₂]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a))).symm
    · exact (xyArc_upperAngle hr hcross (by rw [hPout]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a - 2 * m))).symm

lemma mkDiskRight_cost_rail {O P₁ P₂ Pout : ℝ × ℝ} {r φ a m : ℝ}
    (hr : 0 < r) (hcross : |O.2| < r) (ha : 0 < a) (hm : 0 < m) (ham : a + m < π)
    (hP₁ : P₁ = (O.1 - r * cos (φ - a), O.2 - r * sin (φ - a)))
    (hP₂ : P₂ = (O.1 - r * cos (φ + a), O.2 - r * sin (φ + a)))
    (hPout : Pout = (O.1 - r * cos (φ - a - 2 * m), O.2 - r * sin (φ - a - 2 * m)))
    (hP₁y : 0 < P₁.2) (hP₂y : P₂.2 < 0) (hPouty : 0 < Pout.2) :
    let d := mkDiskRight O r φ a m P₁ P₂ Pout hr hcross ha hm ham hP₁ hP₂ hPout hP₁y hP₂y hPouty
    d.cost.rail true = 2 * (r * m) ∧ d.cost.rail false = 0 := by
  refine ⟨?_, by simp [mkDiskRight, DiskData.cost]⟩
  simp only [mkDiskRight, DiskData.cost, ite_true]
  rw [upperAngle_diff_eq_two_mul hr hcross ha hm ham hP₁ hPout hP₂ hP₁y hPouty hP₂y]; ring

/-- 左开轨盘 `DiskData`（上轨 `ε > 0`、下轨 `2 r m - ε > 0`） -/
noncomputable def mkDiskLeftOpen (O : ℝ × ℝ) (r φ a m ε : ℝ) (Pin Qin P₁ P₂ : ℝ × ℝ)
    (hr : 0 < r) (hcross : |O.2| < r) (ha : 0 < a) (_hm : 0 < m) (ham : a + m < π)
    (hε0 : 0 < ε) (hε1 : ε < 2 * r * m) (hε_pi : ε / r < π)
    (hPin : Pin = (O.1 + r * cos (φ + a + ε / r), O.2 + r * sin (φ + a + ε / r)))
    (hQin : Qin = (O.1 + r * cos (φ - a - 2 * m + ε / r), O.2 + r * sin (φ - a - 2 * m + ε / r)))
    (hP₁ : P₁ = (O.1 + r * cos (φ + a), O.2 + r * sin (φ + a)))
    (hP₂ : P₂ = (O.1 + r * cos (φ - a), O.2 + r * sin (φ - a)))
    (hPiny : 0 < Pin.2) (hQiny : Qin.2 < 0) (hP₁y : 0 < P₁.2) (hP₂y : P₂.2 < 0) :
    DiskData (fun i : Bool => if i then toP Pin else toP Qin)
             (fun i : Bool => if i then toP P₁ else toP P₂) where
  x := O.1; r := r; a := diskHalfAngle O r
  hr := hr.le; ha := (diskHalfAngle_pos hr hcross).le; bound := (diskHalfAngle_lt_pi hr hcross).le
  u := fun i => if i then upperAngle O r Pin else lowerAngle O r Qin
  v := fun i => if i then upperAngle O r P₁ else lowerAngle O r P₂
  lo := fun i => by
    cases i
    · exact (lowerAngle_bounds_of_neg hr hcross (by rw [hQin]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a - 2 * m + ε / r)) hQiny).1.le
    · exact (upperAngle_bounds_of_pos hr hcross (by rw [hPin]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a + ε / r)) hPiny).1.le
  order := fun i => by
    cases i
    · change lowerAngle O r Qin ≤ lowerAngle O r P₂
      have hm' : 0 < m - ε / (2 * r) := by
        have : ε / (2 * r) < m := (div_lt_iff₀ (by linarith)).mpr (by linarith)
        linarith
      have harg : φ - a - 2 * m + ε / r = φ - a - 2 * (m - ε / (2 * r)) := by
        field_simp [hr.ne']; ring
      have hQin' : Qin = (O.1 + r * cos (φ - a - 2 * (m - ε / (2 * r))),
                          O.2 + r * sin (φ - a - 2 * (m - ε / (2 * r)))) := by
        rw [hQin, harg]
      linarith [lowerAngle_diff_eq_two_mul hr hcross ha hm' (by linarith [show 0 < ε / (2 * r) by positivity])
        hQin' hP₂ hP₁ hQiny hP₂y hP₁y]
    · change upperAngle O r Pin ≤ upperAngle O r P₁
      have hδp : 0 < ε / r := div_pos hε0 hr
      have ha_sm : 2 * a < 2 * π - ε / r := by
        have : ε / r < 2 * m := (div_lt_iff₀ hr).mpr (by linarith)
        linarith
      linarith [upperAngle_diff_small_pos hr hcross ha hδp hε_pi hPin hP₁ hP₂ hPiny hP₁y hP₂y ha_sm]
  hi := fun i => by
    cases i
    · exact (lowerAngle_bounds_of_neg hr hcross (by rw [hP₂]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a)) hP₂y).2.le
    · exact (upperAngle_bounds_of_pos hr hcross (by rw [hP₁]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a)) hP₁y).2.le
  start := fun i => by
    cases i
    · exact (xyArc_lowerAngle hr hcross (by rw [hQin]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a - 2 * m + ε / r))).symm
    · exact (xyArc_upperAngle hr hcross (by rw [hPin]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a + ε / r))).symm
  stop := fun i => by
    cases i
    · exact (xyArc_lowerAngle hr hcross (by rw [hP₂]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a))).symm
    · exact (xyArc_upperAngle hr hcross (by rw [hP₁]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a))).symm

lemma mkDiskLeftOpen_cost_rail {O Pin Qin P₁ P₂ : ℝ × ℝ} {r φ a m ε : ℝ}
    (hr : 0 < r) (hcross : |O.2| < r) (ha : 0 < a) (_hm : 0 < m) (ham : a + m < π)
    (hε0 : 0 < ε) (hε1 : ε < 2 * r * m) (hε_pi : ε / r < π)
    (hPin : Pin = (O.1 + r * cos (φ + a + ε / r), O.2 + r * sin (φ + a + ε / r)))
    (hQin : Qin = (O.1 + r * cos (φ - a - 2 * m + ε / r), O.2 + r * sin (φ - a - 2 * m + ε / r)))
    (hP₁ : P₁ = (O.1 + r * cos (φ + a), O.2 + r * sin (φ + a)))
    (hP₂ : P₂ = (O.1 + r * cos (φ - a), O.2 + r * sin (φ - a)))
    (hPiny : 0 < Pin.2) (hQiny : Qin.2 < 0) (hP₁y : 0 < P₁.2) (hP₂y : P₂.2 < 0) :
    let d := mkDiskLeftOpen O r φ a m ε Pin Qin P₁ P₂ hr hcross ha _hm ham hε0 hε1 hε_pi
      hPin hQin hP₁ hP₂ hPiny hQiny hP₁y hP₂y
    d.cost.rail true = ε ∧ d.cost.rail false = 2 * (r * m) - ε := by
  constructor
  · simp only [mkDiskLeftOpen, DiskData.cost, ite_true]
    have ha_sm : 2 * a < 2 * π - ε / r := by
      have : ε / r < 2 * m := (div_lt_iff₀ hr).mpr (by linarith)
      linarith
    rw [upperAngle_diff_small_pos hr hcross ha (div_pos hε0 hr) hε_pi hPin hP₁ hP₂ hPiny hP₁y hP₂y ha_sm]
    field_simp [hr.ne']
  · simp only [mkDiskLeftOpen, DiskData.cost, Bool.false_eq_true, ite_false]
    have hm' : 0 < m - ε / (2 * r) := by
      have : ε / (2 * r) < m := (div_lt_iff₀ (by linarith)).mpr (by linarith)
      linarith
    have harg : φ - a - 2 * m + ε / r = φ - a - 2 * (m - ε / (2 * r)) := by
      field_simp [hr.ne']; ring
    have hQin' : Qin = (O.1 + r * cos (φ - a - 2 * (m - ε / (2 * r))),
                        O.2 + r * sin (φ - a - 2 * (m - ε / (2 * r)))) := by
      rw [hQin, harg]
    rw [lowerAngle_diff_eq_two_mul hr hcross ha hm' (by linarith [show 0 < ε / (2 * r) by positivity])
      hQin' hP₂ hP₁ hQiny hP₂y hP₁y]
    field_simp [hr.ne']

/-- 右开轨盘 `DiskData`（上轨 `2 r m - ε > 0`、下轨 `ε > 0`） -/
noncomputable def mkDiskRightOpen (O : ℝ × ℝ) (r φ a m ε : ℝ) (P₁ P₂ Pout Qout : ℝ × ℝ)
    (hr : 0 < r) (hcross : |O.2| < r) (ha : 0 < a) (_hm : 0 < m) (ham : a + m < π)
    (hε0 : 0 < ε) (hε1 : ε < 2 * r * m) (hε_pi : ε / r < π)
    (hP₁ : P₁ = (O.1 - r * cos (φ - a), O.2 - r * sin (φ - a)))
    (hP₂ : P₂ = (O.1 - r * cos (φ + a), O.2 - r * sin (φ + a)))
    (hPout : Pout = (O.1 - r * cos (φ - a - 2 * m + ε / r), O.2 - r * sin (φ - a - 2 * m + ε / r)))
    (hQout : Qout = (O.1 - r * cos (φ + a + ε / r), O.2 - r * sin (φ + a + ε / r)))
    (hP₁y : 0 < P₁.2) (hP₂y : P₂.2 < 0) (hPouty : 0 < Pout.2) (hQouty : Qout.2 < 0) :
    DiskData (fun i : Bool => if i then toP P₁ else toP P₂)
             (fun i : Bool => if i then toP Pout else toP Qout) where
  x := O.1; r := r; a := diskHalfAngle O r
  hr := hr.le; ha := (diskHalfAngle_pos hr hcross).le; bound := (diskHalfAngle_lt_pi hr hcross).le
  u := fun i => if i then upperAngle O r P₁ else lowerAngle O r P₂
  v := fun i => if i then upperAngle O r Pout else lowerAngle O r Qout
  lo := fun i => by
    cases i
    · exact (lowerAngle_bounds_of_neg hr hcross (by rw [hP₂]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a)) hP₂y).1.le
    · exact (upperAngle_bounds_of_pos hr hcross (by rw [hP₁]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a)) hP₁y).1.le
  order := fun i => by
    cases i
    · change lowerAngle O r P₂ ≤ lowerAngle O r Qout
      have hδp : 0 < ε / r := div_pos hε0 hr
      have ha_sm : 2 * a < 2 * π - ε / r := by
        have : ε / r < 2 * m := (div_lt_iff₀ hr).mpr (by linarith)
        linarith
      linarith [lowerAngle_diff_small_pos hr hcross ha hδp hε_pi hP₂ hQout hP₁ hP₂y hQouty hP₁y ha_sm]
    · change upperAngle O r P₁ ≤ upperAngle O r Pout
      have hm' : 0 < m - ε / (2 * r) := by
        have : ε / (2 * r) < m := (div_lt_iff₀ (by linarith)).mpr (by linarith)
        linarith
      have harg : φ - a - 2 * m + ε / r = φ - a - 2 * (m - ε / (2 * r)) := by
        field_simp [hr.ne']; ring
      have hPout' : Pout = (O.1 - r * cos (φ - a - 2 * (m - ε / (2 * r))),
                            O.2 - r * sin (φ - a - 2 * (m - ε / (2 * r)))) := by
        rw [hPout, harg]
      linarith [upperAngle_diff_eq_two_mul hr hcross ha hm' (by linarith [show 0 < ε / (2 * r) by positivity])
        hP₁ hPout' hP₂ hP₁y hPouty hP₂y]
  hi := fun i => by
    cases i
    · exact (lowerAngle_bounds_of_neg hr hcross (by rw [hQout]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a + ε / r)) hQouty).2.le
    · exact (upperAngle_bounds_of_pos hr hcross (by rw [hPout]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a - 2 * m + ε / r)) hPouty).2.le
  start := fun i => by
    cases i
    · exact (xyArc_lowerAngle hr hcross (by rw [hP₂]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a))).symm
    · exact (xyArc_upperAngle hr hcross (by rw [hP₁]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a))).symm
  stop := fun i => by
    cases i
    · exact (xyArc_lowerAngle hr hcross (by rw [hQout]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ + a + ε / r))).symm
    · exact (xyArc_upperAngle hr hcross (by rw [hPout]; dsimp; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq (φ - a - 2 * m + ε / r))).symm

lemma mkDiskRightOpen_cost_rail {O P₁ P₂ Pout Qout : ℝ × ℝ} {r φ a m ε : ℝ}
    (hr : 0 < r) (hcross : |O.2| < r) (ha : 0 < a) (_hm : 0 < m) (ham : a + m < π)
    (hε0 : 0 < ε) (hε1 : ε < 2 * r * m) (hε_pi : ε / r < π)
    (hP₁ : P₁ = (O.1 - r * cos (φ - a), O.2 - r * sin (φ - a)))
    (hP₂ : P₂ = (O.1 - r * cos (φ + a), O.2 - r * sin (φ + a)))
    (hPout : Pout = (O.1 - r * cos (φ - a - 2 * m + ε / r), O.2 - r * sin (φ - a - 2 * m + ε / r)))
    (hQout : Qout = (O.1 - r * cos (φ + a + ε / r), O.2 - r * sin (φ + a + ε / r)))
    (hP₁y : 0 < P₁.2) (hP₂y : P₂.2 < 0) (hPouty : 0 < Pout.2) (hQouty : Qout.2 < 0) :
    let d := mkDiskRightOpen O r φ a m ε P₁ P₂ Pout Qout hr hcross ha _hm ham hε0 hε1 hε_pi
      hP₁ hP₂ hPout hQout hP₁y hP₂y hPouty hQouty
    d.cost.rail true = 2 * (r * m) - ε ∧ d.cost.rail false = ε := by
  constructor
  · simp only [mkDiskRightOpen, DiskData.cost, ite_true]
    have hm' : 0 < m - ε / (2 * r) := by
      have : ε / (2 * r) < m := (div_lt_iff₀ (by linarith)).mpr (by linarith)
      linarith
    have harg : φ - a - 2 * m + ε / r = φ - a - 2 * (m - ε / (2 * r)) := by
      field_simp [hr.ne']; ring
    have hPout' : Pout = (O.1 - r * cos (φ - a - 2 * (m - ε / (2 * r))),
                          O.2 - r * sin (φ - a - 2 * (m - ε / (2 * r)))) := by
      rw [hPout, harg]
    rw [upperAngle_diff_eq_two_mul hr hcross ha hm' (by linarith [show 0 < ε / (2 * r) by positivity])
      hP₁ hPout' hP₂ hP₁y hPouty hP₂y]
    field_simp [hr.ne']
  · simp only [mkDiskRightOpen, DiskData.cost, Bool.false_eq_true, ite_false]
    have ha_sm : 2 * a < 2 * π - ε / r := by
      have : ε / r < 2 * m := (div_lt_iff₀ hr).mpr (by linarith)
      linarith
    rw [lowerAngle_diff_small_pos hr hcross ha (div_pos hε0 hr) hε_pi hP₂ hQout hP₁ hP₂y hQouty hP₁y ha_sm]
    field_simp [hr.ne']

/-! ## 第四部分：保刚体搬运的 `DiskData` 与 `OpenChain`（未动边界精确保持） -/

noncomputable def diskRigidMove {p q : Sites} (d : DiskData p q)
    (ψ : ℝ) (t : ℝ × ℝ) (hr : 0 < d.r)
    (hcross : |(rigidCS (cos ψ) (sin ψ) t (d.x, -d.r * cos d.a)).2| < d.r)
    (hlo : ∀ i, -radian (diskHalfAngle (rigidCS (cos ψ) (sin ψ) t (d.x, -d.r * cos d.a)) d.r) i ≤
      d.u i + (if i then -ψ else ψ))
    (hhi : ∀ i, d.v i + (if i then -ψ else ψ) ≤
      radian (diskHalfAngle (rigidCS (cos ψ) (sin ψ) t (d.x, -d.r * cos d.a)) d.r) i) :
    DiskData (fun i => toP (rigidCS (cos ψ) (sin ψ) t (ofP (p i))))
             (fun i => toP (rigidCS (cos ψ) (sin ψ) t (ofP (q i)))) where
  x := (rigidCS (cos ψ) (sin ψ) t (d.x, -d.r * cos d.a)).1
  r := d.r
  a := diskHalfAngle (rigidCS (cos ψ) (sin ψ) t (d.x, -d.r * cos d.a)) d.r
  hr := d.hr
  ha := (diskHalfAngle_pos hr hcross).le
  bound := (diskHalfAngle_lt_pi hr hcross).le
  u := fun i => d.u i + (if i then -ψ else ψ)
  v := fun i => d.v i + (if i then -ψ else ψ)
  lo := hlo
  order := fun i => by linarith [d.order i]
  hi := hhi
  start := fun i => by
    have hca := neg_r_mul_cos_diskHalfAngle hr hcross
    have hp := d.start i
    cases i
    · apply PiLp.ext; intro k; fin_cases k
      · change (rigidCS (cos ψ) (sin ψ) t (ofP (p false))).1 =
          (rigidCS (cos ψ) (sin ψ) t (d.x, -d.r * cos d.a)).1 + d.r * sin (d.u false + ψ)
        simp only [ofP, hp, xyArc, xy0, xy1, radian, Bool.false_eq_true, ite_false,
          cos_pi_sub, rigidCS, Real.sin_add]
        ring
      · change (rigidCS (cos ψ) (sin ψ) t (ofP (p false))).2 =
          (-1 : ℝ) * d.r * (cos (d.u false + ψ) - cos (π - diskHalfAngle (rigidCS (cos ψ) (sin ψ) t (d.x, -d.r * cos d.a)) d.r))
        simp only [ofP, hp, xyArc, xy0, xy1, radian, Bool.false_eq_true, ite_false,
          cos_pi_sub, rigidCS, Real.cos_add] at hca ⊢
        linarith
    · apply PiLp.ext; intro k; fin_cases k
      · change (rigidCS (cos ψ) (sin ψ) t (ofP (p true))).1 =
          (rigidCS (cos ψ) (sin ψ) t (d.x, -d.r * cos d.a)).1 + d.r * sin (d.u true + -ψ)
        simp only [ofP, hp, xyArc, xy0, xy1, radian, ite_true, one_mul,
          rigidCS, Real.sin_add, Real.sin_neg, Real.cos_neg]
        ring
      · change (rigidCS (cos ψ) (sin ψ) t (ofP (p true))).2 =
          (1 : ℝ) * d.r * (cos (d.u true + -ψ) - cos (diskHalfAngle (rigidCS (cos ψ) (sin ψ) t (d.x, -d.r * cos d.a)) d.r))
        simp only [ofP, hp, xyArc, xy0, xy1, radian, ite_true, one_mul,
          rigidCS, Real.cos_add, Real.sin_neg, Real.cos_neg] at hca ⊢
        linarith
  stop := fun i => by
    have hca := neg_r_mul_cos_diskHalfAngle hr hcross
    have hq := d.stop i
    cases i
    · apply PiLp.ext; intro k; fin_cases k
      · change (rigidCS (cos ψ) (sin ψ) t (ofP (q false))).1 =
          (rigidCS (cos ψ) (sin ψ) t (d.x, -d.r * cos d.a)).1 + d.r * sin (d.v false + ψ)
        simp only [ofP, hq, xyArc, xy0, xy1, radian, Bool.false_eq_true, ite_false,
          cos_pi_sub, rigidCS, Real.sin_add]
        ring
      · change (rigidCS (cos ψ) (sin ψ) t (ofP (q false))).2 =
          (-1 : ℝ) * d.r * (cos (d.v false + ψ) - cos (π - diskHalfAngle (rigidCS (cos ψ) (sin ψ) t (d.x, -d.r * cos d.a)) d.r))
        simp only [ofP, hq, xyArc, xy0, xy1, radian, Bool.false_eq_true, ite_false,
          cos_pi_sub, rigidCS, Real.cos_add] at hca ⊢
        linarith
    · apply PiLp.ext; intro k; fin_cases k
      · change (rigidCS (cos ψ) (sin ψ) t (ofP (q true))).1 =
          (rigidCS (cos ψ) (sin ψ) t (d.x, -d.r * cos d.a)).1 + d.r * sin (d.v true + -ψ)
        simp only [ofP, hq, xyArc, xy0, xy1, radian, ite_true, one_mul,
          rigidCS, Real.sin_add, Real.sin_neg, Real.cos_neg]
        ring
      · change (rigidCS (cos ψ) (sin ψ) t (ofP (q true))).2 =
          (1 : ℝ) * d.r * (cos (d.v true + -ψ) - cos (diskHalfAngle (rigidCS (cos ψ) (sin ψ) t (d.x, -d.r * cos d.a)) d.r))
        simp only [ofP, hq, xyArc, xy0, xy1, radian, ite_true, one_mul,
          rigidCS, Real.cos_add, Real.sin_neg, Real.cos_neg] at hca ⊢
        linarith

lemma diskRigidMove_cost {p q : Sites} (d : DiskData p q)
    (ψ : ℝ) (t : ℝ × ℝ) (hr : 0 < d.r)
    (hcross : |(rigidCS (cos ψ) (sin ψ) t (d.x, -d.r * cos d.a)).2| < d.r)
    (hlo : ∀ i, -radian (diskHalfAngle (rigidCS (cos ψ) (sin ψ) t (d.x, -d.r * cos d.a)) d.r) i ≤
      d.u i + (if i then -ψ else ψ))
    (hhi : ∀ i, d.v i + (if i then -ψ else ψ) ≤
      radian (diskHalfAngle (rigidCS (cos ψ) (sin ψ) t (d.x, -d.r * cos d.a)) d.r) i) :
    (diskRigidMove d ψ t hr hcross hlo hhi).cost = d.cost := by
  have hrail : (diskRigidMove d ψ t hr hcross hlo hhi).cost.rail = d.cost.rail := by
    funext i; simp only [DiskData.cost, diskRigidMove]; ring
  have hgate : (diskRigidMove d ψ t hr hcross hlo hhi).cost.gate = d.cost.gate := by
    simp only [DiskData.cost, toll]
    have hd := dist2_rigidCS (Real.cos_sq_add_sin_sq ψ) t (ofP (q true)) (ofP (q false))
    rw [dist_toP, hd, ← dist_toP, toP_ofP, toP_ofP]
  cases h1 : (diskRigidMove d ψ t hr hcross hlo hhi).cost
  cases h2 : d.cost
  simp_all

lemma rigidMove_angle_bounds {O' : ℝ × ℝ} {r θ : ℝ} {i : Bool}
    (hr : 0 < r) (hcross : |O'.2| < r) (hθ : θ ∈ Set.Ioo (-π) π)
    (hy : if i then 0 < O'.2 + r * cos θ else O'.2 - r * cos θ < 0) :
    -radian (diskHalfAngle O' r) i ≤ θ ∧ θ ≤ radian (diskHalfAngle O' r) i := by
  have hca := neg_r_mul_cos_diskHalfAngle hr hcross
  have hαp := diskHalfAngle_pos hr hcross
  have hαl := diskHalfAngle_lt_pi hr hcross
  cases i
  · simp only [Bool.false_eq_true, ite_false] at hy
    simp only [radian, Bool.false_eq_true, ite_false]
    have hlt : cos (π - diskHalfAngle O' r) < cos θ := by
      rw [Real.cos_pi_sub]
      have : -cos (diskHalfAngle O' r) = O'.2 / r := by field_simp [hr.ne'] at hca ⊢; linarith
      rw [this, div_lt_iff₀ hr]; linarith
    have habs : |θ| < π - diskHalfAngle O' r := by
      by_contra hge; push Not at hge
      have := strictAntiOn_cos.antitoneOn ⟨by linarith, by linarith⟩
        ⟨abs_nonneg _, (abs_lt.mpr hθ).le⟩ hge
      rw [cos_abs] at this; linarith
    exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2.le⟩
  · simp only [ite_true] at hy
    simp only [radian, ite_true]
    have hlt : cos (diskHalfAngle O' r) < cos θ := by
      have : cos (diskHalfAngle O' r) = -O'.2 / r := by field_simp [hr.ne'] at hca ⊢; linarith
      rw [this, div_lt_iff₀ hr]; linarith
    have habs : |θ| < diskHalfAngle O' r := by
      by_contra hge; push Not at hge
      have := strictAntiOn_cos.antitoneOn ⟨hαp.le, hαl.le⟩
        ⟨abs_nonneg _, (abs_lt.mpr hθ).le⟩ hge
      rw [cos_abs] at this; linarith
    exact ⟨(abs_lt.mp habs).1.le, (abs_lt.mp habs).2.le⟩

noncomputable def diskRigidMoveOfSign {p q : Sites} (d : DiskData p q)
    (ψ : ℝ) (t : ℝ × ℝ) (hr : 0 < d.r)
    (hcross : |(rigidCS (cos ψ) (sin ψ) t (d.x, -d.r * cos d.a)).2| < d.r)
    (hsu : ∀ i, d.u i + (if i then -ψ else ψ) ∈ Set.Ioo (-π) π)
    (hsv : ∀ i, d.v i + (if i then -ψ else ψ) ∈ Set.Ioo (-π) π)
    (hpu : ∀ i, (rigidCS (cos ψ) (sin ψ) t (ofP (p i))).2 = 0 ∨
      (if i then 0 < (rigidCS (cos ψ) (sin ψ) t (ofP (p i))).2
       else (rigidCS (cos ψ) (sin ψ) t (ofP (p i))).2 < 0))
    (hpv : ∀ i, (rigidCS (cos ψ) (sin ψ) t (ofP (q i))).2 = 0 ∨
      (if i then 0 < (rigidCS (cos ψ) (sin ψ) t (ofP (q i))).2
       else (rigidCS (cos ψ) (sin ψ) t (ofP (q i))).2 < 0)) :
    DiskData (fun i => toP (rigidCS (cos ψ) (sin ψ) t (ofP (p i))))
             (fun i => toP (rigidCS (cos ψ) (sin ψ) t (ofP (q i)))) :=
  let O' := rigidCS (cos ψ) (sin ψ) t (d.x, -d.r * cos d.a)
  let a' := diskHalfAngle O' d.r
  have hge_of_eq : ∀ {θ : ℝ} {i : Bool}, θ ∈ Set.Ioo (-π) π →
      (if i then O'.2 + d.r * cos θ = 0 else O'.2 - d.r * cos θ = 0) →
      -radian a' i ≤ θ ∧ θ ≤ radian a' i := by
    intro θ i hθ hz
    have hca := neg_r_mul_cos_diskHalfAngle hr hcross
    have hαp := diskHalfAngle_pos hr hcross
    have hαl := diskHalfAngle_lt_pi hr hcross
    cases i
    · simp only [Bool.false_eq_true, ite_false] at hz
      simp only [radian, Bool.false_eq_true, ite_false]
      have hce : cos θ = cos (π - a') := by
        rw [Real.cos_pi_sub]
        have h1 : d.r * cos θ = -d.r * cos a' := by linarith
        exact mul_left_cancel₀ hr.ne' (by linarith)
      have habs : |θ| = π - a' := strictAntiOn_cos.injOn ⟨abs_nonneg _, (abs_lt.mpr hθ).le⟩
        ⟨by linarith, by linarith⟩ (by rwa [cos_abs])
      exact ⟨by linarith [(abs_le.mp habs.le).1], by linarith [(abs_le.mp habs.le).2]⟩
    · simp only [ite_true] at hz
      simp only [radian, ite_true]
      have hce : cos θ = cos a' := mul_left_cancel₀ hr.ne' (by linarith)
      have habs : |θ| = a' := strictAntiOn_cos.injOn ⟨abs_nonneg _, (abs_lt.mpr hθ).le⟩
        ⟨hαp.le, hαl.le⟩ (by rwa [cos_abs])
      exact ⟨by linarith [(abs_le.mp habs.le).1], by linarith [(abs_le.mp habs.le).2]⟩
  have hcoord_u : ∀ i, (rigidCS (cos ψ) (sin ψ) t (ofP (p i))).2 =
      if i then O'.2 + d.r * cos (d.u i + (if i then -ψ else ψ))
      else O'.2 - d.r * cos (d.u i + (if i then -ψ else ψ)) := fun i => by
    have hp := d.start i; cases i
    · simp only [ofP, hp, xyArc, xy0, xy1, radian, Bool.false_eq_true, ite_false,
        cos_pi_sub, rigidCS, Real.cos_add, O']; ring
    · simp only [ofP, hp, xyArc, xy0, xy1, radian, ite_true, one_mul,
        rigidCS, Real.cos_add, Real.cos_neg, Real.sin_neg, O']; ring
  have hcoord_v : ∀ i, (rigidCS (cos ψ) (sin ψ) t (ofP (q i))).2 =
      if i then O'.2 + d.r * cos (d.v i + (if i then -ψ else ψ))
      else O'.2 - d.r * cos (d.v i + (if i then -ψ else ψ)) := fun i => by
    have hq := d.stop i; cases i
    · simp only [ofP, hq, xyArc, xy0, xy1, radian, Bool.false_eq_true, ite_false,
        cos_pi_sub, rigidCS, Real.cos_add, O']; ring
    · simp only [ofP, hq, xyArc, xy0, xy1, radian, ite_true, one_mul,
        rigidCS, Real.cos_add, Real.cos_neg, Real.sin_neg, O']; ring
  diskRigidMove d ψ t hr hcross
    (fun i => by
      rcases hpu i with hz | hs
      · have hcu := hcoord_u i; rw [hz] at hcu
        exact (hge_of_eq (hsu i) (by cases i <;> simp_all)).1
      · have hcu := hcoord_u i
        exact (rigidMove_angle_bounds hr hcross (hsu i)
          (by cases i <;> (simp only [Bool.false_eq_true, ite_false, ite_true] at hcu hs ⊢; linarith))).1)
    (fun i => by
      rcases hpv i with hz | hs
      · have hcv := hcoord_v i; rw [hz] at hcv
        exact (hge_of_eq (hsv i) (by cases i <;> simp_all)).2
      · have hcv := hcoord_v i
        exact (rigidMove_angle_bounds hr hcross (hsv i)
          (by cases i <;> (simp only [Bool.false_eq_true, ite_false, ite_true] at hcv hs ⊢; linarith))).2)

lemma diskRigidMoveOfSign_cost {p q : Sites} (d : DiskData p q)
    (ψ : ℝ) (t : ℝ × ℝ) (hr : 0 < d.r)
    (hcross : |(rigidCS (cos ψ) (sin ψ) t (d.x, -d.r * cos d.a)).2| < d.r)
    (hsu : ∀ i, d.u i + (if i then -ψ else ψ) ∈ Set.Ioo (-π) π)
    (hsv : ∀ i, d.v i + (if i then -ψ else ψ) ∈ Set.Ioo (-π) π)
    (hpu : ∀ i, (rigidCS (cos ψ) (sin ψ) t (ofP (p i))).2 = 0 ∨
      (if i then 0 < (rigidCS (cos ψ) (sin ψ) t (ofP (p i))).2
       else (rigidCS (cos ψ) (sin ψ) t (ofP (p i))).2 < 0))
    (hpv : ∀ i, (rigidCS (cos ψ) (sin ψ) t (ofP (q i))).2 = 0 ∨
      (if i then 0 < (rigidCS (cos ψ) (sin ψ) t (ofP (q i))).2
       else (rigidCS (cos ψ) (sin ψ) t (ofP (q i))).2 < 0)) :
    (diskRigidMoveOfSign d ψ t hr hcross hsu hsv hpu hpv).cost = d.cost :=
  diskRigidMove_cost d ψ t hr hcross _ _

lemma disk_leftX_eq_of_pole {p q : Sites} (d : DiskData p q) {L : ℝ}
    (hp : p = pole L) (hlt : L < d.x) : d.leftX = L := by
  have h1 : dist (xy d.x (-d.r * cos d.a)) (xy L 0) = d.r := by
    change dist (xy d.x (-d.r * cos d.a)) (pole L true) = d.r
    rw [← congrFun hp true]; exact d.center_start true
  have hsq : (d.x - L) ^ 2 + (d.r * cos d.a) ^ 2 = d.r ^ 2 := by
    have := congrArg (fun z : ℝ => z ^ 2) h1
    rw [dist_eq_norm, DT.norm2] at this
    simp only [PiLp.sub_apply, xy0, xy1] at this; linarith
  have hd : (d.x - L) ^ 2 = (d.r * sin d.a) ^ 2 := by
    linear_combination hsq - d.r ^ 2 * Real.sin_sq_add_cos_sq d.a
  have hpos : 0 ≤ d.r * sin d.a :=
    mul_nonneg d.hr (sin_nonneg_of_nonneg_of_le_pi d.ha d.bound)
  simp only [DiskData.leftX]; nlinarith

lemma disk_rightX_eq_of_pole {p q : Sites} (d : DiskData p q) {D : ℝ}
    (hq : q = pole D) (hlt : d.x < D) : d.rightX = D := by
  have h1 : dist (xy d.x (-d.r * cos d.a)) (xy D 0) = d.r := by
    change dist (xy d.x (-d.r * cos d.a)) (pole D true) = d.r
    rw [← congrFun hq true]; exact d.center_stop true
  have hsq : (D - d.x) ^ 2 + (d.r * cos d.a) ^ 2 = d.r ^ 2 := by
    have := congrArg (fun z : ℝ => z ^ 2) h1
    rw [dist_eq_norm, DT.norm2] at this
    simp only [PiLp.sub_apply, xy0, xy1] at this; linarith
  have hd : (D - d.x) ^ 2 = (d.r * sin d.a) ^ 2 := by
    linear_combination hsq - d.r ^ 2 * Real.sin_sq_add_cos_sq d.a
  have hpos : 0 ≤ d.r * sin d.a :=
    mul_nonneg d.hr (sin_nonneg_of_nonneg_of_le_pi d.ha d.bound)
  simp only [DiskData.rightX]; nlinarith

lemma resetLeft_cost_eq_of_pole {p q : Sites} (d : DiskData p q)
    (hp : p = pole d.leftX) (hr : 0 < d.r) (ha0 : 0 < d.a) (ha1 : d.a < π) :
    d.resetLeft.cost = d.cost := by
  have hsp : 0 < sin d.a := sin_pos_of_pos_of_lt_pi ha0 ha1
  have hu : ∀ i, d.u i = -radian d.a i := by
    intro i
    have h0 : pole d.leftX i = xyArc d.x d.r d.a i (d.u i) := (congrFun hp i).symm.trans (d.start i)
    have hy : xyArc d.x d.r d.a i (d.u i) 1 = 0 := by
      have := congrArg (fun z : DT.P => z 1) h0.symm; simpa [pole] using this
    rcases contact_end d.x d.r d.a (d.u i) i (d.lo i) ((d.order i).trans (d.hi i)) (d.width i) hy with
      hz | hpos | hneg
    · linarith
    · exfalso
      have hx : xyArc d.x d.r d.a i (d.u i) 0 = d.leftX := by
        have := congrArg (fun z : DT.P => z 0) h0.symm; simpa [pole] using this
      rw [hpos, arc_finish] at hx; simp only [xy0, DiskData.leftX] at hx
      nlinarith [mul_pos hr hsp]
    · exact hneg
  have hrail : d.resetLeft.cost.rail = d.cost.rail := by
    funext i; simp only [DiskData.resetLeft, DiskData.cost, hu]
  cases h1 : d.resetLeft.cost; cases h2 : d.cost; simp_all [DiskData.resetLeft, DiskData.cost]

lemma resetRight_cost_eq_of_pole {p q : Sites} (d : DiskData p q)
    (hq : q = pole d.rightX) (hr : 0 < d.r) (ha0 : 0 < d.a) (ha1 : d.a < π) :
    d.resetRight.cost = d.cost := by
  have hsp : 0 < sin d.a := sin_pos_of_pos_of_lt_pi ha0 ha1
  have hv : ∀ i, d.v i = radian d.a i := by
    intro i
    have h0 : pole d.rightX i = xyArc d.x d.r d.a i (d.v i) := (congrFun hq i).symm.trans (d.stop i)
    have hy : xyArc d.x d.r d.a i (d.v i) 1 = 0 := by
      have := congrArg (fun z : DT.P => z 1) h0.symm; simpa [pole] using this
    rcases contact_end d.x d.r d.a (d.v i) i ((d.lo i).trans (d.order i)) (d.hi i) (d.width i) hy with
      hz | hpos | hneg
    · linarith
    · exact hpos
    · exfalso
      have hx : xyArc d.x d.r d.a i (d.v i) 0 = d.rightX := by
        have := congrArg (fun z : DT.P => z 0) h0.symm; simpa [pole] using this
      rw [hneg, arc_start] at hx; simp only [xy0, DiskData.rightX] at hx
      nlinarith [mul_pos hr hsp]
  have hrail : d.resetRight.cost.rail = d.cost.rail := by
    funext i; simp only [DiskData.resetRight, DiskData.cost, hv]
  have hgate : d.resetRight.cost.gate = d.cost.gate := by
    simp only [DiskData.resetRight, DiskData.cost, toll, hq]
  cases h1 : d.resetRight.cost; cases h2 : d.cost; simp_all

/-- 可整体刚体搬运的真实 `DiskData` 子链 -/
inductive OpenChain : Sites → List Step → Sites → Type
| single {p q : Sites} (d : DiskData p q)
    (hr : 0 < d.r) (ha0 : 0 < d.a) (ha1 : d.a < π) :
    OpenChain p [d.cost] q
| cons {p q r : Sites} {ss : List Step} (d : DiskData p q)
    (hr : 0 < d.r) (ha0 : 0 < d.a) (ha1 : d.a < π)
    (hsplit : SplitGate q)
    (rest : OpenChain q ss r) :
    OpenChain p (d.cost :: ss) r

namespace OpenChain

/-- 所有圆半径列表 -/
def radii {p q : Sites} {ss : List Step} : OpenChain p ss q → List ℝ
| .single d _ _ _ => [d.r]
| .cons d _ _ _ _ rest => d.r :: rest.radii

/-- 圆心横坐标严格递增 -/
def CentersStrictAsc {p q : Sites} {ss : List Step} (x₀ : ℝ) : OpenChain p ss q → Prop
| .single d _ _ _ => x₀ < d.x
| .cons d _ _ _ _ rest => x₀ < d.x ∧ rest.CentersStrictAsc d.x

/-- 前缀穿轴点严格递增（每盘均有 `atX p < atX q`） -/
def GateCrossStrictAsc {p q : Sites} {ss : List Step} : OpenChain p ss q → Prop
| .single _ _ _ _ => atX p < atX q
| .cons _ (p := p) (q := q) _ _ _ _ rest => atX p < atX q ∧ rest.GateCrossStrictAsc

/-- 后缀穿轴点严格递增（末盘为 `atX p < d.rightX`） -/
def TailCrossStrictAsc {p q : Sites} {ss : List Step} : OpenChain p ss q → Prop
| .single d _ _ _ => atX p < d.rightX
| .cons _ (p := p) (q := q) _ _ _ _ rest => atX p < atX q ∧ rest.TailCrossStrictAsc

def headX {p q : Sites} {ss : List Step} : OpenChain p ss q → ℝ
| .single d _ _ _ => d.x
| .cons d _ _ _ _ _ => d.x

def lastX {p q : Sites} {ss : List Step} : OpenChain p ss q → ℝ
| .single d _ _ _ => d.x
| .cons _ _ _ _ _ rest => rest.lastX

/-- 将 `StrictTail` 的左界 `x₀` 向下放松 -/
lemma strictTail_mono_x {x₀ x₁ D : ℝ} {p : Sites} {ss : List Step}
    (hle : x₀ ≤ x₁) (h : StrictTail x₁ p ss D) : StrictTail x₀ p ss D := by
  cases h with
  | last d hx hrx => exact StrictTail.last d (by linarith) hrx
  | next d hx hsp hax hrest => exact StrictTail.next d (by linarith) hsp hax hrest

/-- 在 `ψ(ε) → 0, t(ε) → (0, 0)` 下，将前缀 `OpenChain` 搬运并直接拼到任意 `StrictTail` 左侧，
    **`ss : List Step` 完全不变，且无任何 `Eq.rec` 强制转换！** -/
theorem rigidMove_prepend_ev {p q : Sites} {ss : List Step} (c : OpenChain p ss q)
    {x₀ x₁ : ℝ → ℝ} {ψ : ℝ → ℝ} {t : ℝ → ℝ × ℝ}
    (hψ0 : ψ 0 = 0) (ht0 : t 0 = (0, 0))
    (hψc : ContinuousAt ψ 0) (htc : ContinuousAt t 0)
    (hx₀c : ContinuousAt x₀ 0) (hx₁c : ContinuousAt x₁ 0)
    (hp_sp : SplitGate p) (hq_sp : SplitGate q)
    (hcx : c.CentersStrictAsc (x₀ 0))
    (hcr : c.GateCrossStrictAsc)
    (hlast : c.lastX < x₁ 0) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ (D' : ℝ) (ts : List Step),
        StrictTail (x₁ ε) (fun i => toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (q i)))) ts D' →
        StrictTail (x₀ ε) (fun i => toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (p i)))) (ss ++ ts) D' := by
  have hcos : ContinuousAt (fun ε => cos (ψ ε)) 0 := Real.continuous_cos.continuousAt.comp hψc
  have hsin : ContinuousAt (fun ε => sin (ψ ε)) 0 := Real.continuous_sin.continuousAt.comp hψc
  have hrig_fst : ∀ v : ℝ × ℝ, ContinuousAt (fun ε => (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) v).1) 0 :=
    fun v => (htc.fst.add (hcos.mul continuousAt_const)).sub (hsin.mul continuousAt_const)
  have hrig_snd : ∀ v : ℝ × ℝ, ContinuousAt (fun ε => (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) v).2) 0 :=
    fun v => (htc.snd.add (hsin.mul continuousAt_const)).add (hcos.mul continuousAt_const)
  have hrig : ∀ v : ℝ × ℝ, ContinuousAt (fun ε => rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) v) 0 :=
    fun v => (hrig_fst v).prodMk (hrig_snd v)
  have hrig0 : ∀ v : ℝ × ℝ, rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) v = v :=
    fun v => by simp [rigidCS, hψ0, ht0]
  have angle_ev : ∀ {w : ℝ} {i : Bool}, w ∈ Set.Ioo (-π) π →
      ∀ᶠ ε in 𝓝 (0 : ℝ), w + (if i then -ψ ε else ψ ε) ∈ Set.Ioo (-π) π := fun {w i} hw => by
    have hc : ContinuousAt (fun ε => w + (if i then -ψ ε else ψ ε)) 0 :=
      continuousAt_const.add (by cases i <;> [exact hψc; exact hψc.neg])
    have h0 : w + (if i then -ψ 0 else ψ 0) = w := by simp [hψ0]
    exact (hc.eventually (lt_mem_nhds (by dsimp only; rw [h0]; exact hw.1))).and
      (hc.eventually (gt_mem_nhds (by dsimp only; rw [h0]; exact hw.2)))
  have cross_ev : ∀ {p' q' : Sites} (d : DiskData p' q'), 0 < d.r → 0 < d.a → d.a < π →
      ∀ᶠ ε in 𝓝 (0 : ℝ), |(rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (d.x, -d.r * cos d.a)).2| < d.r :=
    fun d hr ha0 ha1 => by
      have hcr0 : |(rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (d.x, -d.r * cos d.a)).2| < d.r := by
        rw [hrig0]; dsimp only; rw [abs_mul, abs_neg, abs_of_pos hr]
        have hca : |cos d.a| < 1 := abs_lt.mpr
          ⟨by have := strictAntiOn_cos ⟨ha0.le, ha1.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ ha1; simpa using this,
           by have := strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ha0.le, ha1.le⟩ ha0; simpa using this⟩
        nlinarith
      exact (hrig_snd _).abs.eventually (gt_mem_nhds hcr0)
  have sp_ev : ∀ {s : Sites}, SplitGate s →
      ∀ᶠ ε in 𝓝 (0 : ℝ),
        0 < (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (s true))).2 ∧
        (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (s false))).2 < 0 := fun {s} hs =>
    ((hrig_snd _).eventually (lt_mem_nhds (show 0 < (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (ofP (s true))).2 by rw [hrig0]; exact hs.1))).and
    ((hrig_snd _).eventually (gt_mem_nhds (show (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (ofP (s false))).2 < 0 by rw [hrig0]; exact hs.2)))
  have ax_ev : ∀ {a b : Sites}, SplitGate a → SplitGate b → atX a < atX b →
      ∀ᶠ ε in 𝓝 (0 : ℝ),
        atX (fun i => toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (a i)))) <
        atX (fun i => toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (b i)))) :=
    fun {a b} ha hb hlt => by
      have h1 := continuousAt_atX_pair (hrig (ofP (a true))) (hrig (ofP (a false)))
        (by rw [hrig0]; exact ha.1) (by rw [hrig0]; exact ha.2)
      have h2 := continuousAt_atX_pair (hrig (ofP (b true))) (hrig (ofP (b false)))
        (by rw [hrig0]; exact hb.1) (by rw [hrig0]; exact hb.2)
      have h0 : 0 < atX (fun i : Bool => if i then toP (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (ofP (b true)))
            else toP (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (ofP (b false)))) -
          atX (fun i : Bool => if i then toP (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (ofP (a true)))
            else toP (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (ofP (a false)))) := by
        simpa [hrig0, atX_toP_pair, atX, ofP] using sub_pos.mpr hlt
      exact ((h2.sub h1).eventually (lt_mem_nhds h0)).mono fun ε h => by
        have ea : (fun i : Bool => toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (a i)))) =
            (fun i : Bool => if i then toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (a true)))
              else toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (a false)))) := by funext i; cases i <;> rfl
        have eb : (fun i : Bool => toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (b i)))) =
            (fun i : Bool => if i then toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (b true)))
              else toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (b false)))) := by funext i; cases i <;> rfl
        rw [ea, eb]
        have h' : (0 : ℝ) < _ - _ := h
        linarith
  induction c generalizing x₀ with
  | @single p' q' d hr ha0 ha1 =>
    have hsu := Filter.eventually_all.mpr fun i => angle_ev (w := d.u i) (i := i) (by
      have hw : radian d.a i < π := by cases i <;> simp [radian] <;> linarith
      exact ⟨by linarith [d.lo i], by linarith [d.order i, d.hi i]⟩)
    have hsv := Filter.eventually_all.mpr fun i => angle_ev (w := d.v i) (i := i) (by
      have hw : radian d.a i < π := by cases i <;> simp [radian] <;> linarith
      exact ⟨by linarith [d.lo i, d.order i], by linarith [d.hi i]⟩)
    have hx_lt := ((hrig_fst (d.x, -d.r * cos d.a)).sub hx₀c).eventually
      (lt_mem_nhds (show (0 : ℝ) < (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (d.x, -d.r * cos d.a)).1 - x₀ 0 by
        rw [hrig0]; dsimp only [CentersStrictAsc] at hcx ⊢; linarith [hcx]))
    have hl_lt := (hx₁c.sub (hrig_fst (d.x, -d.r * cos d.a))).eventually
      (lt_mem_nhds (show (0 : ℝ) < x₁ 0 - (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (d.x, -d.r * cos d.a)).1 by
        rw [hrig0]; dsimp only [lastX] at hlast ⊢; linarith [hlast]))
    filter_upwards [cross_ev d hr ha0 ha1, hsu, hsv, sp_ev hp_sp, sp_ev hq_sp,
      ax_ev hp_sp hq_sp hcr, hx_lt, hl_lt] with ε hcr' hsu' hsv' hsp1 hsp2 hax hxl hll D' ts htail
    let d' := diskRigidMoveOfSign d (ψ ε) (t ε) hr hcr' hsu' hsv'
      (fun i => Or.inr (by cases i <;> [exact hsp1.2; exact hsp1.1]))
      (fun i => Or.inr (by cases i <;> [exact hsp2.2; exact hsp2.1]))
    have hcost : d'.cost = d.cost := diskRigidMoveOfSign_cost d (ψ ε) (t ε) hr hcr' hsu' hsv' _ _
    have hdx : d'.x = (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (d.x, -d.r * cos d.a)).1 := rfl
    have hxl' : (0 : ℝ) < (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (d.x, -d.r * cos d.a)).1 - x₀ ε := hxl
    have hll' : (0 : ℝ) < x₁ ε - (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (d.x, -d.r * cos d.a)).1 := hll
    have htail' : StrictTail d'.x _ ts D' := strictTail_mono_x (by linarith [hdx, hll']) htail
    simp only [List.singleton_append]
    rw [← hcost]
    exact StrictTail.next d' (by linarith [hdx, hxl']) ⟨hsp2.1, hsp2.2⟩ hax htail'
  | @cons p' q' r' ss' d hr ha0 ha1 hsp rest ih =>
    have hsu := Filter.eventually_all.mpr fun i => angle_ev (w := d.u i) (i := i) (by
      have hw : radian d.a i < π := by cases i <;> simp [radian] <;> linarith
      exact ⟨by linarith [d.lo i], by linarith [d.order i, d.hi i]⟩)
    have hsv := Filter.eventually_all.mpr fun i => angle_ev (w := d.v i) (i := i) (by
      have hw : radian d.a i < π := by cases i <;> simp [radian] <;> linarith
      exact ⟨by linarith [d.lo i, d.order i], by linarith [d.hi i]⟩)
    have hx_lt := ((hrig_fst (d.x, -d.r * cos d.a)).sub hx₀c).eventually
      (lt_mem_nhds (show (0 : ℝ) < (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (d.x, -d.r * cos d.a)).1 - x₀ 0 by
        rw [hrig0]; dsimp only; linarith [hcx.1]))
    have hrest := ih (x₀ := fun ε => (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (d.x, -d.r * cos d.a)).1)
      (hrig_fst _) hsp hq_sp (by rw [hrig0]; exact hcx.2) hcr.2 hlast
    filter_upwards [cross_ev d hr ha0 ha1, hsu, hsv, sp_ev hp_sp, sp_ev hsp,
      ax_ev hp_sp hsp hcr.1, hx_lt, hrest] with ε hcr' hsu' hsv' hsp1 hsp2 hax hxl hrt D' ts htail
    let d' := diskRigidMoveOfSign d (ψ ε) (t ε) hr hcr' hsu' hsv'
      (fun i => Or.inr (by cases i <;> [exact hsp1.2; exact hsp1.1]))
      (fun i => Or.inr (by cases i <;> [exact hsp2.2; exact hsp2.1]))
    have hcost : d'.cost = d.cost := diskRigidMoveOfSign_cost d (ψ ε) (t ε) hr hcr' hsu' hsv' _ _
    have hdx : d'.x = (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (d.x, -d.r * cos d.a)).1 := rfl
    have hxl' : (0 : ℝ) < (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (d.x, -d.r * cos d.a)).1 - x₀ ε := hxl
    simp only [List.cons_append]
    rw [← hcost]
    exact StrictTail.next d' (by linarith [hdx, hxl']) ⟨hsp2.1, hsp2.2⟩ hax (hrt D' ts htail)

/-- 在 `ψ(ε) → 0, t(ε) → (0, 0)` 下，将后缀 `OpenChain p ss (pole D)` 搬运为末尾 `StrictTail`，
    **`ss : List Step` 完全不变，且精确满足右虚拟门 `pole (D' ε)`！** -/
theorem rigidMove_tail_ev {p : Sites} {ss : List Step} {D : ℝ} (c : OpenChain p ss (pole D))
    {x₀ D' : ℝ → ℝ} {ψ : ℝ → ℝ} {t : ℝ → ℝ × ℝ}
    (hψ0 : ψ 0 = 0) (ht0 : t 0 = (0, 0)) (hD'0 : D' 0 = D)
    (hψc : ContinuousAt ψ 0) (htc : ContinuousAt t 0)
    (hx₀c : ContinuousAt x₀ 0) (hD'c : ContinuousAt D' 0)
    (hp_sp : SplitGate p)
    (hcx : c.CentersStrictAsc (x₀ 0))
    (hcr : c.TailCrossStrictAsc)
    (hlast : c.lastX < D)
    (hmap_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (D, 0) = (D' ε, 0)) :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      StrictTail (x₀ ε) (fun i => toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (p i)))) ss (D' ε) := by
  have hcos : ContinuousAt (fun ε => cos (ψ ε)) 0 := Real.continuous_cos.continuousAt.comp hψc
  have hsin : ContinuousAt (fun ε => sin (ψ ε)) 0 := Real.continuous_sin.continuousAt.comp hψc
  have hrig_fst : ∀ v : ℝ × ℝ, ContinuousAt (fun ε => (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) v).1) 0 :=
    fun v => (htc.fst.add (hcos.mul continuousAt_const)).sub (hsin.mul continuousAt_const)
  have hrig_snd : ∀ v : ℝ × ℝ, ContinuousAt (fun ε => (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) v).2) 0 :=
    fun v => (htc.snd.add (hsin.mul continuousAt_const)).add (hcos.mul continuousAt_const)
  have hrig : ∀ v : ℝ × ℝ, ContinuousAt (fun ε => rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) v) 0 :=
    fun v => (hrig_fst v).prodMk (hrig_snd v)
  have hrig0 : ∀ v : ℝ × ℝ, rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) v = v :=
    fun v => by simp [rigidCS, hψ0, ht0]
  have angle_ev : ∀ {w : ℝ} {i : Bool}, w ∈ Set.Ioo (-π) π →
      ∀ᶠ ε in 𝓝 (0 : ℝ), w + (if i then -ψ ε else ψ ε) ∈ Set.Ioo (-π) π := fun {w i} hw => by
    have hc : ContinuousAt (fun ε => w + (if i then -ψ ε else ψ ε)) 0 :=
      continuousAt_const.add (by cases i <;> [exact hψc; exact hψc.neg])
    have h0 : w + (if i then -ψ 0 else ψ 0) = w := by simp [hψ0]
    exact (hc.eventually (lt_mem_nhds (by dsimp only; rw [h0]; exact hw.1))).and
      (hc.eventually (gt_mem_nhds (by dsimp only; rw [h0]; exact hw.2)))
  have cross_ev : ∀ {p' q' : Sites} (d : DiskData p' q'), 0 < d.r → 0 < d.a → d.a < π →
      ∀ᶠ ε in 𝓝 (0 : ℝ), |(rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (d.x, -d.r * cos d.a)).2| < d.r :=
    fun d hr ha0 ha1 => by
      have hcr0 : |(rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (d.x, -d.r * cos d.a)).2| < d.r := by
        rw [hrig0]; dsimp only; rw [abs_mul, abs_neg, abs_of_pos hr]
        have hca : |cos d.a| < 1 := abs_lt.mpr
          ⟨by have := strictAntiOn_cos ⟨ha0.le, ha1.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ ha1; simpa using this,
           by have := strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ha0.le, ha1.le⟩ ha0; simpa using this⟩
        nlinarith
      exact (hrig_snd _).abs.eventually (gt_mem_nhds hcr0)
  have sp_ev : ∀ {s : Sites}, SplitGate s →
      ∀ᶠ ε in 𝓝 (0 : ℝ),
        0 < (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (s true))).2 ∧
        (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (s false))).2 < 0 := fun {s} hs =>
    ((hrig_snd _).eventually (lt_mem_nhds (show 0 < (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (ofP (s true))).2 by rw [hrig0]; exact hs.1))).and
    ((hrig_snd _).eventually (gt_mem_nhds (show (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (ofP (s false))).2 < 0 by rw [hrig0]; exact hs.2)))
  have ax_ev : ∀ {a b : Sites}, SplitGate a → SplitGate b → atX a < atX b →
      ∀ᶠ ε in 𝓝 (0 : ℝ),
        atX (fun i => toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (a i)))) <
        atX (fun i => toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (b i)))) :=
    fun {a b} ha hb hlt => by
      have h1 := continuousAt_atX_pair (hrig (ofP (a true))) (hrig (ofP (a false)))
        (by rw [hrig0]; exact ha.1) (by rw [hrig0]; exact ha.2)
      have h2 := continuousAt_atX_pair (hrig (ofP (b true))) (hrig (ofP (b false)))
        (by rw [hrig0]; exact hb.1) (by rw [hrig0]; exact hb.2)
      have h0 : 0 < atX (fun i : Bool => if i then toP (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (ofP (b true)))
            else toP (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (ofP (b false)))) -
          atX (fun i : Bool => if i then toP (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (ofP (a true)))
            else toP (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (ofP (a false)))) := by
        simpa [hrig0, atX_toP_pair, atX, ofP] using sub_pos.mpr hlt
      exact ((h2.sub h1).eventually (lt_mem_nhds h0)).mono fun ε h => by
        have ea : (fun i : Bool => toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (a i)))) =
            (fun i : Bool => if i then toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (a true)))
              else toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (a false)))) := by funext i; cases i <;> rfl
        have eb : (fun i : Bool => toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (b i)))) =
            (fun i : Bool => if i then toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (b true)))
              else toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (b false)))) := by funext i; cases i <;> rfl
        rw [ea, eb]
        have h' : (0 : ℝ) < _ - _ := h
        linarith
  have aux : ∀ {p q : Sites} {ss : List Step} (c : OpenChain p ss q) {x₀ : ℝ → ℝ},
      q = pole D → ContinuousAt x₀ 0 → SplitGate p →
      c.CentersStrictAsc (x₀ 0) → c.TailCrossStrictAsc → c.lastX < D →
      ∀ᶠ ε in 𝓝 (0 : ℝ),
        StrictTail (x₀ ε) (fun i => toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (p i)))) ss (D' ε) := by
    intro p q ss c; induction c with
    | @single p' q' d hr ha0 ha1 =>
      intro x₀ hq hx₀c hp_sp hcx hcr hlast
      have hsu := Filter.eventually_all.mpr fun i => angle_ev (w := d.u i) (i := i) (by
        have hw : radian d.a i < π := by cases i <;> simp [radian] <;> linarith
        exact ⟨by linarith [d.lo i], by linarith [d.order i, d.hi i]⟩)
      have hsv := Filter.eventually_all.mpr fun i => angle_ev (w := d.v i) (i := i) (by
        have hw : radian d.a i < π := by cases i <;> simp [radian] <;> linarith
        exact ⟨by linarith [d.lo i, d.order i], by linarith [d.hi i]⟩)
      have hx_lt := ((hrig_fst (d.x, -d.r * cos d.a)).sub hx₀c).eventually
        (lt_mem_nhds (show (0 : ℝ) < (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (d.x, -d.r * cos d.a)).1 - x₀ 0 by
          rw [hrig0]; dsimp only [CentersStrictAsc] at hcx ⊢; linarith [hcx]))
      have hR_lt := (hD'c.sub (hrig_fst (d.x, -d.r * cos d.a))).eventually
        (lt_mem_nhds (show (0 : ℝ) < D' 0 - (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (d.x, -d.r * cos d.a)).1 by
          rw [hD'0, hrig0]; dsimp only [lastX] at hlast ⊢; linarith [hlast]))
      have hat_c := continuousAt_atX_pair (hrig (ofP (p' true))) (hrig (ofP (p' false)))
        (by rw [hrig0]; exact hp_sp.1) (by rw [hrig0]; exact hp_sp.2)
      have hR_c := continuousAt_rightX_disk
        (O := fun ε => rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (d.x, -d.r * cos d.a))
        (r := fun _ => d.r) (hrig _) continuousAt_const
      have hR0_eq : (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (d.x, -d.r * cos d.a)).1 +
          Real.sqrt (d.r ^ 2 - (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (d.x, -d.r * cos d.a)).2 ^ 2) = d.rightX := by
        rw [hrig0]; dsimp only
        have hsq : d.r ^ 2 - (-(d.r * cos d.a)) ^ 2 = (d.r * sin d.a) ^ 2 := by
          linear_combination -(d.r ^ 2) * Real.sin_sq_add_cos_sq d.a
        rw [show -d.r * cos d.a = -(d.r * cos d.a) by ring, hsq,
          Real.sqrt_sq (mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi ha0.le ha1.le))]; rfl
      have hrx_ev := (hR_c.sub hat_c).eventually (lt_mem_nhds (by
        change (0 : ℝ) < ((rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) _).1 + _) - _
        rw [hR0_eq]; simpa [hrig0, atX_toP_pair, atX, ofP] using sub_pos.mpr hcr))
      filter_upwards [cross_ev d hr ha0 ha1, hsu, hsv, sp_ev hp_sp, hx_lt, hR_lt, hrx_ev, hmap_ev] with
        ε hcr' hsu' hsv' hsp1 hxl hRl hrx hmap
      have hpv_eq : (fun i : Bool => toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (q' i)))) = pole (D' ε) := by
        funext i
        have hi : ofP (q' i) = (D, 0) := by rw [hq]; cases i <;> rfl
        rw [hi, hmap]; apply PiLp.ext; intro k; fin_cases k <;> rfl
      let d' := diskRigidMoveOfSign d (ψ ε) (t ε) hr hcr' hsu' hsv'
        (fun i => Or.inr (by cases i <;> [exact hsp1.2; exact hsp1.1]))
        (fun i => Or.inl (by
          have hi : ofP (q' i) = (D, 0) := by rw [hq]; cases i <;> rfl
          rw [hi, hmap]))
      have hcost : d'.cost = d.cost := diskRigidMoveOfSign_cost d (ψ ε) (t ε) hr hcr' hsu' hsv' _ _
      have hdx : d'.x = (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (d.x, -d.r * cos d.a)).1 := rfl
      have hRl' : (0 : ℝ) < D' ε - (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (d.x, -d.r * cos d.a)).1 := hRl
      have hxl' : (0 : ℝ) < (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (d.x, -d.r * cos d.a)).1 - x₀ ε := hxl
      have hR_eq : d'.rightX = D' ε := disk_rightX_eq_of_pole d' hpv_eq (by linarith [hdx, hRl'])
      have hrc : d'.resetRight.cost = d'.cost :=
        resetRight_cost_eq_of_pole d' (by rwa [hR_eq]) hr (diskHalfAngle_pos hr hcr') (diskHalfAngle_lt_pi hr hcr')
      have hrx' : atX (fun i => toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (p' i)))) < d'.rightX := by
        have ea : (fun i : Bool => toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (p' i)))) =
            (fun i : Bool => if i then toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (p' true)))
              else toP (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (ofP (p' false)))) := by funext i; cases i <;> rfl
        have hReq : d'.rightX = (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (d.x, -d.r * cos d.a)).1 +
            Real.sqrt (d.r ^ 2 - (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (d.x, -d.r * cos d.a)).2 ^ 2) := by
          simp only [DiskData.rightX, d', diskRigidMoveOfSign, diskRigidMove]
          rw [r_mul_sin_diskHalfAngle hr hcr']
        conv_lhs => rw [ea]
        rw [hReq]; have hrx'' : (0 : ℝ) < _ - _ := hrx; linarith
      have hst := StrictTail.last d' (x := x₀ ε) (by linarith [hdx, hxl']) hrx'
      rw [hrc, hcost, hR_eq] at hst; exact hst
    | @cons p' q' r' ss' d hr ha0 ha1 hsp rest ih =>
      intro x₀ hq hx₀c hp_sp hcx hcr hlast
      have hsu := Filter.eventually_all.mpr fun i => angle_ev (w := d.u i) (i := i) (by
        have hw : radian d.a i < π := by cases i <;> simp [radian] <;> linarith
        exact ⟨by linarith [d.lo i], by linarith [d.order i, d.hi i]⟩)
      have hsv := Filter.eventually_all.mpr fun i => angle_ev (w := d.v i) (i := i) (by
        have hw : radian d.a i < π := by cases i <;> simp [radian] <;> linarith
        exact ⟨by linarith [d.lo i, d.order i], by linarith [d.hi i]⟩)
      have hx_lt := ((hrig_fst (d.x, -d.r * cos d.a)).sub hx₀c).eventually
        (lt_mem_nhds (show (0 : ℝ) < (rigidCS (cos (ψ 0)) (sin (ψ 0)) (t 0) (d.x, -d.r * cos d.a)).1 - x₀ 0 by
          rw [hrig0]; dsimp only; linarith [hcx.1]))
      have hrest := ih hq (x₀ := fun ε => (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (d.x, -d.r * cos d.a)).1)
        (hrig_fst _) hsp (by rw [hrig0]; exact hcx.2) hcr.2 hlast
      filter_upwards [cross_ev d hr ha0 ha1, hsu, hsv, sp_ev hp_sp, sp_ev hsp,
        ax_ev hp_sp hsp hcr.1, hx_lt, hrest] with ε hcr' hsu' hsv' hsp1 hsp2 hax hxl hrt
      let d' := diskRigidMoveOfSign d (ψ ε) (t ε) hr hcr' hsu' hsv'
        (fun i => Or.inr (by cases i <;> [exact hsp1.2; exact hsp1.1]))
        (fun i => Or.inr (by cases i <;> [exact hsp2.2; exact hsp2.1]))
      have hcost : d'.cost = d.cost := diskRigidMoveOfSign_cost d (ψ ε) (t ε) hr hcr' hsu' hsv' _ _
      have hdx : d'.x = (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (d.x, -d.r * cos d.a)).1 := rfl
      have hxl' : (0 : ℝ) < (rigidCS (cos (ψ ε)) (sin (ψ ε)) (t ε) (d.x, -d.r * cos d.a)).1 - x₀ ε := hxl
      rw [← hcost]
      exact StrictTail.next d' (by linarith [hdx, hxl']) ⟨hsp2.1, hsp2.2⟩ hax hrt
  exact aux c rfl hx₀c hp_sp hcx hcr hlast

end OpenChain

/-- 从首盘 `d₀`（起点 `pole 0`）、可选中间前缀 `midPre`、两活动盘 `d₁, d₂` 与后缀 `post` 拼出真实 `StrictRun` -/
theorem assemble_strictRun_full {D' : ℝ}
    {q₀ p_in g_mid p_out : Sites} {midPre post : List Step}
    (d₀ : DiskData (pole 0) q₀) (hr₀ : 0 < d₀.r) (ha0₀ : 0 < d₀.a) (ha1₀ : d₀.a < π)
    (hd₀_x : 0 < d₀.x) (hsp₀ : SplitGate q₀)
    (d₁ : DiskData p_in g_mid) (d₂ : DiskData g_mid p_out)
    (htail_all : StrictTail d₀.x q₀ (midPre ++ [d₁.cost, d₂.cost] ++ post) D') :
    StrictRun 0 (d₀.cost :: (midPre ++ [d₁.cost, d₂.cost] ++ post)) D' := by
  have hL0 := disk_leftX_eq_of_pole d₀ rfl hd₀_x
  have hrc0 := resetLeft_cost_eq_of_pole d₀ (by rw [hL0]) hr₀ ha0₀ ha1₀
  have hlt := (inside_circle d₀.x d₀.r d₀.a d₀.hr d₀.ha d₀.bound hsp₀ d₀.center_stop).1
  have hrun := StrictRun.first d₀ hsp₀ hlt htail_all
  rw [hrc0] at hrun
  rwa [hL0] at hrun

/-! ## 第五部分：精确 `price` 恒等式（基于 `Ladder.shift`） -/

lemma advance_eq_of_diff_le {p : Pair} {s : Step}
    (h : |(p true + s.rail true) - (p false + s.rail false)| ≤ s.gate) :
    advance s p = fun i => p i + s.rail i := by
  funext i; unfold advance
  have hb := abs_le.mp h
  cases i
  · simp only [Bool.not_false]; exact min_eq_left (by linarith)
  · simp only [Bool.not_true]; exact min_eq_left (by linarith)

lemma finish_append (xs ys : List Step) (p : Pair) :
    finish (xs ++ ys) p = finish ys (finish xs p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons s ss ih => exact ih (advance s p)

/-- 精确变分价格定理：前缀、后缀 `Step` 列表不动，仅修改两活动盘 `s₁, s₂ ↦ s₁', s₂'` -/
theorem price_varied_eq_exact
    {pre post : List Step} {s₁ s₂ s₁' s₂' : Step}
    {S_pre S₀ ℓ_in₁ ℓ ℓ' ℓ_out₂ M₁ M₂ ΔS₁ ΔS : ℝ}
    (hpre_t : finish pre (flat 0) true = S_pre + ℓ_in₁)
    (hpre_f : finish pre (flat 0) false = S_pre - ℓ_in₁)
    (hbal₁ : M₁ = ℓ_in₁ - ℓ)
    (hbal₂ : M₂ = ℓ_out₂ - ℓ)
    (hmid_gate : s₁.gate = 2)
    (hℓ_slack : |ℓ| < 1)
    (hℓ_out₂ : |ℓ_out₂| ≤ s₂.gate / 2)
    (hs₁_t : s₁.rail true = 0) (hs₁_f : s₁.rail false = 2 * M₁)
    (hs₂_t : s₂.rail true = 2 * M₂) (hs₂_f : s₂.rail false = 0)
    (hprice₀ : price (pre ++ [s₁, s₂] ++ post) = S₀)
    (hm₁_t : S_pre + ℓ_in₁ + s₁'.rail true = S_pre + M₁ + ΔS₁ + ℓ')
    (hm₁_f : S_pre - ℓ_in₁ + s₁'.rail false = S_pre + M₁ + ΔS₁ - ℓ')
    (hmid_slack' : |ℓ'| ≤ s₁'.gate / 2)
    (hm₂_t : S_pre + M₁ + ΔS₁ + ℓ' + s₂'.rail true = S_pre + M₁ + M₂ + ΔS + ℓ_out₂)
    (hm₂_f : S_pre + M₁ + ΔS₁ - ℓ' + s₂'.rail false = S_pre + M₁ + M₂ + ΔS - ℓ_out₂)
    (hgate₂' : s₂'.gate = s₂.gate) :
    price (pre ++ [s₁', s₂'] ++ post) = S₀ + ΔS := by
  have h1_old : advance s₁ (finish pre (flat 0)) =
      fun i => if i then S_pre + M₁ + ℓ else S_pre + M₁ - ℓ := by
    rw [advance_eq_of_diff_le]
    · funext i; cases i <;> simp [hpre_t, hpre_f, hs₁_t, hs₁_f] <;> linarith
    · rw [hpre_t, hpre_f, hs₁_t, hs₁_f, hmid_gate]
      have : (S_pre + ℓ_in₁ + 0) - (S_pre - ℓ_in₁ + 2 * M₁) = 2 * ℓ := by linarith
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have h2_old : advance s₂ (advance s₁ (finish pre (flat 0))) =
      fun i => if i then S_pre + M₁ + M₂ + ℓ_out₂ else S_pre + M₁ + M₂ - ℓ_out₂ := by
    rw [h1_old, advance_eq_of_diff_le]
    · funext i; cases i <;> simp [hs₂_t, hs₂_f] <;> linarith
    · simp only [ite_true, Bool.false_eq_true, ite_false, hs₂_t, hs₂_f]
      have : (S_pre + M₁ + ℓ + 2 * M₂) - (S_pre + M₁ - ℓ + 0) = 2 * ℓ_out₂ := by linarith
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have h1_new : advance s₁' (finish pre (flat 0)) =
      fun i => if i then S_pre + M₁ + ΔS₁ + ℓ' else S_pre + M₁ + ΔS₁ - ℓ' := by
    rw [advance_eq_of_diff_le]
    · funext i; cases i <;> simp [hpre_t, hpre_f, hm₁_t, hm₁_f]
    · rw [hpre_t, hpre_f, hm₁_t, hm₁_f]
      have : (S_pre + M₁ + ΔS₁ + ℓ') - (S_pre + M₁ + ΔS₁ - ℓ') = 2 * ℓ' := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have h2_new : advance s₂' (advance s₁' (finish pre (flat 0))) =
      fun j => (advance s₂ (advance s₁ (finish pre (flat 0)))) j + ΔS := by
    rw [h1_new, h2_old, advance_eq_of_diff_le]
    · funext i; cases i <;> simp [hm₂_t, hm₂_f] <;> ring
    · simp only [ite_true, Bool.false_eq_true, ite_false, hm₂_t, hm₂_f, hgate₂']
      have : (S_pre + M₁ + M₂ + ΔS + ℓ_out₂) - (S_pre + M₁ + M₂ + ΔS - ℓ_out₂) = 2 * ℓ_out₂ := by ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  have hfin : ∀ i, finish (pre ++ [s₁', s₂'] ++ post) (flat 0) i =
      finish (pre ++ [s₁, s₂] ++ post) (flat 0) i + ΔS := fun i => by
    rw [List.append_assoc, finish_append, finish_append]
    rw [List.append_assoc, finish_append, finish_append]
    change finish post (advance s₂' (advance s₁' (finish pre (flat 0)))) i =
      finish post (advance s₂ (advance s₁ (finish pre (flat 0)))) i + ΔS
    rw [h2_new, Ladder.shift]
  unfold price at hprice₀ ⊢
  rw [hfin true, hfin false, min_add_add_right, hprice₀]

/-! ## 第六部分：`OppositeContactChain` 与四类变分在原链相邻圆上的合法实现 -/

/-- 将 `DT.Lean15K.GeomOppositeContacts ρ` 嵌入真实 `DT.Ladder` 严格链的数据结构。
    仅描述原链本身（不含任何局部极大值或变分结论假设）。 -/
structure OppositeContactChain (ρ : ℝ) where
  G : GeomOppositeContacts ρ
  -- 前缀首盘 `d₀`（起点 `pole 0`）+ 可选中间前缀 `midPre` + 后缀 `post`（终点 `pole G.D`）
  q₀ : Sites
  d₀ : DiskData (pole 0) q₀
  hr₀ : 0 < d₀.r
  ha0₀ : 0 < d₀.a
  ha1₀ : d₀.a < π
  hsp₀ : SplitGate q₀
  hd₀_x : 0 < d₀.x
  midPre : List Step
  p_in : Sites
  midPreChain : Option (OpenChain q₀ midPre p_in)
  hpre_eq : q₀ = p_in ∨ midPreChain.isSome
  -- 后缀（非空）
  post : List Step
  p_out : Sites
  postChain : OpenChain p_out post (pole G.D)
  -- 原链在 `p_in`、`p_out` 的精确几何一致
  hpin_true : p_in true = toP G.P₁
  hpin_false : p_in false = toP (G.O₁.1 + G.r₁ * cos (G.φ - G.a₁ - 2 * G.m₁),
                                 G.O₁.2 + G.r₁ * sin (G.φ - G.a₁ - 2 * G.m₁))
  hpout_true : p_out true = toP (G.O₂.1 - G.r₂ * cos (G.φ - G.a₂ - 2 * G.m₂),
                                 G.O₂.2 - G.r₂ * sin (G.φ - G.a₂ - 2 * G.m₂))
  hpout_false : p_out false = toP G.P₂
  -- 严格开条件
  hpin_split : SplitGate p_in
  hpout_split : SplitGate p_out
  hO₁_lt_O₂ : G.O₁.1 < G.O₂.1
  hO₂_lt_post : G.O₂.1 < postChain.headX
  hpost_centers : postChain.CentersStrictAsc G.O₂.1
  hpost_cross : postChain.TailCrossStrictAsc
  hpost_lastX_lt : postChain.lastX < G.D
  hpin_lt_mid : atX p_in < atX (fun i : Bool => if i then toP G.P₁ else toP G.P₂)
  hmid_lt_pout : atX (fun i : Bool => if i then toP G.P₁ else toP G.P₂) < atX p_out
  hmid_centers : ∀ c, midPreChain = some c →
    c.CentersStrictAsc d₀.x ∧ c.GateCrossStrictAsc ∧ c.lastX < G.O₁.1
  hd₀_lt_O₁ : midPreChain = none → d₀.x < G.O₁.1
  hmid_nil : midPreChain = none → midPre = [] ∧ q₀ = p_in
  -- 平衡标签与原链价格 `S₀`
  S_pre : ℝ
  S₀ : ℝ
  hpre_lab_t : finish (d₀.cost :: midPre) (flat 0) true = S_pre + G.ℓ_in₁
  hpre_lab_f : finish (d₀.cost :: midPre) (flat 0) false = S_pre - G.ℓ_in₁
  hprice₀ : price ((d₀.cost :: midPre) ++
    [⟨fun i => if i then 0 else 2 * (G.r₁ * G.m₁), 2⟩,
     ⟨fun i => if i then 2 * (G.r₂ * G.m₂) else 0, 2 * G.h₂⟩] ++ post) = S₀

namespace OppositeContactChain

variable {ρ : ℝ} (C : OppositeContactChain ρ)

noncomputable def pre : List Step := C.d₀.cost :: C.midPre
noncomputable def s₁₀ : Step := ⟨fun i => if i then 0 else 2 * (C.G.r₁ * C.G.m₁), 2⟩
noncomputable def s₂₀ : Step := ⟨fun i => if i then 2 * (C.G.r₂ * C.G.m₂) else 0, 2 * C.G.h₂⟩
noncomputable def xs₀ : List Step := C.pre ++ [C.s₁₀, C.s₂₀] ++ C.post

lemma G_h₁_pos : 0 < C.G.h₁ :=
  div_pos (sin_pos_of_pos_of_lt_pi (by linarith [C.G.ha₁, C.G.hm₁]) C.G.ham₁) C.G.s₁_pos

lemma G_h₂_pos : 0 < C.G.h₂ :=
  div_pos (sin_pos_of_pos_of_lt_pi (by linarith [C.G.ha₂, C.G.hm₂]) C.G.ham₂) C.G.s₂_pos

lemma G_P₁_rel₁ : C.G.P₁ = (C.G.O₁.1 + C.G.r₁ * cos (C.G.φ + C.G.a₁),
                            C.G.O₁.2 + C.G.r₁ * sin (C.G.φ + C.G.a₁)) := C.G.hP₁_on

lemma G_P₂_rel₁ : C.G.P₂ = (C.G.O₁.1 + C.G.r₁ * cos (C.G.φ - C.G.a₁),
                            C.G.O₁.2 + C.G.r₁ * sin (C.G.φ - C.G.a₁)) := by
  have hx := congrArg Prod.fst C.G.hP₁_on
  have hy := congrArg Prod.snd C.G.hP₁_on
  simp only [GeomOppositeContacts.P₂, GeomOppositeContacts.r₁]
  ext
  · dsimp only
    have hd : cos (C.G.φ + C.G.a₁) - cos (C.G.φ - C.G.a₁) = -2 * sin C.G.φ * sin C.G.a₁ := by
      rw [Real.cos_add, Real.cos_sub]; ring
    field_simp [C.G.s₁_pos.ne'] at hx ⊢; linarith
  · dsimp only
    have hd : sin (C.G.φ + C.G.a₁) - sin (C.G.φ - C.G.a₁) = 2 * cos C.G.φ * sin C.G.a₁ := by
      rw [Real.sin_add, Real.sin_sub]; ring
    field_simp [C.G.s₁_pos.ne'] at hy ⊢; linarith

lemma G_P₂_rel₂ : C.G.P₂ = (C.G.O₂.1 - C.G.r₂ * cos (C.G.φ + C.G.a₂),
                            C.G.O₂.2 - C.G.r₂ * sin (C.G.φ + C.G.a₂)) := C.G.hP₂_on

lemma G_P₁_rel₂ : C.G.P₁ = (C.G.O₂.1 - C.G.r₂ * cos (C.G.φ - C.G.a₂),
                            C.G.O₂.2 - C.G.r₂ * sin (C.G.φ - C.G.a₂)) := by
  have hx := congrArg Prod.fst C.G.hP₂_on
  have hy := congrArg Prod.snd C.G.hP₂_on
  simp only [GeomOppositeContacts.P₁, GeomOppositeContacts.r₂]
  ext
  · dsimp only
    have hd : cos (C.G.φ + C.G.a₂) - cos (C.G.φ - C.G.a₂) = -2 * sin C.G.φ * sin C.G.a₂ := by
      rw [Real.cos_add, Real.cos_sub]; ring
    field_simp [C.G.s₂_pos.ne'] at hx ⊢; linarith
  · dsimp only
    have hd : sin (C.G.φ + C.G.a₂) - sin (C.G.φ - C.G.a₂) = 2 * cos C.G.φ * sin C.G.a₂ := by
      rw [Real.sin_add, Real.sin_sub]; ring
    field_simp [C.G.s₂_pos.ne'] at hy ⊢; linarith

lemma G_Qin₁_def : ofP (C.p_in false) =
    (C.G.O₁.1 + C.G.r₁ * cos (C.G.φ - C.G.a₁ - 2 * C.G.m₁),
     C.G.O₁.2 + C.G.r₁ * sin (C.G.φ - C.G.a₁ - 2 * C.G.m₁)) := by
  rw [C.hpin_false]; rfl

lemma G_Pout₂_def : ofP (C.p_out true) =
    (C.G.O₂.1 - C.G.r₂ * cos (C.G.φ - C.G.a₂ - 2 * C.G.m₂),
     C.G.O₂.2 - C.G.r₂ * sin (C.G.φ - C.G.a₂ - 2 * C.G.m₂)) := by
  rw [C.hpout_true]; rfl

lemma G_P₁_eq_pin : ofP (C.p_in true) = C.G.P₁ := by rw [C.hpin_true]; rfl
lemma G_P₂_eq_pout : ofP (C.p_out false) = C.G.P₂ := by rw [C.hpout_false]; rfl

lemma G_Qin₁_from_P₁ :
    (ofP (C.p_in false)) =
      (C.G.P₁.1 + 2 * C.G.h₁ * sin (C.G.φ - C.G.m₁),
       C.G.P₁.2 - 2 * C.G.h₁ * cos (C.G.φ - C.G.m₁)) := by
  rw [C.G_Qin₁_def, C.G_P₁_rel₁]
  simp only [GeomOppositeContacts.h₁, GeomOppositeContacts.r₁]
  ext
  · dsimp only; field_simp [C.G.s₁_pos.ne']
    have h1 := Real.cos_sub (C.G.φ + C.G.a₁) 0
    have h2 : cos (C.G.φ - C.G.a₁ - 2 * C.G.m₁) - cos (C.G.φ + C.G.a₁) =
        2 * sin (C.G.a₁ + C.G.m₁) * sin (C.G.φ - C.G.m₁) := by
      have := Real.cos_sub (C.G.φ - C.G.m₁) (C.G.a₁ + C.G.m₁)
      have := Real.cos_add (C.G.φ - C.G.m₁) (C.G.a₁ + C.G.m₁)
      rw [show (C.G.φ - C.G.m₁) - (C.G.a₁ + C.G.m₁) = C.G.φ - C.G.a₁ - 2 * C.G.m₁ by ring,
          show (C.G.φ - C.G.m₁) + (C.G.a₁ + C.G.m₁) = C.G.φ + C.G.a₁ by ring] at *
      linarith
    linarith
  · dsimp only; field_simp [C.G.s₁_pos.ne']
    have h2 : sin (C.G.φ - C.G.a₁ - 2 * C.G.m₁) - sin (C.G.φ + C.G.a₁) =
        -2 * sin (C.G.a₁ + C.G.m₁) * cos (C.G.φ - C.G.m₁) := by
      have := Real.sin_sub (C.G.φ - C.G.m₁) (C.G.a₁ + C.G.m₁)
      have := Real.sin_add (C.G.φ - C.G.m₁) (C.G.a₁ + C.G.m₁)
      rw [show (C.G.φ - C.G.m₁) - (C.G.a₁ + C.G.m₁) = C.G.φ - C.G.a₁ - 2 * C.G.m₁ by ring,
          show (C.G.φ - C.G.m₁) + (C.G.a₁ + C.G.m₁) = C.G.φ + C.G.a₁ by ring] at *
      linarith
    linarith

lemma G_Pout₂_from_P₂ :
    (ofP (C.p_out true)) =
      (C.G.P₂.1 - 2 * C.G.h₂ * sin (C.G.φ - C.G.m₂),
       C.G.P₂.2 + 2 * C.G.h₂ * cos (C.G.φ - C.G.m₂)) := by
  rw [C.G_Pout₂_def, C.G_P₂_rel₂]
  simp only [GeomOppositeContacts.h₂, GeomOppositeContacts.r₂]
  ext
  · dsimp only; field_simp [C.G.s₂_pos.ne']
    have h2 : cos (C.G.φ - C.G.a₂ - 2 * C.G.m₂) - cos (C.G.φ + C.G.a₂) =
        2 * sin (C.G.a₂ + C.G.m₂) * sin (C.G.φ - C.G.m₂) := by
      have := Real.cos_sub (C.G.φ - C.G.m₂) (C.G.a₂ + C.G.m₂)
      have := Real.cos_add (C.G.φ - C.G.m₂) (C.G.a₂ + C.G.m₂)
      rw [show (C.G.φ - C.G.m₂) - (C.G.a₂ + C.G.m₂) = C.G.φ - C.G.a₂ - 2 * C.G.m₂ by ring,
          show (C.G.φ - C.G.m₂) + (C.G.a₂ + C.G.m₂) = C.G.φ + C.G.a₂ by ring] at *
      linarith
    linarith
  · dsimp only; field_simp [C.G.s₂_pos.ne']
    have h2 : sin (C.G.φ - C.G.a₂ - 2 * C.G.m₂) - sin (C.G.φ + C.G.a₂) =
        -2 * sin (C.G.a₂ + C.G.m₂) * cos (C.G.φ - C.G.m₂) := by
      have := Real.sin_sub (C.G.φ - C.G.m₂) (C.G.a₂ + C.G.m₂)
      have := Real.sin_add (C.G.φ - C.G.m₂) (C.G.a₂ + C.G.m₂)
      rw [show (C.G.φ - C.G.m₂) - (C.G.a₂ + C.G.m₂) = C.G.φ - C.G.a₂ - 2 * C.G.m₂ by ring,
          show (C.G.φ - C.G.m₂) + (C.G.a₂ + C.G.m₂) = C.G.φ + C.G.a₂ by ring] at *
      linarith
    linarith

lemma G_meanCost₁_zero : meanCostFn (hGeom C.G.a₁ C.G.m₁) 1 C.G.m₁ = C.G.r₁ * C.G.m₁ := by
  rw [← rGeom_mul_u_eq_meanCostFn, rGeom_at_hGeom C.G.ha₁ C.G.hm₁ C.G.ham₁]; rfl

lemma G_meanCost₂_zero : meanCostFn (hGeom C.G.a₂ C.G.m₂) 1 C.G.m₂ = C.G.r₂ * C.G.m₂ := by
  rw [← rGeom_mul_u_eq_meanCostFn, rGeom_at_hGeom C.G.ha₂ C.G.hm₂ C.G.ham₂]; rfl

lemma G_out₂_toll : dist2 (ofP (C.p_out true)) (ofP (C.p_out false)) = 2 * C.G.h₂ := by
  rw [C.G_Pout₂_from_P₂, C.G_P₂_eq_pout]
  unfold dist2
  have hsq : (C.G.P₂.1 - (C.G.P₂.1 - 2 * C.G.h₂ * sin (C.G.φ - C.G.m₂))) ^ 2 +
      (C.G.P₂.2 - (C.G.P₂.2 + 2 * C.G.h₂ * cos (C.G.φ - C.G.m₂))) ^ 2 = (2 * C.G.h₂) ^ 2 := by
    linear_combination (2 * C.G.h₂) ^ 2 * Real.sin_sq_add_cos_sq (C.G.φ - C.G.m₂)
  rw [hsq, Real.sqrt_sq (mul_nonneg (by norm_num) C.G_h₂_pos.le)]

/-- 完整刚体搬运辅助：给定归一化前的左右刚体变换 `(θL, tL)`、`(θR, tR)`（在 `0` 处为恒等且连续），
    导出**归一化复合变换 `(ψL, totL)` 与 `(ψR, totR)`** 在 `l ≤ 𝓝 0` 上的全部开条件与 `StrictRun` 拼装！ -/
theorem norm_rigid_assemble_ev {l : Filter ℝ} (hl : l ≤ 𝓝 (0 : ℝ))
    {u v : ℝ → ℝ × ℝ} {θL θR : ℝ → ℝ} {tL tR : ℝ → ℝ × ℝ}
    {O₁' O₂' P₁' P₂' : ℝ → ℝ × ℝ}
    (hu0 : u 0 = (0, 0)) (hv0 : v 0 = (C.G.D, 0))
    (huc : ContinuousAt u 0) (hvc : ContinuousAt v 0)
    (hθL0 : θL 0 = 0) (hθR0 : θR 0 = 0) (hθLc : ContinuousAt θL 0) (hθRc : ContinuousAt θR 0)
    (htL0 : tL 0 = (0, 0)) (htR0 : tR 0 = (0, 0)) (htLc : ContinuousAt tL 0) (htRc : ContinuousAt tR 0)
    (hu_eq : ∀ ε, rigidCS (cos (θL ε)) (sin (θL ε)) (tL ε) (0, 0) = u ε)
    (hv_eq : ∀ ε, rigidCS (cos (θR ε)) (sin (θR ε)) (tR ε) (C.G.D, 0) = v ε)
    (hO₁0 : O₁' 0 = C.G.O₁) (hO₂0 : O₂' 0 = C.G.O₂)
    (hP₁0 : P₁' 0 = C.G.P₁) (hP₂0 : P₂' 0 = C.G.P₂)
    (hO₁c : ContinuousAt O₁' 0) (hO₂c : ContinuousAt O₂' 0)
    (hP₁c : ContinuousAt P₁' 0) (hP₂c : ContinuousAt P₂' 0) :
    ∀ᶠ ε in l,
      let D' := dist2 (u ε) (v ε)
      let ψN := normAngle (u ε) (v ε)
      let tN := normTrans (u ε) (v ε)
      let ψL := -ψN + θL ε
      let ψR := -ψN + θR ε
      let totL := (tN.1 + cos (-ψN) * (tL ε).1 - sin (-ψN) * (tL ε).2,
                   tN.2 + sin (-ψN) * (tL ε).1 + cos (-ψN) * (tL ε).2)
      let totR := (tN.1 + cos (-ψN) * (tR ε).1 - sin (-ψN) * (tR ε).2,
                   tN.2 + sin (-ψN) * (tR ε).1 + cos (-ψN) * (tR ε).2)
      let p_in' : Sites := fun i => toP (rigidCS (cos ψL) (sin ψL) totL (ofP (C.p_in i)))
      let p_out' : Sites := fun i => toP (rigidCS (cos ψR) (sin ψR) totR (ofP (C.p_out i)))
      let g_mid' : Sites := fun i => if i then toP (normMap (u ε) (v ε) (P₁' ε))
                                          else toP (normMap (u ε) (v ε) (P₂' ε))
      0 < D' ∧ 0 ≤ (v ε).1 - (u ε).1 ∧
      0 < (normMap (u ε) (v ε) (P₁' ε)).2 ∧ (normMap (u ε) (v ε) (P₂' ε)).2 < 0 ∧
      SplitGate p_in' ∧ SplitGate g_mid' ∧ SplitGate p_out' ∧
      (normMap (u ε) (v ε) (O₁' ε)).1 < (normMap (u ε) (v ε) (O₂' ε)).1 ∧
      atX p_in' < atX g_mid' ∧ atX g_mid' < atX p_out' ∧
      (∀ (d₁ : DiskData p_in' g_mid') (d₂ : DiskData g_mid' p_out'),
        d₁.x = (normMap (u ε) (v ε) (O₁' ε)).1 →
        d₂.x = (normMap (u ε) (v ε) (O₂' ε)).1 →
        StrictRun 0 (C.pre ++ [d₁.cost, d₂.cost] ++ C.post) D') := by
  have hD0_eq : dist2 (u 0) (v 0) = C.G.D := by
    rw [hu0, hv0]; simp [dist2, Real.sqrt_sq C.G.hD.le]
  have hD0_pos : 0 < dist2 (u 0) (v 0) := by rw [hD0_eq]; exact C.G.hD
  have hDc : ContinuousAt (fun ε => dist2 (u ε) (v ε)) 0 := continuousAt_dist2 huc hvc
  have hψNc : ContinuousAt (fun ε => normAngle (u ε) (v ε)) 0 := continuousAt_normAngle hD0_pos huc hvc
  have htNc : ContinuousAt (fun ε => normTrans (u ε) (v ε)) 0 := continuousAt_normTrans hD0_pos huc hvc
  have hψN0 : normAngle (u 0) (v 0) = 0 := by rw [hu0, hv0]; exact normAngle_base
  have htN0 : normTrans (u 0) (v 0) = (0, 0) := by rw [hu0, hv0]; exact normTrans_base
  let ψL : ℝ → ℝ := fun ε => -normAngle (u ε) (v ε) + θL ε
  let ψR : ℝ → ℝ := fun ε => -normAngle (u ε) (v ε) + θR ε
  let totL : ℝ → ℝ × ℝ := fun ε =>
    ((normTrans (u ε) (v ε)).1 + cos (-normAngle (u ε) (v ε)) * (tL ε).1 - sin (-normAngle (u ε) (v ε)) * (tL ε).2,
     (normTrans (u ε) (v ε)).2 + sin (-normAngle (u ε) (v ε)) * (tL ε).1 + cos (-normAngle (u ε) (v ε)) * (tL ε).2)
  let totR : ℝ → ℝ × ℝ := fun ε =>
    ((normTrans (u ε) (v ε)).1 + cos (-normAngle (u ε) (v ε)) * (tR ε).1 - sin (-normAngle (u ε) (v ε)) * (tR ε).2,
     (normTrans (u ε) (v ε)).2 + sin (-normAngle (u ε) (v ε)) * (tR ε).1 + cos (-normAngle (u ε) (v ε)) * (tR ε).2)
  have hψL0 : ψL 0 = 0 := by simp [ψL, hψN0, hθL0]
  have hψR0 : ψR 0 = 0 := by simp [ψR, hψN0, hθR0]
  have htotL0 : totL 0 = (0, 0) := by simp [totL, hψN0, htN0, htL0]
  have htotR0 : totR 0 = (0, 0) := by simp [totR, hψN0, htN0, htR0]
  have hψLc : ContinuousAt ψL 0 := hψNc.neg.add hθLc
  have hψRc : ContinuousAt ψR 0 := hψNc.neg.add hθRc
  have hcosNc : ContinuousAt (fun ε => cos (-normAngle (u ε) (v ε))) 0 :=
    Real.continuous_cos.continuousAt.comp hψNc.neg
  have hsinNc : ContinuousAt (fun ε => sin (-normAngle (u ε) (v ε))) 0 :=
    Real.continuous_sin.continuousAt.comp hψNc.neg
  have htotLc : ContinuousAt totL 0 :=
    ((htNc.fst.add (hcosNc.mul htLc.fst)).sub (hsinNc.mul htLc.snd)).prodMk
      ((htNc.snd.add (hsinNc.mul htLc.fst)).add (hcosNc.mul htLc.snd))
  have htotRc : ContinuousAt totR 0 :=
    ((htNc.fst.add (hcosNc.mul htRc.fst)).sub (hsinNc.mul htRc.snd)).prodMk
      ((htNc.snd.add (hsinNc.mul htRc.fst)).add (hcosNc.mul htRc.snd))
  have hD_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < dist2 (u ε) (v ε) := hDc.eventually (lt_mem_nhds hD0_pos)
  have hdx_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 ≤ (v ε).1 - (u ε).1 :=
    ((hvc.fst.sub huc.fst).eventually (lt_mem_nhds (show (0 : ℝ) < (v 0).1 - (u 0).1 by rw [hu0, hv0]; simp [C.G.hD]))).mono
      fun _ h => by have h' : (0 : ℝ) < _ - _ := h; linarith
  have hNO₁c := continuousAt_normMap hD0_pos huc hvc hO₁c
  have hNO₂c := continuousAt_normMap hD0_pos huc hvc hO₂c
  have hNP₁c := continuousAt_normMap hD0_pos huc hvc hP₁c
  have hNP₂c := continuousAt_normMap hD0_pos huc hvc hP₂c
  have hNO₁0 : normMap (u 0) (v 0) (O₁' 0) = C.G.O₁ := by rw [hu0, hv0, hO₁0]; exact normMap_base_id C.G.hD _
  have hNO₂0 : normMap (u 0) (v 0) (O₂' 0) = C.G.O₂ := by rw [hu0, hv0, hO₂0]; exact normMap_base_id C.G.hD _
  have hNP₁0 : normMap (u 0) (v 0) (P₁' 0) = C.G.P₁ := by rw [hu0, hv0, hP₁0]; exact normMap_base_id C.G.hD _
  have hNP₂0 : normMap (u 0) (v 0) (P₂' 0) = C.G.P₂ := by rw [hu0, hv0, hP₂0]; exact normMap_base_id C.G.hD _
  have hP₁y_ev := hNP₁c.snd.eventually (lt_mem_nhds (show (0 : ℝ) < (normMap (u 0) (v 0) (P₁' 0)).2 by rw [hNP₁0]; exact C.G.hP₁_above))
  have hP₂y_ev := hNP₂c.snd.eventually (gt_mem_nhds (show (normMap (u 0) (v 0) (P₂' 0)).2 < 0 by rw [hNP₂0]; exact C.G.hP₂_below))
  have hO₁O₂_ev := ((hNO₂c.fst.sub hNO₁c.fst).eventually
    (lt_mem_nhds (show (0 : ℝ) < (normMap (u 0) (v 0) (O₂' 0)).1 - (normMap (u 0) (v 0) (O₁' 0)).1 by
      rw [hNO₁0, hNO₂0]; linarith [C.hO₁_lt_O₂]))).mono fun _ h => sub_pos.mp h
  have hmap_pole0 : ∀ ε, 0 < dist2 (u ε) (v ε) → 0 ≤ (v ε).1 - (u ε).1 →
      rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (0, 0) = (0, 0) := fun ε hD hdx => by
    rw [← rigidCS_comp_angle, hu_eq ε, ← normMap_eq_rigidCS_angle hD hdx, normMap_left]
  have hmap_poleD : ∀ ε, 0 < dist2 (u ε) (v ε) → 0 ≤ (v ε).1 - (u ε).1 →
      rigidCS (cos (ψR ε)) (sin (ψR ε)) (totR ε) (C.G.D, 0) = (dist2 (u ε) (v ε), 0) := fun ε hD hdx => by
    rw [← rigidCS_comp_angle, hv_eq ε, ← normMap_eq_rigidCS_angle hD hdx, normMap_right hD]
  have hcosL : ContinuousAt (fun ε => cos (ψL ε)) 0 := Real.continuous_cos.continuousAt.comp hψLc
  have hsinL : ContinuousAt (fun ε => sin (ψL ε)) 0 := Real.continuous_sin.continuousAt.comp hψLc
  have hcosR : ContinuousAt (fun ε => cos (ψR ε)) 0 := Real.continuous_cos.continuousAt.comp hψRc
  have hsinR : ContinuousAt (fun ε => sin (ψR ε)) 0 := Real.continuous_sin.continuousAt.comp hψRc
  have hrigL_snd : ∀ w : ℝ × ℝ, ContinuousAt (fun ε => (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) w).2) 0 :=
    fun w => (htotLc.snd.add (hsinL.mul continuousAt_const)).add (hcosL.mul continuousAt_const)
  have hrigL_fst : ∀ w : ℝ × ℝ, ContinuousAt (fun ε => (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) w).1) 0 :=
    fun w => (htotLc.fst.add (hcosL.mul continuousAt_const)).sub (hsinL.mul continuousAt_const)
  have hrigR_snd : ∀ w : ℝ × ℝ, ContinuousAt (fun ε => (rigidCS (cos (ψR ε)) (sin (ψR ε)) (totR ε) w).2) 0 :=
    fun w => (htotRc.snd.add (hsinR.mul continuousAt_const)).add (hcosR.mul continuousAt_const)
  have hrigR_fst : ∀ w : ℝ × ℝ, ContinuousAt (fun ε => (rigidCS (cos (ψR ε)) (sin (ψR ε)) (totR ε) w).1) 0 :=
    fun w => (htotRc.fst.add (hcosR.mul continuousAt_const)).sub (hsinR.mul continuousAt_const)
  have hrigL0 : ∀ w : ℝ × ℝ, rigidCS (cos (ψL 0)) (sin (ψL 0)) (totL 0) w = w := fun w => by
    simp [rigidCS, hψL0, htotL0]
  have hrigR0 : ∀ w : ℝ × ℝ, rigidCS (cos (ψR 0)) (sin (ψR 0)) (totR 0) w = w := fun w => by
    simp [rigidCS, hψR0, htotR0]
  have hrigL_c : ∀ w : ℝ × ℝ, ContinuousAt (fun ε => rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) w) 0 :=
    fun w => (hrigL_fst w).prodMk (hrigL_snd w)
  have hrigR_c : ∀ w : ℝ × ℝ, ContinuousAt (fun ε => rigidCS (cos (ψR ε)) (sin (ψR ε)) (totR ε) w) 0 :=
    fun w => (hrigR_fst w).prodMk (hrigR_snd w)
  have hsp_in_ev := ((hrigL_snd (ofP (C.p_in true))).eventually (lt_mem_nhds (by change (0 : ℝ) < (rigidCS (cos (ψL 0)) (sin (ψL 0)) (totL 0) _).2; rw [hrigL0]; exact C.hpin_split.1))).and
    ((hrigL_snd (ofP (C.p_in false))).eventually (gt_mem_nhds (by change (rigidCS (cos (ψL 0)) (sin (ψL 0)) (totL 0) _).2 < 0; rw [hrigL0]; exact C.hpin_split.2)))
  have hsp_out_ev := ((hrigR_snd (ofP (C.p_out true))).eventually (lt_mem_nhds (by change (0 : ℝ) < (rigidCS (cos (ψR 0)) (sin (ψR 0)) (totR 0) _).2; rw [hrigR0]; exact C.hpout_split.1))).and
    ((hrigR_snd (ofP (C.p_out false))).eventually (gt_mem_nhds (by change (rigidCS (cos (ψR 0)) (sin (ψR 0)) (totR 0) _).2 < 0; rw [hrigR0]; exact C.hpout_split.2)))
  have hat_in_c := continuousAt_atX_pair (hrigL_c (ofP (C.p_in true))) (hrigL_c (ofP (C.p_in false)))
    (by rw [hrigL0]; exact C.hpin_split.1) (by rw [hrigL0]; exact C.hpin_split.2)
  have hat_mid_c := continuousAt_atX_pair hNP₁c hNP₂c
    (by rw [hNP₁0]; exact C.G.hP₁_above) (by rw [hNP₂0]; exact C.G.hP₂_below)
  have hat_out_c := continuousAt_atX_pair (hrigR_c (ofP (C.p_out true))) (hrigR_c (ofP (C.p_out false)))
    (by rw [hrigR0]; exact C.hpout_split.1) (by rw [hrigR0]; exact C.hpout_split.2)
  have hax1_ev := (hat_mid_c.sub hat_in_c).eventually (lt_mem_nhds (a := (0 : ℝ)) (by
    have h1 : atX (fun i : Bool => if i then toP (rigidCS (cos (ψL 0)) (sin (ψL 0)) (totL 0) (ofP (C.p_in true)))
        else toP (rigidCS (cos (ψL 0)) (sin (ψL 0)) (totL 0) (ofP (C.p_in false)))) = atX C.p_in := by
      simp [hrigL0, atX]
    have h2 : atX (fun i : Bool => if i then toP (normMap (u 0) (v 0) (P₁' 0))
        else toP (normMap (u 0) (v 0) (P₂' 0))) =
        atX (fun i : Bool => if i then toP C.G.P₁ else toP C.G.P₂) := by simp [hNP₁0, hNP₂0]
    dsimp only [Pi.sub_apply]; rw [h1, h2]; exact sub_pos.mpr C.hpin_lt_mid))
  have hax2_ev := (hat_out_c.sub hat_mid_c).eventually (lt_mem_nhds (a := (0 : ℝ)) (by
    have h1 : atX (fun i : Bool => if i then toP (normMap (u 0) (v 0) (P₁' 0))
        else toP (normMap (u 0) (v 0) (P₂' 0))) =
        atX (fun i : Bool => if i then toP C.G.P₁ else toP C.G.P₂) := by simp [hNP₁0, hNP₂0]
    have h2 : atX (fun i : Bool => if i then toP (rigidCS (cos (ψR 0)) (sin (ψR 0)) (totR 0) (ofP (C.p_out true)))
        else toP (rigidCS (cos (ψR 0)) (sin (ψR 0)) (totR 0) (ofP (C.p_out false)))) = atX C.p_out := by
      simp [hrigR0, atX]
    dsimp only [Pi.sub_apply]; rw [h1, h2]; exact sub_pos.mpr C.hmid_lt_pout))
  have hd0_cr_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      |(rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (C.d₀.x, -C.d₀.r * cos C.d₀.a)).2| < C.d₀.r := by
    have h0 : |(rigidCS (cos (ψL 0)) (sin (ψL 0)) (totL 0) (C.d₀.x, -C.d₀.r * cos C.d₀.a)).2| < C.d₀.r := by
      rw [hrigL0]; dsimp only; rw [abs_mul, abs_neg, abs_of_pos C.hr₀]
      have hca : |cos C.d₀.a| < 1 := abs_lt.mpr
        ⟨by have := strictAntiOn_cos ⟨C.ha0₀.le, C.ha1₀.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ C.ha1₀; simpa using this,
         by have := strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨C.ha0₀.le, C.ha1₀.le⟩ C.ha0₀; simpa using this⟩
      simpa using mul_lt_mul_of_pos_left hca C.hr₀
    exact (hrigL_snd _).abs.eventually (gt_mem_nhds h0)
  have hd0_ang_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      (∀ i, C.d₀.u i + (if i then -ψL ε else ψL ε) ∈ Set.Ioo (-π) π) ∧
      (∀ i, C.d₀.v i + (if i then -ψL ε else ψL ε) ∈ Set.Ioo (-π) π) := by
    have a_ev : ∀ {w : ℝ} {i : Bool}, w ∈ Set.Ioo (-π) π →
        ∀ᶠ ε in 𝓝 (0 : ℝ), w + (if i then -ψL ε else ψL ε) ∈ Set.Ioo (-π) π := fun {w i} hw => by
      have hc : ContinuousAt (fun ε => w + (if i then -ψL ε else ψL ε)) 0 :=
        continuousAt_const.add (by cases i <;> [exact hψLc; exact hψLc.neg])
      have h0 : w + (if i then -ψL 0 else ψL 0) = w := by simp [hψL0]
      exact (hc.eventually (lt_mem_nhds (by dsimp only; rw [h0]; exact hw.1))).and
        (hc.eventually (gt_mem_nhds (by dsimp only; rw [h0]; exact hw.2)))
    exact (Filter.eventually_all.mpr fun i => a_ev (by
      have hw : radian C.d₀.a i < π := by cases i <;> simp [radian] <;> linarith [C.ha0₀, C.ha1₀]
      exact ⟨by linarith [C.d₀.lo i], by linarith [C.d₀.order i, C.d₀.hi i]⟩)).and
      (Filter.eventually_all.mpr fun i => a_ev (by
        have hw : radian C.d₀.a i < π := by cases i <;> simp [radian] <;> linarith [C.ha0₀, C.ha1₀]
        exact ⟨by linarith [C.d₀.lo i, C.d₀.order i], by linarith [C.d₀.hi i]⟩))
  have hd0_sp_ev := ((hrigL_snd (ofP (C.q₀ true))).eventually (lt_mem_nhds (by change (0 : ℝ) < (rigidCS (cos (ψL 0)) (sin (ψL 0)) (totL 0) _).2; rw [hrigL0]; exact C.hsp₀.1))).and
    ((hrigL_snd (ofP (C.q₀ false))).eventually (gt_mem_nhds (by change (rigidCS (cos (ψL 0)) (sin (ψL 0)) (totL 0) _).2 < 0; rw [hrigL0]; exact C.hsp₀.2)))
  have hd0_x_ev := (hrigL_fst (C.d₀.x, -C.d₀.r * cos C.d₀.a)).eventually
    (lt_mem_nhds (by change (0 : ℝ) < (rigidCS (cos (ψL 0)) (sin (ψL 0)) (totL 0) _).1; rw [hrigL0]; exact C.hd₀_x))
  -- 直接使用无 `Eq.rec` 的 `rigidMove_tail_ev` 与 `rigidMove_prepend_ev`！
  have hpost_tail_ev := C.postChain.rigidMove_tail_ev
    (x₀ := fun ε => (normMap (u ε) (v ε) (O₂' ε)).1) (D' := fun ε => dist2 (u ε) (v ε))
    hψR0 htotR0 hD0_eq hψRc htotRc hNO₂c.fst hDc C.hpout_split
    (by rw [hNO₂0]; exact C.hpost_centers) C.hpost_cross C.hpost_lastX_lt
    (by filter_upwards [hD_ev, hdx_ev] with ε hD hdx; exact hmap_poleD ε hD hdx)
  have hmid_prep_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∃ x₁ : ℝ, x₁ < (normMap (u ε) (v ε) (O₁' ε)).1 ∧
      ∀ (ts : List Step),
        StrictTail x₁
          (fun i => toP (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (C.p_in i))))
          ts (dist2 (u ε) (v ε)) →
        StrictTail (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (C.d₀.x, -C.d₀.r * cos C.d₀.a)).1
          (fun i => toP (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (C.q₀ i))))
          (C.midPre ++ ts) (dist2 (u ε) (v ε)) := by
    cases hmc : C.midPreChain with
    | none =>
      obtain ⟨hmn, hqp⟩ := C.hmid_nil hmc
      have hdx0 := C.hd₀_lt_O₁ hmc
      have hlt := (hNO₁c.fst.sub (hrigL_fst (C.d₀.x, -C.d₀.r * cos C.d₀.a))).eventually
        (lt_mem_nhds (a := (0 : ℝ)) (by dsimp only [Pi.sub_apply]; rw [hNO₁0, hrigL0]; linarith [hdx0]))
      filter_upwards [hlt] with ε hε
      refine ⟨(rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (C.d₀.x, -C.d₀.r * cos C.d₀.a)).1,
        sub_pos.mp hε, fun ts htail => ?_⟩
      rw [hmn, List.nil_append]
      rw [← hqp] at htail
      exact htail
    | some mc =>
      obtain ⟨hmcx, hmcr, hmlast⟩ := C.hmid_centers mc hmc
      set δ := (C.G.O₁.1 - mc.lastX) / 2
      have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [hmlast]
      have hpe := mc.rigidMove_prepend_ev
        (x₀ := fun ε => (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (C.d₀.x, -C.d₀.r * cos C.d₀.a)).1)
        (x₁ := fun ε => (normMap (u ε) (v ε) (O₁' ε)).1 - δ)
        hψL0 htotL0 hψLc htotLc (hrigL_fst _) (hNO₁c.fst.sub continuousAt_const) C.hsp₀ C.hpin_split
        (by rw [hrigL0]; exact hmcx) hmcr (by rw [hNO₁0]; dsimp only [δ]; linarith [hmlast])
      filter_upwards [hpe] with ε h
      exact ⟨(normMap (u ε) (v ε) (O₁' ε)).1 - δ, by linarith [hδ_pos],
        fun ts htail => h (dist2 (u ε) (v ε)) ts htail⟩
  have hall : ∀ᶠ ε in 𝓝 (0 : ℝ),
      0 < dist2 (u ε) (v ε) ∧ 0 ≤ (v ε).1 - (u ε).1 ∧
      0 < (normMap (u ε) (v ε) (P₁' ε)).2 ∧ (normMap (u ε) (v ε) (P₂' ε)).2 < 0 ∧
      SplitGate (fun i => toP (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (C.p_in i)))) ∧
      SplitGate (fun i => if i then toP (normMap (u ε) (v ε) (P₁' ε))
                               else toP (normMap (u ε) (v ε) (P₂' ε))) ∧
      SplitGate (fun i => toP (rigidCS (cos (ψR ε)) (sin (ψR ε)) (totR ε) (ofP (C.p_out i)))) ∧
      (normMap (u ε) (v ε) (O₁' ε)).1 < (normMap (u ε) (v ε) (O₂' ε)).1 ∧
      atX (fun i => toP (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (C.p_in i)))) <
        atX (fun i => if i then toP (normMap (u ε) (v ε) (P₁' ε))
                           else toP (normMap (u ε) (v ε) (P₂' ε))) ∧
      atX (fun i => if i then toP (normMap (u ε) (v ε) (P₁' ε))
                         else toP (normMap (u ε) (v ε) (P₂' ε))) <
        atX (fun i => toP (rigidCS (cos (ψR ε)) (sin (ψR ε)) (totR ε) (ofP (C.p_out i)))) ∧
      (∀ (d₁ : DiskData (fun i => toP (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (C.p_in i))))
                        (fun i => if i then toP (normMap (u ε) (v ε) (P₁' ε))
                                       else toP (normMap (u ε) (v ε) (P₂' ε))))
         (d₂ : DiskData (fun i => if i then toP (normMap (u ε) (v ε) (P₁' ε))
                                       else toP (normMap (u ε) (v ε) (P₂' ε)))
                        (fun i => toP (rigidCS (cos (ψR ε)) (sin (ψR ε)) (totR ε) (ofP (C.p_out i))))),
        d₁.x = (normMap (u ε) (v ε) (O₁' ε)).1 →
        d₂.x = (normMap (u ε) (v ε) (O₂' ε)).1 →
        StrictRun 0 (C.pre ++ [d₁.cost, d₂.cost] ++ C.post) (dist2 (u ε) (v ε))) := by
    filter_upwards [hD_ev, hdx_ev, hP₁y_ev, hP₂y_ev, hO₁O₂_ev, hsp_in_ev, hsp_out_ev,
      hax1_ev, hax2_ev, hd0_cr_ev, hd0_ang_ev, hd0_sp_ev, hd0_x_ev,
      hpost_tail_ev, hmid_prep_ev] with
      ε hD hdx hP1y hP2y hO12 hspin hspout hax1 hax2 hd0cr hd0ang hd0sp hd0x
      hposttail hmidprep
    have hax1' : atX (fun i => toP (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (C.p_in i)))) <
        atX (fun i => if i then toP (normMap (u ε) (v ε) (P₁' ε))
                           else toP (normMap (u ε) (v ε) (P₂' ε))) := by
      have ea : (fun i : Bool => toP (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (C.p_in i)))) =
          (fun i : Bool => if i then toP (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (C.p_in true)))
            else toP (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (C.p_in false)))) := by funext i; cases i <;> rfl
      rw [ea]; exact sub_pos.mp hax1
    have hax2' : atX (fun i => if i then toP (normMap (u ε) (v ε) (P₁' ε))
                                    else toP (normMap (u ε) (v ε) (P₂' ε))) <
        atX (fun i => toP (rigidCS (cos (ψR ε)) (sin (ψR ε)) (totR ε) (ofP (C.p_out i)))) := by
      have eb : (fun i : Bool => toP (rigidCS (cos (ψR ε)) (sin (ψR ε)) (totR ε) (ofP (C.p_out i)))) =
          (fun i : Bool => if i then toP (rigidCS (cos (ψR ε)) (sin (ψR ε)) (totR ε) (ofP (C.p_out true)))
            else toP (rigidCS (cos (ψR ε)) (sin (ψR ε)) (totR ε) (ofP (C.p_out false)))) := by funext i; cases i <;> rfl
      rw [eb]; exact sub_pos.mp hax2
    refine ⟨hD, hdx, hP1y, hP2y, ⟨hspin.1, hspin.2⟩, ⟨hP1y, hP2y⟩, ⟨hspout.1, hspout.2⟩,
      hO12, hax1', hax2', ?_⟩
    intro d₁ d₂ hd1x hd2x
    have hp0_eq : (fun i : Bool => toP (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (pole 0 i)))) = pole 0 := by
      funext i
      have hi : ofP (pole 0 i) = (0, 0) := by cases i <;> rfl
      rw [hi, hmap_pole0 ε hD hdx]; apply PiLp.ext; intro k; fin_cases k <;> rfl
    have hpu0 : ∀ i, (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (pole 0 i))).2 = 0 ∨
        (if i then 0 < (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (pole 0 i))).2
         else (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (pole 0 i))).2 < 0) := fun i => by
      left; have hi : ofP (pole 0 i) = (0, 0) := by cases i <;> rfl
      rw [hi, hmap_pole0 ε hD hdx]
    have hpv0 : ∀ i, (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (C.q₀ i))).2 = 0 ∨
        (if i then 0 < (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (C.q₀ i))).2
         else (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (C.q₀ i))).2 < 0) := fun i => by
      cases i <;> [exact Or.inr hd0sp.2; exact Or.inr hd0sp.1]
    let d₀' := diskRigidMoveOfSign C.d₀ (ψL ε) (totL ε) C.hr₀ hd0cr hd0ang.1 hd0ang.2 hpu0 hpv0
    have hd0'_cost : d₀'.cost = C.d₀.cost :=
      diskRigidMoveOfSign_cost C.d₀ (ψL ε) (totL ε) C.hr₀ hd0cr hd0ang.1 hd0ang.2 hpu0 hpv0
    obtain ⟨x₁, hx₁_lt, hmidprep'⟩ := hmidprep
    have htail_d2 : StrictTail d₁.x
        (fun i => if i then toP (normMap (u ε) (v ε) (P₁' ε)) else toP (normMap (u ε) (v ε) (P₂' ε)))
        (d₂.cost :: C.post) (dist2 (u ε) (v ε)) :=
      StrictTail.next d₂ (by rw [hd1x, hd2x]; exact hO12) ⟨hspout.1, hspout.2⟩ hax2'
        (by rw [← hd2x] at hposttail; exact hposttail)
    have htail_d1 : StrictTail x₁
        (fun i => toP (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (C.p_in i))))
        ([d₁.cost, d₂.cost] ++ C.post) (dist2 (u ε) (v ε)) := by
      have h := StrictTail.next d₁ (by rw [hd1x]; exact hx₁_lt) ⟨hP1y, hP2y⟩ hax1' htail_d2
      simpa [List.cons_append] using h
    have htail_pre : StrictTail d₀'.x
        (fun i => toP (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (C.q₀ i))))
        (C.midPre ++ ([d₁.cost, d₂.cost] ++ C.post)) (dist2 (u ε) (v ε)) :=
      hmidprep' ([d₁.cost, d₂.cost] ++ C.post) htail_d1
    have hrun : StrictRun 0 (d₀'.cost :: (C.midPre ++ [d₁.cost, d₂.cost] ++ C.post)) (dist2 (u ε) (v ε)) := by
      have hasm0 : ∀ {s0 : Sites} (hs0 : s0 = pole 0)
          (d : DiskData s0 (fun i => toP (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (C.q₀ i)))))
          (hr : 0 < d.r) (ha0 : 0 < d.a) (ha1 : d.a < π) (hdx : 0 < d.x)
          (ht : StrictTail d.x (fun i => toP (rigidCS (cos (ψL ε)) (sin (ψL ε)) (totL ε) (ofP (C.q₀ i))))
            (C.midPre ++ [d₁.cost, d₂.cost] ++ C.post) (dist2 (u ε) (v ε))),
          StrictRun 0 (d.cost :: (C.midPre ++ [d₁.cost, d₂.cost] ++ C.post)) (dist2 (u ε) (v ε)) := by
        intro _ hs0 d hr ha0 ha1 hdx ht; subst hs0
        exact assemble_strictRun_full d hr ha0 ha1 hdx ⟨hd0sp.1, hd0sp.2⟩ d₁ d₂ ht
      exact hasm0 hp0_eq d₀' C.hr₀ (diskHalfAngle_pos C.hr₀ hd0cr) (diskHalfAngle_lt_pi C.hr₀ hd0cr)
        hd0x (by simpa only [List.append_assoc, List.cons_append] using htail_pre)
    rw [hd0'_cost] at hrun
    simpa only [pre, List.cons_append, List.append_assoc] using hrun
  exact hall.filter_mono hl

/-- 通用：将 `O₁ = P₁ - r₁(cos(φ+a₁), sin(φ+a₁))` 与左刚体旋转的 `Q_in₁` 精确匹配 -/
lemma rotated_Qin₁_on_circle {P₁ P₁' O₁' : ℝ × ℝ} {h₁ k' m₁ δ r₁' a₁' φ : ℝ}
    (hh₁ : 0 < h₁) (hk' : 0 < k') (hu0 : 0 < m₁ + δ) (hu1 : m₁ + δ < π)
    (hr₁' : r₁' = rGeom h₁ k' (m₁ + δ))
    (ha₁' : a₁' = aGeom h₁ k' (m₁ + δ))
    (hO₁' : O₁' = (P₁'.1 - r₁' * cos (φ + a₁'), P₁'.2 - r₁' * sin (φ + a₁'))) :
    transBy (P₁'.1 - P₁.1, P₁'.2 - P₁.2)
      (rotAround P₁ (-δ) (P₁.1 + 2 * h₁ * sin (φ - m₁), P₁.2 - 2 * h₁ * cos (φ - m₁))) =
      (O₁'.1 + r₁' * cos (φ - a₁' - 2 * (m₁ + δ)),
       O₁'.2 + r₁' * sin (φ - a₁' - 2 * (m₁ + δ))) := by
  have hsin_au : r₁' * sin (a₁' + (m₁ + δ)) = h₁ := by
    rw [hr₁', ha₁']; exact rGeom_mul_sin_au hh₁ hk' hu0 hu1
  have h1 : cos (φ - a₁' - 2 * (m₁ + δ)) - cos (φ + a₁') =
      2 * sin (a₁' + (m₁ + δ)) * sin (φ - (m₁ + δ)) := by
    have ha := Real.cos_sub (φ - (m₁ + δ)) (a₁' + (m₁ + δ))
    have hb := Real.cos_add (φ - (m₁ + δ)) (a₁' + (m₁ + δ))
    rw [show φ - (m₁ + δ) - (a₁' + (m₁ + δ)) = φ - a₁' - 2 * (m₁ + δ) by ring] at ha
    rw [show φ - (m₁ + δ) + (a₁' + (m₁ + δ)) = φ + a₁' by ring] at hb
    linarith
  have h2 : sin (φ - a₁' - 2 * (m₁ + δ)) - sin (φ + a₁') =
      -2 * sin (a₁' + (m₁ + δ)) * cos (φ - (m₁ + δ)) := by
    have ha := Real.sin_sub (φ - (m₁ + δ)) (a₁' + (m₁ + δ))
    have hb := Real.sin_add (φ - (m₁ + δ)) (a₁' + (m₁ + δ))
    rw [show φ - (m₁ + δ) - (a₁' + (m₁ + δ)) = φ - a₁' - 2 * (m₁ + δ) by ring] at ha
    rw [show φ - (m₁ + δ) + (a₁' + (m₁ + δ)) = φ + a₁' by ring] at hb
    linarith
  rw [hO₁']; simp only [transBy, rotAround, rot2]; ext
  · dsimp only
    have hs : cos (-δ) * sin (φ - m₁) - sin (-δ) * (-cos (φ - m₁)) = sin (φ - (m₁ + δ)) := by
      rw [Real.cos_neg, Real.sin_neg, show φ - (m₁ + δ) = (φ - m₁) - δ by ring]
      rw [Real.sin_sub (φ - m₁) δ]; ring
    linear_combination 2 * h₁ * hs - 2 * sin (φ - (m₁ + δ)) * hsin_au - r₁' * h1
  · dsimp only
    have hc : sin (-δ) * sin (φ - m₁) + cos (-δ) * (-cos (φ - m₁)) = -cos (φ - (m₁ + δ)) := by
      rw [Real.cos_neg, Real.sin_neg, show φ - (m₁ + δ) = (φ - m₁) - δ by ring]
      rw [Real.cos_sub (φ - m₁) δ]; ring
    linear_combination 2 * h₁ * hc + 2 * cos (φ - (m₁ + δ)) * hsin_au - r₁' * h2

lemma rotated_Pout₂_on_circle {P₂ P₂' O₂' : ℝ × ℝ} {h₂ k' m₂ δ r₂' a₂' φ : ℝ}
    (hh₂ : 0 < h₂) (hk' : 0 < k') (hu0 : 0 < m₂ + δ) (hu1 : m₂ + δ < π)
    (hr₂' : r₂' = rGeom h₂ k' (m₂ + δ))
    (ha₂' : a₂' = aGeom h₂ k' (m₂ + δ))
    (hO₂' : O₂' = (P₂'.1 + r₂' * cos (φ + a₂'), P₂'.2 + r₂' * sin (φ + a₂'))) :
    transBy (P₂'.1 - P₂.1, P₂'.2 - P₂.2)
      (rotAround P₂ (-δ) (P₂.1 - 2 * h₂ * sin (φ - m₂), P₂.2 + 2 * h₂ * cos (φ - m₂))) =
      (O₂'.1 - r₂' * cos (φ - a₂' - 2 * (m₂ + δ)),
       O₂'.2 - r₂' * sin (φ - a₂' - 2 * (m₂ + δ))) := by
  have hsin_au : r₂' * sin (a₂' + (m₂ + δ)) = h₂ := by
    rw [hr₂', ha₂']; exact rGeom_mul_sin_au hh₂ hk' hu0 hu1
  have h1 : cos (φ - a₂' - 2 * (m₂ + δ)) - cos (φ + a₂') =
      2 * sin (a₂' + (m₂ + δ)) * sin (φ - (m₂ + δ)) := by
    have ha := Real.cos_sub (φ - (m₂ + δ)) (a₂' + (m₂ + δ))
    have hb := Real.cos_add (φ - (m₂ + δ)) (a₂' + (m₂ + δ))
    rw [show φ - (m₂ + δ) - (a₂' + (m₂ + δ)) = φ - a₂' - 2 * (m₂ + δ) by ring] at ha
    rw [show φ - (m₂ + δ) + (a₂' + (m₂ + δ)) = φ + a₂' by ring] at hb
    linarith
  have h2 : sin (φ - a₂' - 2 * (m₂ + δ)) - sin (φ + a₂') =
      -2 * sin (a₂' + (m₂ + δ)) * cos (φ - (m₂ + δ)) := by
    have ha := Real.sin_sub (φ - (m₂ + δ)) (a₂' + (m₂ + δ))
    have hb := Real.sin_add (φ - (m₂ + δ)) (a₂' + (m₂ + δ))
    rw [show φ - (m₂ + δ) - (a₂' + (m₂ + δ)) = φ - a₂' - 2 * (m₂ + δ) by ring] at ha
    rw [show φ - (m₂ + δ) + (a₂' + (m₂ + δ)) = φ + a₂' by ring] at hb
    linarith
  rw [hO₂']; simp only [transBy, rotAround, rot2]; ext
  · dsimp only
    have hs : cos (-δ) * (-sin (φ - m₂)) - sin (-δ) * cos (φ - m₂) = -sin (φ - (m₂ + δ)) := by
      rw [Real.cos_neg, Real.sin_neg, show φ - (m₂ + δ) = (φ - m₂) - δ by ring]
      rw [Real.sin_sub (φ - m₂) δ]; ring
    linear_combination 2 * h₂ * hs + 2 * sin (φ - (m₂ + δ)) * hsin_au + r₂' * h1
  · dsimp only
    have hc : sin (-δ) * (-sin (φ - m₂)) + cos (-δ) * cos (φ - m₂) = cos (φ - (m₂ + δ)) := by
      rw [Real.cos_neg, Real.sin_neg, show φ - (m₂ + δ) = (φ - m₂) - δ by ring]
      rw [Real.cos_sub (φ - m₂) δ]; ring
    linear_combination 2 * h₂ * hc - 2 * cos (φ - (m₂ + δ)) * hsin_au + r₂' * h2

lemma P₂_from_P₁_circle {P₁ P₂ O₁' : ℝ × ℝ} {r₁' a₁' k' φ : ℝ}
    (hP₂ : P₂ = (P₁.1 + 2 * k' * sin φ, P₁.2 - 2 * k' * cos φ))
    (hsin_a : r₁' * sin a₁' = k')
    (hO₁' : O₁' = (P₁.1 - r₁' * cos (φ + a₁'), P₁.2 - r₁' * sin (φ + a₁'))) :
    P₂ = (O₁'.1 + r₁' * cos (φ - a₁'), O₁'.2 + r₁' * sin (φ - a₁')) := by
  rw [hP₂, hO₁']; ext
  · dsimp only
    have hdiff : cos (φ - a₁') - cos (φ + a₁') = 2 * sin φ * sin a₁' := by
      rw [Real.cos_sub, Real.cos_add]; ring
    linear_combination -2 * sin φ * hsin_a - r₁' * hdiff
  · dsimp only
    have hdiff : sin (φ - a₁') - sin (φ + a₁') = -2 * cos φ * sin a₁' := by
      rw [Real.sin_sub, Real.sin_add]; ring
    linear_combination 2 * cos φ * hsin_a - r₁' * hdiff

lemma P₁_from_P₂_circle {P₁ P₂ O₂' : ℝ × ℝ} {r₂' a₂' k' φ : ℝ}
    (hP₂ : P₂ = (P₁.1 + 2 * k' * sin φ, P₁.2 - 2 * k' * cos φ))
    (hsin_a : r₂' * sin a₂' = k')
    (hO₂' : O₂' = (P₂.1 + r₂' * cos (φ + a₂'), P₂.2 + r₂' * sin (φ + a₂'))) :
    P₁ = (O₂'.1 - r₂' * cos (φ - a₂'), O₂'.2 - r₂' * sin (φ - a₂')) := by
  rw [hO₂', hP₂]; ext
  · dsimp only
    have hdiff : cos (φ - a₂') - cos (φ + a₂') = 2 * sin φ * sin a₂' := by
      rw [Real.cos_sub, Real.cos_add]; ring
    linear_combination 2 * sin φ * hsin_a + r₂' * hdiff
  · dsimp only
    have hdiff : sin (φ - a₂') - sin (φ + a₂') = -2 * cos φ * sin a₂' := by
      rw [Real.sin_sub, Real.sin_add]; ring
    linear_combination -2 * cos φ * hsin_a + r₂' * hdiff

/-! ### 变分 1：双侧闭合 `base` 变分（`dm₁ G`, `dm₂ G`，`k = 1`） -/

theorem base_variation_valid_ev :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      let D' := C.G.D_base (dm₁ C.G) (dm₂ C.G) ε
      0 < D' ∧
      ∃ ys : List Step, StrictRun 0 ys D' ∧ ys.length = C.xs₀.length ∧
        price ys = C.S₀ - 2 * ε ∧
        ys.take C.pre.length = C.pre ∧
        ys.drop (C.pre.length + 2) = C.post := by
  let kfn : ℝ → ℝ := fun _ => 1
  let u₁ : ℝ → ℝ := fun ε => C.G.m₁ + dm₁ C.G ε
  let u₂ : ℝ → ℝ := fun ε => C.G.m₂ + dm₂ C.G ε
  let r₁f : ℝ → ℝ := fun ε => rGeom C.G.h₁ 1 (u₁ ε)
  let r₂f : ℝ → ℝ := fun ε => rGeom C.G.h₂ 1 (u₂ ε)
  let a₁f : ℝ → ℝ := fun ε => aGeom C.G.h₁ 1 (u₁ ε)
  let a₂f : ℝ → ℝ := fun ε => aGeom C.G.h₂ 1 (u₂ ε)
  let O₁f : ℝ → ℝ × ℝ := fun ε => (C.G.P₁.1 - r₁f ε * cos (C.G.φ + a₁f ε), C.G.P₁.2 - r₁f ε * sin (C.G.φ + a₁f ε))
  let O₂f : ℝ → ℝ × ℝ := fun ε => (C.G.P₂.1 + r₂f ε * cos (C.G.φ + a₂f ε), C.G.P₂.2 + r₂f ε * sin (C.G.φ + a₂f ε))
  let θL : ℝ → ℝ := fun ε => -dm₁ C.G ε
  let θR : ℝ → ℝ := fun ε => -dm₂ C.G ε
  let tL : ℝ → ℝ × ℝ := fun ε => (C.G.P₁.1 - cos (θL ε) * C.G.P₁.1 + sin (θL ε) * C.G.P₁.2,
                                  C.G.P₁.2 - sin (θL ε) * C.G.P₁.1 - cos (θL ε) * C.G.P₁.2)
  let tR : ℝ → ℝ × ℝ := fun ε => (C.G.P₂.1 - cos (θR ε) * C.G.P₂.1 + sin (θR ε) * C.G.P₂.2,
                                  C.G.P₂.2 - sin (θR ε) * C.G.P₂.1 - cos (θR ε) * C.G.P₂.2)
  have hu₁0 : u₁ 0 = C.G.m₁ := by simp [u₁, dm₁, dmFn_zero]
  have hu₂0 : u₂ 0 = C.G.m₂ := by simp [u₂, dm₂, dmFn_zero]
  have hu₁c : ContinuousAt u₁ 0 := continuousAt_const.add (dmFn_continuousAt_zero C.G.ha₁ C.G.hm₁ C.G.ham₁ C.G.hbal₁)
  have hu₂c : ContinuousAt u₂ 0 := continuousAt_const.add (dmFn_continuousAt_zero C.G.ha₂ C.G.hm₂ C.G.ham₂ C.G.hbal₂)
  have hθL0 : θL 0 = 0 := by simp [θL, dm₁, dmFn_zero]
  have hθR0 : θR 0 = 0 := by simp [θR, dm₂, dmFn_zero]
  have hθLc : ContinuousAt θL 0 := (dmFn_continuousAt_zero C.G.ha₁ C.G.hm₁ C.G.ham₁ C.G.hbal₁).neg
  have hθRc : ContinuousAt θR 0 := (dmFn_continuousAt_zero C.G.ha₂ C.G.hm₂ C.G.ham₂ C.G.hbal₂).neg
  have htL0 : tL 0 = (0, 0) := by simp [tL, hθL0]
  have htR0 : tR 0 = (0, 0) := by simp [tR, hθR0]
  have htLc : ContinuousAt tL 0 :=
    ((continuousAt_const.sub ((Real.continuous_cos.continuousAt.comp hθLc).mul continuousAt_const)).add
      ((Real.continuous_sin.continuousAt.comp hθLc).mul continuousAt_const)).prodMk
    ((continuousAt_const.sub ((Real.continuous_sin.continuousAt.comp hθLc).mul continuousAt_const)).sub
      ((Real.continuous_cos.continuousAt.comp hθLc).mul continuousAt_const))
  have htRc : ContinuousAt tR 0 :=
    ((continuousAt_const.sub ((Real.continuous_cos.continuousAt.comp hθRc).mul continuousAt_const)).add
      ((Real.continuous_sin.continuousAt.comp hθRc).mul continuousAt_const)).prodMk
    ((continuousAt_const.sub ((Real.continuous_sin.continuousAt.comp hθRc).mul continuousAt_const)).sub
      ((Real.continuous_cos.continuousAt.comp hθRc).mul continuousAt_const))
  have hr₁0 : r₁f 0 = C.G.r₁ := by simp [r₁f, hu₁0]; exact rGeom_at_hGeom C.G.ha₁ C.G.hm₁ C.G.ham₁
  have hr₂0 : r₂f 0 = C.G.r₂ := by simp [r₂f, hu₂0]; exact rGeom_at_hGeom C.G.ha₂ C.G.hm₂ C.G.ham₂
  have ha₁0 : a₁f 0 = C.G.a₁ := by simp [a₁f, hu₁0]; exact aGeom_at_hGeom C.G.ha₁ C.G.hm₁ C.G.ham₁
  have ha₂0 : a₂f 0 = C.G.a₂ := by simp [a₂f, hu₂0]; exact aGeom_at_hGeom C.G.ha₂ C.G.hm₂ C.G.ham₂
  have hO₁0 : O₁f 0 = C.G.O₁ := by
    simp only [O₁f, hr₁0, ha₁0, C.G_P₁_rel₁]; ext <;> dsimp <;> ring
  have hO₂0 : O₂f 0 = C.G.O₂ := by
    simp only [O₂f, hr₂0, ha₂0, C.G_P₂_rel₂]; ext <;> dsimp <;> ring
  have hr₁c : ContinuousAt r₁f 0 :=
    continuousAt_rGeom (by rw [hu₁0]; exact C.G.hm₁) (by rw [hu₁0]; linarith [C.G.ha₁, C.G.ham₁]) continuousAt_const hu₁c
  have hr₂c : ContinuousAt r₂f 0 :=
    continuousAt_rGeom (by rw [hu₂0]; exact C.G.hm₂) (by rw [hu₂0]; linarith [C.G.ha₂, C.G.ham₂]) continuousAt_const hu₂c
  have ha₁c : ContinuousAt a₁f 0 :=
    continuousAt_aGeom C.G_h₁_pos one_pos (by rw [hu₁0]; exact C.G.hm₁) (by rw [hu₁0]; linarith [C.G.ha₁, C.G.ham₁]) continuousAt_const hu₁c
  have ha₂c : ContinuousAt a₂f 0 :=
    continuousAt_aGeom C.G_h₂_pos one_pos (by rw [hu₂0]; exact C.G.hm₂) (by rw [hu₂0]; linarith [C.G.ha₂, C.G.ham₂]) continuousAt_const hu₂c
  have hO₁c : ContinuousAt O₁f 0 :=
    (continuousAt_const.sub (hr₁c.mul (Real.continuous_cos.continuousAt.comp (continuousAt_const.add ha₁c)))).prodMk
    (continuousAt_const.sub (hr₁c.mul (Real.continuous_sin.continuousAt.comp (continuousAt_const.add ha₁c))))
  have hO₂c : ContinuousAt O₂f 0 :=
    (continuousAt_const.add (hr₂c.mul (Real.continuous_cos.continuousAt.comp (continuousAt_const.add ha₂c)))).prodMk
    (continuousAt_const.add (hr₂c.mul (Real.continuous_sin.continuousAt.comp (continuousAt_const.add ha₂c))))
  have hu_eq : ∀ ε, rigidCS (cos (θL ε)) (sin (θL ε)) (tL ε) (0, 0) = C.G.startBase (dm₁ C.G) ε := by
    intro ε; simp only [rigidCS, tL, θL, GeomOppositeContacts.startBase, rot2]; ext <;> ring
  have hv_eq : ∀ ε, rigidCS (cos (θR ε)) (sin (θR ε)) (tR ε) (C.G.D, 0) = C.G.endBase (dm₂ C.G) ε := by
    intro ε; simp only [rigidCS, tR, θR, GeomOppositeContacts.endBase, rot2]; ext <;> ring
  have huc : ContinuousAt (C.G.startBase (dm₁ C.G)) 0 := by
    have heq : C.G.startBase (dm₁ C.G) = fun ε => rigidCS (cos (θL ε)) (sin (θL ε)) (tL ε) (0, 0) := funext fun ε => (hu_eq ε).symm
    rw [heq]
    have hcL := Real.continuous_cos.continuousAt.comp hθLc
    have hsL := Real.continuous_sin.continuousAt.comp hθLc
    exact ((htLc.fst.add (hcL.mul continuousAt_const)).sub (hsL.mul continuousAt_const)).prodMk
      ((htLc.snd.add (hsL.mul continuousAt_const)).add (hcL.mul continuousAt_const))
  have hvc : ContinuousAt (C.G.endBase (dm₂ C.G)) 0 := by
    have heq : C.G.endBase (dm₂ C.G) = fun ε => rigidCS (cos (θR ε)) (sin (θR ε)) (tR ε) (C.G.D, 0) := funext fun ε => (hv_eq ε).symm
    rw [heq]
    have hcR := Real.continuous_cos.continuousAt.comp hθRc
    have hsR := Real.continuous_sin.continuousAt.comp hθRc
    exact ((htRc.fst.add (hcR.mul continuousAt_const)).sub (hsR.mul continuousAt_const)).prodMk
      ((htRc.snd.add (hsR.mul continuousAt_const)).add (hcR.mul continuousAt_const))
  have hglue := C.norm_rigid_assemble_ev le_rfl
    (u := C.G.startBase (dm₁ C.G)) (v := C.G.endBase (dm₂ C.G))
    (θL := θL) (θR := θR) (tL := tL) (tR := tR)
    (O₁' := O₁f) (O₂' := O₂f) (P₁' := fun _ => C.G.P₁) (P₂' := fun _ => C.G.P₂)
    (by simp [GeomOppositeContacts.startBase, dm₁, dmFn_zero, rot2_zero])
    (by simp [GeomOppositeContacts.endBase, dm₂, dmFn_zero, rot2_zero])
    huc hvc hθL0 hθR0 hθLc hθRc htL0 htR0 htLc htRc hu_eq hv_eq
    hO₁0 hO₂0 rfl rfl hO₁c hO₂c continuousAt_const continuousAt_const
  -- 局部合法角度与中门松弛
  have hang₁ := dmFn_valid_angle_ev C.G.ha₁ C.G.hm₁ C.G.ham₁ C.G.hbal₁
  have hang₂ := dmFn_valid_angle_ev C.G.ha₂ C.G.hm₂ C.G.ham₂ C.G.hbal₂
  have hslack : ∀ᶠ ε in 𝓝 (0 : ℝ), |C.G.ℓ + ε| ≤ 1 := by
    have hlt : ∀ᶠ ε in 𝓝 (0 : ℝ), |C.G.ℓ + ε| < 1 :=
      (continuousAt_const.add continuousAt_id).abs.eventually (gt_mem_nhds (by simpa using C.G.hℓ_slack))
    exact hlt.mono fun _ h => h.le
  have hcost₁ := dm₁_cost_eq_ev C.G
  have hcost₂ := dm₂_cost_eq_ev C.G
  -- 归一化后的两圆严格跨轴
  have hD0_pos : 0 < dist2 (C.G.startBase (dm₁ C.G) 0) (C.G.endBase (dm₂ C.G) 0) := by
    simp [GeomOppositeContacts.startBase, GeomOppositeContacts.endBase, dm₁, dm₂, dmFn_zero, rot2_zero,
      dist2, Real.sqrt_sq C.G.hD.le, C.G.hD]
  have hNO₁c := continuousAt_normMap hD0_pos huc hvc hO₁c
  have hNO₂c := continuousAt_normMap hD0_pos huc hvc hO₂c
  have hNO₁0 : normMap (C.G.startBase (dm₁ C.G) 0) (C.G.endBase (dm₂ C.G) 0) (O₁f 0) = C.G.O₁ := by
    simp [GeomOppositeContacts.startBase, GeomOppositeContacts.endBase, dm₁, dm₂, dmFn_zero, rot2_zero,
      hO₁0, normMap_base_id C.G.hD]
  have hNO₂0 : normMap (C.G.startBase (dm₁ C.G) 0) (C.G.endBase (dm₂ C.G) 0) (O₂f 0) = C.G.O₂ := by
    simp [GeomOppositeContacts.startBase, GeomOppositeContacts.endBase, dm₁, dm₂, dmFn_zero, rot2_zero,
      hO₂0, normMap_base_id C.G.hD]
  have hcr₁_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      |(normMap (C.G.startBase (dm₁ C.G) ε) (C.G.endBase (dm₂ C.G) ε) (O₁f ε)).2| < r₁f ε :=
    ((hr₁c.sub hNO₁c.snd.abs).eventually (lt_mem_nhds
      (show (0 : ℝ) < r₁f 0 - |(normMap (C.G.startBase (dm₁ C.G) 0) (C.G.endBase (dm₂ C.G) 0) (O₁f 0)).2| by
        rw [hr₁0, hNO₁0]; exact sub_pos.mpr C.G.hO₁_cross))).mono
      fun _ h => by have h' : (0 : ℝ) < _ - _ := h; linarith
  have hcr₂_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      |(normMap (C.G.startBase (dm₁ C.G) ε) (C.G.endBase (dm₂ C.G) ε) (O₂f ε)).2| < r₂f ε :=
    ((hr₂c.sub hNO₂c.snd.abs).eventually (lt_mem_nhds
      (show (0 : ℝ) < r₂f 0 - |(normMap (C.G.startBase (dm₁ C.G) 0) (C.G.endBase (dm₂ C.G) 0) (O₂f 0)).2| by
        rw [hr₂0, hNO₂0]; exact sub_pos.mpr C.G.hO₂_cross))).mono
      fun _ h => by have h' : (0 : ℝ) < _ - _ := h; linarith
  filter_upwards [hglue, hang₁, hang₂, hslack, hcost₁, hcost₂, hcr₁_ev, hcr₂_ev] with
    ε hg ha1 ha2 hs hc1 hc2 hcr1 hcr2
  obtain ⟨hD, hdx, hP1y, hP2y, hspin, hspmid, hspout, hO12, hax1, hax2, hasm⟩ := hg
  refine ⟨hD, ?_⟩
  set uε := C.G.startBase (dm₁ C.G) ε
  set vε := C.G.endBase (dm₂ C.G) ε
  set ψN := normAngle uε vε
  set tN := normTrans uε vε
  set φ' := C.G.φ - ψN
  have hu₁_lt : u₁ ε < π := by dsimp only [u₁, dm₁]; linarith [ha1.2, C.G.ha₁]
  have hu₂_lt : u₂ ε < π := by dsimp only [u₂, dm₂]; linarith [ha2.2, C.G.ha₂]
  have hr₁_p : 0 < r₁f ε := rGeom_pos C.G_h₁_pos one_pos ha1.1 hu₁_lt
  have hr₂_p : 0 < r₂f ε := rGeom_pos C.G_h₂_pos one_pos ha2.1 hu₂_lt
  have ha₁_p : 0 < a₁f ε := aGeom_pos C.G_h₁_pos one_pos ha1.1 hu₁_lt
  have ha₂_p : 0 < a₂f ε := aGeom_pos C.G_h₂_pos one_pos ha2.1 hu₂_lt
  have ham₁' : a₁f ε + u₁ ε < π := aGeom_add_lt_pi C.G_h₁_pos one_pos ha1.1 hu₁_lt
  have ham₂' : a₂f ε + u₂ ε < π := aGeom_add_lt_pi C.G_h₂_pos one_pos ha2.1 hu₂_lt
  set O₁N := normMap uε vε (O₁f ε)
  set O₂N := normMap uε vε (O₂f ε)
  set P₁N := normMap uε vε C.G.P₁
  set P₂N := normMap uε vε C.G.P₂
  have hL_eq : ∀ w : ℝ × ℝ,
      rigidCS (cos (-ψN + θL ε)) (sin (-ψN + θL ε))
        (tN.1 + cos (-ψN) * (tL ε).1 - sin (-ψN) * (tL ε).2,
         tN.2 + sin (-ψN) * (tL ε).1 + cos (-ψN) * (tL ε).2) w =
      normMap uε vε (rotAround C.G.P₁ (θL ε) w) := fun w => by
    rw [← rigidCS_comp_angle, ← rotAround_eq_rigidCS, ← normMap_eq_rigidCS_angle hD hdx]
  have hR_eq : ∀ w : ℝ × ℝ,
      rigidCS (cos (-ψN + θR ε)) (sin (-ψN + θR ε))
        (tN.1 + cos (-ψN) * (tR ε).1 - sin (-ψN) * (tR ε).2,
         tN.2 + sin (-ψN) * (tR ε).1 + cos (-ψN) * (tR ε).2) w =
      normMap uε vε (rotAround C.G.P₂ (θR ε) w) := fun w => by
    rw [← rigidCS_comp_angle, ← rotAround_eq_rigidCS, ← normMap_eq_rigidCS_angle hD hdx]
  have hpin_t_eq : toP (rigidCS (cos (-ψN + θL ε)) (sin (-ψN + θL ε))
      (tN.1 + cos (-ψN) * (tL ε).1 - sin (-ψN) * (tL ε).2,
       tN.2 + sin (-ψN) * (tL ε).1 + cos (-ψN) * (tL ε).2) (ofP (C.p_in true))) = toP P₁N := by
    rw [hL_eq, C.G_P₁_eq_pin]; simp [rotAround, rot2, P₁N]
  have hpout_f_eq : toP (rigidCS (cos (-ψN + θR ε)) (sin (-ψN + θR ε))
      (tN.1 + cos (-ψN) * (tR ε).1 - sin (-ψN) * (tR ε).2,
       tN.2 + sin (-ψN) * (tR ε).1 + cos (-ψN) * (tR ε).2) (ofP (C.p_out false))) = toP P₂N := by
    rw [hR_eq, C.G_P₂_eq_pout]; simp [rotAround, rot2, P₂N]
  have hP₁N_rel₁ : P₁N = (O₁N.1 + r₁f ε * cos (φ' + a₁f ε), O₁N.2 + r₁f ε * sin (φ' + a₁f ε)) := by
    have hP₁O : C.G.P₁ = ((O₁f ε).1 + (1 : ℝ) * r₁f ε * cos (C.G.φ + a₁f ε),
                          (O₁f ε).2 + (1 : ℝ) * r₁f ε * sin (C.G.φ + a₁f ε)) := by
      simp only [O₁f]; ext <;> dsimp <;> ring
    have h := normMap_polar (u := uε) (v := vε) (O := O₁f ε) (r := r₁f ε) (α := C.G.φ + a₁f ε) (sgn := 1) hD hdx
    rw [← hP₁O] at h
    rw [show C.G.φ + a₁f ε - ψN = φ' + a₁f ε by dsimp only [φ']; ring] at h
    simpa only [one_mul] using h
  have hP₂N_rel₁ : P₂N = (O₁N.1 + r₁f ε * cos (φ' - a₁f ε), O₁N.2 + r₁f ε * sin (φ' - a₁f ε)) := by
    have hP₂_raw : C.G.P₂ = ((O₁f ε).1 + (1 : ℝ) * r₁f ε * cos (C.G.φ - a₁f ε),
                              (O₁f ε).2 + (1 : ℝ) * r₁f ε * sin (C.G.φ - a₁f ε)) := by
      have hp2 := P₂_from_P₁_circle (P₁ := C.G.P₁) (P₂ := C.G.P₂) (O₁' := O₁f ε) (r₁' := r₁f ε) (a₁' := a₁f ε) (k' := 1) (φ := C.G.φ)
        (by simp [GeomOppositeContacts.P₁, GeomOppositeContacts.P₂]; constructor <;> ring)
        (rGeom_mul_sin_a C.G_h₁_pos one_pos ha1.1 hu₁_lt) rfl
      simpa only [one_mul] using hp2
    have h := normMap_polar (u := uε) (v := vε) (O := O₁f ε) (r := r₁f ε) (α := C.G.φ - a₁f ε) (sgn := 1) hD hdx
    rw [← hP₂_raw] at h
    rw [show C.G.φ - a₁f ε - ψN = φ' - a₁f ε by dsimp only [φ']; ring] at h
    simpa only [one_mul] using h
  have hQin_eq : rotAround C.G.P₁ (θL ε) (ofP (C.p_in false)) =
      ((O₁f ε).1 + (1 : ℝ) * r₁f ε * cos (C.G.φ - a₁f ε - 2 * u₁ ε),
       (O₁f ε).2 + (1 : ℝ) * r₁f ε * sin (C.G.φ - a₁f ε - 2 * u₁ ε)) := by
    rw [C.G_Qin₁_from_P₁]
    have h := rotated_Qin₁_on_circle (P₁ := C.G.P₁) (P₁' := C.G.P₁) (O₁' := O₁f ε)
      (h₁ := C.G.h₁) (k' := 1) (m₁ := C.G.m₁) (δ := dm₁ C.G ε) (r₁' := r₁f ε) (a₁' := a₁f ε) (φ := C.G.φ)
      C.G_h₁_pos one_pos ha1.1 hu₁_lt rfl rfl rfl
    simpa [transBy, θL, u₁] using h
  set QinN := normMap uε vε (rotAround C.G.P₁ (θL ε) (ofP (C.p_in false)))
  have hQinN_rel : QinN = (O₁N.1 + r₁f ε * cos (φ' - a₁f ε - 2 * u₁ ε),
                           O₁N.2 + r₁f ε * sin (φ' - a₁f ε - 2 * u₁ ε)) := by
    have h := normMap_polar (u := uε) (v := vε) (O := O₁f ε) (r := r₁f ε) (α := C.G.φ - a₁f ε - 2 * u₁ ε) (sgn := 1) hD hdx
    rw [← hQin_eq] at h
    rw [show C.G.φ - a₁f ε - 2 * u₁ ε - ψN = φ' - a₁f ε - 2 * u₁ ε by dsimp only [φ']; ring] at h
    simpa only [one_mul] using h
  have hP₂N_rel₂ : P₂N = (O₂N.1 - r₂f ε * cos (φ' + a₂f ε), O₂N.2 - r₂f ε * sin (φ' + a₂f ε)) := by
    have hP₂O : C.G.P₂ = ((O₂f ε).1 + (-1 : ℝ) * r₂f ε * cos (C.G.φ + a₂f ε),
                          (O₂f ε).2 + (-1 : ℝ) * r₂f ε * sin (C.G.φ + a₂f ε)) := by
      simp only [O₂f]; ext <;> dsimp <;> ring
    have h := normMap_polar (u := uε) (v := vε) (O := O₂f ε) (r := r₂f ε) (α := C.G.φ + a₂f ε) (sgn := -1) hD hdx
    rw [← hP₂O] at h
    rw [show C.G.φ + a₂f ε - ψN = φ' + a₂f ε by dsimp only [φ']; ring] at h
    have h' : P₂N = (O₂N.1 + (-1 : ℝ) * r₂f ε * cos (φ' + a₂f ε), O₂N.2 + (-1 : ℝ) * r₂f ε * sin (φ' + a₂f ε)) := h
    rw [h']; ext <;> dsimp <;> ring
  have hP₁N_rel₂ : P₁N = (O₂N.1 - r₂f ε * cos (φ' - a₂f ε), O₂N.2 - r₂f ε * sin (φ' - a₂f ε)) := by
    have hP₁_raw : C.G.P₁ = ((O₂f ε).1 + (-1 : ℝ) * r₂f ε * cos (C.G.φ - a₂f ε),
                              (O₂f ε).2 + (-1 : ℝ) * r₂f ε * sin (C.G.φ - a₂f ε)) := by
      have hp1 := P₁_from_P₂_circle (P₁ := C.G.P₁) (P₂ := C.G.P₂) (O₂' := O₂f ε) (r₂' := r₂f ε) (a₂' := a₂f ε) (k' := 1) (φ := C.G.φ)
        (by simp [GeomOppositeContacts.P₁, GeomOppositeContacts.P₂]; constructor <;> ring)
        (rGeom_mul_sin_a C.G_h₂_pos one_pos ha2.1 hu₂_lt) rfl
      rw [hp1]; ext <;> dsimp <;> ring
    have h := normMap_polar (u := uε) (v := vε) (O := O₂f ε) (r := r₂f ε) (α := C.G.φ - a₂f ε) (sgn := -1) hD hdx
    rw [← hP₁_raw] at h
    rw [show C.G.φ - a₂f ε - ψN = φ' - a₂f ε by dsimp only [φ']; ring] at h
    have h' : P₁N = (O₂N.1 + (-1 : ℝ) * r₂f ε * cos (φ' - a₂f ε), O₂N.2 + (-1 : ℝ) * r₂f ε * sin (φ' - a₂f ε)) := h
    rw [h']; ext <;> dsimp <;> ring
  have hPout_eq : rotAround C.G.P₂ (θR ε) (ofP (C.p_out true)) =
      ((O₂f ε).1 + (-1 : ℝ) * r₂f ε * cos (C.G.φ - a₂f ε - 2 * u₂ ε),
       (O₂f ε).2 + (-1 : ℝ) * r₂f ε * sin (C.G.φ - a₂f ε - 2 * u₂ ε)) := by
    rw [C.G_Pout₂_from_P₂]
    have h := rotated_Pout₂_on_circle (P₂ := C.G.P₂) (P₂' := C.G.P₂) (O₂' := O₂f ε)
      (h₂ := C.G.h₂) (k' := 1) (m₂ := C.G.m₂) (δ := dm₂ C.G ε) (r₂' := r₂f ε) (a₂' := a₂f ε) (φ := C.G.φ)
      C.G_h₂_pos one_pos ha2.1 hu₂_lt rfl rfl rfl
    have h' : rotAround C.G.P₂ (θR ε) (C.G.P₂.1 - 2 * C.G.h₂ * sin (C.G.φ - C.G.m₂),
        C.G.P₂.2 + 2 * C.G.h₂ * cos (C.G.φ - C.G.m₂)) =
        ((O₂f ε).1 - r₂f ε * cos (C.G.φ - a₂f ε - 2 * u₂ ε),
         (O₂f ε).2 - r₂f ε * sin (C.G.φ - a₂f ε - 2 * u₂ ε)) := by
      simpa [transBy, θR, u₂] using h
    rw [h']; ext <;> dsimp <;> ring
  set PoutN := normMap uε vε (rotAround C.G.P₂ (θR ε) (ofP (C.p_out true)))
  have hPoutN_rel : PoutN = (O₂N.1 - r₂f ε * cos (φ' - a₂f ε - 2 * u₂ ε),
                             O₂N.2 - r₂f ε * sin (φ' - a₂f ε - 2 * u₂ ε)) := by
    have h := normMap_polar (u := uε) (v := vε) (O := O₂f ε) (r := r₂f ε) (α := C.G.φ - a₂f ε - 2 * u₂ ε) (sgn := -1) hD hdx
    rw [← hPout_eq] at h
    rw [show C.G.φ - a₂f ε - 2 * u₂ ε - ψN = φ' - a₂f ε - 2 * u₂ ε by dsimp only [φ']; ring] at h
    have h' : PoutN = (O₂N.1 + (-1 : ℝ) * r₂f ε * cos (φ' - a₂f ε - 2 * u₂ ε), O₂N.2 + (-1 : ℝ) * r₂f ε * sin (φ' - a₂f ε - 2 * u₂ ε)) := h
    rw [h']; ext <;> dsimp <;> ring
  have hQiny : QinN.2 < 0 := by
    have h2 : (rigidCS (cos (-ψN + θL ε)) (sin (-ψN + θL ε))
      (tN.1 + cos (-ψN) * (tL ε).1 - sin (-ψN) * (tL ε).2,
       tN.2 + sin (-ψN) * (tL ε).1 + cos (-ψN) * (tL ε).2) (ofP (C.p_in false))).2 < 0 := hspin.2
    rwa [hL_eq] at h2
  have hPouty : 0 < PoutN.2 := by
    have h1 : 0 < (rigidCS (cos (-ψN + θR ε)) (sin (-ψN + θR ε))
      (tN.1 + cos (-ψN) * (tR ε).1 - sin (-ψN) * (tR ε).2,
       tN.2 + sin (-ψN) * (tR ε).1 + cos (-ψN) * (tR ε).2) (ofP (C.p_out true))).2 := hspout.1
    rwa [hR_eq] at h1
  let d₁ := mkDiskLeft O₁N (r₁f ε) φ' (a₁f ε) (u₁ ε) P₁N P₂N QinN
    hr₁_p hcr1 ha₁_p ha1.1 ham₁' hP₁N_rel₁ hP₂N_rel₁ hQinN_rel hP1y hP2y hQiny
  let d₂ := mkDiskRight O₂N (r₂f ε) φ' (a₂f ε) (u₂ ε) P₁N P₂N PoutN
    hr₂_p hcr2 ha₂_p ha2.1 ham₂' hP₁N_rel₂ hP₂N_rel₂ hPoutN_rel hP1y hP2y hPouty
  have hp_in_eq : (fun i => toP (rigidCS (cos (-ψN + θL ε)) (sin (-ψN + θL ε))
      (tN.1 + cos (-ψN) * (tL ε).1 - sin (-ψN) * (tL ε).2,
       tN.2 + sin (-ψN) * (tL ε).1 + cos (-ψN) * (tL ε).2) (ofP (C.p_in i)))) =
      (fun i : Bool => if i then toP P₁N else toP QinN) := by
    funext i; cases i
    · simp only [Bool.false_eq_true, ite_false]; rw [hL_eq]
    · simp only [ite_true]; rw [hL_eq, C.G_P₁_eq_pin]; simp [rotAround, rot2, P₁N]
  have hp_out_eq : (fun i => toP (rigidCS (cos (-ψN + θR ε)) (sin (-ψN + θR ε))
      (tN.1 + cos (-ψN) * (tR ε).1 - sin (-ψN) * (tR ε).2,
       tN.2 + sin (-ψN) * (tR ε).1 + cos (-ψN) * (tR ε).2) (ofP (C.p_out i)))) =
      (fun i : Bool => if i then toP PoutN else toP P₂N) := by
    funext i; cases i
    · simp only [Bool.false_eq_true, ite_false]; rw [hR_eq, C.G_P₂_eq_pout]; simp [rotAround, rot2, P₂N]
    · simp only [ite_true]; rw [hR_eq]
  have hrun : StrictRun 0 (C.pre ++ [d₁.cost, d₂.cost] ++ C.post) (dist2 uε vε) := by
    have hcast : ∀ {p₁ p₁' q₁ q₁' : Sites} (h1 : p₁' = p₁) (h2 : q₁' = q₁)
        (a : DiskData p₁ (fun i : Bool => if i then toP P₁N else toP P₂N))
        (b : DiskData (fun i : Bool => if i then toP P₁N else toP P₂N) q₁)
        (ha : a.x = O₁N.1) (hb : b.x = O₂N.1),
        (∀ (a' : DiskData p₁' (fun i : Bool => if i then toP P₁N else toP P₂N))
           (b' : DiskData (fun i : Bool => if i then toP P₁N else toP P₂N) q₁'),
          a'.x = O₁N.1 → b'.x = O₂N.1 → StrictRun 0 (C.pre ++ [a'.cost, b'.cost] ++ C.post) (dist2 uε vε)) →
        StrictRun 0 (C.pre ++ [a.cost, b.cost] ++ C.post) (dist2 uε vε) := by
      intro _ _ _ _ h1 h2 a b ha hb hf; subst h1; subst h2; exact hf a b ha hb
    exact hcast hp_in_eq hp_out_eq d₁ d₂ rfl rfl hasm
  have hr1_eq := mkDiskLeft_cost_rail hr₁_p hcr1 ha₁_p ha1.1 ham₁' hP₁N_rel₁ hP₂N_rel₁ hQinN_rel hP1y hP2y hQiny
  have hr2_eq := mkDiskRight_cost_rail hr₂_p hcr2 ha₂_p ha2.1 ham₂' hP₁N_rel₂ hP₂N_rel₂ hPoutN_rel hP1y hP2y hPouty
  have hm1_val : r₁f ε * u₁ ε = C.G.r₁ * C.G.m₁ - ε := by
    change rGeom C.G.h₁ 1 (C.G.m₁ + dm₁ C.G ε) * (C.G.m₁ + dm₁ C.G ε) = _
    rw [rGeom_mul_u_eq_meanCostFn, show C.G.h₁ = hGeom C.G.a₁ C.G.m₁ from rfl, hc1, C.G_meanCost₁_zero]
  have hm2_val : r₂f ε * u₂ ε = C.G.r₂ * C.G.m₂ - ε := by
    change rGeom C.G.h₂ 1 (C.G.m₂ + dm₂ C.G ε) * (C.G.m₂ + dm₂ C.G ε) = _
    rw [rGeom_mul_u_eq_meanCostFn, show C.G.h₂ = hGeom C.G.a₂ C.G.m₂ from rfl, hc2, C.G_meanCost₂_zero]
  have hg1_val : d₁.cost.gate = 2 := by
    simp only [d₁, DiskData.cost, toll_toP_pair, P₁N, P₂N]
    rw [dist2_normMap hD]
    unfold dist2 GeomOppositeContacts.P₁ GeomOppositeContacts.P₂
    have hsq : ((C.G.Mg.1 + sin C.G.φ) - (C.G.Mg.1 - sin C.G.φ)) ^ 2 +
        ((C.G.Mg.2 - cos C.G.φ) - (C.G.Mg.2 + cos C.G.φ)) ^ 2 = 2 ^ 2 := by
      linear_combination 4 * Real.sin_sq_add_cos_sq C.G.φ
    rw [hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hg2_val : d₂.cost.gate = 2 * C.G.h₂ := by
    simp only [d₂, DiskData.cost, toll_toP_pair, PoutN, P₂N]
    rw [dist2_normMap hD]
    have hro := dist2_rotAround C.G.P₂ (θR ε) (ofP (C.p_out true)) C.G.P₂
    have hfix : rotAround C.G.P₂ (θR ε) C.G.P₂ = C.G.P₂ := by simp [rotAround, rot2]
    rw [show dist2 (rotAround C.G.P₂ (θR ε) (ofP (C.p_out true))) C.G.P₂ =
        dist2 (rotAround C.G.P₂ (θR ε) (ofP (C.p_out true))) (rotAround C.G.P₂ (θR ε) C.G.P₂) by rw [hfix],
      hro, ← C.G_P₂_eq_pout]
    exact C.G_out₂_toll
  have hb₁ : C.G.r₁ * C.G.m₁ = C.G.ℓ_in₁ - C.G.ℓ := C.G.hbal₁_eq
  have hb₂ : C.G.r₂ * C.G.m₂ = C.G.ℓ_out₂ - C.G.ℓ := C.G.hbal₂_eq
  have hr1_t : d₁.cost.rail true = 0 := hr1_eq.1
  have hr1_f : d₁.cost.rail false = 2 * (r₁f ε * u₁ ε) := hr1_eq.2
  have hr2_t : d₂.cost.rail true = 2 * (r₂f ε * u₂ ε) := hr2_eq.1
  have hr2_f : d₂.cost.rail false = 0 := hr2_eq.2
  have hprice := price_varied_eq_exact
    (pre := C.pre) (post := C.post) (s₁ := C.s₁₀) (s₂ := C.s₂₀) (s₁' := d₁.cost) (s₂' := d₂.cost)
    (S_pre := C.S_pre) (S₀ := C.S₀) (ℓ_in₁ := C.G.ℓ_in₁) (ℓ := C.G.ℓ) (ℓ' := C.G.ℓ + ε)
    (ℓ_out₂ := C.G.ℓ_out₂) (M₁ := C.G.r₁ * C.G.m₁) (M₂ := C.G.r₂ * C.G.m₂)
    (ΔS₁ := -ε) (ΔS := -2 * ε)
    C.hpre_lab_t C.hpre_lab_f hb₁ hb₂ rfl C.G.hℓ_slack
    (by simp [s₂₀]; exact (abs_le.mpr ⟨(abs_le.mp C.G.hℓ_out₂).1, (abs_le.mp C.G.hℓ_out₂).2⟩))
    rfl rfl rfl rfl C.hprice₀
    (by rw [hr1_t]; linarith [hb₁])
    (by rw [hr1_f, hm1_val]; linarith [hb₁])
    (by rw [hg1_val]; linarith)
    (by rw [hr2_t, hm2_val]; linarith [hb₂])
    (by rw [hr2_f]; linarith [hb₂])
    (by rw [hg2_val]; rfl)
  refine ⟨C.pre ++ [d₁.cost, d₂.cost] ++ C.post, hrun, by simp [xs₀], ?_, ?_, ?_⟩
  · linarith
  · simp [List.append_assoc]
  · simp [List.append_assoc]

/-! ### 变分 2：双侧闭合 `k` 变分（`km₁ G`, `km₂ G`，`k = 1 + ε`） -/

theorem k_variation_valid_ev :
    ∀ᶠ ε in 𝓝 (0 : ℝ),
      let D' := C.G.D_k (km₁ C.G) (km₂ C.G) ε
      0 < D' ∧
      ∃ ys : List Step, StrictRun 0 ys D' ∧ ys.length = C.xs₀.length ∧
        price ys = C.S₀ ∧
        ys.take C.pre.length = C.pre ∧
        ys.drop (C.pre.length + 2) = C.post := by
  let kf : ℝ → ℝ := fun ε => 1 + ε
  let u₁ : ℝ → ℝ := fun ε => C.G.m₁ + km₁ C.G ε
  let u₂ : ℝ → ℝ := fun ε => C.G.m₂ + km₂ C.G ε
  let r₁f : ℝ → ℝ := fun ε => rGeom C.G.h₁ (kf ε) (u₁ ε)
  let r₂f : ℝ → ℝ := fun ε => rGeom C.G.h₂ (kf ε) (u₂ ε)
  let a₁f : ℝ → ℝ := fun ε => aGeom C.G.h₁ (kf ε) (u₁ ε)
  let a₂f : ℝ → ℝ := fun ε => aGeom C.G.h₂ (kf ε) (u₂ ε)
  let P₁f : ℝ → ℝ × ℝ := fun ε => (C.G.P₁.1 - ε * sin C.G.φ, C.G.P₁.2 + ε * cos C.G.φ)
  let P₂f : ℝ → ℝ × ℝ := fun ε => (C.G.P₂.1 + ε * sin C.G.φ, C.G.P₂.2 - ε * cos C.G.φ)
  let O₁f : ℝ → ℝ × ℝ := fun ε => ((P₁f ε).1 - r₁f ε * cos (C.G.φ + a₁f ε), (P₁f ε).2 - r₁f ε * sin (C.G.φ + a₁f ε))
  let O₂f : ℝ → ℝ × ℝ := fun ε => ((P₂f ε).1 + r₂f ε * cos (C.G.φ + a₂f ε), (P₂f ε).2 + r₂f ε * sin (C.G.φ + a₂f ε))
  let θL : ℝ → ℝ := fun ε => -km₁ C.G ε
  let θR : ℝ → ℝ := fun ε => -km₂ C.G ε
  let tL : ℝ → ℝ × ℝ := fun ε => (-ε * sin C.G.φ + C.G.P₁.1 - cos (θL ε) * C.G.P₁.1 + sin (θL ε) * C.G.P₁.2,
                                  ε * cos C.G.φ + C.G.P₁.2 - sin (θL ε) * C.G.P₁.1 - cos (θL ε) * C.G.P₁.2)
  let tR : ℝ → ℝ × ℝ := fun ε => (ε * sin C.G.φ + C.G.P₂.1 - cos (θR ε) * C.G.P₂.1 + sin (θR ε) * C.G.P₂.2,
                                  -ε * cos C.G.φ + C.G.P₂.2 - sin (θR ε) * C.G.P₂.1 - cos (θR ε) * C.G.P₂.2)
  have hkm₁_c : ContinuousAt (km₁ C.G) 0 := (kmFn_hasDerivAt_zero C.G.ha₁ C.G.hm₁ C.G.ham₁ C.G.hbal₁).continuousAt
  have hkm₂_c : ContinuousAt (km₂ C.G) 0 := (kmFn_hasDerivAt_zero C.G.ha₂ C.G.hm₂ C.G.ham₂ C.G.hbal₂).continuousAt
  have hkm₁_0 : km₁ C.G 0 = 0 := kmFn_zero C.G.ha₁ C.G.hm₁ C.G.ham₁ C.G.hbal₁
  have hkm₂_0 : km₂ C.G 0 = 0 := kmFn_zero C.G.ha₂ C.G.hm₂ C.G.ham₂ C.G.hbal₂
  have hk0 : kf 0 = 1 := by simp [kf]
  have hkc : ContinuousAt kf 0 := continuousAt_const.add continuousAt_id
  have hu₁0 : u₁ 0 = C.G.m₁ := by simp [u₁, hkm₁_0]
  have hu₂0 : u₂ 0 = C.G.m₂ := by simp [u₂, hkm₂_0]
  have hu₁c : ContinuousAt u₁ 0 := continuousAt_const.add hkm₁_c
  have hu₂c : ContinuousAt u₂ 0 := continuousAt_const.add hkm₂_c
  have hP₁0 : P₁f 0 = C.G.P₁ := by simp [P₁f]
  have hP₂0 : P₂f 0 = C.G.P₂ := by simp [P₂f]
  have hP₁c : ContinuousAt P₁f 0 :=
    (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)).prodMk
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
  have hP₂c : ContinuousAt P₂f 0 :=
    (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).prodMk
    (continuousAt_const.sub (continuousAt_id.mul continuousAt_const))
  have hθL0 : θL 0 = 0 := by simp [θL, hkm₁_0]
  have hθR0 : θR 0 = 0 := by simp [θR, hkm₂_0]
  have hθLc : ContinuousAt θL 0 := hkm₁_c.neg
  have hθRc : ContinuousAt θR 0 := hkm₂_c.neg
  have htL0 : tL 0 = (0, 0) := by simp [tL, hθL0]
  have htR0 : tR 0 = (0, 0) := by simp [tR, hθR0]
  have htLc : ContinuousAt tL 0 :=
    (((continuousAt_id.neg.mul continuousAt_const).add continuousAt_const).sub
      ((Real.continuous_cos.continuousAt.comp hθLc).mul continuousAt_const) |>.add
      ((Real.continuous_sin.continuousAt.comp hθLc).mul continuousAt_const)).prodMk
    (((continuousAt_id.mul continuousAt_const).add continuousAt_const).sub
      ((Real.continuous_sin.continuousAt.comp hθLc).mul continuousAt_const) |>.sub
      ((Real.continuous_cos.continuousAt.comp hθLc).mul continuousAt_const))
  have htRc : ContinuousAt tR 0 :=
    (((continuousAt_id.mul continuousAt_const).add continuousAt_const).sub
      ((Real.continuous_cos.continuousAt.comp hθRc).mul continuousAt_const) |>.add
      ((Real.continuous_sin.continuousAt.comp hθRc).mul continuousAt_const)).prodMk
    (((continuousAt_id.neg.mul continuousAt_const).add continuousAt_const).sub
      ((Real.continuous_sin.continuousAt.comp hθRc).mul continuousAt_const) |>.sub
      ((Real.continuous_cos.continuousAt.comp hθRc).mul continuousAt_const))
  have hr₁0 : r₁f 0 = C.G.r₁ := by simp [r₁f, hk0, hu₁0]; exact rGeom_at_hGeom C.G.ha₁ C.G.hm₁ C.G.ham₁
  have hr₂0 : r₂f 0 = C.G.r₂ := by simp [r₂f, hk0, hu₂0]; exact rGeom_at_hGeom C.G.ha₂ C.G.hm₂ C.G.ham₂
  have ha₁0 : a₁f 0 = C.G.a₁ := by simp [a₁f, hk0, hu₁0]; exact aGeom_at_hGeom C.G.ha₁ C.G.hm₁ C.G.ham₁
  have ha₂0 : a₂f 0 = C.G.a₂ := by simp [a₂f, hk0, hu₂0]; exact aGeom_at_hGeom C.G.ha₂ C.G.hm₂ C.G.ham₂
  have hO₁0 : O₁f 0 = C.G.O₁ := by simp only [O₁f, hP₁0, hr₁0, ha₁0, C.G_P₁_rel₁]; ext <;> dsimp <;> ring
  have hO₂0 : O₂f 0 = C.G.O₂ := by simp only [O₂f, hP₂0, hr₂0, ha₂0, C.G_P₂_rel₂]; ext <;> dsimp <;> ring
  have hr₁c : ContinuousAt r₁f 0 :=
    continuousAt_rGeom (by rw [hu₁0]; exact C.G.hm₁) (by rw [hu₁0]; linarith [C.G.ha₁, C.G.ham₁]) hkc hu₁c
  have hr₂c : ContinuousAt r₂f 0 :=
    continuousAt_rGeom (by rw [hu₂0]; exact C.G.hm₂) (by rw [hu₂0]; linarith [C.G.ha₂, C.G.ham₂]) hkc hu₂c
  have ha₁c : ContinuousAt a₁f 0 :=
    continuousAt_aGeom C.G_h₁_pos (by rw [hk0]; exact one_pos) (by rw [hu₁0]; exact C.G.hm₁) (by rw [hu₁0]; linarith [C.G.ha₁, C.G.ham₁]) hkc hu₁c
  have ha₂c : ContinuousAt a₂f 0 :=
    continuousAt_aGeom C.G_h₂_pos (by rw [hk0]; exact one_pos) (by rw [hu₂0]; exact C.G.hm₂) (by rw [hu₂0]; linarith [C.G.ha₂, C.G.ham₂]) hkc hu₂c
  have hO₁c : ContinuousAt O₁f 0 :=
    (hP₁c.fst.sub (hr₁c.mul (Real.continuous_cos.continuousAt.comp (continuousAt_const.add ha₁c)))).prodMk
    (hP₁c.snd.sub (hr₁c.mul (Real.continuous_sin.continuousAt.comp (continuousAt_const.add ha₁c))))
  have hO₂c : ContinuousAt O₂f 0 :=
    (hP₂c.fst.add (hr₂c.mul (Real.continuous_cos.continuousAt.comp (continuousAt_const.add ha₂c)))).prodMk
    (hP₂c.snd.add (hr₂c.mul (Real.continuous_sin.continuousAt.comp (continuousAt_const.add ha₂c))))
  have hu_eq : ∀ ε, rigidCS (cos (θL ε)) (sin (θL ε)) (tL ε) (0, 0) = C.G.startK (km₁ C.G) ε := by
    intro ε; simp only [rigidCS, tL, θL, GeomOppositeContacts.startK, rot2]; ext <;> ring
  have hv_eq : ∀ ε, rigidCS (cos (θR ε)) (sin (θR ε)) (tR ε) (C.G.D, 0) = C.G.endK (km₂ C.G) ε := by
    intro ε; simp only [rigidCS, tR, θR, GeomOppositeContacts.endK, rot2]; ext <;> ring
  have huc : ContinuousAt (C.G.startK (km₁ C.G)) 0 := by
    have heq : C.G.startK (km₁ C.G) = fun ε => tL ε := funext fun ε => by simp [← hu_eq ε, rigidCS]
    rw [heq]; exact htLc
  have hvc : ContinuousAt (C.G.endK (km₂ C.G)) 0 := by
    have heq : C.G.endK (km₂ C.G) = fun ε => rigidCS (cos (θR ε)) (sin (θR ε)) (tR ε) (C.G.D, 0) := funext fun ε => (hv_eq ε).symm
    rw [heq]
    have hcR := Real.continuous_cos.continuousAt.comp hθRc
    have hsR := Real.continuous_sin.continuousAt.comp hθRc
    exact ((htRc.fst.add (hcR.mul continuousAt_const)).sub (hsR.mul continuousAt_const)).prodMk
      ((htRc.snd.add (hsR.mul continuousAt_const)).add (hcR.mul continuousAt_const))
  have hglue := C.norm_rigid_assemble_ev le_rfl
    (u := C.G.startK (km₁ C.G)) (v := C.G.endK (km₂ C.G))
    (θL := θL) (θR := θR) (tL := tL) (tR := tR)
    (O₁' := O₁f) (O₂' := O₂f) (P₁' := P₁f) (P₂' := P₂f)
    (by simp [GeomOppositeContacts.startK, hkm₁_0, rot2_zero])
    (by simp [GeomOppositeContacts.endK, hkm₂_0, rot2_zero])
    huc hvc hθL0 hθR0 hθLc hθRc htL0 htR0 htLc htRc hu_eq hv_eq
    hO₁0 hO₂0 hP₁0 hP₂0 hO₁c hO₂c hP₁c hP₂c
  have hk_pos_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < kf ε := hkc.eventually (lt_mem_nhds (by rw [hk0]; exact one_pos))
  have hu₁_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < u₁ ε ∧ u₁ ε < π :=
    (hu₁c.eventually (lt_mem_nhds (by rw [hu₁0]; exact C.G.hm₁))).and
    (hu₁c.eventually (gt_mem_nhds (by rw [hu₁0]; linarith [C.G.ha₁, C.G.ham₁])))
  have hu₂_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < u₂ ε ∧ u₂ ε < π :=
    (hu₂c.eventually (lt_mem_nhds (by rw [hu₂0]; exact C.G.hm₂))).and
    (hu₂c.eventually (gt_mem_nhds (by rw [hu₂0]; linarith [C.G.ha₂, C.G.ham₂])))
  have hslack_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), |C.G.ℓ| ≤ kf ε :=
    (hkc.eventually (lt_mem_nhds (by rw [hk0]; exact C.G.hℓ_slack))).mono fun _ h => h.le
  have hD0_pos : 0 < dist2 (C.G.startK (km₁ C.G) 0) (C.G.endK (km₂ C.G) 0) := by
    simp [GeomOppositeContacts.startK, GeomOppositeContacts.endK, hkm₁_0, hkm₂_0, rot2_zero,
      dist2, Real.sqrt_sq C.G.hD.le, C.G.hD]
  have hNO₁c := continuousAt_normMap hD0_pos huc hvc hO₁c
  have hNO₂c := continuousAt_normMap hD0_pos huc hvc hO₂c
  have hNO₁0 : normMap (C.G.startK (km₁ C.G) 0) (C.G.endK (km₂ C.G) 0) (O₁f 0) = C.G.O₁ := by
    simp [GeomOppositeContacts.startK, GeomOppositeContacts.endK, hkm₁_0, hkm₂_0, rot2_zero,
      hO₁0, normMap_base_id C.G.hD]
  have hNO₂0 : normMap (C.G.startK (km₁ C.G) 0) (C.G.endK (km₂ C.G) 0) (O₂f 0) = C.G.O₂ := by
    simp [GeomOppositeContacts.startK, GeomOppositeContacts.endK, hkm₁_0, hkm₂_0, rot2_zero,
      hO₂0, normMap_base_id C.G.hD]
  have hcr₁_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      |(normMap (C.G.startK (km₁ C.G) ε) (C.G.endK (km₂ C.G) ε) (O₁f ε)).2| < r₁f ε :=
    ((hr₁c.sub hNO₁c.snd.abs).eventually (lt_mem_nhds
      (show (0 : ℝ) < r₁f 0 - |(normMap (C.G.startK (km₁ C.G) 0) (C.G.endK (km₂ C.G) 0) (O₁f 0)).2| by
        rw [hr₁0, hNO₁0]; exact sub_pos.mpr C.G.hO₁_cross))).mono
      fun _ h => by have h' : (0 : ℝ) < _ - _ := h; linarith
  have hcr₂_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      |(normMap (C.G.startK (km₁ C.G) ε) (C.G.endK (km₂ C.G) ε) (O₂f ε)).2| < r₂f ε :=
    ((hr₂c.sub hNO₂c.snd.abs).eventually (lt_mem_nhds
      (show (0 : ℝ) < r₂f 0 - |(normMap (C.G.startK (km₁ C.G) 0) (C.G.endK (km₂ C.G) 0) (O₂f 0)).2| by
        rw [hr₂0, hNO₂0]; exact sub_pos.mpr C.G.hO₂_cross))).mono
      fun _ h => by have h' : (0 : ℝ) < _ - _ := h; linarith
  filter_upwards [hglue, hk_pos_ev, hu₁_ev, hu₂_ev, hslack_ev,
    km₁_cost_eq_ev C.G, km₂_cost_eq_ev C.G, hcr₁_ev, hcr₂_ev] with
    ε hg hkp hu1 hu2 hs hc1 hc2 hcr1 hcr2
  obtain ⟨hD, hdx, hP1y, hP2y, hspin, hspmid, hspout, hO12, hax1, hax2, hasm⟩ := hg
  refine ⟨hD, ?_⟩
  set uε := C.G.startK (km₁ C.G) ε
  set vε := C.G.endK (km₂ C.G) ε
  set ψN := normAngle uε vε
  set tN := normTrans uε vε
  set φ' := C.G.φ - ψN
  have hr₁_p : 0 < r₁f ε := rGeom_pos C.G_h₁_pos hkp hu1.1 hu1.2
  have hr₂_p : 0 < r₂f ε := rGeom_pos C.G_h₂_pos hkp hu2.1 hu2.2
  have ha₁_p : 0 < a₁f ε := aGeom_pos C.G_h₁_pos hkp hu1.1 hu1.2
  have ha₂_p : 0 < a₂f ε := aGeom_pos C.G_h₂_pos hkp hu2.1 hu2.2
  have ham₁' : a₁f ε + u₁ ε < π := aGeom_add_lt_pi C.G_h₁_pos hkp hu1.1 hu1.2
  have ham₂' : a₂f ε + u₂ ε < π := aGeom_add_lt_pi C.G_h₂_pos hkp hu2.1 hu2.2
  set O₁N := normMap uε vε (O₁f ε)
  set O₂N := normMap uε vε (O₂f ε)
  set P₁N := normMap uε vε (P₁f ε)
  set P₂N := normMap uε vε (P₂f ε)
  have hL_eq : ∀ w : ℝ × ℝ,
      rigidCS (cos (-ψN + θL ε)) (sin (-ψN + θL ε))
        (tN.1 + cos (-ψN) * (tL ε).1 - sin (-ψN) * (tL ε).2,
         tN.2 + sin (-ψN) * (tL ε).1 + cos (-ψN) * (tL ε).2) w =
      normMap uε vε (transBy (-ε * sin C.G.φ, ε * cos C.G.φ) (rotAround C.G.P₁ (θL ε) w)) := fun w => by
    rw [← rigidCS_comp_angle, ← normMap_eq_rigidCS_angle hD hdx, transBy_rotAround_eq_rigidCS]
  have hR_eq : ∀ w : ℝ × ℝ,
      rigidCS (cos (-ψN + θR ε)) (sin (-ψN + θR ε))
        (tN.1 + cos (-ψN) * (tR ε).1 - sin (-ψN) * (tR ε).2,
         tN.2 + sin (-ψN) * (tR ε).1 + cos (-ψN) * (tR ε).2) w =
      normMap uε vε (transBy (ε * sin C.G.φ, -ε * cos C.G.φ) (rotAround C.G.P₂ (θR ε) w)) := fun w => by
    rw [← rigidCS_comp_angle, ← normMap_eq_rigidCS_angle hD hdx, transBy_rotAround_eq_rigidCS]
  have hP₁P₂_rel : P₂f ε = ((P₁f ε).1 + 2 * kf ε * sin C.G.φ, (P₁f ε).2 - 2 * kf ε * cos C.G.φ) := by
    simp only [P₁f, P₂f, kf, GeomOppositeContacts.P₁, GeomOppositeContacts.P₂]; ext <;> ring
  have hP₁N_rel₁ : P₁N = (O₁N.1 + r₁f ε * cos (φ' + a₁f ε), O₁N.2 + r₁f ε * sin (φ' + a₁f ε)) := by
    have hP₁O : P₁f ε = ((O₁f ε).1 + (1 : ℝ) * r₁f ε * cos (C.G.φ + a₁f ε),
                         (O₁f ε).2 + (1 : ℝ) * r₁f ε * sin (C.G.φ + a₁f ε)) := by
      simp only [O₁f]; ext <;> dsimp <;> ring
    have h := normMap_polar (u := uε) (v := vε) (O := O₁f ε) (r := r₁f ε) (α := C.G.φ + a₁f ε) (sgn := 1) hD hdx
    rw [← hP₁O] at h
    have harg : C.G.φ + a₁f ε - ψN = φ' + a₁f ε := by dsimp only [φ']; ring
    rw [harg] at h; simpa only [one_mul] using h
  have hP₂N_rel₁ : P₂N = (O₁N.1 + r₁f ε * cos (φ' - a₁f ε), O₁N.2 + r₁f ε * sin (φ' - a₁f ε)) := by
    have hP₂_raw : P₂f ε = ((O₁f ε).1 + (1 : ℝ) * r₁f ε * cos (C.G.φ - a₁f ε),
                            (O₁f ε).2 + (1 : ℝ) * r₁f ε * sin (C.G.φ - a₁f ε)) := by
      have hp2 := P₂_from_P₁_circle hP₁P₂_rel (rGeom_mul_sin_a C.G_h₁_pos hkp hu1.1 hu1.2) rfl
      simpa only [one_mul] using hp2
    have h := normMap_polar (u := uε) (v := vε) (O := O₁f ε) (r := r₁f ε) (α := C.G.φ - a₁f ε) (sgn := 1) hD hdx
    rw [← hP₂_raw] at h
    have harg : C.G.φ - a₁f ε - ψN = φ' - a₁f ε := by dsimp only [φ']; ring
    rw [harg] at h; simpa only [one_mul] using h
  have hQin_eq : transBy (-ε * sin C.G.φ, ε * cos C.G.φ) (rotAround C.G.P₁ (θL ε) (ofP (C.p_in false))) =
      ((O₁f ε).1 + (1 : ℝ) * r₁f ε * cos (C.G.φ - a₁f ε - 2 * u₁ ε),
       (O₁f ε).2 + (1 : ℝ) * r₁f ε * sin (C.G.φ - a₁f ε - 2 * u₁ ε)) := by
    rw [C.G_Qin₁_from_P₁]
    have h := rotated_Qin₁_on_circle (P₁ := C.G.P₁) (P₁' := P₁f ε) (O₁' := O₁f ε)
      (h₁ := C.G.h₁) (k' := kf ε) (m₁ := C.G.m₁) (δ := km₁ C.G ε) (r₁' := r₁f ε) (a₁' := a₁f ε) (φ := C.G.φ)
      C.G_h₁_pos hkp hu1.1 hu1.2 rfl rfl rfl
    have hdiff : ((P₁f ε).1 - C.G.P₁.1, (P₁f ε).2 - C.G.P₁.2) = (-ε * sin C.G.φ, ε * cos C.G.φ) := by
      simp [P₁f]
    rw [hdiff] at h; simpa [θL, u₁] using h
  set QinN := normMap uε vε (transBy (-ε * sin C.G.φ, ε * cos C.G.φ) (rotAround C.G.P₁ (θL ε) (ofP (C.p_in false))))
  have hQinN_rel : QinN = (O₁N.1 + r₁f ε * cos (φ' - a₁f ε - 2 * u₁ ε),
                           O₁N.2 + r₁f ε * sin (φ' - a₁f ε - 2 * u₁ ε)) := by
    have h := normMap_polar (u := uε) (v := vε) (O := O₁f ε) (r := r₁f ε) (α := C.G.φ - a₁f ε - 2 * u₁ ε) (sgn := 1) hD hdx
    rw [← hQin_eq] at h
    rw [show C.G.φ - a₁f ε - 2 * u₁ ε - ψN = φ' - a₁f ε - 2 * u₁ ε by dsimp only [φ']; ring] at h
    simpa only [one_mul] using h
  have hP₂N_rel₂ : P₂N = (O₂N.1 - r₂f ε * cos (φ' + a₂f ε), O₂N.2 - r₂f ε * sin (φ' + a₂f ε)) := by
    have hP₂O : P₂f ε = ((O₂f ε).1 + (-1 : ℝ) * r₂f ε * cos (C.G.φ + a₂f ε),
                         (O₂f ε).2 + (-1 : ℝ) * r₂f ε * sin (C.G.φ + a₂f ε)) := by
      simp only [O₂f]; ext <;> dsimp <;> ring
    have h := normMap_polar (u := uε) (v := vε) (O := O₂f ε) (r := r₂f ε) (α := C.G.φ + a₂f ε) (sgn := -1) hD hdx
    rw [← hP₂O] at h
    rw [show C.G.φ + a₂f ε - ψN = φ' + a₂f ε by dsimp only [φ']; ring] at h
    have h' : P₂N = (O₂N.1 + (-1 : ℝ) * r₂f ε * cos (φ' + a₂f ε), O₂N.2 + (-1 : ℝ) * r₂f ε * sin (φ' + a₂f ε)) := h
    rw [h']; ext <;> dsimp <;> ring
  have hP₁N_rel₂ : P₁N = (O₂N.1 - r₂f ε * cos (φ' - a₂f ε), O₂N.2 - r₂f ε * sin (φ' - a₂f ε)) := by
    have hP₁_raw : P₁f ε = ((O₂f ε).1 + (-1 : ℝ) * r₂f ε * cos (C.G.φ - a₂f ε),
                            (O₂f ε).2 + (-1 : ℝ) * r₂f ε * sin (C.G.φ - a₂f ε)) := by
      have hp1 := P₁_from_P₂_circle hP₁P₂_rel (rGeom_mul_sin_a C.G_h₂_pos hkp hu2.1 hu2.2) rfl
      rw [hp1]; ext <;> dsimp <;> ring
    have h := normMap_polar (u := uε) (v := vε) (O := O₂f ε) (r := r₂f ε) (α := C.G.φ - a₂f ε) (sgn := -1) hD hdx
    rw [← hP₁_raw] at h
    rw [show C.G.φ - a₂f ε - ψN = φ' - a₂f ε by dsimp only [φ']; ring] at h
    have h' : P₁N = (O₂N.1 + (-1 : ℝ) * r₂f ε * cos (φ' - a₂f ε), O₂N.2 + (-1 : ℝ) * r₂f ε * sin (φ' - a₂f ε)) := h
    rw [h']; ext <;> dsimp <;> ring
  have hPout_eq : transBy (ε * sin C.G.φ, -ε * cos C.G.φ) (rotAround C.G.P₂ (θR ε) (ofP (C.p_out true))) =
      ((O₂f ε).1 + (-1 : ℝ) * r₂f ε * cos (C.G.φ - a₂f ε - 2 * u₂ ε),
       (O₂f ε).2 + (-1 : ℝ) * r₂f ε * sin (C.G.φ - a₂f ε - 2 * u₂ ε)) := by
    rw [C.G_Pout₂_from_P₂]
    have h := rotated_Pout₂_on_circle (P₂ := C.G.P₂) (P₂' := P₂f ε) (O₂' := O₂f ε)
      (h₂ := C.G.h₂) (k' := kf ε) (m₂ := C.G.m₂) (δ := km₂ C.G ε) (r₂' := r₂f ε) (a₂' := a₂f ε) (φ := C.G.φ)
      C.G_h₂_pos hkp hu2.1 hu2.2 rfl rfl rfl
    have hdiff : ((P₂f ε).1 - C.G.P₂.1, (P₂f ε).2 - C.G.P₂.2) = (ε * sin C.G.φ, -ε * cos C.G.φ) := by
      simp [P₂f]
    rw [hdiff] at h
    have h' : transBy (ε * sin C.G.φ, -(ε * cos C.G.φ))
        (rotAround C.G.P₂ (θR ε) (C.G.P₂.1 - 2 * C.G.h₂ * sin (C.G.φ - C.G.m₂),
          C.G.P₂.2 + 2 * C.G.h₂ * cos (C.G.φ - C.G.m₂))) =
        ((O₂f ε).1 - r₂f ε * cos (C.G.φ - a₂f ε - 2 * u₂ ε),
         (O₂f ε).2 - r₂f ε * sin (C.G.φ - a₂f ε - 2 * u₂ ε)) := by
      simpa [θR, u₂] using h
    rw [show (-ε * cos C.G.φ) = -(ε * cos C.G.φ) by ring, h']; ext <;> dsimp <;> ring
  set PoutN := normMap uε vε (transBy (ε * sin C.G.φ, -ε * cos C.G.φ) (rotAround C.G.P₂ (θR ε) (ofP (C.p_out true))))
  have hPoutN_rel : PoutN = (O₂N.1 - r₂f ε * cos (φ' - a₂f ε - 2 * u₂ ε),
                             O₂N.2 - r₂f ε * sin (φ' - a₂f ε - 2 * u₂ ε)) := by
    have h := normMap_polar (u := uε) (v := vε) (O := O₂f ε) (r := r₂f ε) (α := C.G.φ - a₂f ε - 2 * u₂ ε) (sgn := -1) hD hdx
    rw [← hPout_eq] at h
    rw [show C.G.φ - a₂f ε - 2 * u₂ ε - ψN = φ' - a₂f ε - 2 * u₂ ε by dsimp only [φ']; ring] at h
    have h' : PoutN = (O₂N.1 + (-1 : ℝ) * r₂f ε * cos (φ' - a₂f ε - 2 * u₂ ε), O₂N.2 + (-1 : ℝ) * r₂f ε * sin (φ' - a₂f ε - 2 * u₂ ε)) := h
    rw [h']; ext <;> dsimp <;> ring
  have hQiny : QinN.2 < 0 := by
    have h2 : (rigidCS (cos (-ψN + θL ε)) (sin (-ψN + θL ε))
      (tN.1 + cos (-ψN) * (tL ε).1 - sin (-ψN) * (tL ε).2,
       tN.2 + sin (-ψN) * (tL ε).1 + cos (-ψN) * (tL ε).2) (ofP (C.p_in false))).2 < 0 := hspin.2
    rwa [hL_eq] at h2
  have hPouty : 0 < PoutN.2 := by
    have h1 : 0 < (rigidCS (cos (-ψN + θR ε)) (sin (-ψN + θR ε))
      (tN.1 + cos (-ψN) * (tR ε).1 - sin (-ψN) * (tR ε).2,
       tN.2 + sin (-ψN) * (tR ε).1 + cos (-ψN) * (tR ε).2) (ofP (C.p_out true))).2 := hspout.1
    rwa [hR_eq] at h1
  let d₁ := mkDiskLeft O₁N (r₁f ε) φ' (a₁f ε) (u₁ ε) P₁N P₂N QinN
    hr₁_p hcr1 ha₁_p hu1.1 ham₁' hP₁N_rel₁ hP₂N_rel₁ hQinN_rel hP1y hP2y hQiny
  let d₂ := mkDiskRight O₂N (r₂f ε) φ' (a₂f ε) (u₂ ε) P₁N P₂N PoutN
    hr₂_p hcr2 ha₂_p hu2.1 ham₂' hP₁N_rel₂ hP₂N_rel₂ hPoutN_rel hP1y hP2y hPouty
  have hp_in_eq : (fun i => toP (rigidCS (cos (-ψN + θL ε)) (sin (-ψN + θL ε))
      (tN.1 + cos (-ψN) * (tL ε).1 - sin (-ψN) * (tL ε).2,
       tN.2 + sin (-ψN) * (tL ε).1 + cos (-ψN) * (tL ε).2) (ofP (C.p_in i)))) =
      (fun i : Bool => if i then toP P₁N else toP QinN) := by
    funext i; cases i
    · simp only [Bool.false_eq_true, ite_false]; rw [hL_eq]
    · simp only [ite_true]; rw [hL_eq, C.G_P₁_eq_pin]
      have : transBy (-ε * sin C.G.φ, ε * cos C.G.φ) (rotAround C.G.P₁ (θL ε) C.G.P₁) = P₁f ε := by
        simp only [transBy, rotAround, rot2, P₁f]; ext <;> dsimp only <;> ring
      rw [this]
  have hp_out_eq : (fun i => toP (rigidCS (cos (-ψN + θR ε)) (sin (-ψN + θR ε))
      (tN.1 + cos (-ψN) * (tR ε).1 - sin (-ψN) * (tR ε).2,
       tN.2 + sin (-ψN) * (tR ε).1 + cos (-ψN) * (tR ε).2) (ofP (C.p_out i)))) =
      (fun i : Bool => if i then toP PoutN else toP P₂N) := by
    funext i; cases i
    · simp only [Bool.false_eq_true, ite_false]; rw [hR_eq, C.G_P₂_eq_pout]
      have : transBy (ε * sin C.G.φ, -ε * cos C.G.φ) (rotAround C.G.P₂ (θR ε) C.G.P₂) = P₂f ε := by
        simp only [transBy, rotAround, rot2, P₂f]; ext <;> dsimp only <;> ring
      rw [this]
    · simp only [ite_true]; rw [hR_eq]
  have hrun : StrictRun 0 (C.pre ++ [d₁.cost, d₂.cost] ++ C.post) (dist2 uε vε) := by
    have hcast : ∀ {p₁ p₁' q₁ q₁' : Sites} (h1 : p₁' = p₁) (h2 : q₁' = q₁)
        (a : DiskData p₁ (fun i : Bool => if i then toP P₁N else toP P₂N))
        (b : DiskData (fun i : Bool => if i then toP P₁N else toP P₂N) q₁)
        (ha : a.x = O₁N.1) (hb : b.x = O₂N.1),
        (∀ (a' : DiskData p₁' (fun i : Bool => if i then toP P₁N else toP P₂N))
           (b' : DiskData (fun i : Bool => if i then toP P₁N else toP P₂N) q₁'),
          a'.x = O₁N.1 → b'.x = O₂N.1 → StrictRun 0 (C.pre ++ [a'.cost, b'.cost] ++ C.post) (dist2 uε vε)) →
        StrictRun 0 (C.pre ++ [a.cost, b.cost] ++ C.post) (dist2 uε vε) := by
      intro _ _ _ _ h1 h2 a b ha hb hf; subst h1; subst h2; exact hf a b ha hb
    exact hcast hp_in_eq hp_out_eq d₁ d₂ rfl rfl hasm
  have hr1_eq := mkDiskLeft_cost_rail hr₁_p hcr1 ha₁_p hu1.1 ham₁' hP₁N_rel₁ hP₂N_rel₁ hQinN_rel hP1y hP2y hQiny
  have hr2_eq := mkDiskRight_cost_rail hr₂_p hcr2 ha₂_p hu2.1 ham₂' hP₁N_rel₂ hP₂N_rel₂ hPoutN_rel hP1y hP2y hPouty
  have hm1_val : r₁f ε * u₁ ε = C.G.r₁ * C.G.m₁ := by
    change rGeom C.G.h₁ (1 + ε) (C.G.m₁ + km₁ C.G ε) * (C.G.m₁ + km₁ C.G ε) = _
    rw [rGeom_mul_u_eq_meanCostFn, show C.G.h₁ = hGeom C.G.a₁ C.G.m₁ from rfl, hc1, C.G_meanCost₁_zero]
  have hm2_val : r₂f ε * u₂ ε = C.G.r₂ * C.G.m₂ := by
    change rGeom C.G.h₂ (1 + ε) (C.G.m₂ + km₂ C.G ε) * (C.G.m₂ + km₂ C.G ε) = _
    rw [rGeom_mul_u_eq_meanCostFn, show C.G.h₂ = hGeom C.G.a₂ C.G.m₂ from rfl, hc2, C.G_meanCost₂_zero]
  have hg1_val : d₁.cost.gate = 2 * kf ε := by
    simp only [d₁, DiskData.cost, toll_toP_pair, P₁N, P₂N]
    rw [dist2_normMap hD]
    unfold dist2
    rw [hP₁P₂_rel]
    have hsq : ((P₁f ε).1 + 2 * kf ε * sin C.G.φ - (P₁f ε).1) ^ 2 +
        ((P₁f ε).2 - 2 * kf ε * cos C.G.φ - (P₁f ε).2) ^ 2 = (2 * kf ε) ^ 2 := by
      linear_combination (2 * kf ε) ^ 2 * Real.sin_sq_add_cos_sq C.G.φ
    rw [hsq, Real.sqrt_sq (mul_nonneg (by norm_num) hkp.le)]
  have hg2_val : d₂.cost.gate = 2 * C.G.h₂ := by
    simp only [d₂, DiskData.cost, toll_toP_pair, PoutN, P₂N]
    rw [dist2_normMap hD]
    have htr : dist2 (transBy (ε * sin C.G.φ, -ε * cos C.G.φ) (rotAround C.G.P₂ (θR ε) (ofP (C.p_out true)))) (P₂f ε) =
        dist2 (rotAround C.G.P₂ (θR ε) (ofP (C.p_out true))) (rotAround C.G.P₂ (θR ε) C.G.P₂) := by
      have : P₂f ε = transBy (ε * sin C.G.φ, -ε * cos C.G.φ) (rotAround C.G.P₂ (θR ε) C.G.P₂) := by
        simp only [transBy, rotAround, rot2, P₂f]; ext <;> dsimp only <;> ring
      rw [this, dist2_transBy]
    rw [htr, dist2_rotAround, ← C.G_P₂_eq_pout]; exact C.G_out₂_toll
  have hb₁ : C.G.r₁ * C.G.m₁ = C.G.ℓ_in₁ - C.G.ℓ := C.G.hbal₁_eq
  have hb₂ : C.G.r₂ * C.G.m₂ = C.G.ℓ_out₂ - C.G.ℓ := C.G.hbal₂_eq
  have hr1_t : d₁.cost.rail true = 0 := hr1_eq.1
  have hr1_f : d₁.cost.rail false = 2 * (r₁f ε * u₁ ε) := hr1_eq.2
  have hr2_t : d₂.cost.rail true = 2 * (r₂f ε * u₂ ε) := hr2_eq.1
  have hr2_f : d₂.cost.rail false = 0 := hr2_eq.2
  have hprice := price_varied_eq_exact
    (pre := C.pre) (post := C.post) (s₁ := C.s₁₀) (s₂ := C.s₂₀) (s₁' := d₁.cost) (s₂' := d₂.cost)
    (S_pre := C.S_pre) (S₀ := C.S₀) (ℓ_in₁ := C.G.ℓ_in₁) (ℓ := C.G.ℓ) (ℓ' := C.G.ℓ)
    (ℓ_out₂ := C.G.ℓ_out₂) (M₁ := C.G.r₁ * C.G.m₁) (M₂ := C.G.r₂ * C.G.m₂)
    (ΔS₁ := 0) (ΔS := 0)
    C.hpre_lab_t C.hpre_lab_f hb₁ hb₂ rfl C.G.hℓ_slack
    (by simp [s₂₀]; exact abs_le.mpr ⟨(abs_le.mp C.G.hℓ_out₂).1, (abs_le.mp C.G.hℓ_out₂).2⟩)
    rfl rfl rfl rfl C.hprice₀
    (by rw [hr1_t]; linarith [hb₁])
    (by rw [hr1_f, hm1_val]; linarith [hb₁])
    (by rw [hg1_val]; linarith)
    (by rw [hr2_t, hm2_val]; linarith [hb₂])
    (by rw [hr2_f]; linarith [hb₂])
    (by rw [hg2_val]; rfl)
  refine ⟨C.pre ++ [d₁.cost, d₂.cost] ++ C.post, hrun, by simp [xs₀], ?_, ?_, ?_⟩
  · linarith
  · simp [List.append_assoc]
  · simp [List.append_assoc]

/-! ### 变分 3：单侧开轨 `open₁`（`ε > 0`，左盘上轨开至 `ε`，右盘沿 `dm₂ G`） -/

theorem open₁_variation_valid_ev :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let D' := C.G.D_open₁ (dm₂ C.G) ε
      0 < D' ∧
      ∃ ys : List Step, StrictRun 0 ys D' ∧ ys.length = C.xs₀.length ∧
        price ys = C.S₀ - ε ∧
        ys.take C.pre.length = C.pre ∧
        ys.drop (C.pre.length + 2) = C.post := by
  let u₂ : ℝ → ℝ := fun ε => C.G.m₂ + dm₂ C.G ε
  let r₂f : ℝ → ℝ := fun ε => rGeom C.G.h₂ 1 (u₂ ε)
  let a₂f : ℝ → ℝ := fun ε => aGeom C.G.h₂ 1 (u₂ ε)
  let O₂f : ℝ → ℝ × ℝ := fun ε => (C.G.P₂.1 + r₂f ε * cos (C.G.φ + a₂f ε), C.G.P₂.2 + r₂f ε * sin (C.G.φ + a₂f ε))
  let θL : ℝ → ℝ := fun ε => ε / C.G.r₁
  let θR : ℝ → ℝ := fun ε => -dm₂ C.G ε
  let tL : ℝ → ℝ × ℝ := fun ε => (C.G.O₁.1 - cos (θL ε) * C.G.O₁.1 + sin (θL ε) * C.G.O₁.2,
                                  C.G.O₁.2 - sin (θL ε) * C.G.O₁.1 - cos (θL ε) * C.G.O₁.2)
  let tR : ℝ → ℝ × ℝ := fun ε => (C.G.P₂.1 - cos (θR ε) * C.G.P₂.1 + sin (θR ε) * C.G.P₂.2,
                                  C.G.P₂.2 - sin (θR ε) * C.G.P₂.1 - cos (θR ε) * C.G.P₂.2)
  have hu₂0 : u₂ 0 = C.G.m₂ := by simp [u₂, dm₂, dmFn_zero]
  have hu₂c : ContinuousAt u₂ 0 := continuousAt_const.add (dmFn_continuousAt_zero C.G.ha₂ C.G.hm₂ C.G.ham₂ C.G.hbal₂)
  have hθL0 : θL 0 = 0 := by simp [θL]
  have hθR0 : θR 0 = 0 := by simp [θR, dm₂, dmFn_zero]
  have hθLc : ContinuousAt θL 0 := continuousAt_id.div_const C.G.r₁
  have hθRc : ContinuousAt θR 0 := (dmFn_continuousAt_zero C.G.ha₂ C.G.hm₂ C.G.ham₂ C.G.hbal₂).neg
  have htL0 : tL 0 = (0, 0) := by simp [tL, hθL0]
  have htR0 : tR 0 = (0, 0) := by simp [tR, hθR0]
  have htLc : ContinuousAt tL 0 :=
    ((continuousAt_const.sub ((Real.continuous_cos.continuousAt.comp hθLc).mul continuousAt_const)).add
      ((Real.continuous_sin.continuousAt.comp hθLc).mul continuousAt_const)).prodMk
    ((continuousAt_const.sub ((Real.continuous_sin.continuousAt.comp hθLc).mul continuousAt_const)).sub
      ((Real.continuous_cos.continuousAt.comp hθLc).mul continuousAt_const))
  have htRc : ContinuousAt tR 0 :=
    ((continuousAt_const.sub ((Real.continuous_cos.continuousAt.comp hθRc).mul continuousAt_const)).add
      ((Real.continuous_sin.continuousAt.comp hθRc).mul continuousAt_const)).prodMk
    ((continuousAt_const.sub ((Real.continuous_sin.continuousAt.comp hθRc).mul continuousAt_const)).sub
      ((Real.continuous_cos.continuousAt.comp hθRc).mul continuousAt_const))
  have hr₂0 : r₂f 0 = C.G.r₂ := by simp [r₂f, hu₂0]; exact rGeom_at_hGeom C.G.ha₂ C.G.hm₂ C.G.ham₂
  have ha₂0 : a₂f 0 = C.G.a₂ := by simp [a₂f, hu₂0]; exact aGeom_at_hGeom C.G.ha₂ C.G.hm₂ C.G.ham₂
  have hO₂0 : O₂f 0 = C.G.O₂ := by simp only [O₂f, hr₂0, ha₂0, C.G_P₂_rel₂]; ext <;> dsimp <;> ring
  have hr₂c : ContinuousAt r₂f 0 :=
    continuousAt_rGeom (by rw [hu₂0]; exact C.G.hm₂) (by rw [hu₂0]; linarith [C.G.ha₂, C.G.ham₂]) continuousAt_const hu₂c
  have ha₂c : ContinuousAt a₂f 0 :=
    continuousAt_aGeom C.G_h₂_pos one_pos (by rw [hu₂0]; exact C.G.hm₂) (by rw [hu₂0]; linarith [C.G.ha₂, C.G.ham₂]) continuousAt_const hu₂c
  have hO₂c : ContinuousAt O₂f 0 :=
    (continuousAt_const.add (hr₂c.mul (Real.continuous_cos.continuousAt.comp (continuousAt_const.add ha₂c)))).prodMk
    (continuousAt_const.add (hr₂c.mul (Real.continuous_sin.continuousAt.comp (continuousAt_const.add ha₂c))))
  have hu_eq : ∀ ε, rigidCS (cos (θL ε)) (sin (θL ε)) (tL ε) (0, 0) = C.G.startOpen₁ ε := by
    intro ε; simp only [rigidCS, tL, θL, GeomOppositeContacts.startOpen₁, rot2]; ext <;> ring
  have hv_eq : ∀ ε, rigidCS (cos (θR ε)) (sin (θR ε)) (tR ε) (C.G.D, 0) = C.G.endBase (dm₂ C.G) ε := by
    intro ε; simp only [rigidCS, tR, θR, GeomOppositeContacts.endBase, rot2]; ext <;> ring
  have huc : ContinuousAt C.G.startOpen₁ 0 := by
    have heq : C.G.startOpen₁ = fun ε => tL ε := funext fun ε => by simp [← hu_eq ε, rigidCS]
    rw [heq]; exact htLc
  have hvc : ContinuousAt (C.G.endBase (dm₂ C.G)) 0 := by
    have heq : C.G.endBase (dm₂ C.G) = fun ε => rigidCS (cos (θR ε)) (sin (θR ε)) (tR ε) (C.G.D, 0) := funext fun ε => (hv_eq ε).symm
    rw [heq]
    have hcR := Real.continuous_cos.continuousAt.comp hθRc
    have hsR := Real.continuous_sin.continuousAt.comp hθRc
    exact ((htRc.fst.add (hcR.mul continuousAt_const)).sub (hsR.mul continuousAt_const)).prodMk
      ((htRc.snd.add (hsR.mul continuousAt_const)).add (hcR.mul continuousAt_const))
  have hglue := C.norm_rigid_assemble_ev (l := 𝓝[>] (0 : ℝ)) nhdsWithin_le_nhds
    (u := C.G.startOpen₁) (v := C.G.endBase (dm₂ C.G))
    (θL := θL) (θR := θR) (tL := tL) (tR := tR)
    (O₁' := fun _ => C.G.O₁) (O₂' := O₂f) (P₁' := fun _ => C.G.P₁) (P₂' := fun _ => C.G.P₂)
    (by simp [GeomOppositeContacts.startOpen₁, rot2_zero])
    (by simp [GeomOppositeContacts.endBase, dm₂, dmFn_zero, rot2_zero])
    huc hvc hθL0 hθR0 hθLc hθRc htL0 htR0 htLc htRc hu_eq hv_eq
    rfl hO₂0 rfl rfl continuousAt_const hO₂c continuousAt_const continuousAt_const
  have hε_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hε_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 2 * C.G.r₁ * C.G.m₁ ∧ ε / C.G.r₁ < π :=
    ((continuousAt_id.eventually (gt_mem_nhds (mul_pos (mul_pos (by norm_num) C.G.r₁_pos) C.G.hm₁))).and
     ((continuousAt_id.div_const C.G.r₁).eventually (gt_mem_nhds (by simp [Real.pi_pos])))).filter_mono nhdsWithin_le_nhds
  have hang₂ := (dmFn_valid_angle_ev C.G.ha₂ C.G.hm₂ C.G.ham₂ C.G.hbal₂).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hslack : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |C.G.ℓ + ε| ≤ 1 :=
    (((continuousAt_const.add continuousAt_id).abs.eventually (gt_mem_nhds (by simpa using C.G.hℓ_slack))).mono
      fun _ h => h.le).filter_mono nhdsWithin_le_nhds
  have hD0_pos : 0 < dist2 (C.G.startOpen₁ 0) (C.G.endBase (dm₂ C.G) 0) := by
    simp [GeomOppositeContacts.startOpen₁, GeomOppositeContacts.endBase, dm₂, dmFn_zero, rot2_zero,
      dist2, Real.sqrt_sq C.G.hD.le, C.G.hD]
  have hNO₁c := continuousAt_normMap hD0_pos huc hvc (continuousAt_const (y := C.G.O₁))
  have hNO₂c := continuousAt_normMap hD0_pos huc hvc hO₂c
  have hNO₁0 : normMap (C.G.startOpen₁ 0) (C.G.endBase (dm₂ C.G) 0) C.G.O₁ = C.G.O₁ := by
    simp [GeomOppositeContacts.startOpen₁, GeomOppositeContacts.endBase, dm₂, dmFn_zero, rot2_zero,
      normMap_base_id C.G.hD]
  have hNO₂0 : normMap (C.G.startOpen₁ 0) (C.G.endBase (dm₂ C.G) 0) (O₂f 0) = C.G.O₂ := by
    simp [GeomOppositeContacts.startOpen₁, GeomOppositeContacts.endBase, dm₂, dmFn_zero, rot2_zero,
      hO₂0, normMap_base_id C.G.hD]
  have hcr₁_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |(normMap (C.G.startOpen₁ ε) (C.G.endBase (dm₂ C.G) ε) C.G.O₁).2| < C.G.r₁ :=
    (hNO₁c.snd.abs.eventually (gt_mem_nhds (show |(normMap (C.G.startOpen₁ 0) (C.G.endBase (dm₂ C.G) 0) C.G.O₁).2| < C.G.r₁ by
      rw [hNO₁0]; exact C.G.hO₁_cross))).filter_mono nhdsWithin_le_nhds
  have hcr₂_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |(normMap (C.G.startOpen₁ ε) (C.G.endBase (dm₂ C.G) ε) (O₂f ε)).2| < r₂f ε :=
    (((hr₂c.sub hNO₂c.snd.abs).eventually (lt_mem_nhds
      (show (0 : ℝ) < r₂f 0 - |(normMap (C.G.startOpen₁ 0) (C.G.endBase (dm₂ C.G) 0) (O₂f 0)).2| by
        rw [hr₂0, hNO₂0]; exact sub_pos.mpr C.G.hO₂_cross))).mono
      fun _ h => by have h' : (0 : ℝ) < _ - _ := h; linarith).filter_mono nhdsWithin_le_nhds
  filter_upwards [hglue, hε_pos, hε_small, hang₂, hslack,
    (dm₂_cost_eq_ev C.G).filter_mono nhdsWithin_le_nhds, hcr₁_ev, hcr₂_ev] with
    ε hg hε0 hεs ha2 hs hc2 hcr1 hcr2
  obtain ⟨hD, hdx, hP1y, hP2y, hspin, hspmid, hspout, hO12, hax1, hax2, hasm⟩ := hg
  refine ⟨hD, ?_⟩
  set uε := C.G.startOpen₁ ε
  set vε := C.G.endBase (dm₂ C.G) ε
  set ψN := normAngle uε vε
  set tN := normTrans uε vε
  set φ' := C.G.φ - ψN
  have hu₂_lt : u₂ ε < π := by dsimp only [u₂, dm₂]; linarith [ha2.2, C.G.ha₂]
  have hr₂_p : 0 < r₂f ε := rGeom_pos C.G_h₂_pos one_pos ha2.1 hu₂_lt
  have ha₂_p : 0 < a₂f ε := aGeom_pos C.G_h₂_pos one_pos ha2.1 hu₂_lt
  have ham₂' : a₂f ε + u₂ ε < π := aGeom_add_lt_pi C.G_h₂_pos one_pos ha2.1 hu₂_lt
  set O₁N := normMap uε vε C.G.O₁
  set O₂N := normMap uε vε (O₂f ε)
  set P₁N := normMap uε vε C.G.P₁
  set P₂N := normMap uε vε C.G.P₂
  have hL_eq : ∀ w : ℝ × ℝ,
      rigidCS (cos (-ψN + θL ε)) (sin (-ψN + θL ε))
        (tN.1 + cos (-ψN) * (tL ε).1 - sin (-ψN) * (tL ε).2,
         tN.2 + sin (-ψN) * (tL ε).1 + cos (-ψN) * (tL ε).2) w =
      normMap uε vε (rotAround C.G.O₁ (θL ε) w) := fun w => by
    rw [← rigidCS_comp_angle, ← rotAround_eq_rigidCS, ← normMap_eq_rigidCS_angle hD hdx]
  have hR_eq : ∀ w : ℝ × ℝ,
      rigidCS (cos (-ψN + θR ε)) (sin (-ψN + θR ε))
        (tN.1 + cos (-ψN) * (tR ε).1 - sin (-ψN) * (tR ε).2,
         tN.2 + sin (-ψN) * (tR ε).1 + cos (-ψN) * (tR ε).2) w =
      normMap uε vε (rotAround C.G.P₂ (θR ε) w) := fun w => by
    rw [← rigidCS_comp_angle, ← rotAround_eq_rigidCS, ← normMap_eq_rigidCS_angle hD hdx]
  have rot_polar_add : ∀ {O : ℝ × ℝ} {r α δ : ℝ},
      rotAround O δ (O.1 + r * cos α, O.2 + r * sin α) =
        (O.1 + (1 : ℝ) * r * cos (α + δ), O.2 + (1 : ℝ) * r * sin (α + δ)) := by
    intro O r α δ; simp only [rotAround, rot2, Real.cos_add, Real.sin_add]; ext <;> ring
  set PinN := normMap uε vε (rotAround C.G.O₁ (θL ε) (ofP (C.p_in true)))
  set QinN := normMap uε vε (rotAround C.G.O₁ (θL ε) (ofP (C.p_in false)))
  set PoutN := normMap uε vε (rotAround C.G.P₂ (θR ε) (ofP (C.p_out true)))
  have hPinN_rel : PinN = (O₁N.1 + C.G.r₁ * cos (φ' + C.G.a₁ + θL ε),
                           O₁N.2 + C.G.r₁ * sin (φ' + C.G.a₁ + θL ε)) := by
    have hraw : rotAround C.G.O₁ (θL ε) (ofP (C.p_in true)) =
        (C.G.O₁.1 + (1 : ℝ) * C.G.r₁ * cos (C.G.φ + C.G.a₁ + θL ε),
         C.G.O₁.2 + (1 : ℝ) * C.G.r₁ * sin (C.G.φ + C.G.a₁ + θL ε)) := by
      rw [C.G_P₁_eq_pin, C.G_P₁_rel₁]; exact rot_polar_add
    have h := normMap_polar (u := uε) (v := vε) (O := C.G.O₁) (r := C.G.r₁) (α := C.G.φ + C.G.a₁ + θL ε) (sgn := 1) hD hdx
    rw [← hraw] at h
    rw [show C.G.φ + C.G.a₁ + θL ε - ψN = φ' + C.G.a₁ + θL ε by dsimp only [φ']; ring] at h
    simpa only [one_mul] using h
  have hQinN_rel : QinN = (O₁N.1 + C.G.r₁ * cos (φ' - C.G.a₁ - 2 * C.G.m₁ + θL ε),
                           O₁N.2 + C.G.r₁ * sin (φ' - C.G.a₁ - 2 * C.G.m₁ + θL ε)) := by
    have hraw : rotAround C.G.O₁ (θL ε) (ofP (C.p_in false)) =
        (C.G.O₁.1 + (1 : ℝ) * C.G.r₁ * cos (C.G.φ - C.G.a₁ - 2 * C.G.m₁ + θL ε),
         C.G.O₁.2 + (1 : ℝ) * C.G.r₁ * sin (C.G.φ - C.G.a₁ - 2 * C.G.m₁ + θL ε)) := by
      rw [C.G_Qin₁_def]; exact rot_polar_add
    have h := normMap_polar (u := uε) (v := vε) (O := C.G.O₁) (r := C.G.r₁) (α := C.G.φ - C.G.a₁ - 2 * C.G.m₁ + θL ε) (sgn := 1) hD hdx
    rw [← hraw] at h
    rw [show C.G.φ - C.G.a₁ - 2 * C.G.m₁ + θL ε - ψN = φ' - C.G.a₁ - 2 * C.G.m₁ + θL ε by dsimp only [φ']; ring] at h
    simpa only [one_mul] using h
  have hP₁N_rel₁ : P₁N = (O₁N.1 + C.G.r₁ * cos (φ' + C.G.a₁), O₁N.2 + C.G.r₁ * sin (φ' + C.G.a₁)) := by
    have hraw : C.G.P₁ = (C.G.O₁.1 + (1 : ℝ) * C.G.r₁ * cos (C.G.φ + C.G.a₁),
                          C.G.O₁.2 + (1 : ℝ) * C.G.r₁ * sin (C.G.φ + C.G.a₁)) := by
      simpa only [one_mul] using C.G_P₁_rel₁
    have h := normMap_polar (u := uε) (v := vε) (O := C.G.O₁) (r := C.G.r₁) (α := C.G.φ + C.G.a₁) (sgn := 1) hD hdx
    rw [← hraw] at h
    rw [show C.G.φ + C.G.a₁ - ψN = φ' + C.G.a₁ by dsimp only [φ']; ring] at h
    simpa only [one_mul] using h
  have hP₂N_rel₁ : P₂N = (O₁N.1 + C.G.r₁ * cos (φ' - C.G.a₁), O₁N.2 + C.G.r₁ * sin (φ' - C.G.a₁)) := by
    have hraw : C.G.P₂ = (C.G.O₁.1 + (1 : ℝ) * C.G.r₁ * cos (C.G.φ - C.G.a₁),
                          C.G.O₁.2 + (1 : ℝ) * C.G.r₁ * sin (C.G.φ - C.G.a₁)) := by
      simpa only [one_mul] using C.G_P₂_rel₁
    have h := normMap_polar (u := uε) (v := vε) (O := C.G.O₁) (r := C.G.r₁) (α := C.G.φ - C.G.a₁) (sgn := 1) hD hdx
    rw [← hraw] at h
    rw [show C.G.φ - C.G.a₁ - ψN = φ' - C.G.a₁ by dsimp only [φ']; ring] at h
    simpa only [one_mul] using h
  have hP₂N_rel₂ : P₂N = (O₂N.1 - r₂f ε * cos (φ' + a₂f ε), O₂N.2 - r₂f ε * sin (φ' + a₂f ε)) := by
    have hP₂O : C.G.P₂ = ((O₂f ε).1 + (-1 : ℝ) * r₂f ε * cos (C.G.φ + a₂f ε),
                          (O₂f ε).2 + (-1 : ℝ) * r₂f ε * sin (C.G.φ + a₂f ε)) := by
      simp only [O₂f]; ext <;> dsimp <;> ring
    have h := normMap_polar (u := uε) (v := vε) (O := O₂f ε) (r := r₂f ε) (α := C.G.φ + a₂f ε) (sgn := -1) hD hdx
    rw [← hP₂O] at h
    rw [show C.G.φ + a₂f ε - ψN = φ' + a₂f ε by dsimp only [φ']; ring] at h
    have h' : P₂N = (O₂N.1 + (-1 : ℝ) * r₂f ε * cos (φ' + a₂f ε), O₂N.2 + (-1 : ℝ) * r₂f ε * sin (φ' + a₂f ε)) := h
    rw [h']; ext <;> dsimp <;> ring
  have hP₁N_rel₂ : P₁N = (O₂N.1 - r₂f ε * cos (φ' - a₂f ε), O₂N.2 - r₂f ε * sin (φ' - a₂f ε)) := by
    have hP₁_raw : C.G.P₁ = ((O₂f ε).1 + (-1 : ℝ) * r₂f ε * cos (C.G.φ - a₂f ε),
                              (O₂f ε).2 + (-1 : ℝ) * r₂f ε * sin (C.G.φ - a₂f ε)) := by
      have hp1 := P₁_from_P₂_circle (P₁ := C.G.P₁) (P₂ := C.G.P₂) (O₂' := O₂f ε) (r₂' := r₂f ε) (a₂' := a₂f ε) (k' := 1) (φ := C.G.φ)
        (by simp [GeomOppositeContacts.P₁, GeomOppositeContacts.P₂]; constructor <;> ring)
        (rGeom_mul_sin_a C.G_h₂_pos one_pos ha2.1 hu₂_lt) rfl
      rw [hp1]; ext <;> dsimp <;> ring
    have h := normMap_polar (u := uε) (v := vε) (O := O₂f ε) (r := r₂f ε) (α := C.G.φ - a₂f ε) (sgn := -1) hD hdx
    rw [← hP₁_raw] at h
    rw [show C.G.φ - a₂f ε - ψN = φ' - a₂f ε by dsimp only [φ']; ring] at h
    have h' : P₁N = (O₂N.1 + (-1 : ℝ) * r₂f ε * cos (φ' - a₂f ε), O₂N.2 + (-1 : ℝ) * r₂f ε * sin (φ' - a₂f ε)) := h
    rw [h']; ext <;> dsimp <;> ring
  have hPout_eq : rotAround C.G.P₂ (θR ε) (ofP (C.p_out true)) =
      ((O₂f ε).1 + (-1 : ℝ) * r₂f ε * cos (C.G.φ - a₂f ε - 2 * u₂ ε),
       (O₂f ε).2 + (-1 : ℝ) * r₂f ε * sin (C.G.φ - a₂f ε - 2 * u₂ ε)) := by
    rw [C.G_Pout₂_from_P₂]
    have h := rotated_Pout₂_on_circle (P₂ := C.G.P₂) (P₂' := C.G.P₂) (O₂' := O₂f ε)
      (h₂ := C.G.h₂) (k' := 1) (m₂ := C.G.m₂) (δ := dm₂ C.G ε) (r₂' := r₂f ε) (a₂' := a₂f ε) (φ := C.G.φ)
      C.G_h₂_pos one_pos ha2.1 hu₂_lt rfl rfl rfl
    have h' : rotAround C.G.P₂ (θR ε) (C.G.P₂.1 - 2 * C.G.h₂ * sin (C.G.φ - C.G.m₂),
        C.G.P₂.2 + 2 * C.G.h₂ * cos (C.G.φ - C.G.m₂)) =
        ((O₂f ε).1 - r₂f ε * cos (C.G.φ - a₂f ε - 2 * u₂ ε),
         (O₂f ε).2 - r₂f ε * sin (C.G.φ - a₂f ε - 2 * u₂ ε)) := by
      simpa [transBy, θR, u₂] using h
    rw [h']; ext <;> dsimp <;> ring
  have hPoutN_rel : PoutN = (O₂N.1 - r₂f ε * cos (φ' - a₂f ε - 2 * u₂ ε),
                             O₂N.2 - r₂f ε * sin (φ' - a₂f ε - 2 * u₂ ε)) := by
    have h := normMap_polar (u := uε) (v := vε) (O := O₂f ε) (r := r₂f ε) (α := C.G.φ - a₂f ε - 2 * u₂ ε) (sgn := -1) hD hdx
    rw [← hPout_eq] at h
    rw [show C.G.φ - a₂f ε - 2 * u₂ ε - ψN = φ' - a₂f ε - 2 * u₂ ε by dsimp only [φ']; ring] at h
    have h' : PoutN = (O₂N.1 + (-1 : ℝ) * r₂f ε * cos (φ' - a₂f ε - 2 * u₂ ε), O₂N.2 + (-1 : ℝ) * r₂f ε * sin (φ' - a₂f ε - 2 * u₂ ε)) := h
    rw [h']; ext <;> dsimp <;> ring
  have hPiny : 0 < PinN.2 := by
    have h1 : 0 < (rigidCS (cos (-ψN + θL ε)) (sin (-ψN + θL ε))
      (tN.1 + cos (-ψN) * (tL ε).1 - sin (-ψN) * (tL ε).2,
       tN.2 + sin (-ψN) * (tL ε).1 + cos (-ψN) * (tL ε).2) (ofP (C.p_in true))).2 := hspin.1
    rwa [hL_eq] at h1
  have hQiny : QinN.2 < 0 := by
    have h2 : (rigidCS (cos (-ψN + θL ε)) (sin (-ψN + θL ε))
      (tN.1 + cos (-ψN) * (tL ε).1 - sin (-ψN) * (tL ε).2,
       tN.2 + sin (-ψN) * (tL ε).1 + cos (-ψN) * (tL ε).2) (ofP (C.p_in false))).2 < 0 := hspin.2
    rwa [hL_eq] at h2
  have hPouty : 0 < PoutN.2 := by
    have h1 : 0 < (rigidCS (cos (-ψN + θR ε)) (sin (-ψN + θR ε))
      (tN.1 + cos (-ψN) * (tR ε).1 - sin (-ψN) * (tR ε).2,
       tN.2 + sin (-ψN) * (tR ε).1 + cos (-ψN) * (tR ε).2) (ofP (C.p_out true))).2 := hspout.1
    rwa [hR_eq] at h1
  let d₁ := mkDiskLeftOpen O₁N C.G.r₁ φ' C.G.a₁ C.G.m₁ ε PinN QinN P₁N P₂N
    C.G.r₁_pos hcr1 C.G.ha₁ C.G.hm₁ C.G.ham₁ hε0 hεs.1 hεs.2
    hPinN_rel hQinN_rel hP₁N_rel₁ hP₂N_rel₁ hPiny hQiny hP1y hP2y
  let d₂ := mkDiskRight O₂N (r₂f ε) φ' (a₂f ε) (u₂ ε) P₁N P₂N PoutN
    hr₂_p hcr2 ha₂_p ha2.1 ham₂' hP₁N_rel₂ hP₂N_rel₂ hPoutN_rel hP1y hP2y hPouty
  have hp_in_eq : (fun i => toP (rigidCS (cos (-ψN + θL ε)) (sin (-ψN + θL ε))
      (tN.1 + cos (-ψN) * (tL ε).1 - sin (-ψN) * (tL ε).2,
       tN.2 + sin (-ψN) * (tL ε).1 + cos (-ψN) * (tL ε).2) (ofP (C.p_in i)))) =
      (fun i : Bool => if i then toP PinN else toP QinN) := by
    funext i; cases i <;> (simp only [Bool.false_eq_true, ite_false, ite_true]; rw [hL_eq])
  have hp_out_eq : (fun i => toP (rigidCS (cos (-ψN + θR ε)) (sin (-ψN + θR ε))
      (tN.1 + cos (-ψN) * (tR ε).1 - sin (-ψN) * (tR ε).2,
       tN.2 + sin (-ψN) * (tR ε).1 + cos (-ψN) * (tR ε).2) (ofP (C.p_out i)))) =
      (fun i : Bool => if i then toP PoutN else toP P₂N) := by
    funext i; cases i
    · simp only [Bool.false_eq_true, ite_false]; rw [hR_eq, C.G_P₂_eq_pout]; simp [rotAround, rot2, P₂N]
    · simp only [ite_true]; rw [hR_eq]
  have hrun : StrictRun 0 (C.pre ++ [d₁.cost, d₂.cost] ++ C.post) (dist2 uε vε) := by
    have hcast : ∀ {p₁ p₁' q₁ q₁' : Sites} (h1 : p₁' = p₁) (h2 : q₁' = q₁)
        (a : DiskData p₁ (fun i : Bool => if i then toP P₁N else toP P₂N))
        (b : DiskData (fun i : Bool => if i then toP P₁N else toP P₂N) q₁)
        (ha : a.x = O₁N.1) (hb : b.x = O₂N.1),
        (∀ (a' : DiskData p₁' (fun i : Bool => if i then toP P₁N else toP P₂N))
           (b' : DiskData (fun i : Bool => if i then toP P₁N else toP P₂N) q₁'),
          a'.x = O₁N.1 → b'.x = O₂N.1 → StrictRun 0 (C.pre ++ [a'.cost, b'.cost] ++ C.post) (dist2 uε vε)) →
        StrictRun 0 (C.pre ++ [a.cost, b.cost] ++ C.post) (dist2 uε vε) := by
      intro _ _ _ _ h1 h2 a b ha hb hf; subst h1; subst h2; exact hf a b ha hb
    exact hcast hp_in_eq hp_out_eq d₁ d₂ rfl rfl hasm
  have hr1_eq := mkDiskLeftOpen_cost_rail C.G.r₁_pos hcr1 C.G.ha₁ C.G.hm₁ C.G.ham₁ hε0 hεs.1 hεs.2
    hPinN_rel hQinN_rel hP₁N_rel₁ hP₂N_rel₁ hPiny hQiny hP1y hP2y
  have hr2_eq := mkDiskRight_cost_rail hr₂_p hcr2 ha₂_p ha2.1 ham₂' hP₁N_rel₂ hP₂N_rel₂ hPoutN_rel hP1y hP2y hPouty
  have hm2_val : r₂f ε * u₂ ε = C.G.r₂ * C.G.m₂ - ε := by
    change rGeom C.G.h₂ 1 (C.G.m₂ + dm₂ C.G ε) * (C.G.m₂ + dm₂ C.G ε) = _
    rw [rGeom_mul_u_eq_meanCostFn, show C.G.h₂ = hGeom C.G.a₂ C.G.m₂ from rfl, hc2, C.G_meanCost₂_zero]
  have hg1_val : d₁.cost.gate = 2 := by
    simp only [d₁, DiskData.cost, toll_toP_pair, P₁N, P₂N]
    rw [dist2_normMap hD]
    unfold dist2 GeomOppositeContacts.P₁ GeomOppositeContacts.P₂
    have hsq : ((C.G.Mg.1 + sin C.G.φ) - (C.G.Mg.1 - sin C.G.φ)) ^ 2 +
        ((C.G.Mg.2 - cos C.G.φ) - (C.G.Mg.2 + cos C.G.φ)) ^ 2 = 2 ^ 2 := by
      linear_combination 4 * Real.sin_sq_add_cos_sq C.G.φ
    rw [hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hg2_val : d₂.cost.gate = 2 * C.G.h₂ := by
    simp only [d₂, DiskData.cost, toll_toP_pair, PoutN, P₂N]
    rw [dist2_normMap hD]
    have hro := dist2_rotAround C.G.P₂ (θR ε) (ofP (C.p_out true)) C.G.P₂
    have hfix : rotAround C.G.P₂ (θR ε) C.G.P₂ = C.G.P₂ := by simp [rotAround, rot2]
    rw [show dist2 (rotAround C.G.P₂ (θR ε) (ofP (C.p_out true))) C.G.P₂ =
        dist2 (rotAround C.G.P₂ (θR ε) (ofP (C.p_out true))) (rotAround C.G.P₂ (θR ε) C.G.P₂) by rw [hfix],
      hro, ← C.G_P₂_eq_pout]
    exact C.G_out₂_toll
  have hb₁ : C.G.r₁ * C.G.m₁ = C.G.ℓ_in₁ - C.G.ℓ := C.G.hbal₁_eq
  have hb₂ : C.G.r₂ * C.G.m₂ = C.G.ℓ_out₂ - C.G.ℓ := C.G.hbal₂_eq
  have hr1_t : d₁.cost.rail true = ε := hr1_eq.1
  have hr1_f : d₁.cost.rail false = 2 * (C.G.r₁ * C.G.m₁) - ε := hr1_eq.2
  have hr2_t : d₂.cost.rail true = 2 * (r₂f ε * u₂ ε) := hr2_eq.1
  have hr2_f : d₂.cost.rail false = 0 := hr2_eq.2
  have hprice := price_varied_eq_exact
    (pre := C.pre) (post := C.post) (s₁ := C.s₁₀) (s₂ := C.s₂₀) (s₁' := d₁.cost) (s₂' := d₂.cost)
    (S_pre := C.S_pre) (S₀ := C.S₀) (ℓ_in₁ := C.G.ℓ_in₁) (ℓ := C.G.ℓ) (ℓ' := C.G.ℓ + ε)
    (ℓ_out₂ := C.G.ℓ_out₂) (M₁ := C.G.r₁ * C.G.m₁) (M₂ := C.G.r₂ * C.G.m₂)
    (ΔS₁ := 0) (ΔS := -ε)
    C.hpre_lab_t C.hpre_lab_f hb₁ hb₂ rfl C.G.hℓ_slack
    (by simp [s₂₀]; exact abs_le.mpr ⟨(abs_le.mp C.G.hℓ_out₂).1, (abs_le.mp C.G.hℓ_out₂).2⟩)
    rfl rfl rfl rfl C.hprice₀
    (by rw [hr1_t]; linarith [hb₁])
    (by rw [hr1_f]; linarith [hb₁])
    (by rw [hg1_val]; linarith)
    (by rw [hr2_t, hm2_val]; linarith [hb₂])
    (by rw [hr2_f]; linarith [hb₂])
    (by rw [hg2_val]; rfl)
  refine ⟨C.pre ++ [d₁.cost, d₂.cost] ++ C.post, hrun, by simp [xs₀], ?_, ?_, ?_⟩
  · linarith
  · simp [List.append_assoc]
  · simp [List.append_assoc]

/-! ### 变分 4：单侧开轨 `open₂`（`ε > 0`，左盘沿 `dm₁ G`，右盘下轨开至 `ε`） -/

theorem open₂_variation_valid_ev :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      let D' := C.G.D_open₂ (dm₁ C.G) ε
      0 < D' ∧
      ∃ ys : List Step, StrictRun 0 ys D' ∧ ys.length = C.xs₀.length ∧
        price ys = C.S₀ - ε ∧
        ys.take C.pre.length = C.pre ∧
        ys.drop (C.pre.length + 2) = C.post := by
  let u₁ : ℝ → ℝ := fun ε => C.G.m₁ + dm₁ C.G ε
  let r₁f : ℝ → ℝ := fun ε => rGeom C.G.h₁ 1 (u₁ ε)
  let a₁f : ℝ → ℝ := fun ε => aGeom C.G.h₁ 1 (u₁ ε)
  let O₁f : ℝ → ℝ × ℝ := fun ε => (C.G.P₁.1 - r₁f ε * cos (C.G.φ + a₁f ε), C.G.P₁.2 - r₁f ε * sin (C.G.φ + a₁f ε))
  let θL : ℝ → ℝ := fun ε => -dm₁ C.G ε
  let θR : ℝ → ℝ := fun ε => ε / C.G.r₂
  let tL : ℝ → ℝ × ℝ := fun ε => (C.G.P₁.1 - cos (θL ε) * C.G.P₁.1 + sin (θL ε) * C.G.P₁.2,
                                  C.G.P₁.2 - sin (θL ε) * C.G.P₁.1 - cos (θL ε) * C.G.P₁.2)
  let tR : ℝ → ℝ × ℝ := fun ε => (C.G.O₂.1 - cos (θR ε) * C.G.O₂.1 + sin (θR ε) * C.G.O₂.2,
                                  C.G.O₂.2 - sin (θR ε) * C.G.O₂.1 - cos (θR ε) * C.G.O₂.2)
  have hu₁0 : u₁ 0 = C.G.m₁ := by simp [u₁, dm₁, dmFn_zero]
  have hu₁c : ContinuousAt u₁ 0 := continuousAt_const.add (dmFn_continuousAt_zero C.G.ha₁ C.G.hm₁ C.G.ham₁ C.G.hbal₁)
  have hθL0 : θL 0 = 0 := by simp [θL, dm₁, dmFn_zero]
  have hθR0 : θR 0 = 0 := by simp [θR]
  have hθLc : ContinuousAt θL 0 := (dmFn_continuousAt_zero C.G.ha₁ C.G.hm₁ C.G.ham₁ C.G.hbal₁).neg
  have hθRc : ContinuousAt θR 0 := continuousAt_id.div_const C.G.r₂
  have htL0 : tL 0 = (0, 0) := by simp [tL, hθL0]
  have htR0 : tR 0 = (0, 0) := by simp [tR, hθR0]
  have htLc : ContinuousAt tL 0 :=
    ((continuousAt_const.sub ((Real.continuous_cos.continuousAt.comp hθLc).mul continuousAt_const)).add
      ((Real.continuous_sin.continuousAt.comp hθLc).mul continuousAt_const)).prodMk
    ((continuousAt_const.sub ((Real.continuous_sin.continuousAt.comp hθLc).mul continuousAt_const)).sub
      ((Real.continuous_cos.continuousAt.comp hθLc).mul continuousAt_const))
  have htRc : ContinuousAt tR 0 :=
    ((continuousAt_const.sub ((Real.continuous_cos.continuousAt.comp hθRc).mul continuousAt_const)).add
      ((Real.continuous_sin.continuousAt.comp hθRc).mul continuousAt_const)).prodMk
    ((continuousAt_const.sub ((Real.continuous_sin.continuousAt.comp hθRc).mul continuousAt_const)).sub
      ((Real.continuous_cos.continuousAt.comp hθRc).mul continuousAt_const))
  have hr₁0 : r₁f 0 = C.G.r₁ := by simp [r₁f, hu₁0]; exact rGeom_at_hGeom C.G.ha₁ C.G.hm₁ C.G.ham₁
  have ha₁0 : a₁f 0 = C.G.a₁ := by simp [a₁f, hu₁0]; exact aGeom_at_hGeom C.G.ha₁ C.G.hm₁ C.G.ham₁
  have hO₁0 : O₁f 0 = C.G.O₁ := by simp only [O₁f, hr₁0, ha₁0, C.G_P₁_rel₁]; ext <;> dsimp <;> ring
  have hr₁c : ContinuousAt r₁f 0 :=
    continuousAt_rGeom (by rw [hu₁0]; exact C.G.hm₁) (by rw [hu₁0]; linarith [C.G.ha₁, C.G.ham₁]) continuousAt_const hu₁c
  have ha₁c : ContinuousAt a₁f 0 :=
    continuousAt_aGeom C.G_h₁_pos one_pos (by rw [hu₁0]; exact C.G.hm₁) (by rw [hu₁0]; linarith [C.G.ha₁, C.G.ham₁]) continuousAt_const hu₁c
  have hO₁c : ContinuousAt O₁f 0 :=
    (continuousAt_const.sub (hr₁c.mul (Real.continuous_cos.continuousAt.comp (continuousAt_const.add ha₁c)))).prodMk
    (continuousAt_const.sub (hr₁c.mul (Real.continuous_sin.continuousAt.comp (continuousAt_const.add ha₁c))))
  have hu_eq : ∀ ε, rigidCS (cos (θL ε)) (sin (θL ε)) (tL ε) (0, 0) = C.G.startBase (dm₁ C.G) ε := by
    intro ε; simp only [rigidCS, tL, θL, GeomOppositeContacts.startBase, rot2]; ext <;> ring
  have hv_eq : ∀ ε, rigidCS (cos (θR ε)) (sin (θR ε)) (tR ε) (C.G.D, 0) = C.G.endOpen₂ ε := by
    intro ε; simp only [rigidCS, tR, θR, GeomOppositeContacts.endOpen₂, rot2]; ext <;> ring
  have huc : ContinuousAt (C.G.startBase (dm₁ C.G)) 0 := by
    have heq : C.G.startBase (dm₁ C.G) = fun ε => tL ε := funext fun ε => by simp [← hu_eq ε, rigidCS]
    rw [heq]; exact htLc
  have hvc : ContinuousAt C.G.endOpen₂ 0 := by
    have heq : C.G.endOpen₂ = fun ε => rigidCS (cos (θR ε)) (sin (θR ε)) (tR ε) (C.G.D, 0) := funext fun ε => (hv_eq ε).symm
    rw [heq]
    have hcR := Real.continuous_cos.continuousAt.comp hθRc
    have hsR := Real.continuous_sin.continuousAt.comp hθRc
    exact ((htRc.fst.add (hcR.mul continuousAt_const)).sub (hsR.mul continuousAt_const)).prodMk
      ((htRc.snd.add (hsR.mul continuousAt_const)).add (hcR.mul continuousAt_const))
  have hglue := C.norm_rigid_assemble_ev (l := 𝓝[>] (0 : ℝ)) nhdsWithin_le_nhds
    (u := C.G.startBase (dm₁ C.G)) (v := C.G.endOpen₂)
    (θL := θL) (θR := θR) (tL := tL) (tR := tR)
    (O₁' := O₁f) (O₂' := fun _ => C.G.O₂) (P₁' := fun _ => C.G.P₁) (P₂' := fun _ => C.G.P₂)
    (by simp [GeomOppositeContacts.startBase, dm₁, dmFn_zero, rot2_zero])
    (by simp [GeomOppositeContacts.endOpen₂, rot2_zero])
    huc hvc hθL0 hθR0 hθLc hθRc htL0 htR0 htLc htRc hu_eq hv_eq
    hO₁0 rfl rfl rfl hO₁c continuousAt_const continuousAt_const continuousAt_const
  have hε_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hε_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 2 * C.G.r₂ * C.G.m₂ ∧ ε / C.G.r₂ < π :=
    ((continuousAt_id.eventually (gt_mem_nhds (mul_pos (mul_pos (by norm_num) C.G.r₂_pos) C.G.hm₂))).and
     ((continuousAt_id.div_const C.G.r₂).eventually (gt_mem_nhds (by simp [Real.pi_pos])))).filter_mono nhdsWithin_le_nhds
  have hang₁ := (dmFn_valid_angle_ev C.G.ha₁ C.G.hm₁ C.G.ham₁ C.G.hbal₁).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hslack : ∀ᶠ ε in 𝓝[>] (0 : ℝ), |C.G.ℓ + ε| ≤ 1 :=
    (((continuousAt_const.add continuousAt_id).abs.eventually (gt_mem_nhds (by simpa using C.G.hℓ_slack))).mono
      fun _ h => h.le).filter_mono nhdsWithin_le_nhds
  have hD0_pos : 0 < dist2 (C.G.startBase (dm₁ C.G) 0) (C.G.endOpen₂ 0) := by
    simp [GeomOppositeContacts.startBase, GeomOppositeContacts.endOpen₂, dm₁, dmFn_zero, rot2_zero,
      dist2, Real.sqrt_sq C.G.hD.le, C.G.hD]
  have hNO₁c := continuousAt_normMap hD0_pos huc hvc hO₁c
  have hNO₂c := continuousAt_normMap hD0_pos huc hvc (continuousAt_const (y := C.G.O₂))
  have hNO₁0 : normMap (C.G.startBase (dm₁ C.G) 0) (C.G.endOpen₂ 0) (O₁f 0) = C.G.O₁ := by
    simp [GeomOppositeContacts.startBase, GeomOppositeContacts.endOpen₂, dm₁, dmFn_zero, rot2_zero,
      hO₁0, normMap_base_id C.G.hD]
  have hNO₂0 : normMap (C.G.startBase (dm₁ C.G) 0) (C.G.endOpen₂ 0) C.G.O₂ = C.G.O₂ := by
    simp [GeomOppositeContacts.startBase, GeomOppositeContacts.endOpen₂, dm₁, dmFn_zero, rot2_zero,
      normMap_base_id C.G.hD]
  have hcr₁_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |(normMap (C.G.startBase (dm₁ C.G) ε) (C.G.endOpen₂ ε) (O₁f ε)).2| < r₁f ε :=
    (((hr₁c.sub hNO₁c.snd.abs).eventually (lt_mem_nhds
      (show (0 : ℝ) < r₁f 0 - |(normMap (C.G.startBase (dm₁ C.G) 0) (C.G.endOpen₂ 0) (O₁f 0)).2| by
        rw [hr₁0, hNO₁0]; exact sub_pos.mpr C.G.hO₁_cross))).mono
      fun _ h => by have h' : (0 : ℝ) < _ - _ := h; linarith).filter_mono nhdsWithin_le_nhds
  have hcr₂_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      |(normMap (C.G.startBase (dm₁ C.G) ε) (C.G.endOpen₂ ε) C.G.O₂).2| < C.G.r₂ :=
    (hNO₂c.snd.abs.eventually (gt_mem_nhds (show |(normMap (C.G.startBase (dm₁ C.G) 0) (C.G.endOpen₂ 0) C.G.O₂).2| < C.G.r₂ by
      rw [hNO₂0]; exact C.G.hO₂_cross))).filter_mono nhdsWithin_le_nhds
  filter_upwards [hglue, hε_pos, hε_small, hang₁, hslack,
    (dm₁_cost_eq_ev C.G).filter_mono nhdsWithin_le_nhds, hcr₁_ev, hcr₂_ev] with
    ε hg hε0 hεs ha1 hs hc1 hcr1 hcr2
  obtain ⟨hD, hdx, hP1y, hP2y, hspin, hspmid, hspout, hO12, hax1, hax2, hasm⟩ := hg
  refine ⟨hD, ?_⟩
  set uε := C.G.startBase (dm₁ C.G) ε
  set vε := C.G.endOpen₂ ε
  set ψN := normAngle uε vε
  set tN := normTrans uε vε
  set φ' := C.G.φ - ψN
  have hu₁_lt : u₁ ε < π := by dsimp only [u₁, dm₁]; linarith [ha1.2, C.G.ha₁]
  have hr₁_p : 0 < r₁f ε := rGeom_pos C.G_h₁_pos one_pos ha1.1 hu₁_lt
  have ha₁_p : 0 < a₁f ε := aGeom_pos C.G_h₁_pos one_pos ha1.1 hu₁_lt
  have ham₁' : a₁f ε + u₁ ε < π := aGeom_add_lt_pi C.G_h₁_pos one_pos ha1.1 hu₁_lt
  set O₁N := normMap uε vε (O₁f ε)
  set O₂N := normMap uε vε C.G.O₂
  set P₁N := normMap uε vε C.G.P₁
  set P₂N := normMap uε vε C.G.P₂
  have hL_eq : ∀ w : ℝ × ℝ,
      rigidCS (cos (-ψN + θL ε)) (sin (-ψN + θL ε))
        (tN.1 + cos (-ψN) * (tL ε).1 - sin (-ψN) * (tL ε).2,
         tN.2 + sin (-ψN) * (tL ε).1 + cos (-ψN) * (tL ε).2) w =
      normMap uε vε (rotAround C.G.P₁ (θL ε) w) := fun w => by
    rw [← rigidCS_comp_angle, ← rotAround_eq_rigidCS, ← normMap_eq_rigidCS_angle hD hdx]
  have hR_eq : ∀ w : ℝ × ℝ,
      rigidCS (cos (-ψN + θR ε)) (sin (-ψN + θR ε))
        (tN.1 + cos (-ψN) * (tR ε).1 - sin (-ψN) * (tR ε).2,
         tN.2 + sin (-ψN) * (tR ε).1 + cos (-ψN) * (tR ε).2) w =
      normMap uε vε (rotAround C.G.O₂ (θR ε) w) := fun w => by
    rw [← rigidCS_comp_angle, ← rotAround_eq_rigidCS, ← normMap_eq_rigidCS_angle hD hdx]
  have rot_polar_sub : ∀ {O : ℝ × ℝ} {r α δ : ℝ},
      rotAround O δ (O.1 - r * cos α, O.2 - r * sin α) =
        (O.1 + (-1 : ℝ) * r * cos (α + δ), O.2 + (-1 : ℝ) * r * sin (α + δ)) := by
    intro O r α δ; simp only [rotAround, rot2, Real.cos_add, Real.sin_add]; ext <;> ring
  set QinN := normMap uε vε (rotAround C.G.P₁ (θL ε) (ofP (C.p_in false)))
  set PoutN := normMap uε vε (rotAround C.G.O₂ (θR ε) (ofP (C.p_out true)))
  set QoutN := normMap uε vε (rotAround C.G.O₂ (θR ε) (ofP (C.p_out false)))
  have hP₁N_rel₁ : P₁N = (O₁N.1 + r₁f ε * cos (φ' + a₁f ε), O₁N.2 + r₁f ε * sin (φ' + a₁f ε)) := by
    have hP₁O : C.G.P₁ = ((O₁f ε).1 + (1 : ℝ) * r₁f ε * cos (C.G.φ + a₁f ε),
                          (O₁f ε).2 + (1 : ℝ) * r₁f ε * sin (C.G.φ + a₁f ε)) := by
      simp only [O₁f]; ext <;> dsimp <;> ring
    have h := normMap_polar (u := uε) (v := vε) (O := O₁f ε) (r := r₁f ε) (α := C.G.φ + a₁f ε) (sgn := 1) hD hdx
    rw [← hP₁O] at h
    rw [show C.G.φ + a₁f ε - ψN = φ' + a₁f ε by dsimp only [φ']; ring] at h
    simpa only [one_mul] using h
  have hP₂N_rel₁ : P₂N = (O₁N.1 + r₁f ε * cos (φ' - a₁f ε), O₁N.2 + r₁f ε * sin (φ' - a₁f ε)) := by
    have hP₂_raw : C.G.P₂ = ((O₁f ε).1 + (1 : ℝ) * r₁f ε * cos (C.G.φ - a₁f ε),
                              (O₁f ε).2 + (1 : ℝ) * r₁f ε * sin (C.G.φ - a₁f ε)) := by
      have hp2 := P₂_from_P₁_circle (P₁ := C.G.P₁) (P₂ := C.G.P₂) (O₁' := O₁f ε) (r₁' := r₁f ε) (a₁' := a₁f ε) (k' := 1) (φ := C.G.φ)
        (by simp [GeomOppositeContacts.P₁, GeomOppositeContacts.P₂]; constructor <;> ring)
        (rGeom_mul_sin_a C.G_h₁_pos one_pos ha1.1 hu₁_lt) rfl
      simpa only [one_mul] using hp2
    have h := normMap_polar (u := uε) (v := vε) (O := O₁f ε) (r := r₁f ε) (α := C.G.φ - a₁f ε) (sgn := 1) hD hdx
    rw [← hP₂_raw] at h
    rw [show C.G.φ - a₁f ε - ψN = φ' - a₁f ε by dsimp only [φ']; ring] at h
    simpa only [one_mul] using h
  have hQin_eq : rotAround C.G.P₁ (θL ε) (ofP (C.p_in false)) =
      ((O₁f ε).1 + (1 : ℝ) * r₁f ε * cos (C.G.φ - a₁f ε - 2 * u₁ ε),
       (O₁f ε).2 + (1 : ℝ) * r₁f ε * sin (C.G.φ - a₁f ε - 2 * u₁ ε)) := by
    rw [C.G_Qin₁_from_P₁]
    have h := rotated_Qin₁_on_circle (P₁ := C.G.P₁) (P₁' := C.G.P₁) (O₁' := O₁f ε)
      (h₁ := C.G.h₁) (k' := 1) (m₁ := C.G.m₁) (δ := dm₁ C.G ε) (r₁' := r₁f ε) (a₁' := a₁f ε) (φ := C.G.φ)
      C.G_h₁_pos one_pos ha1.1 hu₁_lt rfl rfl rfl
    simpa [transBy, θL, u₁] using h
  have hQinN_rel : QinN = (O₁N.1 + r₁f ε * cos (φ' - a₁f ε - 2 * u₁ ε),
                           O₁N.2 + r₁f ε * sin (φ' - a₁f ε - 2 * u₁ ε)) := by
    have h := normMap_polar (u := uε) (v := vε) (O := O₁f ε) (r := r₁f ε) (α := C.G.φ - a₁f ε - 2 * u₁ ε) (sgn := 1) hD hdx
    rw [← hQin_eq] at h
    rw [show C.G.φ - a₁f ε - 2 * u₁ ε - ψN = φ' - a₁f ε - 2 * u₁ ε by dsimp only [φ']; ring] at h
    simpa only [one_mul] using h
  have hP₁N_rel₂ : P₁N = (O₂N.1 - C.G.r₂ * cos (φ' - C.G.a₂), O₂N.2 - C.G.r₂ * sin (φ' - C.G.a₂)) := by
    have hraw : C.G.P₁ = (C.G.O₂.1 + (-1 : ℝ) * C.G.r₂ * cos (C.G.φ - C.G.a₂),
                          C.G.O₂.2 + (-1 : ℝ) * C.G.r₂ * sin (C.G.φ - C.G.a₂)) := by
      rw [C.G_P₁_rel₂]; ext <;> dsimp <;> ring
    have h := normMap_polar (u := uε) (v := vε) (O := C.G.O₂) (r := C.G.r₂) (α := C.G.φ - C.G.a₂) (sgn := -1) hD hdx
    rw [← hraw] at h
    rw [show C.G.φ - C.G.a₂ - ψN = φ' - C.G.a₂ by dsimp only [φ']; ring] at h
    have h' : P₁N = (O₂N.1 + (-1 : ℝ) * C.G.r₂ * cos (φ' - C.G.a₂), O₂N.2 + (-1 : ℝ) * C.G.r₂ * sin (φ' - C.G.a₂)) := h
    rw [h']; ext <;> dsimp <;> ring
  have hP₂N_rel₂ : P₂N = (O₂N.1 - C.G.r₂ * cos (φ' + C.G.a₂), O₂N.2 - C.G.r₂ * sin (φ' + C.G.a₂)) := by
    have hraw : C.G.P₂ = (C.G.O₂.1 + (-1 : ℝ) * C.G.r₂ * cos (C.G.φ + C.G.a₂),
                          C.G.O₂.2 + (-1 : ℝ) * C.G.r₂ * sin (C.G.φ + C.G.a₂)) := by
      rw [C.G_P₂_rel₂]; ext <;> dsimp <;> ring
    have h := normMap_polar (u := uε) (v := vε) (O := C.G.O₂) (r := C.G.r₂) (α := C.G.φ + C.G.a₂) (sgn := -1) hD hdx
    rw [← hraw] at h
    rw [show C.G.φ + C.G.a₂ - ψN = φ' + C.G.a₂ by dsimp only [φ']; ring] at h
    have h' : P₂N = (O₂N.1 + (-1 : ℝ) * C.G.r₂ * cos (φ' + C.G.a₂), O₂N.2 + (-1 : ℝ) * C.G.r₂ * sin (φ' + C.G.a₂)) := h
    rw [h']; ext <;> dsimp <;> ring
  have hPoutN_rel : PoutN = (O₂N.1 - C.G.r₂ * cos (φ' - C.G.a₂ - 2 * C.G.m₂ + θR ε),
                             O₂N.2 - C.G.r₂ * sin (φ' - C.G.a₂ - 2 * C.G.m₂ + θR ε)) := by
    have hraw : rotAround C.G.O₂ (θR ε) (ofP (C.p_out true)) =
        (C.G.O₂.1 + (-1 : ℝ) * C.G.r₂ * cos (C.G.φ - C.G.a₂ - 2 * C.G.m₂ + θR ε),
         C.G.O₂.2 + (-1 : ℝ) * C.G.r₂ * sin (C.G.φ - C.G.a₂ - 2 * C.G.m₂ + θR ε)) := by
      rw [C.G_Pout₂_def]; exact rot_polar_sub
    have h := normMap_polar (u := uε) (v := vε) (O := C.G.O₂) (r := C.G.r₂) (α := C.G.φ - C.G.a₂ - 2 * C.G.m₂ + θR ε) (sgn := -1) hD hdx
    rw [← hraw] at h
    rw [show C.G.φ - C.G.a₂ - 2 * C.G.m₂ + θR ε - ψN = φ' - C.G.a₂ - 2 * C.G.m₂ + θR ε by dsimp only [φ']; ring] at h
    have h' : PoutN = (O₂N.1 + (-1 : ℝ) * C.G.r₂ * cos (φ' - C.G.a₂ - 2 * C.G.m₂ + θR ε), O₂N.2 + (-1 : ℝ) * C.G.r₂ * sin (φ' - C.G.a₂ - 2 * C.G.m₂ + θR ε)) := h
    rw [h']; ext <;> dsimp <;> ring
  have hQoutN_rel : QoutN = (O₂N.1 - C.G.r₂ * cos (φ' + C.G.a₂ + θR ε),
                             O₂N.2 - C.G.r₂ * sin (φ' + C.G.a₂ + θR ε)) := by
    have hraw : rotAround C.G.O₂ (θR ε) (ofP (C.p_out false)) =
        (C.G.O₂.1 + (-1 : ℝ) * C.G.r₂ * cos (C.G.φ + C.G.a₂ + θR ε),
         C.G.O₂.2 + (-1 : ℝ) * C.G.r₂ * sin (C.G.φ + C.G.a₂ + θR ε)) := by
      rw [C.G_P₂_eq_pout, C.G_P₂_rel₂]; exact rot_polar_sub
    have h := normMap_polar (u := uε) (v := vε) (O := C.G.O₂) (r := C.G.r₂) (α := C.G.φ + C.G.a₂ + θR ε) (sgn := -1) hD hdx
    rw [← hraw] at h
    rw [show C.G.φ + C.G.a₂ + θR ε - ψN = φ' + C.G.a₂ + θR ε by dsimp only [φ']; ring] at h
    have h' : QoutN = (O₂N.1 + (-1 : ℝ) * C.G.r₂ * cos (φ' + C.G.a₂ + θR ε), O₂N.2 + (-1 : ℝ) * C.G.r₂ * sin (φ' + C.G.a₂ + θR ε)) := h
    rw [h']; ext <;> dsimp <;> ring
  have hQiny : QinN.2 < 0 := by
    have h2 : (rigidCS (cos (-ψN + θL ε)) (sin (-ψN + θL ε))
      (tN.1 + cos (-ψN) * (tL ε).1 - sin (-ψN) * (tL ε).2,
       tN.2 + sin (-ψN) * (tL ε).1 + cos (-ψN) * (tL ε).2) (ofP (C.p_in false))).2 < 0 := hspin.2
    rwa [hL_eq] at h2
  have hPouty : 0 < PoutN.2 := by
    have h1 : 0 < (rigidCS (cos (-ψN + θR ε)) (sin (-ψN + θR ε))
      (tN.1 + cos (-ψN) * (tR ε).1 - sin (-ψN) * (tR ε).2,
       tN.2 + sin (-ψN) * (tR ε).1 + cos (-ψN) * (tR ε).2) (ofP (C.p_out true))).2 := hspout.1
    rwa [hR_eq] at h1
  have hQouty : QoutN.2 < 0 := by
    have h2 : (rigidCS (cos (-ψN + θR ε)) (sin (-ψN + θR ε))
      (tN.1 + cos (-ψN) * (tR ε).1 - sin (-ψN) * (tR ε).2,
       tN.2 + sin (-ψN) * (tR ε).1 + cos (-ψN) * (tR ε).2) (ofP (C.p_out false))).2 < 0 := hspout.2
    rwa [hR_eq] at h2
  let d₁ := mkDiskLeft O₁N (r₁f ε) φ' (a₁f ε) (u₁ ε) P₁N P₂N QinN
    hr₁_p hcr1 ha₁_p ha1.1 ham₁' hP₁N_rel₁ hP₂N_rel₁ hQinN_rel hP1y hP2y hQiny
  let d₂ := mkDiskRightOpen O₂N C.G.r₂ φ' C.G.a₂ C.G.m₂ ε P₁N P₂N PoutN QoutN
    C.G.r₂_pos hcr2 C.G.ha₂ C.G.hm₂ C.G.ham₂ hε0 hεs.1 hεs.2
    hP₁N_rel₂ hP₂N_rel₂ hPoutN_rel hQoutN_rel hP1y hP2y hPouty hQouty
  have hp_in_eq : (fun i => toP (rigidCS (cos (-ψN + θL ε)) (sin (-ψN + θL ε))
      (tN.1 + cos (-ψN) * (tL ε).1 - sin (-ψN) * (tL ε).2,
       tN.2 + sin (-ψN) * (tL ε).1 + cos (-ψN) * (tL ε).2) (ofP (C.p_in i)))) =
      (fun i : Bool => if i then toP P₁N else toP QinN) := by
    funext i; cases i
    · simp only [Bool.false_eq_true, ite_false]; rw [hL_eq]
    · simp only [ite_true]; rw [hL_eq, C.G_P₁_eq_pin]; simp [rotAround, rot2, P₁N]
  have hp_out_eq : (fun i => toP (rigidCS (cos (-ψN + θR ε)) (sin (-ψN + θR ε))
      (tN.1 + cos (-ψN) * (tR ε).1 - sin (-ψN) * (tR ε).2,
       tN.2 + sin (-ψN) * (tR ε).1 + cos (-ψN) * (tR ε).2) (ofP (C.p_out i)))) =
      (fun i : Bool => if i then toP PoutN else toP QoutN) := by
    funext i; cases i <;> (simp only [Bool.false_eq_true, ite_false, ite_true]; rw [hR_eq])
  have hrun : StrictRun 0 (C.pre ++ [d₁.cost, d₂.cost] ++ C.post) (dist2 uε vε) := by
    have hcast : ∀ {p₁ p₁' q₁ q₁' : Sites} (h1 : p₁' = p₁) (h2 : q₁' = q₁)
        (a : DiskData p₁ (fun i : Bool => if i then toP P₁N else toP P₂N))
        (b : DiskData (fun i : Bool => if i then toP P₁N else toP P₂N) q₁)
        (ha : a.x = O₁N.1) (hb : b.x = O₂N.1),
        (∀ (a' : DiskData p₁' (fun i : Bool => if i then toP P₁N else toP P₂N))
           (b' : DiskData (fun i : Bool => if i then toP P₁N else toP P₂N) q₁'),
          a'.x = O₁N.1 → b'.x = O₂N.1 → StrictRun 0 (C.pre ++ [a'.cost, b'.cost] ++ C.post) (dist2 uε vε)) →
        StrictRun 0 (C.pre ++ [a.cost, b.cost] ++ C.post) (dist2 uε vε) := by
      intro _ _ _ _ h1 h2 a b ha hb hf; subst h1; subst h2; exact hf a b ha hb
    exact hcast hp_in_eq hp_out_eq d₁ d₂ rfl rfl hasm
  have hr1_eq := mkDiskLeft_cost_rail hr₁_p hcr1 ha₁_p ha1.1 ham₁' hP₁N_rel₁ hP₂N_rel₁ hQinN_rel hP1y hP2y hQiny
  have hr2_eq := mkDiskRightOpen_cost_rail C.G.r₂_pos hcr2 C.G.ha₂ C.G.hm₂ C.G.ham₂ hε0 hεs.1 hεs.2
    hP₁N_rel₂ hP₂N_rel₂ hPoutN_rel hQoutN_rel hP1y hP2y hPouty hQouty
  have hm1_val : r₁f ε * u₁ ε = C.G.r₁ * C.G.m₁ - ε := by
    change rGeom C.G.h₁ 1 (C.G.m₁ + dm₁ C.G ε) * (C.G.m₁ + dm₁ C.G ε) = _
    rw [rGeom_mul_u_eq_meanCostFn, show C.G.h₁ = hGeom C.G.a₁ C.G.m₁ from rfl, hc1, C.G_meanCost₁_zero]
  have hg1_val : d₁.cost.gate = 2 := by
    simp only [d₁, DiskData.cost, toll_toP_pair, P₁N, P₂N]
    rw [dist2_normMap hD]
    unfold dist2 GeomOppositeContacts.P₁ GeomOppositeContacts.P₂
    have hsq : ((C.G.Mg.1 + sin C.G.φ) - (C.G.Mg.1 - sin C.G.φ)) ^ 2 +
        ((C.G.Mg.2 - cos C.G.φ) - (C.G.Mg.2 + cos C.G.φ)) ^ 2 = 2 ^ 2 := by
      linear_combination 4 * Real.sin_sq_add_cos_sq C.G.φ
    rw [hsq, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hg2_val : d₂.cost.gate = 2 * C.G.h₂ := by
    simp only [d₂, DiskData.cost, toll_toP_pair, PoutN, QoutN]
    rw [dist2_normMap hD, dist2_rotAround]; exact C.G_out₂_toll
  have hb₁ : C.G.r₁ * C.G.m₁ = C.G.ℓ_in₁ - C.G.ℓ := C.G.hbal₁_eq
  have hb₂ : C.G.r₂ * C.G.m₂ = C.G.ℓ_out₂ - C.G.ℓ := C.G.hbal₂_eq
  have hr1_t : d₁.cost.rail true = 0 := hr1_eq.1
  have hr1_f : d₁.cost.rail false = 2 * (r₁f ε * u₁ ε) := hr1_eq.2
  have hr2_t : d₂.cost.rail true = 2 * (C.G.r₂ * C.G.m₂) - ε := hr2_eq.1
  have hr2_f : d₂.cost.rail false = ε := hr2_eq.2
  have hprice := price_varied_eq_exact
    (pre := C.pre) (post := C.post) (s₁ := C.s₁₀) (s₂ := C.s₂₀) (s₁' := d₁.cost) (s₂' := d₂.cost)
    (S_pre := C.S_pre) (S₀ := C.S₀) (ℓ_in₁ := C.G.ℓ_in₁) (ℓ := C.G.ℓ) (ℓ' := C.G.ℓ + ε)
    (ℓ_out₂ := C.G.ℓ_out₂) (M₁ := C.G.r₁ * C.G.m₁) (M₂ := C.G.r₂ * C.G.m₂)
    (ΔS₁ := -ε) (ΔS := -ε)
    C.hpre_lab_t C.hpre_lab_f hb₁ hb₂ rfl C.G.hℓ_slack
    (by simp [s₂₀]; exact abs_le.mpr ⟨(abs_le.mp C.G.hℓ_out₂).1, (abs_le.mp C.G.hℓ_out₂).2⟩)
    rfl rfl rfl rfl C.hprice₀
    (by rw [hr1_t]; linarith [hb₁])
    (by rw [hr1_f, hm1_val]; linarith [hb₁])
    (by rw [hg1_val]; linarith)
    (by rw [hr2_t]; linarith [hb₂])
    (by rw [hr2_f]; linarith [hb₂])
    (by rw [hg2_val]; rfl)
  refine ⟨C.pre ++ [d₁.cost, d₂.cost] ++ C.post, hrun, by simp [xs₀], ?_, ?_, ?_⟩
  · linarith
  · simp [List.append_assoc]
  · simp [List.append_assoc]

/-! ## 第七部分：消除 `DT.Lean16E.opposite_contacts_local_max_impossible` 的全部四条极大值假设 -/

/-- **Lean17E 主定理**：
    对嵌入在真实 `DT.Ladder.StrictRun` 链中的异号双接触 `C : OppositeContactChain ρ`
    （满足原链极值比 `S₀ = ρ * G.D`），若原链在同长度 `StrictRun` 族内满足尺度不变极值性
    `∀ D ys, 0 < D → StrictRun 0 ys D → ys.length = C.xs₀.length → price ys ≤ ρ * D`，
    则四类局部合法变分（`base`, `k`, `open₁`, `open₂`）直接排出
    `DT.Lean16E.opposite_contacts_local_max_impossible` 的全部四条极大值前提，导出 `False`！ -/
theorem opposite_contacts_chain_max_impossible
    (hS₀ : C.S₀ = ρ * C.G.D)
    (hmax : ∀ {D : ℝ} {ys : List Step},
      0 < D → StrictRun 0 ys D → ys.length = C.xs₀.length → price ys ≤ ρ * D) :
    False := by
  have hmax_base : IsLocalMax
      (fun ε => (C.S₀ - 2 * ε) - ρ * C.G.D_base (dm₁ C.G) (dm₂ C.G) ε) 0 := by
    filter_upwards [C.base_variation_valid_ev] with ε ⟨hD, ys, hrun, hlen, hp, _, _⟩
    have hle := hmax hD hrun hlen
    have hD0 : C.G.D_base (dm₁ C.G) (dm₂ C.G) 0 = C.G.D := by
      simp [GeomOppositeContacts.D_base, GeomOppositeContacts.startBase,
        GeomOppositeContacts.endBase, dm₁, dm₂, dmFn_zero, rot2_zero,
        dist2, Real.sqrt_sq C.G.hD.le]
    rw [hD0]; linarith
  have hmax_k : IsLocalMax
      (fun ε => C.S₀ - ρ * C.G.D_k (km₁ C.G) (km₂ C.G) ε) 0 := by
    filter_upwards [C.k_variation_valid_ev] with ε ⟨hD, ys, hrun, hlen, hp, _, _⟩
    have hle := hmax hD hrun hlen
    have hD0 : C.G.D_k (km₁ C.G) (km₂ C.G) 0 = C.G.D := by
      simp [GeomOppositeContacts.D_k, GeomOppositeContacts.startK,
        GeomOppositeContacts.endK, km₁, km₂, kmFn_zero, rot2_zero,
        dist2, Real.sqrt_sq C.G.hD.le]
    rw [hD0]; linarith
  have hmax_open₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (C.S₀ - ε) - ρ * C.G.D_open₁ (dm₂ C.G) ε ≤ C.S₀ - ρ * C.G.D_open₁ (dm₂ C.G) 0 := by
    filter_upwards [C.open₁_variation_valid_ev] with ε ⟨hD, ys, hrun, hlen, hp, _, _⟩
    have hle := hmax hD hrun hlen
    have hD0 : C.G.D_open₁ (dm₂ C.G) 0 = C.G.D := by
      simp [GeomOppositeContacts.D_open₁, GeomOppositeContacts.startOpen₁,
        GeomOppositeContacts.endBase, dm₂, dmFn_zero, rot2_zero,
        dist2, Real.sqrt_sq C.G.hD.le]
    rw [hD0]; linarith
  have hmax_open₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (C.S₀ - ε) - ρ * C.G.D_open₂ (dm₁ C.G) ε ≤ C.S₀ - ρ * C.G.D_open₂ (dm₁ C.G) 0 := by
    filter_upwards [C.open₂_variation_valid_ev] with ε ⟨hD, ys, hrun, hlen, hp, _, _⟩
    have hle := hmax hD hrun hlen
    have hD0 : C.G.D_open₂ (dm₁ C.G) 0 = C.G.D := by
      simp [GeomOppositeContacts.D_open₂, GeomOppositeContacts.startBase,
        GeomOppositeContacts.endOpen₂, dm₁, dmFn_zero, rot2_zero,
        dist2, Real.sqrt_sq C.G.hD.le]
    rw [hD0]; linarith
  exact DT.Lean16E.opposite_contacts_local_max_impossible C.G hmax_base hmax_k hmax_open₁ hmax_open₂

end OppositeContactChain

/-! ## 第八部分：`#print axioms` 全量审计 -/

#print axioms normMap_left
#print axioms normMap_right
#print axioms dist2_normMap
#print axioms normMap_eq_rigidCS_angle
#print axioms rGeom_mul_sin_a
#print axioms rGeom_mul_sin_au
#print axioms rGeom_at_hGeom
#print axioms aGeom_at_hGeom
#print axioms lowerAngle_diff_eq_two_mul
#print axioms upperAngle_diff_eq_two_mul
#print axioms mkDiskLeft_cost_rail
#print axioms mkDiskRight_cost_rail
#print axioms mkDiskLeftOpen_cost_rail
#print axioms mkDiskRightOpen_cost_rail
#print axioms diskRigidMoveOfSign_cost
#print axioms OpenChain.rigidMove_prepend_ev
#print axioms OpenChain.rigidMove_tail_ev
#print axioms price_varied_eq_exact
#print axioms OppositeContactChain.norm_rigid_assemble_ev
#print axioms OppositeContactChain.base_variation_valid_ev
#print axioms OppositeContactChain.k_variation_valid_ev
#print axioms OppositeContactChain.open₁_variation_valid_ev
#print axioms OppositeContactChain.open₂_variation_valid_ev
#print axioms OppositeContactChain.opposite_contacts_chain_max_impossible

end DT.Lean17E
