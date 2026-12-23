import Combined
import R12I
import R12K

/-!
# Lean13C：右臂 `Window` → 左臂 `Window` 完整镜像构造、`Adjacent`/`LocalWalls` 转移、
`R12K` 双侧 `Barrier` 桥接与非对称网格 `T` 反例

本模块放于独立命名空间 `DT.WindowMirror`，严格无 `sorry`、`admit`、自定义 `axiom`、
`native_decide` 或 `unsafe`，且**不假设 `T : ℕ → Mesh` 镜面对称**，完成以下七部分形式化证明：

1. **镜像变换统一与共轭相似 `mirrorSimilar`**：
   严格统一 `CoverageLedger.yAxisMirror`、`Similar.mirrorX` 与 `GlobalEmptyCircle.mirrorX`；
   构造共轭相似 `mirrorSimilar S = M ∘ S ∘ M⁻¹` 并证明其与 `R12K.realSim` 精确对齐
   (`mirrorSimilar (realSim E k hk) = realSim (mirrorX E) k hk`)。
2. **右 `Window` → 左 `Window` 逐字段构造 (`mirrorWindow`)**：
   给定任意右臂 `R : Window K (right K) r m k T h`，仅假设 `K` 纵轴对称、标签差绝对值在
   `R.pool` 上镜像不变、以及**左臂镜像标签对具备 `Barrier T`**（绝不要求 `T` 本身镜面对称），
   逐字段构造实际左臂窗口 `Window K (left K) (mirror.f r) m k T h`（全部 18 个字段显式证明），
   并证明与 `Shell.shell`、`Shell.Repeat`、`CoverageLedger.ShellRealization` 精确兼容。
3. **`Adjacent`、`Six` 与 `LocalWalls` 全套镜像转移**：
   证明 `check_mirror`、`mirrorWindow_adjacent`、`mirrorWindow_six`、`encloses_mirror`、
   `pocket_mirror` 与 `mirrorWindow_localWalls`（其中 `LocalWalls` 甚至无需标签对称前提）。
4. **`Verify.Rail`（`Sweep`/`ArcData`/`Outer`）、`Verify.Passed` 与 `R12I.PocketPassed` 完整镜像不变性**：
   补齐 `CoverageLedger` 与 `R12I` 遗留的 `Rail`/`Passed`/`PocketPassed` 纵轴镜像不变性，
   构造广义 `LocalWallsPassed` 镜像转移定理。
5. **单侧归约至 `DT.sharp_adjacent` 与 `DT.sharp_six`**：
   证明 `sharp_adjacent_of_right`、`sharp_adjacent_of_right_odd` 与 `sharp_six_of_right_pocketPassed`，
   将 `Combined.sharp_adjacent` 中的双侧窗口、双侧 `LocalWalls`、双侧 `Adjacent` 严格归约为
   仅右臂窗口 + 双侧 `Barrier`。
6. **`R12K` 非对称重剖分网格 `T'` 上的具体双侧 `Barrier` 自动放电**：
   在 `R12K.RealConfigJointData` 上定义具体几何右臂扇形标签 `RealRightTag`，证明其对称性、
   `pool` 上对 `D.g` 的自相似封闭性 `keep`，以及对 `R12K` 从任意非对称初始网格构造出的**同一 `T'`**
   自动同时推出右臂 `Barrier T' x y` 与左臂 `Barrier T' (mirror.f x) (mirror.f y)`。
7. **正式 Lean 4 反例（必要性定理）**：
   - `counterexample_barrier_not_auto_mirrored`：构造 6 点严格镜面对称点集上的合法 `DT.Mesh`
     `twoSqMesh`（左右两共圆正方形取不同对角线），存在 `p, q ∈ right V` 使 `Barrier T p q` 成立，
     而 `¬ Barrier T (mirror.f p) (mirror.f q)`！严格证明在 `T` 未必镜面对称时，双侧 `Barrier`
     假设不可省略。
   - `counterexample_label_symmetry_needed`：证明缺少标签镜像差不变性时，`Check` 无法自动镜像转移。
-/

open Filter Topology Metric Set
open scoped RealInnerProductSpace Classical

namespace DT
namespace WindowMirror

noncomputable section

/-! ## 第一部分：纵轴镜像统一、半平面对应与共轭相似 `mirrorSimilar` -/

/-- 纵轴镜像 `(x, y) ↦ (-x, y)`，直接复用 `CoverageLedger.yAxisMirror`。 -/
abbrev mirror : Similar := CoverageLedger.yAxisMirror

theorem mirror_eq_similarMirrorX : mirror = Similar.mirrorX := by
  rfl

theorem mirror_f_eq_mirrorX (z : P) : mirror.f z = mirrorX z := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [mirror, CoverageLedger.yAxisMirror, Similar.f, flip, mirrorX]

theorem mirror_apply_zero (z : P) : mirror.f z 0 = -(z 0) := by
  rw [mirror_f_eq_mirrorX, mirrorX_apply_zero]

theorem mirror_apply_one (z : P) : mirror.f z 1 = z 1 := by
  rw [mirror_f_eq_mirrorX, mirrorX_apply_one]

theorem mirror_involutive (z : P) : mirror.f (mirror.f z) = z :=
  CoverageLedger.yAxisMirror_involutive z

theorem mirror_injective : Function.Injective mirror.f := by
  intro x y h
  have := congrArg mirror.f h
  rwa [mirror_involutive, mirror_involutive] at this

theorem mirror_dist (x y : P) : dist (mirror.f x) (mirror.f y) = dist x y :=
  CoverageLedger.yAxisMirror_dist x y

theorem mirror_zero : mirror.f 0 = 0 := by
  rw [mirror_f_eq_mirrorX, mirrorX_zero]

theorem mirror_norm (x : P) : ‖mirror.f x‖ = ‖x‖ := by
  rw [mirror_f_eq_mirrorX, mirrorX_norm]

theorem mirror_add (x y : P) : mirror.f (x + y) = mirror.f x + mirror.f y := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change mirror.f (x + y) 0 = (mirror.f x + mirror.f y) 0
    simp only [PiLp.add_apply, mirror_apply_zero]; ring
  · change mirror.f (x + y) 1 = (mirror.f x + mirror.f y) 1
    simp only [PiLp.add_apply, mirror_apply_one]

theorem mirror_sub (x y : P) : mirror.f (x - y) = mirror.f x - mirror.f y := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change mirror.f (x - y) 0 = (mirror.f x - mirror.f y) 0
    simp only [PiLp.sub_apply, mirror_apply_zero]; ring
  · change mirror.f (x - y) 1 = (mirror.f x - mirror.f y) 1
    simp only [PiLp.sub_apply, mirror_apply_one]

theorem mirror_smul (c : ℝ) (x : P) : mirror.f (c • x) = c • mirror.f x := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [mirror_apply_zero, mirror_apply_one]

theorem mirror_inner (x y : P) : ⟪mirror.f x, mirror.f y⟫ = ⟪x, y⟫ := by
  rw [dot2, dot2, mirror_apply_zero, mirror_apply_zero, mirror_apply_one, mirror_apply_one]
  ring

theorem mirror_inner_adj (x y : P) : ⟪x, mirror.f y⟫ = ⟪mirror.f x, y⟫ := by
  rw [dot2, dot2, mirror_apply_zero, mirror_apply_zero, mirror_apply_one, mirror_apply_one]
  ring

theorem mirror_image_involutive (A : Set P) : mirror.f '' (mirror.f '' A) = A := by
  ext z
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rwa [mirror_involutive]
  · intro hz
    exact ⟨mirror.f z, ⟨z, hz, rfl⟩, mirror_involutive z⟩

theorem mem_mirror_image_iff {A : Set P} {x : P} :
    x ∈ mirror.f '' A ↔ mirror.f x ∈ A := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [mirror_involutive]
  · intro hx
    exact ⟨mirror.f x, hx, mirror_involutive x⟩

theorem mirror_mem_right_of_left {K : Set P} (hK : ∀ z ∈ K, mirror.f z ∈ K)
    {x : P} (hx : x ∈ left K) : mirror.f x ∈ right K := by
  refine ⟨hK x hx.1, ?_⟩
  rw [mirror_apply_zero]
  linarith [hx.2]

theorem mirror_mem_left_of_right {K : Set P} (hK : ∀ z ∈ K, mirror.f z ∈ K)
    {x : P} (hx : x ∈ right K) : mirror.f x ∈ left K := by
  refine ⟨hK x hx.1, ?_⟩
  rw [mirror_apply_zero]
  linarith [hx.2]

theorem left_eq_mirror_image_right {K : Set P} (hK : ∀ z ∈ K, mirror.f z ∈ K) :
    left K = mirror.f '' right K := by
  ext x
  rw [mem_mirror_image_iff]
  constructor
  · exact mirror_mem_right_of_left hK
  · intro hx
    simpa [mirror_involutive] using mirror_mem_left_of_right hK hx

theorem right_eq_mirror_image_left {K : Set P} (hK : ∀ z ∈ K, mirror.f z ∈ K) :
    right K = mirror.f '' left K := by
  rw [left_eq_mirror_image_right hK, mirror_image_involutive]

theorem mirror_image_eq_self {K : Set P} (hK : ∀ z ∈ K, mirror.f z ∈ K) :
    mirror.f '' K = K := by
  ext x
  rw [mem_mirror_image_iff]
  exact ⟨fun hx => by simpa [mirror_involutive] using hK _ hx, hK x⟩

/-- 由奇标签 `h (mirror.f z) = -h z` 自动导出镜像标签差绝对值不变性。 -/
theorem abs_label_mirror_of_odd {h : P → ℝ} {A : Set P}
    (hodd : ∀ z ∈ A, h (mirror.f z) = -h z) :
    ∀ x ∈ A, ∀ y ∈ A, |h (mirror.f y) - h (mirror.f x)| = |h y - h x| := by
  intro x hx y hy
  rw [hodd y hy, hodd x hx, show -h y - -h x = -(h y - h x) by ring, abs_neg]

/-- 由广义反对称 `h (mirror.f z) = c - h z` 导出镜像标签差绝对值不变性。 -/
theorem abs_label_mirror_of_const_sub {h : P → ℝ} {A : Set P} {c : ℝ}
    (hsym : ∀ z ∈ A, h (mirror.f z) = c - h z) :
    ∀ x ∈ A, ∀ y ∈ A, |h (mirror.f y) - h (mirror.f x)| = |h y - h x| := by
  intro x hx y hy
  rw [hsym y hy, hsym x hx, show (c - h y) - (c - h x) = -(h y - h x) by ring, abs_neg]

/-- 相似变换在纵轴镜像下的共轭 `M ∘ S ∘ M⁻¹`。
    因 `(-1) * S.a * (-1) = S.a`、`1 * S.b * 1 = S.b`，缩放比 `k` 与符号 `(a, b)` 均精确不变，
    仅平移向量 `c` 变为 `mirror.f S.c`。 -/
def mirrorSimilar (S : Similar) : Similar where
  c := mirror.f S.c
  k := S.k
  a := S.a
  b := S.b
  pos := S.pos
  ax := S.ax
  byy := S.byy

theorem mirrorSimilar_f (S : Similar) (x : P) :
    (mirrorSimilar S).f (mirror.f x) = mirror.f (S.f x) := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change mirror.f S.c 0 + S.k * (S.a * mirror.f x 0) = mirror.f (S.f x) 0
    rw [mirror_apply_zero, mirror_apply_zero, mirror_apply_zero]
    simp only [Similar.f, flip, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ↓reduceIte]
    ring
  · change mirror.f S.c 1 + S.k * (S.b * mirror.f x 1) = mirror.f (S.f x) 1
    rw [mirror_apply_one, mirror_apply_one, mirror_apply_one]
    simp only [Similar.f, flip, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, one_ne_zero, ↓reduceIte]

theorem mirrorSimilar_f_conj (S : Similar) (x : P) :
    (mirrorSimilar S).f x = mirror.f (S.f (mirror.f x)) := by
  simpa [mirror_involutive] using mirrorSimilar_f S (mirror.f x)

theorem mirrorSimilar_k (S : Similar) : (mirrorSimilar S).k = S.k := rfl

theorem mirrorSimilar_involutive (S : Similar) : mirrorSimilar (mirrorSimilar S) = S := by
  cases S with
  | mk c k a b pos ax byy =>
    simp [mirrorSimilar, mirror_involutive]

/-- 与 `R12K.realSim` 精确对齐：`mirrorSimilar (realSim E k hk)` 正是以 `mirrorX E` 为锚点的左臂收缩相似。 -/
theorem mirrorSimilar_realSim (E : P) {k : ℝ} (hk : 0 < k) :
    mirrorSimilar (realSim E k hk) = realSim (mirrorX E) k hk := by
  have hc : mirror.f (E - k • conjY E) = mirrorX E - k • conjY (mirrorX E) := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change mirror.f (E - k • conjY E) 0 = (mirrorX E - k • conjY (mirrorX E)) 0
      rw [mirror_apply_zero, PiLp.sub_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, conjY_apply_zero, conjY_apply_zero, mirrorX_apply_zero]
      ring
    · change mirror.f (E - k • conjY E) 1 = (mirrorX E - k • conjY (mirrorX E)) 1
      rw [mirror_apply_one, PiLp.sub_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul, conjY_apply_one, conjY_apply_one, mirrorX_apply_one]
  unfold mirrorSimilar realSim
  congr 1

/-! ## 第二部分：右臂 `Window` → 左臂 `Window` 逐字段构造（不假设 `T` 镜面对称） -/

/-- `HasCopy` 在纵轴镜像下保持：同一模型集 `S` 与 `FourGuards S 0 1`，仅横坐标反射符号 `a ↦ -a`。 -/
theorem hasCopy_mirror {K S : Set P} {e : P} {m : ℝ}
    (hK : ∀ z ∈ K, mirror.f z ∈ K) (hc : HasCopy K S e m) :
    HasCopy K S (mirror.f e) m := by
  obtain ⟨a, b, ha, hb, hsub⟩ := hc
  refine ⟨-a, b, by linarith, hb, fun z hz => ?_⟩
  have hmem : mirror.f (e + m • flip a b z) ∈ K := hK _ (hsub z hz)
  have heq : mirror.f (e + m • flip a b z) = mirror.f e + m • flip (-a) b z := by
    apply PiLp.ext
    intro i
    fin_cases i
    · change mirror.f (e + m • flip a b z) 0 = (mirror.f e + m • flip (-a) b z) 0
      rw [mirror_add, mirror_smul, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul]
      simp only [mirror_apply_zero, flip, PiLp.toLp_apply, ↓reduceIte]
      ring
    · change mirror.f (e + m • flip a b z) 1 = (mirror.f e + m • flip (-a) b z) 1
      rw [mirror_add, mirror_smul, PiLp.add_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul]
      simp only [mirror_apply_one, flip, PiLp.toLp_apply, one_ne_zero, ↓reduceIte]
  rwa [heq] at hmem

/-- `Tail` 字段的完整镜像证明。 -/
theorem tail_mirror {K : Set P} {e : P} {m k : ℝ}
    (hK : ∀ z ∈ K, mirror.f z ∈ K) (t : Tail K e m k) :
    Tail K (mirror.f e) m k where
  mpos := t.mpos
  lo := t.lo
  hi := t.hi
  model := by
    obtain ⟨S, hfg, hcopy⟩ := t.model
    exact ⟨S, hfg, fun n => hasCopy_mirror hK (hcopy n)⟩

/-- `Band` 字段的完整镜像证明。 -/
theorem band_mirror {e : P} {m k : ℝ} {x : P} {i : ℕ}
    (hb : Band e m k x i) : Band (mirror.f e) m k (mirror.f x) i := by
  unfold Band at hb ⊢
  rwa [mirror_dist]

/-- **主构造定理（右 `Window` → 左 `Window` 逐字段构造）**：
    给定任意右臂窗口 `R : Window K (right K) r m k T h`，无需假设 `T` 镜面对称，
    仅要求：
    1. 构型点集纵轴对称：`hK : ∀ z ∈ K, mirror.f z ∈ K`；
    2. `R.pool` 上标签差绝对值镜像不变：`hpool`；
    3. 同一网格 `T` 在左臂镜像标签对上也具备 `Barrier T`：`hfanL`；
    即可逐字段构造实际的左臂窗口 `Window K (left K) (mirror.f r) m k T h`。 -/
def mirrorWindow
    {K : Set P} {r : P} {m k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (R : Window K (right K) r m k T h)
    (hK : ∀ z ∈ K, mirror.f z ∈ K)
    (hpool : ∀ x ∈ R.pool, ∀ y ∈ R.pool,
      |h (mirror.f y) - h (mirror.f x)| = |h y - h x|)
    (hfanL : ∀ x y, R.tag x y → Barrier T (mirror.f x) (mirror.f y)) :
    Window K (left K) (mirror.f r) m k T h where
  tail := tail_mirror hK R.tail
  level := fun i => mirror.f '' R.level i
  cover := by
    intro x hx
    rcases R.cover (mirror.f x) (mirror_mem_right_of_left hK hx) with hEq | ⟨i, hi⟩
    · left
      have := congrArg mirror.f hEq
      simpa [mirror_involutive] using this
    · right
      exact ⟨i, mirror.f x, hi, mirror_involutive x⟩
  band := by
    rintro i _ ⟨y, hy, rfl⟩
    exact band_mirror (R.band i y hy)
  S := mirrorSimilar R.S
  pool := mirror.f '' R.pool
  sub := by
    rintro _ ⟨y, hy, rfl⟩
    exact hK y (R.sub hy)
  copies := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mirrorSimilar_f]
    exact ⟨R.S.f y, R.copies y hy, rfl⟩
  inner := by
    rintro i hi _ ⟨y, hy, rfl⟩
    exact ⟨y, R.inner i hi hy, rfl⟩
  prev := by
    rintro i hi _ ⟨y, hy, rfl⟩
    obtain ⟨w, hw, hSw⟩ := R.prev i hi y hy
    refine ⟨mirror.f w, ⟨w, hw, rfl⟩, ?_⟩
    rw [mirrorSimilar_f, hSw]
  labels := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [mirrorSimilar_f, mirrorSimilar_f, mirrorSimilar_k]
    rw [hpool (R.S.f x) (R.copies x hx) (R.S.f y) (R.copies y hy)]
    rw [hpool x hx y hy]
    exact R.labels x hx y hy
  tag := fun x y => R.tag (mirror.f x) (mirror.f y)
  keep := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ htag
    rw [mirror_involutive, mirror_involutive] at htag
    rw [mirrorSimilar_f, mirrorSimilar_f, mirror_involutive, mirror_involutive]
    exact R.keep x hx y hy htag
  fan := by
    intro x y htag
    have hb := hfanL (mirror.f x) (mirror.f y) htag
    rwa [mirror_involutive, mirror_involutive] at hb
  frontSet := mirror.f '' R.frontSet
  first := by
    rintro _ ⟨y, hy, rfl⟩
    exact hK y (R.first hy)
  bodySet := mirror.f '' R.bodySet
  later := Set.image_mono R.later

/-- 当左端点以显式变量 `l` 给出且满足 `hl : l = mirror.f r` 时的便捷包装。 -/
def mirrorWindowAt
    {K : Set P} {l r : P} {m k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (hl : l = mirror.f r)
    (R : Window K (right K) r m k T h)
    (hK : ∀ z ∈ K, mirror.f z ∈ K)
    (hpool : ∀ x ∈ R.pool, ∀ y ∈ R.pool,
      |h (mirror.f y) - h (mirror.f x)| = |h y - h x|)
    (hfanL : ∀ x y, R.tag x y → Barrier T (mirror.f x) (mirror.f y)) :
    Window K (left K) l m k T h :=
  hl ▸ mirrorWindow R hK hpool hfanL

/-- 当 `h` 为奇函数 (`h (mirror.f z) = -h z`) 时的便捷构造。 -/
def mirrorWindowOfOdd
    {K : Set P} {r : P} {m k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (R : Window K (right K) r m k T h)
    (hK : ∀ z ∈ K, mirror.f z ∈ K)
    (hodd : ∀ z ∈ R.pool, h (mirror.f z) = -h z)
    (hfanL : ∀ x y, R.tag x y → Barrier T (mirror.f x) (mirror.f y)) :
    Window K (left K) (mirror.f r) m k T h :=
  mirrorWindow R hK (abs_label_mirror_of_odd hodd) hfanL

/-- `Shell.shell` 在纵轴镜像下精确等变。 -/
theorem shell_mirror {K : Set P} {r : P} {m k : ℝ}
    (hK : ∀ z ∈ K, mirror.f z ∈ K) (i : ℕ) :
    shell (left K) (mirror.f r) m k i = mirror.f '' shell (right K) r m k i := by
  ext x
  rw [mem_mirror_image_iff]
  unfold shell
  simp only [Set.mem_ofPred_eq]
  have hmem : x ∈ left K ↔ mirror.f x ∈ right K := by
    constructor
    · exact mirror_mem_right_of_left hK
    · intro hR; simpa [mirror_involutive] using mirror_mem_left_of_right hK hR
  have hd : dist x (mirror.f r) = dist (mirror.f x) r := by
    rw [← mirror_dist, mirror_involutive]
  rw [hmem, hd]

/-- `Shell.Repeat` 在纵轴镜像下精确保持（对应共轭相似 `mirrorSimilar g`）。 -/
theorem repeat_mirror {K pool : Set P} {r : P} {m : ℝ} {g : Similar}
    (hK : ∀ z ∈ K, mirror.f z ∈ K)
    (rep : Repeat (right K) pool r m g) :
    Repeat (left K) (mirror.f '' pool) (mirror.f r) m (mirrorSimilar g) where
  fixed := by
    rw [mirrorSimilar_f, rep.fixed]
  start := by
    intro p hp hnot
    have hpR : mirror.f p ∈ right K := mirror_mem_right_of_left hK hp
    have hnotR : mirror.f p ∉ pool := fun h => hnot ⟨mirror.f p, h, mirror_involutive p⟩
    have hd := rep.start (mirror.f p) hpR hnotR
    have hdist : dist p (mirror.f r) = dist (mirror.f p) r := by
      rw [← mirror_dist, mirror_involutive]
    rwa [hdist]
  preimage := by
    rintro _ ⟨p, hp, rfl⟩ hlt
    rw [mirror_dist] at hlt
    obtain ⟨q, hqR, hgq⟩ := rep.preimage p hp hlt
    refine ⟨mirror.f q, mirror_mem_left_of_right hK hqR, ?_⟩
    rw [mirrorSimilar_f, hgq]

/-- 若右臂窗口满足 `R.frontSet = K`（如 `Shell.radial`），则镜像左臂窗口亦满足 `L.frontSet = K`。 -/
theorem mirrorWindow_frontSet_eq_K
    {K : Set P} {r : P} {m k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (R : Window K (right K) r m k T h)
    (hK : ∀ z ∈ K, mirror.f z ∈ K)
    (hpool : ∀ x ∈ R.pool, ∀ y ∈ R.pool,
      |h (mirror.f y) - h (mirror.f x)| = |h y - h x|)
    (hfanL : ∀ x y, R.tag x y → Barrier T (mirror.f x) (mirror.f y))
    (hfront : R.frontSet = K) :
    (mirrorWindow R hK hpool hfanL).frontSet = K := by
  change mirror.f '' R.frontSet = K
  rw [hfront, mirror_image_eq_self hK]

/-- 若右臂窗口满足 `R.bodySet = R.pool`（如 `Shell.radial` 与 `R12I.adjacent_of_00_01_pool`），
    则镜像左臂窗口亦满足 `L.bodySet = L.pool`。 -/
theorem mirrorWindow_bodySet_eq_pool
    {K : Set P} {r : P} {m k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (R : Window K (right K) r m k T h)
    (hK : ∀ z ∈ K, mirror.f z ∈ K)
    (hpool : ∀ x ∈ R.pool, ∀ y ∈ R.pool,
      |h (mirror.f y) - h (mirror.f x)| = |h y - h x|)
    (hfanL : ∀ x y, R.tag x y → Barrier T (mirror.f x) (mirror.f y))
    (hbody : R.bodySet = R.pool) :
    (mirrorWindow R hK hpool hfanL).bodySet = (mirrorWindow R hK hpool hfanL).pool := by
  change mirror.f '' R.bodySet = mirror.f '' R.pool
  rw [hbody]

/-- `R12I.adjacent_of_00_01_pool` 的第 1 层原像前提 `hprev0` 在镜像下精确保持。 -/
theorem mirrorWindow_prev0
    {K : Set P} {r : P} {m k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (R : Window K (right K) r m k T h)
    (hK : ∀ z ∈ K, mirror.f z ∈ K)
    (hpool : ∀ x ∈ R.pool, ∀ y ∈ R.pool,
      |h (mirror.f y) - h (mirror.f x)| = |h y - h x|)
    (hfanL : ∀ x y, R.tag x y → Barrier T (mirror.f x) (mirror.f y))
    (hprev0 : ∀ x ∈ R.level 1, ∃ z ∈ R.level 0 ∩ R.pool, R.S.f z = x) :
    let L := mirrorWindow R hK hpool hfanL
    ∀ x ∈ L.level 1, ∃ z ∈ L.level 0 ∩ L.pool, L.S.f z = x := by
  intro L
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨z, ⟨hz0, hzp⟩, hSz⟩ := hprev0 y hy
  refine ⟨mirror.f z, ⟨⟨z, hz0, rfl⟩, ⟨z, hzp, rfl⟩⟩, ?_⟩
  change (mirrorSimilar R.S).f (mirror.f z) = mirror.f y
  rw [mirrorSimilar_f, hSz]

/-- `CoverageLedger.ShellRealization`（899 格壳层分解）从右臂精确镜像至左臂 `mirrorWindow`。 -/
def mirrorShellRealization
    {K : Set P} {r : P} {m k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    {R : Window K (right K) r m k T h}
    (hK : ∀ z ∈ K, mirror.f z ∈ K)
    (hpool : ∀ x ∈ R.pool, ∀ y ∈ R.pool,
      |h (mirror.f y) - h (mirror.f x)| = |h y - h x|)
    (hfanL : ∀ x y, R.tag x y → Barrier T (mirror.f x) (mirror.f y))
    (SR : CoverageLedger.ShellRealization R) :
    CoverageLedger.ShellRealization (mirrorWindow R hK hpool hfanL) where
  R0 := fun s => mirror.f '' SR.R0 s
  R1 := fun s => mirror.f '' SR.R1 s
  R2 := fun s => mirror.f '' SR.R2 s
  cover0 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs⟩ := SR.cover0 p hp
    exact ⟨s, p, hs, rfl⟩
  cover1 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs⟩ := SR.cover1 p hp
    exact ⟨s, p, hs, rfl⟩
  cover2 := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨s, hs⟩ := SR.cover2 p hp
    exact ⟨s, p, hs, rfl⟩

/-! ## 第三部分：`Check`、`Adjacent`、`Six`、`Encloses`、`Pocket`、`LocalWalls` 全套镜像转移 -/

/-- 单层对 `Check` 的镜像不变性（标签差条件精确局部化至 `L i × L j`）。 -/
theorem check_mirror {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {L : ℕ → Set P} {i j : ℕ}
    (hlab : ∀ p ∈ L i, ∀ q ∈ L j, |h (mirror.f q) - h (mirror.f p)| = |h q - h p|)
    (hc : Check D tag h L i j) :
    Check (mirror.f '' D) (fun x y => tag (mirror.f x) (mirror.f y)) h (fun n => mirror.f '' L n) i j := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ s v supp gap
  have hsub : ∀ z ∈ D, mirror.f z ∈ mirror.f '' D := fun z hz => ⟨z, hz, rfl⟩
  obtain ⟨b, w, supp'⟩ := pull mirror hsub supp
  rw [mirror_dist, hlab p hp q hq] at gap
  rw [mirror_involutive, mirror_involutive]
  exact hc p hp q hq b w supp' gap

/-- **`Window.Adjacent` 镜像转移主定理**（标签差不变性仅需落在前三壳层 `level 0 ∪ level 1 ∪ level 2`）。 -/
theorem mirrorWindow_adjacent
    {K : Set P} {r : P} {m k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (R : Window K (right K) r m k T h)
    (hK : ∀ z ∈ K, mirror.f z ∈ K)
    (hpool : ∀ x ∈ R.pool, ∀ y ∈ R.pool,
      |h (mirror.f y) - h (mirror.f x)| = |h y - h x|)
    (hfanL : ∀ x y, R.tag x y → Barrier T (mirror.f x) (mirror.f y))
    (h00 : ∀ p ∈ R.level 0, ∀ q ∈ R.level 0, |h (mirror.f q) - h (mirror.f p)| = |h q - h p|)
    (h01 : ∀ p ∈ R.level 0, ∀ q ∈ R.level 1, |h (mirror.f q) - h (mirror.f p)| = |h q - h p|)
    (testsR : R.Adjacent) :
    (mirrorWindow R hK hpool hfanL).Adjacent := by
  constructor
  · intro d hd
    interval_cases d
    · exact check_mirror h00 (testsR.1 0 (by omega))
    · exact check_mirror h01 (testsR.1 1 (by omega))
  · intro d hd
    interval_cases d
    · exact check_mirror
        (fun p hp q hq => hpool p (R.inner 1 le_rfl hp) q (R.inner 1 le_rfl hq))
        (testsR.2 0 (by omega))
    · exact check_mirror
        (fun p hp q hq => hpool p (R.inner 1 le_rfl hp) q (R.inner 2 (by omega) hq))
        (testsR.2 1 (by omega))

/-- 若 `h` 在全域满足 `|h (mirror.f y) - h (mirror.f x)| = |h y - h x|`，则 `R.Adjacent` 无附加壳层条件自动转移。 -/
theorem mirrorWindow_adjacent_global
    {K : Set P} {r : P} {m k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (R : Window K (right K) r m k T h)
    (hK : ∀ z ∈ K, mirror.f z ∈ K)
    (habs : ∀ x y : P, |h (mirror.f y) - h (mirror.f x)| = |h y - h x|)
    (hfanL : ∀ x y, R.tag x y → Barrier T (mirror.f x) (mirror.f y))
    (testsR : R.Adjacent) :
    (mirrorWindow R hK (fun x _ y _ => habs x y) hfanL).Adjacent :=
  mirrorWindow_adjacent R hK (fun x _ y _ => habs x y) hfanL
    (fun p _ q _ => habs p q) (fun p _ q _ => habs p q) testsR

/-- **`Window.Six` 镜像转移定理**。 -/
theorem mirrorWindow_six
    {K : Set P} {r : P} {m k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (R : Window K (right K) r m k T h)
    (hK : ∀ z ∈ K, mirror.f z ∈ K)
    (habs : ∀ x y : P, |h (mirror.f y) - h (mirror.f x)| = |h y - h x|)
    (hfanL : ∀ x y, R.tag x y → Barrier T (mirror.f x) (mirror.f y))
    (sixR : R.Six) :
    (mirrorWindow R hK (fun x _ y _ => habs x y) hfanL).Six := by
  constructor
  · intro d hd
    exact check_mirror (fun p _ q _ => habs p q) (sixR.1 d hd)
  · intro d hd
    exact check_mirror (fun p _ q _ => habs p q) (sixR.2 d hd)

/-- `RingGuard.Encloses` 在纵轴镜像下的完整不变性。 -/
theorem encloses_mirror {D : Set P} {e : P} {m : ℝ}
    (henc : Encloses D e m) : Encloses (mirror.f '' D) (mirror.f e) m := by
  intro n hn
  have hmn : 0 < ‖mirror.f n‖ := by rwa [mirror_norm]
  obtain ⟨z, hz, r, hdist, hinner⟩ := henc (mirror.f n) hmn
  refine ⟨mirror.f z, ⟨z, hz, rfl⟩, r, ?_, ?_⟩
  · rwa [mirror_dist]
  · rw [mirror_norm] at hinner
    rw [← mirror_sub, mirror_inner_adj]
    exact hinner

/-- `Adjacent.Pocket` 在纵轴镜像下的完整不变性（**完全不依赖标签函数 `h`**）。 -/
theorem pocket_mirror {D : Set P} {tag : P → P → Prop} {L : ℕ → Set P}
    {e : P} {m k : ℝ} {i : ℕ}
    (hpock : Pocket D tag L e m k i) :
    Pocket (mirror.f '' D) (fun x y => tag (mirror.f x) (mirror.f y))
      (fun n => mirror.f '' L n) (mirror.f e) m k i := by
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hlo hhi hnear
  rw [mirror_dist] at hlo hhi hnear
  rcases hpock p hp q hq hlo hhi hnear with hfour | htag
  · left
    exact mirror.copy_four (fun z hz => ⟨z, hz, rfl⟩) hfour
  · right
    dsimp only
    rwa [mirror_involutive, mirror_involutive]

/-- **`Window.LocalWalls` 镜像转移主定理**（5 个合取项逐项证明，无需额外标签前提）。 -/
theorem mirrorWindow_localWalls
    {K : Set P} {r : P} {m k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (R : Window K (right K) r m k T h)
    (hK : ∀ z ∈ K, mirror.f z ∈ K)
    (hpool : ∀ x ∈ R.pool, ∀ y ∈ R.pool,
      |h (mirror.f y) - h (mirror.f x)| = |h y - h x|)
    (hfanL : ∀ x y, R.tag x y → Barrier T (mirror.f x) (mirror.f y))
    (wallsR : R.LocalWalls) :
    (mirrorWindow R hK hpool hfanL).LocalWalls := by
  obtain ⟨hhi, henc0, henc1, hpock0, hpock1⟩ := wallsR
  refine ⟨?_, encloses_mirror henc0, encloses_mirror henc1,
    pocket_mirror hpock0, pocket_mirror hpock1⟩
  rintro i _ ⟨p, hp, rfl⟩
  rw [mirror_dist]
  exact hhi i p hp

/-! ## 第四部分：`Rail`（`Sweep`/`ArcData`/`Outer`）、`Passed` 与 `R12I.PocketPassed` 完整镜像不变性 -/

/-- `Sweep` 在纵轴镜像下的精确不变性。 -/
theorem sweep_mirror {p q n a : P} (hs : Sweep p q n a) :
    Sweep (mirror.f p) (mirror.f q) (mirror.f n) (mirror.f a) := by
  obtain ⟨d, O, r, hd, h0, hrd, hOd, hp, ha, hne, hstep⟩ := hs
  refine ⟨d, fun t => mirror.f (O t), r, hd, ?_, hrd, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mirror_sub, mirror_norm]; exact h0
  · dsimp only; rw [hOd, mirror_sub, mirror_smul]
  · rw [← mirror_sub, mirror_norm]; exact hp
  · rw [← mirror_sub, mirror_norm]; exact ha
  · intro heq; exact hne (mirror_injective heq)
  · intro t ht
    obtain ⟨w, v, z, hO, hr, hdot, hpos⟩ := hstep t ht
    refine ⟨mirror.f w, v, mirror.f z, ?_, hr, ?_, ?_⟩
    · have hder := LocalFanReduction.similar_hasDerivAt_comp mirror hO
      have hfw : mirror.k • flip mirror.a mirror.b w = mirror.f w := by
        simp [mirror, CoverageLedger.yAxisMirror, Similar.f]
      rwa [hfw] at hder
    · rw [← mirror_sub, mirror_inner]; exact hdot
    · intro htpos
      rw [← mirror_sub, mirror_inner]
      exact hpos htpos

/-- `ArcData` 在纵轴镜像下的精确不变性。 -/
theorem arcData_mirror {p q n : P} {C : ℝ} (ha : ArcData p q n C) :
    ArcData (mirror.f p) (mirror.f q) (mirror.f n) C := by
  obtain ⟨d, y, u, hd, hy0, hu0, hyd, hdy, hdu, hC⟩ := ha
  refine ⟨d, y, u, hd, hy0, hu0, ?_, hdy, hdu, ?_⟩
  · rw [← mirror_sub, mirror_inner]; exact hyd
  · rcases hC with rfl | ⟨x, hx0, hxd, hdx⟩
    · exact Or.inl rfl
    · right
      refine ⟨x, hx0, ?_, hdx⟩
      rw [← mirror_sub, mirror_norm]; exact hxd

/-- `Outer` 在纵轴镜像下的精确不变性。 -/
theorem outer_mirror {D : Set P} {p q n : P} (ho : Outer D p q n) :
    Outer (mirror.f '' D) (mirror.f p) (mirror.f q) (mirror.f n) := by
  rcases ho with hneg | harc0 | ⟨harc1, a, ha, hlt⟩
  · left
    rw [← mirror_sub, mirror_inner]; exact hneg
  · right; left
    exact arcData_mirror harc0
  · right; right
    refine ⟨arcData_mirror harc1, mirror.f a, ⟨a, ha, rfl⟩, ?_⟩
    rw [← mirror_sub, mirror_norm, mirror_inner]
    exact hlt

/-- **`Verify.Rail` 的完整纵轴镜像不变性**（补齐 `CoverageLedger` 注释中标注的缺口）。 -/
theorem rail_mirror {D : Set P} {p q : P} (hr : Rail D p q) :
    Rail (mirror.f '' D) (mirror.f p) (mirror.f q) := by
  obtain ⟨n, hnorm, ⟨a, ha, hsw⟩, hout⟩ := hr
  have hfn : flip mirror.a mirror.b n = mirror.f n := by
    simp [mirror, CoverageLedger.yAxisMirror, Similar.f]
  have hnorm' : NormalAt (mirror.f '' D) (mirror.f p) (mirror.f n) := by
    rw [← hfn]
    exact LocalFanReduction.similar_copy_normalAt mirror (fun z hz => ⟨z, hz, rfl⟩) hnorm
  exact ⟨mirror.f n, hnorm', ⟨mirror.f a, ⟨a, ha, rfl⟩, sweep_mirror hsw⟩, outer_mirror hout⟩

/-- **`Verify.Passed` 全部 8 个分支的完整纵轴镜像不变性**。 -/
theorem passed_mirror {D : Set P} {tag : P → P → Prop} {h : P → ℝ} {p q : P}
    (hlab : |h (mirror.f q) - h (mirror.f p)| = |h q - h p|)
    (hp : Passed D tag h p q) :
    Passed (mirror.f '' D) (fun x y => tag (mirror.f x) (mirror.f y)) h (mirror.f p) (mirror.f q) := by
  rcases hp with hok | htag | hf1 | hf2 | hr1 | hr2 | hb1 | hb2
  · left
    rwa [hlab, mirror_dist]
  · right; left
    dsimp only
    rwa [mirror_involutive, mirror_involutive]
  · right; right; left
    exact mirror.copy_four (fun z hz => ⟨z, hz, rfl⟩) hf1
  · right; right; right; left
    exact mirror.copy_four (fun z hz => ⟨z, hz, rfl⟩) hf2
  · right; right; right; right; left
    exact rail_mirror hr1
  · right; right; right; right; right; left
    exact rail_mirror hr2
  · right; right; right; right; right; right; left
    exact LocalFanReduction.yAxisMirror_preserves_bracket (fun z hz => ⟨z, hz, rfl⟩) hb1
  · right; right; right; right; right; right; right
    exact LocalFanReduction.yAxisMirror_preserves_bracket (fun z hz => ⟨z, hz, rfl⟩) hb2

/-- **`R12I.PocketPassed` 的纵轴镜像不变性**（支持在 `02/13` 层使用 `Bracket` 与标签安全）。 -/
theorem pocketPassed_mirror {D : Set P} {tag : P → P → Prop} {h : P → ℝ}
    {L : ℕ → Set P} {e : P} {m k : ℝ} {i : ℕ}
    (hlab : ∀ p ∈ L i, ∀ q ∈ L (i + 2), |h (mirror.f q) - h (mirror.f p)| = |h q - h p|)
    (hp : LocalFanReduction.PocketPassed D tag h L e m k i) :
    LocalFanReduction.PocketPassed (mirror.f '' D)
      (fun x y => tag (mirror.f x) (mirror.f y)) h (fun n => mirror.f '' L n)
      (mirror.f e) m k i := by
  rintro _ ⟨p, hpL, rfl⟩ _ ⟨q, hqL, rfl⟩ hlo hhi hnear
  rw [mirror_dist] at hlo hhi hnear
  exact passed_mirror (hlab p hpL q hqL) (hp p hpL q hqL hlo hhi hnear)

/-- 使用 `R12I.PocketPassed` 替代 `Adjacent.Pocket` 的广义局部墙接口。 -/
def LocalWallsPassed {K B : Set P} {e : P} {m k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (W : Window K B e m k T h) : Prop :=
  (∀ i, ∀ p ∈ W.level (i + 2), dist p e < 0.45 * (m * k ^ (i + 1))) ∧
  Encloses W.frontSet e (m * k ^ 0) ∧ Encloses W.bodySet e (m * k ^ 1) ∧
  LocalFanReduction.PocketPassed W.frontSet W.tag h W.level e m k 0 ∧
  LocalFanReduction.PocketPassed W.bodySet W.tag h W.level e m k 1

theorem localWallsPassed_to_six {K B : Set P} {e : P} {m k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (W : Window K B e m k T h) (near : W.Adjacent) (walls : LocalWallsPassed W) : W.Six := by
  obtain ⟨hi, a, b, c, d⟩ := walls
  constructor
  · intro j hj
    by_cases lt : j ≤ 1
    · exact near.1 _ lt
    have eq : j = 2 := by omega
    subst j
    exact LocalFanReduction.pocketPassed_check W.tail a (fun x hx => (W.band 0 x hx).1) (hi 0) c
  · intro j hj
    by_cases lt : j ≤ 1
    · exact near.2 _ lt
    have eq : j = 2 := by omega
    subst j
    exact LocalFanReduction.pocketPassed_check W.tail b (fun x hx => (W.band 1 x hx).1) (hi 1) d

theorem mirrorWindow_localWallsPassed
    {K : Set P} {r : P} {m k : ℝ} {T : ℕ → Mesh} {h : P → ℝ}
    (R : Window K (right K) r m k T h)
    (hK : ∀ z ∈ K, mirror.f z ∈ K)
    (hpool : ∀ x ∈ R.pool, ∀ y ∈ R.pool,
      |h (mirror.f y) - h (mirror.f x)| = |h y - h x|)
    (hfanL : ∀ x y, R.tag x y → Barrier T (mirror.f x) (mirror.f y))
    (h02 : ∀ p ∈ R.level 0, ∀ q ∈ R.level 2, |h (mirror.f q) - h (mirror.f p)| = |h q - h p|)
    (wallsR : LocalWallsPassed R) :
    LocalWallsPassed (mirrorWindow R hK hpool hfanL) := by
  obtain ⟨hhi, henc0, henc1, hp0, hp1⟩ := wallsR
  refine ⟨?_, encloses_mirror henc0, encloses_mirror henc1,
    pocketPassed_mirror h02 hp0,
    pocketPassed_mirror
      (fun p hp q hq => hpool p (R.inner 1 le_rfl hp) q (R.inner 3 (by omega) hq)) hp1⟩
  rintro i _ ⟨p, hp, rfl⟩
  rw [mirror_dist]
  exact hhi i p hp

/-! ## 第五部分：单侧归约至 `DT.sharp_adjacent` 与 `DT.sharp_six` -/

theorem mirror_ne_self_of_x_pos {r : P} (hr : 0 < r 0) : mirror.f r ≠ r := by
  intro heq
  have h0 := congrArg (fun p : P => p 0) heq
  rw [mirror_apply_zero] at h0
  linarith

theorem dist_mirror_self_of_x_pos {r : P} (hr : 0 < r 0) :
    dist (mirror.f r) r = 2 * r 0 := by
  have hsq : dist (mirror.f r) r ^ 2 = (2 * r 0) ^ 2 := by
    rw [dist_eq_norm, norm2]
    simp only [PiLp.sub_apply, mirror_apply_zero, mirror_apply_one]
    ring
  nlinarith [dist_nonneg (x := mirror.f r) (y := r)]

theorem cal_of_odd_right {h : P → ℝ} {r : P} {U : ℝ}
    (hr : 0 < r 0) (hodd_r : h (mirror.f r) = -h r) (hcalR : h r = U * r 0) :
    h r - h (mirror.f r) = U * dist (mirror.f r) r := by
  rw [hodd_r, dist_mirror_self_of_x_pos hr]
  linarith

/-- **单侧 `sharp_adjacent` 归约主定理**：
    直接调用 `DT.sharp_adjacent`，仅需提供右臂窗口 `R`、右臂 `wallsR : R.LocalWalls`、
    右臂 `testsR : R.Adjacent`、构型对称 `hK`、标签差绝对值镜像不变性，以及**双侧 `Barrier`**
    (`hfanL : ∀ x y, R.tag x y → Barrier T (mirror.f x) (mirror.f y)`)——**不假设 `T` 镜面对称**！ -/
theorem sharp_adjacent_of_right
    {T : ℕ → Mesh} {h : P → ℝ} {l r : P} {U m k : ℝ} {K : Set P}
    (hl : l = mirror.f r)
    (hu : 1 ≤ U) (up : Core U) (center : Center T K)
    (ends : ∀ n, l ∈ (T n).sites ∧ r ∈ (T n).sites) (ne : l ≠ r)
    {A : Set P} (compact : IsCompact K) (sub : ∀ n, ∀ z ∈ (T n).sites, z ∈ K)
    (dense : Sample T K) (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ K)
    (cont : ContinuousOn h K) (cal : h r - h l = U * dist l r)
    (hK : ∀ z ∈ K, mirror.f z ∈ K)
    (habs : ∀ x y : P, |h (mirror.f y) - h (mirror.f x)| = |h y - h x|)
    (R : Window K (right K) r m k T h)
    (hfanL : ∀ x y, R.tag x y → Barrier T (mirror.f x) (mirror.f y))
    (wallsR : R.LocalWalls) (testsR : R.Adjacent) (reg : Regular K A h) :
    Sharp U := by
  subst hl
  let L := mirrorWindow R hK (fun x _ y _ => habs x y) hfanL
  exact sharp_adjacent hu up center ends ne compact sub dense exc count incl cont cal
    L R (mirrorWindow_localWalls R hK (fun x _ y _ => habs x y) hfanL wallsR) wallsR
    (mirrorWindow_adjacent_global R hK habs hfanL testsR) testsR reg

/-- 奇标签版本单侧 `sharp_adjacent` 归约：自动从 `0 < r 0`、`hodd` 与单侧校准 `h r = U * r 0`
    放电 `l ≠ r` 与 `h r - h l = U * dist l r`。 -/
theorem sharp_adjacent_of_right_odd
    {T : ℕ → Mesh} {h : P → ℝ} {r : P} {U m k : ℝ} {K : Set P}
    (hu : 1 ≤ U) (up : Core U) (center : Center T K)
    (hr : 0 < r 0)
    (ends : ∀ n, mirror.f r ∈ (T n).sites ∧ r ∈ (T n).sites)
    {A : Set P} (compact : IsCompact K) (sub : ∀ n, ∀ z ∈ (T n).sites, z ∈ K)
    (dense : Sample T K) (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ K)
    (cont : ContinuousOn h K)
    (hK : ∀ z ∈ K, mirror.f z ∈ K)
    (hodd : ∀ z : P, h (mirror.f z) = -h z)
    (hcalR : h r = U * r 0)
    (R : Window K (right K) r m k T h)
    (hfanL : ∀ x y, R.tag x y → Barrier T (mirror.f x) (mirror.f y))
    (wallsR : R.LocalWalls) (testsR : R.Adjacent) (reg : Regular K A h) :
    Sharp U :=
  sharp_adjacent_of_right rfl hu up center ends (mirror_ne_self_of_x_pos hr)
    compact sub dense exc count incl cont (cal_of_odd_right hr (hodd r) hcalR)
    hK (fun x y => abs_label_mirror_of_odd (A := Set.univ) (fun z _ => hodd z) x trivial y trivial)
    R hfanL wallsR testsR reg

/-- 广义 `R12I.PocketPassed` 版本的单侧 `sharp_six` 归约主定理。 -/
theorem sharp_six_of_right_pocketPassed
    {T : ℕ → Mesh} {h : P → ℝ} {l r : P} {U m k : ℝ} {K : Set P}
    (hl : l = mirror.f r)
    (hu : 1 ≤ U) (up : Core U) (center : Center T K)
    (ends : ∀ n, l ∈ (T n).sites ∧ r ∈ (T n).sites) (ne : l ≠ r)
    {A : Set P} (compact : IsCompact K) (sub : ∀ n, ∀ z ∈ (T n).sites, z ∈ K)
    (dense : Sample T K) (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ K)
    (cont : ContinuousOn h K) (cal : h r - h l = U * dist l r)
    (hK : ∀ z ∈ K, mirror.f z ∈ K)
    (habs : ∀ x y : P, |h (mirror.f y) - h (mirror.f x)| = |h y - h x|)
    (R : Window K (right K) r m k T h)
    (hfanL : ∀ x y, R.tag x y → Barrier T (mirror.f x) (mirror.f y))
    (wallsR : LocalWallsPassed R) (testsR : R.Adjacent) (reg : Regular K A h) :
    Sharp U := by
  subst hl
  let L := mirrorWindow R hK (fun x _ y _ => habs x y) hfanL
  have hLadj := mirrorWindow_adjacent_global R hK habs hfanL testsR
  have hLwalls := mirrorWindow_localWallsPassed R hK (fun x _ y _ => habs x y) hfanL
    (fun p _ q _ => habs p q) wallsR
  exact sharp_six hu up center ends ne compact sub dense exc count incl cont cal
    L R (localWallsPassed_to_six L hLadj hLwalls) (localWallsPassed_to_six R testsR wallsR) reg

/-! ## 第六部分：`R12K` 非对称重剖分网格 `T'` 上的双侧 `Barrier` 自动放电与闭环对接 -/

/-- `R12K` 中的双臂全构型 `D.K = fullConfig D.Core D.T0 D.E D.k` 自动满足纵轴镜像对称！ -/
theorem fullConfig_mirror_symm (D : RealConfigJointData) :
    ∀ z ∈ D.K, mirror.f z ∈ D.K := by
  intro z hz
  rw [mirror_f_eq_mirrorX]
  rcases hz with hR | ⟨w, hw, rfl⟩
  · exact Or.inr ⟨z, hR, rfl⟩
  · rw [mirrorX_involutive]; exact Or.inl hw

private lemma atAngle_add_two_pi_local (F : CircleChart) (t : ℝ) :
    F.atAngle (t + 2 * Real.pi) = F.atAngle t := by
  apply PiLp.ext
  intro i
  fin_cases i
  · change F.atAngle (t + 2 * Real.pi) 0 = F.atAngle t 0
    rw [F.x, F.x, Real.cos_add_two_pi]
  · change F.atAngle (t + 2 * Real.pi) 1 = F.atAngle t 1
    rw [F.y, F.y, Real.sin_add_two_pi]

/-- 开弧像等变引理（`R12K.Similar.mapCircle_arc_image` 的 `Ioo` 对应版本，用于辐条横截 `Crosses`）。 -/
theorem mapCircle_arc_image_Ioo (g : Similar) (F : CircleChart) (l r : ℝ) :
    (g.mapCircle F).atAngle '' Ioo (g.mapArcL l r) (g.mapArcR l r) =
      g.f '' (F.atAngle '' Ioo l r) := by
  have hneg1 : (-1 : ℝ) ≠ 1 := by norm_num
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
      rw [hrew, atAngle_add_two_pi_local]
    · rintro ⟨_, ⟨t, ⟨ht1, ht2⟩, rfl⟩, rfl⟩
      refine ⟨t + Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
      congr 1
      have hrew : t + Real.pi + Real.pi = t + 2 * Real.pi := by ring
      rw [hrew, atAngle_add_two_pi_local]

/-- `R12K` 实构型中单个扇形圆索引 `idx` 诱发的几何标签（同圆弧异点对，或被该扇形开弧辐条横截的对）。 -/
def CircleFanTag (D : RealConfigJointData) (idx : RealConfigIdx) (p q : P) : Prop :=
  (∃ a ∈ Icc (D.l idx) (D.r idx), ∃ c ∈ Icc (D.l idx) (D.r idx),
    a ≠ c ∧ (D.F idx).atAngle a = p ∧ (D.F idx).atAngle c = q) ∨
  (∃ t ∈ Ioo (D.l idx) (D.r idx),
    Crosses p q ((D.F idx).atAngle (D.apex idx)) ((D.F idx).atAngle t))

/-- 右臂具体几何扇形标签：
    - 任意右臂换向圆 `j : ℕ` 诱发的 `CircleFanTag D (.right j)`（在 `D.g` 下精确封闭 `j ↦ j + 1`）；
    - 或在至少一点位于 `pool` 之外（即涉及 `Core` 中央圆弧）时，中央圆 `.center` 诱发的 `CircleFanTag D .center`。 -/
def RealRightTag (D : RealConfigJointData) (pool : Set P) (p q : P) : Prop :=
  (∃ j : ℕ, CircleFanTag D (.right j) p q) ∨
  ((p ∉ pool ∨ q ∉ pool) ∧ CircleFanTag D .center p q)

theorem circleFanTag_symm (D : RealConfigJointData) (idx : RealConfigIdx) {p q : P}
    (h : CircleFanTag D idx p q) : CircleFanTag D idx q p := by
  rcases h with ⟨a, ha, c, hc, hne, rfl, rfl⟩ | ⟨t, ht, hcr⟩
  · exact Or.inl ⟨c, hc, a, ha, hne.symm, rfl, rfl⟩
  · right
    refine ⟨t, ht, ?_⟩
    have hrev : ∀ x y z : P, turn y x z = -turn x y z := fun x y z => by unfold turn; ring
    have h1 : turn q p ((D.F idx).atAngle (D.apex idx)) =
        -turn p q ((D.F idx).atAngle (D.apex idx)) := hrev p q _
    have h2 : turn q p ((D.F idx).atAngle t) = -turn p q ((D.F idx).atAngle t) := hrev p q _
    refine ⟨?_, ?_⟩
    · rw [h1, h2, neg_mul_neg]; exact hcr.1
    · rw [mul_comm]; exact hcr.2

theorem realRightTag_symm (D : RealConfigJointData) (pool : Set P) {p q : P}
    (h : RealRightTag D pool p q) : RealRightTag D pool q p := by
  rcases h with ⟨j, hj⟩ | ⟨hout, hc⟩
  · exact Or.inl ⟨j, circleFanTag_symm D (.right j) hj⟩
  · exact Or.inr ⟨hout.symm, circleFanTag_symm D .center hc⟩

/-- 右臂换向圆扇形标签在收缩相似 `D.g` 下精确前移一层 `j ↦ j + 1`！ -/
theorem circleFanTag_right_shift (D : RealConfigJointData) (j : ℕ) {p q : P}
    (h : CircleFanTag D (.right j) p q) :
    CircleFanTag D (.right (j + 1)) (D.g.f p) (D.g.f q) := by
  have hIcc_j : (D.F (.right j)).atAngle '' Icc (D.l (.right j)) (D.r (.right j)) =
      (D.g.pow j).f '' (D.F₀.atAngle '' Icc D.l₀ D.r₀) :=
    (D.g.pow j).mapCircle_arc_image D.F₀ D.l₀ D.r₀
  have hIcc_s : (D.F (.right (j + 1))).atAngle '' Icc (D.l (.right (j + 1))) (D.r (.right (j + 1))) =
      (D.g.pow (j + 1)).f '' (D.F₀.atAngle '' Icc D.l₀ D.r₀) :=
    (D.g.pow (j + 1)).mapCircle_arc_image D.F₀ D.l₀ D.r₀
  have hIoo_j : (D.F (.right j)).atAngle '' Ioo (D.l (.right j)) (D.r (.right j)) =
      (D.g.pow j).f '' (D.F₀.atAngle '' Ioo D.l₀ D.r₀) :=
    mapCircle_arc_image_Ioo (D.g.pow j) D.F₀ D.l₀ D.r₀
  have hIoo_s : (D.F (.right (j + 1))).atAngle '' Ioo (D.l (.right (j + 1))) (D.r (.right (j + 1))) =
      (D.g.pow (j + 1)).f '' (D.F₀.atAngle '' Ioo D.l₀ D.r₀) :=
    mapCircle_arc_image_Ioo (D.g.pow (j + 1)) D.F₀ D.l₀ D.r₀
  have hord_j := realArc_order D.g D.hX_pos D.hX_width D.hlr₀ D.hrd₀ D.hdl₀ (.right j)
  have hne_of_pt : ∀ a c : ℝ, a ∈ Icc (D.l (.right j)) (D.r (.right j)) →
      c ∈ Icc (D.l (.right j)) (D.r (.right j)) → a ≠ c →
      (D.F (.right j)).atAngle a ≠ (D.F (.right j)).atAngle c := by
    intro a c ha hc hne
    dsimp only [RealConfigJointData.l, RealConfigJointData.r] at ha hc
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (D.F (.right j)).atAngle_ne_of_lt hlt (by linarith [ha.1, hc.2, hord_j.2.1, hord_j.2.2])
    · exact ((D.F (.right j)).atAngle_ne_of_lt hgt (by linarith [hc.1, ha.2, hord_j.2.1, hord_j.2.2])).symm
  have hginj : Function.Injective D.g.f := by
    intro x y hxy
    have hd : dist (D.g.f x) (D.g.f y) = 0 := by rw [hxy, dist_self]
    rw [D.g.scale] at hd
    exact dist_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left D.g.pos.ne')
  rcases h with ⟨a, ha, c, hc, hne, rfl, rfl⟩ | ⟨t, ht, hcr⟩
  · -- 同圆弧异点对经 `D.g` 精确映至下一层同圆弧异点对
    have hp_mem : D.g.f ((D.F (.right j)).atAngle a) ∈
        (D.F (.right (j + 1))).atAngle '' Icc (D.l (.right (j + 1))) (D.r (.right (j + 1))) := by
      have h1 : (D.F (.right j)).atAngle a ∈ (D.g.pow j).f '' (D.F₀.atAngle '' Icc D.l₀ D.r₀) := by
        rw [← hIcc_j]; exact ⟨a, ha, rfl⟩
      obtain ⟨w, hw, hEq⟩ := h1
      rw [hIcc_s, ← hEq, ← Similar.pow_f_succ]
      exact ⟨w, hw, rfl⟩
    have hq_mem : D.g.f ((D.F (.right j)).atAngle c) ∈
        (D.F (.right (j + 1))).atAngle '' Icc (D.l (.right (j + 1))) (D.r (.right (j + 1))) := by
      have h1 : (D.F (.right j)).atAngle c ∈ (D.g.pow j).f '' (D.F₀.atAngle '' Icc D.l₀ D.r₀) := by
        rw [← hIcc_j]; exact ⟨c, hc, rfl⟩
      obtain ⟨w, hw, hEq⟩ := h1
      rw [hIcc_s, ← hEq, ← Similar.pow_f_succ]
      exact ⟨w, hw, rfl⟩
    obtain ⟨a', ha', ha'eq⟩ := hp_mem
    obtain ⟨c', hc', hc'eq⟩ := hq_mem
    have hne' : a' ≠ c' := by
      intro hEq
      have hpq : D.g.f ((D.F (.right j)).atAngle a) = D.g.f ((D.F (.right j)).atAngle c) := by
        rw [← ha'eq, ← hc'eq, hEq]
      exact hne_of_pt a c ha hc hne (hginj hpq)
    exact Or.inl ⟨a', ha', c', hc', hne', ha'eq, hc'eq⟩
  · -- 辐条横截经 `D.g.transverse` 精确映至下一层辐条横截
    have ht_mem : D.g.f ((D.F (.right j)).atAngle t) ∈
        (D.F (.right (j + 1))).atAngle '' Ioo (D.l (.right (j + 1))) (D.r (.right (j + 1))) := by
      have h1 : (D.F (.right j)).atAngle t ∈ (D.g.pow j).f '' (D.F₀.atAngle '' Ioo D.l₀ D.r₀) := by
        rw [← hIoo_j]; exact ⟨t, ht, rfl⟩
      obtain ⟨w, hw, hEq⟩ := h1
      rw [hIoo_s, ← hEq, ← Similar.pow_f_succ]
      exact ⟨w, hw, rfl⟩
    obtain ⟨t', ht', ht'eq⟩ := ht_mem
    have hapex : D.g.f ((D.F (.right j)).atAngle (D.apex (.right j))) =
        (D.F (.right (j + 1))).atAngle (D.apex (.right (j + 1))) := by
      dsimp only [RealConfigJointData.F, RealConfigJointData.apex, realConfigCircle, realArcApex]
      rw [(D.g.pow j).mapCircle_atAngle_apex, (D.g.pow (j + 1)).mapCircle_atAngle_apex,
        Similar.pow_f_succ]
    right
    refine ⟨t', ht', ?_⟩
    have htr := D.g.transverse hcr
    rwa [hapex, ← ht'eq] at htr

/-- **`Window.keep` 自动成立**：`RealRightTag D pool` 在 `pool` 上对 `D.g` 精确封闭！ -/
theorem realRightTag_keep (D : RealConfigJointData) (pool : Set P) :
    ∀ x ∈ pool, ∀ y ∈ pool, RealRightTag D pool x y → RealRightTag D pool (D.g.f x) (D.g.f y) := by
  intro x hx y hy htag
  rcases htag with ⟨j, hj⟩ | ⟨hout, _⟩
  · exact Or.inl ⟨j + 1, circleFanTag_right_shift D j hj⟩
  · rcases hout with hnx | hny
    · exact absurd hx hnx
    · exact absurd hy hny

/-- 右臂换向圆 `CircleFanTag D (.right j)` 在纵轴镜像下精确变为左臂 `CircleFanTag D (.left j)`！ -/
theorem circleFanTag_right_to_left (D : RealConfigJointData) (j : ℕ) {p q : P}
    (h : CircleFanTag D (.right j) p q) :
    CircleFanTag D (.left j) (mirror.f p) (mirror.f q) := by
  have hIcc : (D.F (.left j)).atAngle '' Icc (D.l (.left j)) (D.r (.left j)) =
      mirror.f '' ((D.F (.right j)).atAngle '' Icc (D.l (.right j)) (D.r (.right j))) := by
    rw [mirror_eq_similarMirrorX]
    exact Similar.mirrorX.mapCircle_arc_image (D.F (.right j)) (D.l (.right j)) (D.r (.right j))
  have hIoo : (D.F (.left j)).atAngle '' Ioo (D.l (.left j)) (D.r (.left j)) =
      mirror.f '' ((D.F (.right j)).atAngle '' Ioo (D.l (.right j)) (D.r (.right j))) := by
    rw [mirror_eq_similarMirrorX]
    exact mapCircle_arc_image_Ioo Similar.mirrorX (D.F (.right j)) (D.l (.right j)) (D.r (.right j))
  have hapex : (D.F (.left j)).atAngle (D.apex (.left j)) =
      mirror.f ((D.F (.right j)).atAngle (D.apex (.right j))) := by
    rw [mirror_eq_similarMirrorX]
    exact Similar.mirrorX.mapCircle_atAngle_apex (D.F (.right j)) (D.apex (.right j))
  have hord_j := realArc_order D.g D.hX_pos D.hX_width D.hlr₀ D.hrd₀ D.hdl₀ (.right j)
  rcases h with ⟨a, ha, c, hc, hne, rfl, rfl⟩ | ⟨t, ht, hcr⟩
  · have hp_mem : mirror.f ((D.F (.right j)).atAngle a) ∈
        (D.F (.left j)).atAngle '' Icc (D.l (.left j)) (D.r (.left j)) := by
      rw [hIcc]; exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    have hq_mem : mirror.f ((D.F (.right j)).atAngle c) ∈
        (D.F (.left j)).atAngle '' Icc (D.l (.left j)) (D.r (.left j)) := by
      rw [hIcc]; exact ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    obtain ⟨a', ha', ha'eq⟩ := hp_mem
    obtain ⟨c', hc', hc'eq⟩ := hq_mem
    have hne' : a' ≠ c' := by
      intro hEq
      have hpq : mirror.f ((D.F (.right j)).atAngle a) = mirror.f ((D.F (.right j)).atAngle c) := by
        rw [← ha'eq, ← hc'eq, hEq]
      have hsame := mirror_injective hpq
      dsimp only [RealConfigJointData.l, RealConfigJointData.r] at ha hc
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (D.F (.right j)).atAngle_ne_of_lt hlt
          (by linarith [ha.1, hc.2, hord_j.2.1, hord_j.2.2]) hsame
      · exact (D.F (.right j)).atAngle_ne_of_lt hgt
          (by linarith [hc.1, ha.2, hord_j.2.1, hord_j.2.2]) hsame.symm
    exact Or.inl ⟨a', ha', c', hc', hne', ha'eq, hc'eq⟩
  · have ht_mem : mirror.f ((D.F (.right j)).atAngle t) ∈
        (D.F (.left j)).atAngle '' Ioo (D.l (.left j)) (D.r (.left j)) := by
      rw [hIoo]; exact ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    obtain ⟨t', ht', ht'eq⟩ := ht_mem
    right
    refine ⟨t', ht', ?_⟩
    have htr := mirror.transverse hcr
    rwa [← hapex, ← ht'eq] at htr

/-- 中央圆 `CircleFanTag D .center` 在纵轴镜像下自保持！ -/
theorem circleFanTag_center_mirror (D : RealConfigJointData) {p q : P}
    (h : CircleFanTag D .center p q) :
    CircleFanTag D .center (mirror.f p) (mirror.f q) := by
  have hmir_at : ∀ t : ℝ, mirror.f (D.F_c.atAngle t) = D.F_c.atAngle (Real.pi - t) := by
    intro t
    apply PiLp.ext; intro i; fin_cases i
    · change mirror.f (D.F_c.atAngle t) 0 = D.F_c.atAngle (Real.pi - t) 0
      rw [mirror_apply_zero, D.F_c.x, D.F_c.x, D.hc_center, D.hc_r, Real.cos_pi_sub]
      simp
    · change mirror.f (D.F_c.atAngle t) 1 = D.F_c.atAngle (Real.pi - t) 1
      rw [mirror_apply_one, D.F_c.y, D.F_c.y, D.hc_center, D.hc_r, Real.sin_pi_sub]
  have hapex : mirror.f (D.F_c.atAngle (3 * Real.pi / 2)) = D.F_c.atAngle (3 * Real.pi / 2) := by
    rw [centralCircle_atAngle_apex_eq_zCorner D.F_c D.hc_center D.hc_r]
    apply PiLp.ext; intro i; fin_cases i <;> simp [mirror_apply_zero, mirror_apply_one, zCorner]
  rcases h with ⟨a, ha, c, hc, hne, rfl, rfl⟩ | ⟨t, ht, hcr⟩
  · left
    dsimp only [RealConfigJointData.F, RealConfigJointData.l, RealConfigJointData.r,
      realConfigCircle, realArcL, realArcR] at ha hc ⊢
    refine ⟨Real.pi - a, ⟨by linarith [ha.2], by linarith [ha.1]⟩,
      Real.pi - c, ⟨by linarith [hc.2], by linarith [hc.1]⟩,
      by intro hEq; apply hne; linarith, (hmir_at a).symm, (hmir_at c).symm⟩
  · right
    dsimp only [RealConfigJointData.F, RealConfigJointData.l, RealConfigJointData.r,
      RealConfigJointData.apex, realConfigCircle, realArcL, realArcR, realArcApex] at ht hcr ⊢
    refine ⟨Real.pi - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    have htr := mirror.transverse hcr
    rwa [hapex, hmir_at t] at htr

/-- 由单一索引的 `Spokes T'` 推出 `CircleFanTag D idx → Barrier T'`。 -/
theorem circleFanTag_barrier (D : RealConfigJointData) {T' : ℕ → Mesh} (idx : RealConfigIdx)
    (hsp : Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx)) {p q : P}
    (htag : CircleFanTag D idx p q) : Barrier T' p q := by
  have hord := realArc_order D.g D.hX_pos D.hX_width D.hlr₀ D.hrd₀ D.hdl₀ idx
  rcases htag with ⟨a, ha, c, hc, hne, rfl, rfl⟩ | ⟨t, ht, hcr⟩
  · exact fan_pair hsp hord.2.1 hord.2.2 ha hc hne
  · obtain ⟨w, hw, hedge⟩ := hsp t ht
    rcases proper_cut hcr.1 hcr.2 with hcut | hcut
    · exact ⟨_, _, hcut, fun _ => (D.F idx).atAngle (D.apex idx), w,
        tendsto_const_nhds, hw, hedge⟩
    · exact ⟨_, _, hcut, w, fun _ => (D.F idx).atAngle (D.apex idx),
        hw, tendsto_const_nhds, hedge.mono fun n hn => (T' n).symm hn⟩

/-- **核心双侧 `Barrier` 放电定理（无需 `T'` 镜面对称！）**：
    只要 `T'` 满足 `R12K` 给出的全族 `Spokes T'`（`∀ idx : RealConfigIdx, Spokes T' ...`），
    则对同一非对称 `T'`，右臂标签 `RealRightTag D pool` **同时**推出：
    1. 右臂 `R.fan`：`∀ x y, RealRightTag D pool x y → Barrier T' x y`；
    2. 左臂 `hfanL`：`∀ x y, RealRightTag D pool x y → Barrier T' (mirror.f x) (mirror.f y)`！ -/
theorem realRightTag_bilateral_barrier (D : RealConfigJointData) (pool : Set P) {T' : ℕ → Mesh}
    (hsp : ∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx)) :
    (∀ x y, RealRightTag D pool x y → Barrier T' x y) ∧
    (∀ x y, RealRightTag D pool x y → Barrier T' (mirror.f x) (mirror.f y)) := by
  constructor
  · intro x y htag
    rcases htag with ⟨j, hj⟩ | ⟨_, hc⟩
    · exact circleFanTag_barrier D (.right j) (hsp (.right j)) hj
    · exact circleFanTag_barrier D .center (hsp .center) hc
  · intro x y htag
    rcases htag with ⟨j, hj⟩ | ⟨_, hc⟩
    · exact circleFanTag_barrier D (.left j) (hsp (.left j)) (circleFanTag_right_to_left D j hj)
    · exact circleFanTag_barrier D .center (hsp .center) (circleFanTag_center_mirror D hc)

/-- **端到端 `R12K` → `mirrorWindow` 联合对接定理**：
    对任意由 `R12K` 得到的带全族 `Spokes` 的（一般非对称）网格 `T'`，
    以及任意在其上以 `RealRightTag D pool` 为标签的右臂窗口 `R`（及 `R.Adjacent`、`R.LocalWalls`），
    无需任何 `T'` 的镜面对称假设，直接导出同一 `T'` 上的左臂 `L`、`L.Adjacent` 与 `L.LocalWalls`！ -/
theorem r12k_mirror_window_bundle (D : RealConfigJointData) {T' : ℕ → Mesh} {h : P → ℝ}
    {pool0 : Set P}
    (hsp : ∀ idx : RealConfigIdx, Spokes T' (D.F idx) (D.l idx) (D.r idx) (D.apex idx))
    (habs : ∀ x y : P, |h (mirror.f y) - h (mirror.f x)| = |h y - h x|)
    (R : Window D.K (right D.K) D.E D.m D.k T' h)
    (htag_eq : ∀ x y, R.tag x y → RealRightTag D pool0 x y)
    (testsR : R.Adjacent) (wallsR : R.LocalWalls) :
    ∃ L : Window D.K (left D.K) (mirrorX D.E) D.m D.k T' h,
      L.Adjacent ∧ L.LocalWalls := by
  have hK := fullConfig_mirror_symm D
  have hbil := (realRightTag_bilateral_barrier D pool0 hsp).2
  have hfanL : ∀ x y, R.tag x y → Barrier T' (mirror.f x) (mirror.f y) :=
    fun x y hxy => hbil x y (htag_eq x y hxy)
  have hgen : ∀ l : P, l = mirror.f D.E →
      ∃ L : Window D.K (left D.K) l D.m D.k T' h, L.Adjacent ∧ L.LocalWalls := by
    intro l hl
    subst hl
    exact ⟨mirrorWindow R hK (fun x _ y _ => habs x y) hfanL,
      mirrorWindow_adjacent_global R hK habs hfanL testsR,
      mirrorWindow_localWalls R hK (fun x _ y _ => habs x y) hfanL wallsR⟩
  exact hgen (mirrorX D.E) (mirror_f_eq_mirrorX D.E).symm

/-! ## 第七部分：正式 Lean 4 反例——非镜面对称 `T` 下 `Barrier` 不可自动镜像、标签对称性不可省 -/

section Counterexamples

/-- 6 点严格镜面对称双正方形顶点：共享纵轴边 `(0,0)-(0,2)`，右正方形取对角线 `(0,0)-(2,2)`，
    左正方形取**非镜像的另一条**对角线 `(0,2)-(-2,0)`。 -/
private def p00 : P := WithLp.toLp 2 ![0, 0]
private def p02 : P := WithLp.toLp 2 ![0, 2]
private def p20 : P := WithLp.toLp 2 ![2, 0]
private def p22 : P := WithLp.toLp 2 ![2, 2]
private def pm20 : P := WithLp.toLp 2 ![-2, 0]
private def pm22 : P := WithLp.toLp 2 ![-2, 2]

private lemma p00_0 : p00 0 = 0 := rfl
private lemma p00_1 : p00 1 = 0 := rfl
private lemma p02_0 : p02 0 = 0 := rfl
private lemma p02_1 : p02 1 = 2 := rfl
private lemma p20_0 : p20 0 = 2 := rfl
private lemma p20_1 : p20 1 = 0 := rfl
private lemma p22_0 : p22 0 = 2 := rfl
private lemma p22_1 : p22 1 = 2 := rfl
private lemma pm20_0 : pm20 0 = -2 := rfl
private lemma pm20_1 : pm20 1 = 0 := rfl
private lemma pm22_0 : pm22 0 = -2 := rfl
private lemma pm22_1 : pm22 1 = 2 := rfl

private lemma pt_ne_of_coord0 {a b : P} (h : a 0 ≠ b 0) : a ≠ b :=
  fun heq => h (congrArg (fun p : P => p 0) heq)

private lemma pt_ne_of_coord1 {a b : P} (h : a 1 ≠ b 1) : a ≠ b :=
  fun heq => h (congrArg (fun p : P => p 1) heq)

private def twoSqSites : Finset P := {p00, p02, p20, p22, pm20, pm22}

private lemma twoSqSites_mirror_symm : ∀ z ∈ twoSqSites, mirror.f z ∈ twoSqSites := by
  have hm00 : mirror.f p00 = p00 := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [mirror_apply_zero, mirror_apply_one, p00]
  have hm02 : mirror.f p02 = p02 := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [mirror_apply_zero, mirror_apply_one, p02]
  have hm20 : mirror.f p20 = pm20 := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [mirror_apply_zero, mirror_apply_one, p20, pm20]
  have hm22 : mirror.f p22 = pm22 := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [mirror_apply_zero, mirror_apply_one, p22, pm22]
  have hmm20 : mirror.f pm20 = p20 := by
    rw [← hm20, mirror_involutive]
  have hmm22 : mirror.f pm22 = p22 := by
    rw [← hm22, mirror_involutive]
  intro z hz
  simp only [twoSqSites, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl hm00
  · exact Or.inr (Or.inl hm02)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hm20))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hm22))))
  · exact Or.inr (Or.inr (Or.inl hmm20))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hmm22)))

/-- 无向边列表的 9 条边（共圆双正方形的两种不对称三角剖分）：
    共享边 `(p00, p02)`；右方框 + 右对角线 `(p00, p22)`；左方框 + 左对角线 `(p02, pm20)`。 -/
private def twoSqUndir (x y : P) : Prop :=
  (x = p00 ∧ y = p02) ∨
  (x = p00 ∧ y = p20) ∨ (x = p20 ∧ y = p22) ∨ (x = p22 ∧ y = p02) ∨ (x = p00 ∧ y = p22) ∨
  (x = p00 ∧ y = pm20) ∨ (x = pm20 ∧ y = pm22) ∨ (x = pm22 ∧ y = p02) ∨ (x = p02 ∧ y = pm20)

private def twoSqEdge (x y : P) : Prop := twoSqUndir x y ∨ twoSqUndir y x

private lemma inside_coords {a z b : P} (h : Inside a z b) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      z 0 = (1 - t) * a 0 + t * b 0 ∧ z 1 = (1 - t) * a 1 + t * b 1 := by
  obtain ⟨t, ht0, ht1, rfl⟩ := param h
  refine ⟨t, ht0, ht1, ?_, ?_⟩
  · simp [along]
  · simp [along]

private lemma not_inside_of_coords {a z b : P}
    (h : ∀ t : ℝ, 0 < t → t < 1 →
      z 0 = (1 - t) * a 0 + t * b 0 → z 1 = (1 - t) * a 1 + t * b 1 → False) :
    ¬ Inside a z b := by
  intro hi
  obtain ⟨t, ht0, ht1, h0, h1⟩ := inside_coords hi
  exact h t ht0 ht1 h0 h1

private lemma disjoint_interiors_of_coords {a b c d : P}
    (h : ∀ t u : ℝ, 0 < t → t < 1 → 0 < u → u < 1 →
      (1 - t) * a 0 + t * b 0 = (1 - u) * c 0 + u * d 0 →
      (1 - t) * a 1 + t * b 1 = (1 - u) * c 1 + u * d 1 → False) :
    ∀ z, Inside a z b → Inside c z d → False := by
  intro z h1 h2
  obtain ⟨t, ht0, ht1, hz0, hz1⟩ := inside_coords h1
  obtain ⟨u, hu0, hu1, hz0', hz1'⟩ := inside_coords h2
  exact h t u ht0 ht1 hu0 hu1 (hz0.symm.trans hz0') (hz1.symm.trans hz1')

private lemma inside_midpoint {a b : P} (hne : a ≠ b) :
    Inside a (along a b (1 / 2)) b :=
  inside_at hne (by norm_num) (by norm_num)

private lemma dist_sq_eval (c x : P) :
    dist c x ^ 2 = (c 0 - x 0) ^ 2 + (c 1 - x 1) ^ 2 := by
  rw [dist_eq_norm, norm2]
  simp only [PiLp.sub_apply]
  ring

private lemma emptyDisk_right (x y : P)
    (hx : (x 0 - 1) ^ 2 + (x 1 - 1) ^ 2 = 2)
    (hy : (y 0 - 1) ^ 2 + (y 1 - 1) ^ 2 = 2) :
    EmptyDisk twoSqSites x y := by
  let c : P := WithLp.toLp 2 ![1, 1]
  have hc0 : c 0 = 1 := rfl
  have hc1 : c 1 = 1 := rfl
  have hdx : dist c x ^ 2 = 2 := by rw [dist_sq_eval, hc0, hc1]; linarith
  have hdy : dist c y ^ 2 = 2 := by rw [dist_sq_eval, hc0, hc1]; linarith
  refine ⟨c, ?_, ?_⟩
  · nlinarith [dist_nonneg (x := c) (y := x), dist_nonneg (x := c) (y := y)]
  · intro z hz
    have hdz : 2 ≤ dist c z ^ 2 := by
      rw [dist_sq_eval, hc0, hc1]
      simp only [twoSqSites, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [p00_0, p00_1, p02_0, p02_1, p20_0, p20_1, p22_0, p22_1, pm20_0, pm20_1, pm22_0, pm22_1]
    nlinarith [dist_nonneg (x := c) (y := x), dist_nonneg (x := c) (y := z)]

private lemma emptyDisk_left (x y : P)
    (hx : (x 0 + 1) ^ 2 + (x 1 - 1) ^ 2 = 2)
    (hy : (y 0 + 1) ^ 2 + (y 1 - 1) ^ 2 = 2) :
    EmptyDisk twoSqSites x y := by
  let c : P := WithLp.toLp 2 ![-1, 1]
  have hc0 : c 0 = -1 := rfl
  have hc1 : c 1 = 1 := rfl
  have hdx : dist c x ^ 2 = 2 := by rw [dist_sq_eval, hc0, hc1]; linarith
  have hdy : dist c y ^ 2 = 2 := by rw [dist_sq_eval, hc0, hc1]; linarith
  refine ⟨c, ?_, ?_⟩
  · nlinarith [dist_nonneg (x := c) (y := x), dist_nonneg (x := c) (y := y)]
  · intro z hz
    have hdz : 2 ≤ dist c z ^ 2 := by
      rw [dist_sq_eval, hc0, hc1]
      simp only [twoSqSites, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
        norm_num [p00_0, p00_1, p02_0, p02_1, p20_0, p20_1, p22_0, p22_1, pm20_0, pm20_1, pm22_0, pm22_1]
    nlinarith [dist_nonneg (x := c) (y := x), dist_nonneg (x := c) (y := z)]

private lemma inside_symm_local {a z b : P} (h : Inside a z b) : Inside b z a := by
  refine ⟨h.2.1, h.1, ?_⟩
  have hb := h.2.2
  unfold Between at hb ⊢
  rw [dist_comm b a, dist_comm b z, dist_comm z a, add_comm]
  exact hb

/-- 6 点严格镜面对称点集上的合法 `DT.Mesh`（但边集不镜面对称！）。 -/
private def twoSqMesh : Mesh where
  sites := twoSqSites
  edge := twoSqEdge
  ends := by
    intro x y h
    rcases h with h | h <;>
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      refine ⟨by simp [twoSqSites], by simp [twoSqSites], ?_⟩
    all_goals first
      | (apply pt_ne_of_coord0; norm_num [p00_0, p02_0, p20_0, p22_0, pm20_0, pm22_0]; done)
      | (apply pt_ne_of_coord1; norm_num [p00_1, p02_1, p20_1, p22_1, pm20_1, pm22_1])
  symm := by
    intro x y h
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h
  clear := by
    have hclear_undir : ∀ x y, twoSqUndir x y → Clear twoSqSites x y := by
      intro x y h z hz
      simp only [twoSqSites, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact not_inside_of_coords (fun t ht0 ht1 h0 h1 => by
        simp only [p00_0, p00_1, p02_0, p02_1, p20_0, p20_1, p22_0, p22_1, pm20_0, pm20_1, pm22_0, pm22_1] at h0 h1
        linarith)
    intro x y h
    rcases h with h | h
    · exact hclear_undir x y h
    · intro z hz hi
      exact hclear_undir y x h z hz (inside_symm_local hi)
  plane := by
    have hplane_undir : ∀ x y a b, twoSqUndir x y → twoSqUndir a b →
        ∀ z, Inside x z y → Inside a z b → (x = a ∧ y = b) := by
      intro x y a b hxy hab z hz1 hz2
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals first
        | exact ⟨rfl, rfl⟩
        | (exfalso; refine disjoint_interiors_of_coords (fun t u ht0 ht1 hu0 hu1 h0 h1 => by
            simp only [p00_0, p00_1, p02_0, p02_1, p20_0, p20_1, p22_0, p22_1, pm20_0, pm20_1, pm22_0, pm22_1] at h0 h1
            linarith) z hz1 hz2)
    intro x y a b hxy hab z hz1 hz2
    rcases hxy with h1 | h1 <;> rcases hab with h2 | h2
    · exact Or.inl (hplane_undir x y a b h1 h2 z hz1 hz2)
    · have := hplane_undir x y b a h1 h2 z hz1 (inside_symm_local hz2)
      exact Or.inr ⟨this.1, this.2⟩
    · have := hplane_undir y x a b h1 h2 z (inside_symm_local hz1) hz2
      exact Or.inr ⟨this.2, this.1⟩
    · have := hplane_undir y x b a h1 h2 z (inside_symm_local hz1) (inside_symm_local hz2)
      exact Or.inl ⟨this.2, this.1⟩
  maximal := by
    have hmid_eq : ∀ a b c d : P,
        a 0 + b 0 = c 0 + d 0 → a 1 + b 1 = c 1 + d 1 →
        along a b (1 / 2) = along c d (1 / 2) := by
      intro a b c d h0 h1
      apply PiLp.ext; intro i; fin_cases i
      · change along a b (1 / 2) 0 = along c d (1 / 2) 0
        simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
      · change along a b (1 / 2) 1 = along c d (1 / 2) 1
        simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
    have hnot_clear_00 : ¬ Clear twoSqSites pm20 p20 := by
      intro hc
      have hmid : along pm20 p20 (1 / 2) = p00 := by
        apply PiLp.ext; intro i; fin_cases i
        · change along pm20 p20 (1 / 2) 0 = p00 0
          simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p00_0, p20_0, pm20_0]; norm_num
        · change along pm20 p20 (1 / 2) 1 = p00 1
          simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p00_1, p20_1, pm20_1]; norm_num
      have hi : Inside pm20 p00 p20 := by
        rw [← hmid]
        exact inside_midpoint (pt_ne_of_coord0 (by norm_num [pm20_0, p20_0]))
      exact hc p00 (by simp [twoSqSites]) hi
    have hnot_clear_02 : ¬ Clear twoSqSites pm22 p22 := by
      intro hc
      have hmid : along pm22 p22 (1 / 2) = p02 := by
        apply PiLp.ext; intro i; fin_cases i
        · change along pm22 p22 (1 / 2) 0 = p02 0
          simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p02_0, p22_0, pm22_0]; norm_num
        · change along pm22 p22 (1 / 2) 1 = p02 1
          simp only [along, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, p02_1, p22_1, pm22_1]; norm_num
      have hi : Inside pm22 p02 p22 := by
        rw [← hmid]
        exact inside_midpoint (pt_ne_of_coord0 (by norm_num [pm22_0, p22_0]))
      exact hc p02 (by simp [twoSqSites]) hi
    have hnot_compat_diag : ∀ x y a b : P,
        x ≠ y → a ≠ b → twoSqEdge a b →
        x 0 + y 0 = a 0 + b 0 → x 1 + y 1 = a 1 + b 1 →
        ¬ Compatible twoSqEdge x y := by
      intro x y a b hxy hab hedge h0 h1 hcomp
      have hmid := hmid_eq x y a b h0 h1
      exact hcomp a b hedge (along x y (1 / 2)) (inside_midpoint hxy) (hmid ▸ inside_midpoint hab)
    intro x y hx hy hne hcl hcomp
    simp only [twoSqSites, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hne
      | (left; simp [twoSqUndir]; done)
      | (right; simp [twoSqUndir]; done)
      | exact absurd hcl hnot_clear_00
      | exact absurd (fun z hz hi => hcl z hz (inside_symm_local hi)) hnot_clear_00
      | exact absurd hcl hnot_clear_02
      | exact absurd (fun z hz hi => hcl z hz (inside_symm_local hi)) hnot_clear_02
      | (exfalso; refine hnot_compat_diag _ _ p00 p22 hne
          (pt_ne_of_coord0 (by norm_num [p00_0, p22_0]))
          (Or.inl (by simp [twoSqUndir])) ?_ ?_ hcomp <;>
          (norm_num [p00_0, p02_0, p20_0, p22_0, pm20_0, pm22_0, p00_1, p02_1, p20_1, p22_1, pm20_1, pm22_1]; done))
      | (exfalso; refine hnot_compat_diag _ _ p02 pm20 hne
          (pt_ne_of_coord0 (by norm_num [p02_0, pm20_0]))
          (Or.inl (by simp [twoSqUndir])) ?_ ?_ hcomp <;>
          (norm_num [p00_0, p02_0, p20_0, p22_0, pm20_0, pm22_0, p00_1, p02_1, p20_1, p22_1, pm20_1, pm22_1]; done))
      | (exfalso; refine hnot_compat_diag _ _ p00 p02 hne
          (pt_ne_of_coord1 (by norm_num [p00_1, p02_1]))
          (Or.inl (by simp [twoSqUndir])) ?_ ?_ hcomp <;>
          norm_num [p00_0, p02_0, p20_0, p22_0, pm20_0, pm22_0, p00_1, p02_1, p20_1, p22_1, pm20_1, pm22_1])
  empty := by
    have hempty_undir : ∀ x y, twoSqUndir x y → EmptyDisk twoSqSites x y := by
      intro x y h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact emptyDisk_right p00 p02 (by norm_num [p00_0, p00_1]) (by norm_num [p02_0, p02_1])
      · exact emptyDisk_right p00 p20 (by norm_num [p00_0, p00_1]) (by norm_num [p20_0, p20_1])
      · exact emptyDisk_right p20 p22 (by norm_num [p20_0, p20_1]) (by norm_num [p22_0, p22_1])
      · exact emptyDisk_right p22 p02 (by norm_num [p22_0, p22_1]) (by norm_num [p02_0, p02_1])
      · exact emptyDisk_right p00 p22 (by norm_num [p00_0, p00_1]) (by norm_num [p22_0, p22_1])
      · exact emptyDisk_left p00 pm20 (by norm_num [p00_0, p00_1]) (by norm_num [pm20_0, pm20_1])
      · exact emptyDisk_left pm20 pm22 (by norm_num [pm20_0, pm20_1]) (by norm_num [pm22_0, pm22_1])
      · exact emptyDisk_left pm22 p02 (by norm_num [pm22_0, pm22_1]) (by norm_num [p02_0, p02_1])
      · exact emptyDisk_left p02 pm20 (by norm_num [p02_0, p02_1]) (by norm_num [pm20_0, pm20_1])
    intro x y h
    rcases h with h | h
    · exact hempty_undir x y h
    · obtain ⟨c, heq, hle⟩ := hempty_undir y x h
      exact ⟨c, heq.symm, fun z hz => by rw [← heq]; exact hle z hz⟩

/-- **正式反例定理 1（双侧 `Barrier` 不可省略）**：
    存在严格合法的 `T : ℕ → Mesh`（每步点集 `twoSqSites` 均严格纵轴镜面对称！），
    以及右半平面两点 `p, q ∈ right (twoSqSites : Set P)`（`0 ≤ p 0 ∧ 0 ≤ q 0`），
    使得 `Barrier T p q` 成立，但镜像后的左半平面点对 `¬ Barrier T (mirror.f p) (mirror.f q)`！
    因此在 `T` 未必镜面对称时，从右 `Window` 构造左 `Window` 必须显式提供左臂 `Barrier`。 -/
theorem counterexample_barrier_not_auto_mirrored :
    ∃ T : ℕ → Mesh,
      (∀ n, ∀ z ∈ (T n).sites, mirror.f z ∈ (T n).sites) ∧
      ∃ p q : P,
        p ∈ right ((T 0).sites : Set P) ∧
        q ∈ right ((T 0).sites : Set P) ∧
        Barrier T p q ∧
        ¬ Barrier T (mirror.f p) (mirror.f q) := by
  let T : ℕ → Mesh := fun _ => twoSqMesh
  refine ⟨T, fun _ => twoSqSites_mirror_symm, p02, p20, ?_, ?_, ?_, ?_⟩
  · exact ⟨by simp [T, twoSqMesh, twoSqSites], by norm_num [p02_0]⟩
  · exact ⟨by simp [T, twoSqMesh, twoSqSites], by norm_num [p20_0]⟩
  · -- 右对角线 `(p00, p22)` 严格横截 `(p02, p20)`，故 `Barrier T p02 p20` 成立
    have hcuts : Cuts p02 p20 p22 p00 := by
      unfold Cuts turn
      norm_num [p00_0, p00_1, p02_0, p02_1, p20_0, p20_1, p22_0, p22_1]
    exact ⟨p22, p00, hcuts, fun _ => p22, fun _ => p00,
      tendsto_const_nhds, tendsto_const_nhds,
      Eventually.of_forall (fun _ => Or.inr (by simp [twoSqUndir]))⟩
  · -- 镜像点对 `(mirror.f p02, mirror.f p20) = (p02, pm20)` 本身就是 `twoSqMesh` 的边，
    -- 由 `barrier_excludes` 不可能存在 `Barrier T`！
    intro hbar
    have hm02 : mirror.f p02 = p02 := by
      apply PiLp.ext; intro i; fin_cases i <;> simp [mirror_apply_zero, mirror_apply_one, p02]
    have hm20 : mirror.f p20 = pm20 := by
      apply PiLp.ext; intro i; fin_cases i <;> simp [mirror_apply_zero, mirror_apply_one, p20, pm20]
    rw [hm02, hm20] at hbar
    exact barrier_excludes (j := id) strictMono_id
      (x := fun _ => p02) (y := fun _ => pm20)
      (fun _ => Or.inl (by simp [twoSqUndir]))
      tendsto_const_nhds tendsto_const_nhds hbar

/-- **正式反例定理 2（标签镜像差不变性不可省略）**：
    即使 `K`、`L`、`tag` 均严格纵轴镜面对称，若标签 `h` 不满足镜像差绝对值不变性
    （例如 `h(x, y) = x` 在左半平面改为 `2x`），则右半平面成立的 `Check` 无法自动镜像转移到左半平面！ -/
theorem counterexample_label_symmetry_needed :
    ∃ (K : Set P) (L : ℕ → Set P) (h : P → ℝ),
      (∀ z ∈ K, mirror.f z ∈ K) ∧
      Check K (fun _ _ => False) h L 0 0 ∧
      ¬ Check (mirror.f '' K) (fun _ _ => False) h (fun n => mirror.f '' L n) 0 0 := by
  let a : P := WithLp.toLp 2 ![0, 0]
  let b : P := WithLp.toLp 2 ![1, 0]
  let c : P := WithLp.toLp 2 ![-1, 0]
  let K : Set P := {a, b, c}
  let L : ℕ → Set P := fun _ => {a, b}
  let h : P → ℝ := fun z => if 0 ≤ z 0 then z 0 else 2 * z 0
  have hma : mirror.f a = a := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [mirror_apply_zero, mirror_apply_one, a]
  have hmb : mirror.f b = c := by
    apply PiLp.ext; intro i; fin_cases i <;> simp [mirror_apply_zero, mirror_apply_one, b, c]
  have hmc : mirror.f c = b := by rw [← hmb, mirror_involutive]
  have hK : ∀ z ∈ K, mirror.f z ∈ K := by
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact Or.inl hma
    · exact Or.inr (Or.inr hmb)
    · exact Or.inr (Or.inl hmc)
  have hdab : dist a b = 1 := by
    have hsq : dist a b ^ 2 = 1 := by
      rw [dist_eq_norm, norm2]; simp [a, b]
    nlinarith [dist_nonneg (x := a) (y := b)]
  have hdac : dist a c = 1 := by
    rw [← hma, ← hmb, mirror_dist, hdab]
  refine ⟨K, L, h, hK, ?_, ?_⟩
  · -- 右半平面 `{a, b}` 上 `|h q - h p| = dist p q`，故 `dist p q < |h q - h p|` 恒假
    intro p hp q hq _ _ _ gap
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · simp at gap
    · have : |h b - h a| = 1 := by simp [h, a, b]
      linarith
    · have : |h a - h b| = 1 := by simp [h, a, b]
      rw [dist_comm] at gap; linarith
    · simp at gap
  · -- 镜像后 `{a, c}` 上 `|h c - h a| = 2 > 1 = dist a c`，且存在支撑空圆 `Support K a c`
    intro hchk
    have haL : a ∈ mirror.f '' L 0 := ⟨a, Or.inl rfl, hma⟩
    have hcL : c ∈ mirror.f '' L 0 := ⟨b, Or.inr rfl, hmb⟩
    -- 构造支撑 `Support (mirror.f '' K) a c (2/3) (-1/3, 0)`：圆心 `(-1/2, 0)`、半径 `1/2`
    let v : P := WithLp.toLp 2 ![-(1 / 3 : ℝ), 0]
    have hnv : ‖v‖ = 1 / 3 := by
      have hsq : ‖v‖ ^ 2 = (1 / 3 : ℝ) ^ 2 := by rw [norm2]; norm_num [v]
      nlinarith [norm_nonneg v]
    have hsupp : Support (mirror.f '' K) a c (2 / 3) v := by
      refine ⟨by norm_num, by linarith, ?_, ?_⟩
      · simp only [val, norm2, dot2, a, c, v]; norm_num
      · rw [mirror_image_eq_self hK]
        intro z hz
        rcases hz with rfl | rfl | rfl <;>
          (simp only [val, norm2, dot2, a, b, c, v]; norm_num)
    have hgap : dist a c < |h c - h a| := by
      have hhc : h c = -2 := by simp [h, c]
      have hha : h a = 0 := by simp [h, a]
      rw [hdac, hhc, hha]; norm_num
    exact hchk a haL c hcL (2 / 3) v hsupp hgap

end Counterexamples

end

end WindowMirror
end DT

/-! ## 第八部分：全量公理核验 (`#print axioms`) -/

#print axioms DT.WindowMirror.mirror_eq_similarMirrorX
#print axioms DT.WindowMirror.mirror_f_eq_mirrorX
#print axioms DT.WindowMirror.left_eq_mirror_image_right
#print axioms DT.WindowMirror.right_eq_mirror_image_left
#print axioms DT.WindowMirror.abs_label_mirror_of_odd
#print axioms DT.WindowMirror.abs_label_mirror_of_const_sub
#print axioms DT.WindowMirror.mirrorSimilar_f
#print axioms DT.WindowMirror.mirrorSimilar_f_conj
#print axioms DT.WindowMirror.mirrorSimilar_involutive
#print axioms DT.WindowMirror.mirrorSimilar_realSim
#print axioms DT.WindowMirror.hasCopy_mirror
#print axioms DT.WindowMirror.tail_mirror
#print axioms DT.WindowMirror.band_mirror
#print axioms DT.WindowMirror.mirrorWindow
#print axioms DT.WindowMirror.mirrorWindowAt
#print axioms DT.WindowMirror.mirrorWindowOfOdd
#print axioms DT.WindowMirror.shell_mirror
#print axioms DT.WindowMirror.repeat_mirror
#print axioms DT.WindowMirror.mirrorWindow_frontSet_eq_K
#print axioms DT.WindowMirror.mirrorWindow_bodySet_eq_pool
#print axioms DT.WindowMirror.mirrorWindow_prev0
#print axioms DT.WindowMirror.mirrorShellRealization
#print axioms DT.WindowMirror.check_mirror
#print axioms DT.WindowMirror.mirrorWindow_adjacent
#print axioms DT.WindowMirror.mirrorWindow_adjacent_global
#print axioms DT.WindowMirror.mirrorWindow_six
#print axioms DT.WindowMirror.encloses_mirror
#print axioms DT.WindowMirror.pocket_mirror
#print axioms DT.WindowMirror.mirrorWindow_localWalls
#print axioms DT.WindowMirror.sweep_mirror
#print axioms DT.WindowMirror.arcData_mirror
#print axioms DT.WindowMirror.outer_mirror
#print axioms DT.WindowMirror.rail_mirror
#print axioms DT.WindowMirror.passed_mirror
#print axioms DT.WindowMirror.pocketPassed_mirror
#print axioms DT.WindowMirror.localWallsPassed_to_six
#print axioms DT.WindowMirror.mirrorWindow_localWallsPassed
#print axioms DT.WindowMirror.mirror_ne_self_of_x_pos
#print axioms DT.WindowMirror.dist_mirror_self_of_x_pos
#print axioms DT.WindowMirror.cal_of_odd_right
#print axioms DT.WindowMirror.sharp_adjacent_of_right
#print axioms DT.WindowMirror.sharp_adjacent_of_right_odd
#print axioms DT.WindowMirror.sharp_six_of_right_pocketPassed
#print axioms DT.WindowMirror.fullConfig_mirror_symm
#print axioms DT.WindowMirror.mapCircle_arc_image_Ioo
#print axioms DT.WindowMirror.circleFanTag_symm
#print axioms DT.WindowMirror.realRightTag_symm
#print axioms DT.WindowMirror.circleFanTag_right_shift
#print axioms DT.WindowMirror.realRightTag_keep
#print axioms DT.WindowMirror.circleFanTag_right_to_left
#print axioms DT.WindowMirror.circleFanTag_center_mirror
#print axioms DT.WindowMirror.circleFanTag_barrier
#print axioms DT.WindowMirror.realRightTag_bilateral_barrier
#print axioms DT.WindowMirror.r12k_mirror_window_bundle
#print axioms DT.WindowMirror.counterexample_barrier_not_auto_mirrored
#print axioms DT.WindowMirror.counterexample_label_symmetry_needed
