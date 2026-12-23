import Strict
import Extremum
import Padding

open Real Filter Topology
open DT.Ladder

namespace DT.Lean15E
noncomputable section

/-! # Lean15E：上界退化——定长有界半径序列的紧致提取与零半径极限 `Measured` 核查

本模块在独立命名空间 `DT.Lean15E` 内，针对论文 `Delaunay.tex` §3.2 与
`Lean05/Lean` 的 `Extremum.Boundary`、`Measured`、`StrictRun` 完成以下形式化证明：

1. **显式圆盘记录 `DiskRec` 与连续性**（`tendsto_radian`, `tendsto_xyArc`, `tendsto_toll`,
   `DiskConv.converges_step`, `tendsto_atX`）；
2. **定长有界半径序列的子列提取**（`compact_diskRec`, `compact_chain_subseq`,
   `compact_strictRun_subseq`, `measured_of_tracks_and_strictRun`）：
   - 保留固定长度 `N`、相邻门匹配 `ChainRec` 与 `Measured`；
   - 保留圆心轴序 `Pairwise (· ≤ ·)`（以及由 `StrictRun` 得到的区间界 `l₀ ≤ d.x ≤ r₀`）；
   - 保留门长 `toll`、双轨长 `r * (v i - u i)`、`Tracks` 与 `price` 极限；
   - 自动由有界半径 `r ≤ B` 与左端有界导出所有圆心 `|d.x|` 的一致上界；
   - 在极限门仍为 `SplitGate` 时保留 `atX` 收敛与轴序；
3. **极限半径 `r = 0` 的专项核查（绝不预设 `Boundary`）**：
   - `zero_radius_disk_collapse` / `zero_radius_disk_provides_measured_limit`：
     即使 `r_n → 0` 且角度参数在紧盒内任意震荡，子列极限仍直接给出合法 `DiskData (pole x) (pole x)`
     与 `Measured [⟨flat 0, 0⟩] [x] (pole x) (pole x)`；
   - `zero_radius_neighbor_axial_contact` / `not_all_zero_radius_of_lt`：
     零半径盘迫使其前后邻盘在该点触轴，且当 `l₀ < r₀` 时不可能所有盘半径皆为 `0`；
   - `zero_radius_reduces_strict_length`：若超标极限链 `U * (r₀ - l₀) < price xs` 含任一零半径盘，
     `classify_violation` + `strict_restored` 必输出盘数**严格更小**的 `StrictRun`；
   - `zero_radius_pieces_decomposition` / `zero_radius_pieces_decomposition_unconditional`：
     **不预设 `Boundary`，也不预设 `0 ≤ d.x ≤ 1`**，直接由 `chainRec_pole_le` 导出 `0 ≤ d.x ≤ 1`
     并构造 `Pieces (AsChain MeasuredRealizes) N 0 xs true true 1`（即 `Extremum.Boundary` 右支的确切形式）；
   - `zero_radius_abscissa_in_interval`：证明任意 `ChainRec ds (pole l) (pole r)` 中零半径盘
     必自动满足 `l ≤ d.x ≤ r`。
-/

/-! ## 一、显式圆盘记录与与 `DT.Ladder.DiskData` 的双向桥接 -/

structure DiskRec where
  x : ℝ
  r : ℝ
  a : ℝ
  hr : 0 ≤ r
  ha : 0 ≤ a
  bound : a ≤ π
  u : Pair
  v : Pair
  lo : ∀ i, -radian a i ≤ u i
  order : ∀ i, u i ≤ v i
  hi : ∀ i, v i ≤ radian a i

namespace DiskRec

def src (d : DiskRec) : Sites := fun i => xyArc d.x d.r d.a i (d.u i)
def dst (d : DiskRec) : Sites := fun i => xyArc d.x d.r d.a i (d.v i)
def leftX (d : DiskRec) : ℝ := d.x - d.r * sin d.a
def rightX (d : DiskRec) : ℝ := d.x + d.r * sin d.a
def step (d : DiskRec) : Step := ⟨fun i => d.r * (d.v i - d.u i), toll d.dst⟩

def toDiskData (d : DiskRec) : DiskData d.src d.dst where
  x := d.x
  r := d.r
  a := d.a
  hr := d.hr
  ha := d.ha
  bound := d.bound
  u := d.u
  v := d.v
  lo := d.lo
  order := d.order
  hi := d.hi
  start := fun _ => rfl
  stop := fun _ => rfl

@[simp] theorem toDiskData_x (d : DiskRec) : d.toDiskData.x = d.x := rfl
@[simp] theorem toDiskData_cost (d : DiskRec) : d.toDiskData.cost = d.step := rfl
@[simp] theorem toDiskData_leftX (d : DiskRec) : d.toDiskData.leftX = d.leftX := rfl
@[simp] theorem toDiskData_rightX (d : DiskRec) : d.toDiskData.rightX = d.rightX := rfl

def ofDiskData {p q : Sites} (d : DiskData p q) : DiskRec where
  x := d.x
  r := d.r
  a := d.a
  hr := d.hr
  ha := d.ha
  bound := d.bound
  u := d.u
  v := d.v
  lo := d.lo
  order := d.order
  hi := d.hi

@[simp] theorem ofDiskData_src {p q : Sites} (d : DiskData p q) : (ofDiskData d).src = p := by
  funext i; exact (d.start i).symm

@[simp] theorem ofDiskData_dst {p q : Sites} (d : DiskData p q) : (ofDiskData d).dst = q := by
  funext i; exact (d.stop i).symm

@[simp] theorem ofDiskData_x {p q : Sites} (d : DiskData p q) : (ofDiskData d).x = d.x := rfl

theorem ofDiskData_step_eq {p q : Sites} (d : DiskData p q) : (ofDiskData d).step = d.cost := by
  have hd : (ofDiskData d).dst = q := ofDiskData_dst d
  unfold step DiskData.cost
  rw [hd]
  rfl

theorem width (d : DiskRec) (i : Bool) : radian d.a i ≤ π := by
  cases i
  · simp [radian, d.ha]
  · exact d.bound

theorem abs_u_le_pi (d : DiskRec) (i : Bool) : |d.u i| ≤ π :=
  abs_le.mpr ⟨by linarith [d.lo i, d.width i], by linarith [d.order i, d.hi i, d.width i]⟩

theorem abs_v_le_pi (d : DiskRec) (i : Bool) : |d.v i| ≤ π :=
  abs_le.mpr ⟨by linarith [d.lo i, d.order i, d.width i], by linarith [d.hi i, d.width i]⟩

theorem dst_sub_src_x_abs (d : DiskRec) (i : Bool) :
    |d.dst i 0 - d.src i 0| ≤ 2 * d.r := by
  simp only [src, dst, xyArc, xy0]
  have h1 : |sin (d.v i) - sin (d.u i)| ≤ 2 := by
    calc |sin (d.v i) - sin (d.u i)|
        ≤ |sin (d.v i)| + |sin (d.u i)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (abs_sin_le_one _) (abs_sin_le_one _)
      _ = 2 := by norm_num
  have eq : d.x + d.r * sin (d.v i) - (d.x + d.r * sin (d.u i)) =
      d.r * (sin (d.v i) - sin (d.u i)) := by ring
  rw [eq, abs_mul, abs_of_nonneg d.hr]
  exact (mul_le_mul_of_nonneg_left h1 d.hr).trans_eq (by ring)

theorem abs_x_sub_src_x (d : DiskRec) (i : Bool) :
    |d.x - d.src i 0| ≤ d.r := by
  simp only [src, xyArc, xy0]
  have eq : d.x - (d.x + d.r * sin (d.u i)) = -(d.r * sin (d.u i)) := by ring
  rw [eq, abs_neg, abs_mul, abs_of_nonneg d.hr]
  exact (mul_le_mul_of_nonneg_left (abs_sin_le_one (d.u i)) d.hr).trans_eq (by ring)

theorem step_gate_nonneg (d : DiskRec) : 0 ≤ d.step.gate := dist_nonneg

theorem step_rail_nonneg (d : DiskRec) (i : Bool) : 0 ≤ d.step.rail i :=
  mul_nonneg d.hr (sub_nonneg.mpr (d.order i))

theorem ok_step (d : DiskRec) : ok (toll d.src) d.step := d.toDiskData.ok_step

/-- 水平平移不变性 -/
def shift (c : ℝ) (d : DiskRec) : DiskRec where
  x := d.x + c
  r := d.r
  a := d.a
  hr := d.hr
  ha := d.ha
  bound := d.bound
  u := d.u
  v := d.v
  lo := d.lo
  order := d.order
  hi := d.hi

@[simp] theorem shift_x (c : ℝ) (d : DiskRec) : (d.shift c).x = d.x + c := rfl
@[simp] theorem shift_r (c : ℝ) (d : DiskRec) : (d.shift c).r = d.r := rfl

theorem shift_src (c : ℝ) (d : DiskRec) (i : Bool) :
    (d.shift c).src i = xy (d.src i 0 + c) (d.src i 1) := by
  apply PiLp.ext; intro k; fin_cases k
  · simp [shift, src, xyArc]; ring
  · simp [shift, src, xyArc]

theorem shift_dst (c : ℝ) (d : DiskRec) (i : Bool) :
    (d.shift c).dst i = xy (d.dst i 0 + c) (d.dst i 1) := by
  apply PiLp.ext; intro k; fin_cases k
  · simp [shift, dst, xyArc]; ring
  · simp [shift, dst, xyArc]

theorem shift_step (c : ℝ) (d : DiskRec) : (d.shift c).step = d.step := by
  unfold step
  have hgate : toll (d.shift c).dst = toll d.dst := by
    unfold toll
    rw [shift_dst, shift_dst]
    have hsq : dist (xy (d.dst true 0 + c) (d.dst true 1))
        (xy (d.dst false 0 + c) (d.dst false 1)) ^ 2 =
        dist (d.dst true) (d.dst false) ^ 2 := by
      simp only [dist_eq_norm, norm2, PiLp.sub_apply, xy0, xy1]; ring
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hrail : (fun i => (d.shift c).r * ((d.shift c).v i - (d.shift c).u i)) =
      fun i => d.r * (d.v i - d.u i) := rfl
  rw [hrail, hgate]

/-- 零半径退化圆盘的构造 -/
def zeroDisk (x : ℝ) : DiskRec where
  x := x
  r := 0
  a := 0
  hr := le_rfl
  ha := le_rfl
  bound := pi_pos.le
  u := flat 0
  v := flat 0
  lo := fun i => by
    cases i
    · simp [radian, flat]; linarith [pi_pos]
    · simp [radian, flat]
  order := fun _ => le_rfl
  hi := fun i => by
    cases i
    · simp [radian, flat]; linarith [pi_pos]
    · simp [radian, flat]

end DiskRec

/-! ## 二、参数收敛、门收敛、轨长收敛与轴交点收敛 -/

theorem tendsto_radian {a : ℕ → ℝ} {a₀ : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (i : Bool) :
    Tendsto (fun n => radian (a n) i) atTop (𝓝 (radian a₀ i)) := by
  cases i
  · exact tendsto_const_nhds.sub ha
  · exact ha

theorem tendsto_coord {p : ℕ → P} {p₀ : P}
    (hp : Tendsto p atTop (𝓝 p₀)) (k : Fin 2) :
    Tendsto (fun n => p n k) atTop (𝓝 (p₀ k)) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) k).continuousAt.tendsto).comp hp

theorem tendsto_xy {x y : ℕ → ℝ} {x₀ y₀ : ℝ}
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) :
    Tendsto (fun n => xy (x n) (y n)) atTop (𝓝 (xy x₀ y₀)) := by
  have hf : Tendsto (fun n => (fun i : Fin 2 => if i = 0 then x n else y n))
      atTop (𝓝 (fun i : Fin 2 => if i = 0 then x₀ else y₀)) := by
    rw [tendsto_pi_nhds]
    intro i; fin_cases i
    · simpa using hx
    · simpa using hy
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt.tendsto.comp hf

theorem tendsto_xyArc {x r a t : ℕ → ℝ} {x₀ r₀ a₀ t₀ : ℝ} (i : Bool)
    (hx : Tendsto x atTop (𝓝 x₀)) (hr : Tendsto r atTop (𝓝 r₀))
    (ha : Tendsto a atTop (𝓝 a₀)) (ht : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun n => xyArc (x n) (r n) (a n) i (t n)) atTop (𝓝 (xyArc x₀ r₀ a₀ i t₀)) := by
  unfold xyArc
  exact tendsto_xy
    (hx.add (hr.mul (Real.continuous_sin.continuousAt.tendsto.comp ht)))
    (((tendsto_const_nhds.mul hr).mul
      ((Real.continuous_cos.continuousAt.tendsto.comp ht).sub
        (Real.continuous_cos.continuousAt.tendsto.comp (tendsto_radian ha i)))))

theorem tendsto_toll {q : ℕ → Sites} {q₀ : Sites}
    (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (q₀ i))) :
    Tendsto (fun n => toll (q n)) atTop (𝓝 (toll q₀)) :=
  (hq true).dist (hq false)

theorem tendsto_atX {p : ℕ → Sites} {p₀ : Sites}
    (hp : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 (p₀ i)))
    (hsplit : SplitGate p₀) :
    Tendsto (fun n => atX (p n)) atTop (𝓝 (atX p₀)) := by
  have coord (i : Bool) (k : Fin 2) : Tendsto (fun n => p n i k) atTop (𝓝 (p₀ i k)) :=
    tendsto_coord (hp i) k
  have hden_ne : p₀ true 1 - p₀ false 1 ≠ 0 := by linarith [hsplit.1, hsplit.2]
  unfold atX
  exact (((coord true 1).mul (coord false 0)).sub
    ((coord false 1).mul (coord true 0))).div
    ((coord true 1).sub (coord false 1)) hden_ne

theorem tendsto_pole {x : ℕ → ℝ} {x₀ : ℝ} (hx : Tendsto x atTop (𝓝 x₀)) (i : Bool) :
    Tendsto (fun n => pole (x n) i) atTop (𝓝 (pole x₀ i)) :=
  tendsto_xy hx tendsto_const_nhds

/-- 圆盘参数收敛 -/
structure DiskConv (seq : ℕ → DiskRec) (d : DiskRec) : Prop where
  hx : Tendsto (fun n => (seq n).x) atTop (𝓝 d.x)
  hr : Tendsto (fun n => (seq n).r) atTop (𝓝 d.r)
  ha : Tendsto (fun n => (seq n).a) atTop (𝓝 d.a)
  hu : ∀ i, Tendsto (fun n => (seq n).u i) atTop (𝓝 (d.u i))
  hv : ∀ i, Tendsto (fun n => (seq n).v i) atTop (𝓝 (d.v i))

theorem DiskConv.comp {seq : ℕ → DiskRec} {d : DiskRec} {j : ℕ → ℕ}
    (h : DiskConv seq d) (hj : StrictMono j) : DiskConv (seq ∘ j) d where
  hx := h.hx.comp hj.tendsto_atTop
  hr := h.hr.comp hj.tendsto_atTop
  ha := h.ha.comp hj.tendsto_atTop
  hu := fun i => (h.hu i).comp hj.tendsto_atTop
  hv := fun i => (h.hv i).comp hj.tendsto_atTop

theorem DiskConv.tendsto_src {seq : ℕ → DiskRec} {d : DiskRec}
    (h : DiskConv seq d) (i : Bool) :
    Tendsto (fun n => (seq n).src i) atTop (𝓝 (d.src i)) :=
  tendsto_xyArc i h.hx h.hr h.ha (h.hu i)

theorem DiskConv.tendsto_dst {seq : ℕ → DiskRec} {d : DiskRec}
    (h : DiskConv seq d) (i : Bool) :
    Tendsto (fun n => (seq n).dst i) atTop (𝓝 (d.dst i)) :=
  tendsto_xyArc i h.hx h.hr h.ha (h.hv i)

theorem DiskConv.tendsto_leftX {seq : ℕ → DiskRec} {d : DiskRec} (h : DiskConv seq d) :
    Tendsto (fun n => (seq n).leftX) atTop (𝓝 d.leftX) :=
  h.hx.sub (h.hr.mul (Real.continuous_sin.continuousAt.tendsto.comp h.ha))

theorem DiskConv.tendsto_rightX {seq : ℕ → DiskRec} {d : DiskRec} (h : DiskConv seq d) :
    Tendsto (fun n => (seq n).rightX) atTop (𝓝 d.rightX) :=
  h.hx.add (h.hr.mul (Real.continuous_sin.continuousAt.tendsto.comp h.ha))

theorem DiskConv.converges_step {seq : ℕ → DiskRec} {d : DiskRec} (h : DiskConv seq d) :
    Converges (fun n => (seq n).step) d.step :=
  ⟨tendsto_toll h.tendsto_dst, fun i => h.hr.mul ((h.hv i).sub (h.hu i))⟩

theorem DiskConv.tendsto_atX_src {seq : ℕ → DiskRec} {d : DiskRec}
    (h : DiskConv seq d) (hs : SplitGate d.src) :
    Tendsto (fun n => atX (seq n).src) atTop (𝓝 (atX d.src)) :=
  tendsto_atX h.tendsto_src hs

theorem DiskConv.tendsto_atX_dst {seq : ℕ → DiskRec} {d : DiskRec}
    (h : DiskConv seq d) (hd : SplitGate d.dst) :
    Tendsto (fun n => atX (seq n).dst) atTop (𝓝 (atX d.dst)) :=
  tendsto_atX h.tendsto_dst hd

/-- 单盘收敛保留 `SplitGate` 的弱符号，且在严格 `SplitGate` 极限下保留轴序 -/
theorem DiskConv.weak_split_dst {seq : ℕ → DiskRec} {d : DiskRec}
    (h : DiskConv seq d) (hsp : ∀ n, SplitGate (seq n).dst) :
    0 ≤ d.dst true 1 ∧ d.dst false 1 ≤ 0 := by
  constructor
  · exact ge_of_tendsto (tendsto_coord (h.tendsto_dst true) 1)
      (Eventually.of_forall fun n => (hsp n).1.le)
  · exact le_of_tendsto (tendsto_coord (h.tendsto_dst false) 1)
      (Eventually.of_forall fun n => (hsp n).2.le)

theorem DiskConv.axial_order_preserved {seq : ℕ → DiskRec} {d : DiskRec}
    (_h : DiskConv seq d) (hs : SplitGate d.src) (hd : SplitGate d.dst) :
    atX d.src ≤ atX d.dst :=
  (d.toDiskData.ordered_axis hs hd).1

/-- 单盘紧性：无须对 `r` 加正下界，允许 `r_n → 0`、`a_n → 0`、`a_n → π` -/
theorem compact_diskRec {X B : ℝ} (seq : ℕ → DiskRec)
    (hx_bd : ∀ n, |(seq n).x| ≤ X) (hr_bd : ∀ n, (seq n).r ≤ B) :
    ∃ (d : DiskRec) (j : ℕ → ℕ),
      StrictMono j ∧ DiskConv (seq ∘ j) d ∧ |d.x| ≤ X ∧ d.r ≤ B := by
  let K := (Set.Icc (-X) X ×ˢ Set.Icc (0 : ℝ) B) ×ˢ
    (Set.Icc (0 : ℝ) π ×ˢ
      ((Set.Icc (-π) π ×ˢ Set.Icc (-π) π) ×ˢ (Set.Icc (-π) π ×ˢ Set.Icc (-π) π)))
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).prod
      (isCompact_Icc.prod
        ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)))
  let f : ℕ → (ℝ × ℝ) × (ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) := fun n =>
    (((seq n).x, (seq n).r),
      ((seq n).a,
        (((seq n).u true, (seq n).u false), ((seq n).v true, (seq n).v false))))
  have hf : ∀ n, f n ∈ K := fun n => by
    refine ⟨⟨abs_le.mp (hx_bd n), ⟨(seq n).hr, hr_bd n⟩⟩,
      ⟨(seq n).ha, (seq n).bound⟩,
      ⟨⟨abs_le.mp ((seq n).abs_u_le_pi true), abs_le.mp ((seq n).abs_u_le_pi false)⟩,
        ⟨abs_le.mp ((seq n).abs_v_le_pi true), abs_le.mp ((seq n).abs_v_le_pi false)⟩⟩⟩
  obtain ⟨⟨⟨x₀, r₀⟩, ⟨a₀, ⟨⟨ut, uf⟩, ⟨vt, vf⟩⟩⟩⟩, hmem, j, hj, hlim⟩ := hK.tendsto_subseq hf
  have h1 := continuous_fst.continuousAt.tendsto.comp hlim
  have h2 := continuous_snd.continuousAt.tendsto.comp hlim
  have hx : Tendsto (fun n => (seq (j n)).x) atTop (𝓝 x₀) :=
    continuous_fst.continuousAt.tendsto.comp h1
  have hr : Tendsto (fun n => (seq (j n)).r) atTop (𝓝 r₀) :=
    continuous_snd.continuousAt.tendsto.comp h1
  have ha : Tendsto (fun n => (seq (j n)).a) atTop (𝓝 a₀) :=
    continuous_fst.continuousAt.tendsto.comp h2
  have hpair := continuous_snd.continuousAt.tendsto.comp h2
  have hup := continuous_fst.continuousAt.tendsto.comp hpair
  have hvp := continuous_snd.continuousAt.tendsto.comp hpair
  have hut : Tendsto (fun n => (seq (j n)).u true) atTop (𝓝 ut) :=
    continuous_fst.continuousAt.tendsto.comp hup
  have huf : Tendsto (fun n => (seq (j n)).u false) atTop (𝓝 uf) :=
    continuous_snd.continuousAt.tendsto.comp hup
  have hvt : Tendsto (fun n => (seq (j n)).v true) atTop (𝓝 vt) :=
    continuous_fst.continuousAt.tendsto.comp hvp
  have hvf : Tendsto (fun n => (seq (j n)).v false) atTop (𝓝 vf) :=
    continuous_snd.continuousAt.tendsto.comp hvp
  let u₀ : Pair := fun i => if i then ut else uf
  let v₀ : Pair := fun i => if i then vt else vf
  have hu : ∀ i, Tendsto (fun n => (seq (j n)).u i) atTop (𝓝 (u₀ i)) := fun i => by
    cases i; exact huf; exact hut
  have hv : ∀ i, Tendsto (fun n => (seq (j n)).v i) atTop (𝓝 (v₀ i)) := fun i => by
    cases i; exact hvf; exact hvt
  let d : DiskRec := {
    x := x₀
    r := r₀
    a := a₀
    hr := hmem.1.2.1
    ha := hmem.2.1.1
    bound := hmem.2.1.2
    u := u₀
    v := v₀
    lo := fun i => le_of_tendsto_of_tendsto ((tendsto_radian ha i).neg) (hu i)
      (Eventually.of_forall fun n => (seq (j n)).lo i)
    order := fun i => le_of_tendsto_of_tendsto (hu i) (hv i)
      (Eventually.of_forall fun n => (seq (j n)).order i)
    hi := fun i => le_of_tendsto_of_tendsto (hv i) (tendsto_radian ha i)
      (Eventually.of_forall fun n => (seq (j n)).hi i)
  }
  exact ⟨d, j, hj, ⟨hx, hr, ha, hu, hv⟩, abs_le.mpr hmem.1.1, hmem.1.2.2⟩

/-! ## 三、显式圆盘链 `ChainRec` 与定长子列紧致提取 -/

inductive ChainRec : List DiskRec → Sites → Sites → Prop
| one (d : DiskRec) : ChainRec [d] d.src d.dst
| cons (d : DiskRec) {ds : List DiskRec} {q : Sites} :
    ChainRec ds d.dst q → ChainRec (d :: ds) d.src q

theorem ChainRec.ne_nil {ds : List DiskRec} {p q : Sites} (h : ChainRec ds p q) : ds ≠ [] := by
  cases h <;> simp

theorem ChainRec.toMeasured {ds : List DiskRec} {p q : Sites} (h : ChainRec ds p q) :
    Measured (ds.map DiskRec.step) (ds.map DiskRec.x) p q := by
  induction h with
  | one d => exact .one d.toDiskData
  | cons d _ ih => exact .next d.toDiskData ih

theorem ChainRec.ofMeasured {ss : List Step} {cs : List ℝ} {p q : Sites}
    (h : Measured ss cs p q) :
    ∃ ds : List DiskRec, ChainRec ds p q ∧
      ds.map DiskRec.step = ss ∧ ds.map DiskRec.x = cs := by
  induction h with
  | one d =>
    refine ⟨[DiskRec.ofDiskData d], ?_, ?_, ?_⟩
    · have := ChainRec.one (DiskRec.ofDiskData d)
      simpa [DiskRec.ofDiskData_src, DiskRec.ofDiskData_dst] using this
    · simp [DiskRec.ofDiskData_step_eq]
    · simp
  | next d _ ih =>
    obtain ⟨ds, hc, hs, hx⟩ := ih
    refine ⟨DiskRec.ofDiskData d :: ds, ?_, ?_, ?_⟩
    · have h1 := ChainRec.cons (DiskRec.ofDiskData d) (by simpa [DiskRec.ofDiskData_dst] using hc)
      simpa [DiskRec.ofDiskData_src] using h1
    · simp [DiskRec.ofDiskData_step_eq, hs]
    · simp [hx]

theorem ChainRec.append {ds₁ ds₂ : List DiskRec} {p m q : Sites}
    (h₁ : ChainRec ds₁ p m) (h₂ : ChainRec ds₂ m q) :
    ChainRec (ds₁ ++ ds₂) p q := by
  induction h₁ with
  | one d => exact .cons d h₂
  | cons d _ ih => exact .cons d (ih h₂)

theorem ChainRec.shift {ds : List DiskRec} {p q : Sites} (c : ℝ)
    (h : ChainRec ds p q) :
    ChainRec (ds.map (DiskRec.shift c))
      (fun i => xy (p i 0 + c) (p i 1))
      (fun i => xy (q i 0 + c) (q i 1)) := by
  induction h with
  | one d =>
    have hsrc : (d.shift c).src = fun i => xy (d.src i 0 + c) (d.src i 1) :=
      funext (d.shift_src c)
    have hdst : (d.shift c).dst = fun i => xy (d.dst i 0 + c) (d.dst i 1) :=
      funext (d.shift_dst c)
    have h1 := ChainRec.one (d.shift c)
    rwa [hsrc, hdst] at h1
  | cons d _ ih =>
    have hsrc : (d.shift c).src = fun i => xy (d.src i 0 + c) (d.src i 1) :=
      funext (d.shift_src c)
    have hdst : (d.shift c).dst = fun i => xy (d.dst i 0 + c) (d.dst i 1) :=
      funext (d.shift_dst c)
    have h1 := ChainRec.cons (d.shift c) (hdst.symm ▸ ih)
    simpa only [List.map_cons, hsrc] using h1

theorem shift_pole (c x : ℝ) :
    (fun i : Bool => xy (pole x i 0 + c) (pole x i 1)) = pole (x + c) := by
  funext i; simp [pole]

/-- 平移 `Measured` 到起点 `pole 0` -/
theorem measured_shift_to_zero {ss : List Step} {cs : List ℝ} {l r : ℝ}
    (h : Measured ss cs (pole l) (pole r)) :
    Measured ss (cs.map (fun x => x - l)) (pole 0) (pole (r - l)) := by
  obtain ⟨ds, hc, hstep, hx⟩ := ChainRec.ofMeasured h
  have hsh := hc.shift (-l)
  rw [shift_pole, shift_pole] at hsh
  have hm := hsh.toMeasured
  have hstep_map : (ds.map (DiskRec.shift (-l))).map DiskRec.step = ss := by
    rw [List.map_map]
    have heq : (DiskRec.step ∘ DiskRec.shift (-l)) = DiskRec.step := funext (fun d => d.shift_step (-l))
    rw [heq, hstep]
  have hx_map : (ds.map (DiskRec.shift (-l))).map DiskRec.x = cs.map (fun x => x - l) := by
    rw [List.map_map, ← hx, List.map_map]
    simp [DiskRec.shift, Function.comp_def, sub_eq_add_neg]
  rw [hstep_map, hx_map] at hm
  simpa [sub_eq_add_neg] using hm

/-- `Measured` 链上所有步的门长非负 -/
theorem ChainRec.steps_gate_nonneg {ds : List DiskRec} {p q : Sites} (_h : ChainRec ds p q) :
    ∀ s ∈ ds.map DiskRec.step, 0 ≤ s.gate := by
  intro s hs
  obtain ⟨d, _, rfl⟩ := List.mem_map.mp hs
  exact d.step_gate_nonneg

/-- 若 `Measured` 终门为 `pole r`，则 `extend ss (flat 0) (flat 0) = ss` -/
theorem extend_flat_zero_of_last_gate_zero :
    ∀ {ss : List Step}, (∀ s, ss.getLast? = some s → s.gate = 0) →
      extend ss (flat 0) (flat 0) = ss
  | [], _ => rfl
  | [s], h => by
    have hg : s.gate = 0 := h s rfl
    cases s with
    | mk rail gate =>
      simp only at hg
      subst hg
      simp only [extend, flat, zero_add, add_zero]
  | s :: t :: rest, h => by
    have htail : ∀ u, (t :: rest).getLast? = some u → u.gate = 0 := by
      intro u hu
      exact h u (by simpa [List.getLast?_cons_cons] using hu)
    have ih := extend_flat_zero_of_last_gate_zero htail
    simp only [extend, flat, zero_add, ih]

theorem ChainRec.last_gate_zero_of_pole {ds : List DiskRec} {p : Sites} {r : ℝ}
    (h : ChainRec ds p (pole r)) :
    ∀ s, (ds.map DiskRec.step).getLast? = some s → s.gate = 0 := by
  generalize hq : pole r = q at h
  induction h with
  | one d =>
    intro s hs
    simp only [List.map_singleton, List.getLast?_singleton, Option.some.injEq] at hs
    subst hs
    change toll d.dst = 0
    rw [← hq]; simp [toll, pole]
  | cons d hc ih =>
    intro s hs
    have hne : List.map DiskRec.step _ ≠ [] := fun he => hc.ne_nil (List.map_eq_nil_iff.mp he)
    simp only [List.map_cons, List.getLast?_cons_of_ne_nil hne] at hs
    exact ih hq s hs

/-- 链上圆心横坐标界仅需左端界与半径界，无需额外假设 `|d.x| ≤ X` -/
theorem ChainRec.center_bound_of_radius_bound {ds : List DiskRec} {p q : Sites} {L₀ B : ℝ}
    (h : ChainRec ds p q) (hB : 0 ≤ B)
    (hp : |p true 0| ≤ L₀) (hr : ∀ d ∈ ds, d.r ≤ B) :
    ∀ d ∈ ds, |d.x| ≤ L₀ + (2 * ds.length + 1) * B := by
  induction h generalizing L₀ with
  | one d =>
    intro u hu
    have eq : u = d := List.mem_singleton.mp hu
    subst eq
    have h1 := DiskRec.abs_x_sub_src_x u true
    have h2 : |u.x| ≤ |u.src true 0| + |u.x - u.src true 0| := by
      simpa using abs_add_le (u.src true 0) (u.x - u.src true 0)
    have hdr := hr u (by simp)
    simp only [List.length_singleton, Nat.cast_one]
    linarith
  | @cons d rest q hc ih =>
    intro u hu
    have hdr : d.r ≤ B := hr d (by simp)
    have hx_d : |d.x| ≤ L₀ + B := by
      have h1 := DiskRec.abs_x_sub_src_x d true
      have h2 : |d.x| ≤ |d.src true 0| + |d.x - d.src true 0| := by
        simpa using abs_add_le (d.src true 0) (d.x - d.src true 0)
      linarith
    rcases List.mem_cons.mp hu with rfl | mem
    · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      nlinarith
    · have hdst : |d.dst true 0| ≤ L₀ + 2 * B := by
        have h1 := d.dst_sub_src_x_abs true
        have h2 : |d.dst true 0| ≤ |d.src true 0| + |d.dst true 0 - d.src true 0| := by
          simpa using abs_add_le (d.src true 0) (d.dst true 0 - d.src true 0)
        linarith
      have hih := ih hdst (fun z hz => hr z (List.mem_cons_of_mem _ hz)) u mem
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- 圆盘链的逐项参数收敛 -/
inductive ChainConv : (ℕ → List DiskRec) → List DiskRec → Prop
| nil : ChainConv (fun _ => []) []
| cons {d : ℕ → DiskRec} {d₀ : DiskRec} {ds : ℕ → List DiskRec} {ds₀ : List DiskRec} :
    DiskConv d d₀ → ChainConv ds ds₀ → ChainConv (fun n => d n :: ds n) (d₀ :: ds₀)

theorem ChainConv.comp {seq : ℕ → List DiskRec} {ds : List DiskRec} {j : ℕ → ℕ}
    (h : ChainConv seq ds) (hj : StrictMono j) : ChainConv (seq ∘ j) ds := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact .cons (hd.comp hj) ih

theorem ChainConv.tracks {seq : ℕ → List DiskRec} {ds : List DiskRec}
    (h : ChainConv seq ds) :
    Tracks (fun n => (seq n).map DiskRec.step) (ds.map DiskRec.step) := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih => exact .cons hd.converges_step ih

theorem ChainConv.length_eq {seq : ℕ → List DiskRec} {ds : List DiskRec}
    (h : ChainConv seq ds) : ∀ n, (seq n).length = ds.length := by
  induction h with
  | nil => intro _; rfl
  | cons _ _ ih => intro n; simp [ih n]

theorem ChainConv.tendsto_price {seq : ℕ → List DiskRec} {ds : List DiskRec}
    (h : ChainConv seq ds) :
    Tendsto (fun n => price ((seq n).map DiskRec.step)) atTop
      (𝓝 (price (ds.map DiskRec.step))) :=
  price_limit h.tracks

theorem ChainConv.mem_bound_le {seq : ℕ → List DiskRec} {ds : List DiskRec} {B : ℝ}
    (h : ChainConv seq ds) (hr : ∀ n, ∀ d ∈ seq n, d.r ≤ B) :
    ∀ d ∈ ds, d.r ≤ B := by
  induction h with
  | nil => intro _ hm; simp at hm
  | cons hd _ ih =>
    intro u hm
    rcases List.mem_cons.mp hm with rfl | mem
    · exact le_of_tendsto hd.hr (Eventually.of_forall fun n => hr n _ (by simp))
    · exact ih (fun n z hz => hr n z (List.mem_cons_of_mem _ hz)) u mem

theorem ChainConv.x_le_of_head {d : ℕ → DiskRec} {d₀ : DiskRec}
    {ds : ℕ → List DiskRec} {ds₀ : List DiskRec}
    (hd : DiskConv d d₀) (ht : ChainConv ds ds₀)
    (hle : ∀ n, ∀ u ∈ ds n, (d n).x ≤ u.x) :
    ∀ u₀ ∈ ds₀, d₀.x ≤ u₀.x := by
  induction ht with
  | nil => intro _ hm; simp at hm
  | cons hf _ ih =>
    intro u₀ hm
    rcases List.mem_cons.mp hm with rfl | mem
    · exact le_of_tendsto_of_tendsto hd.hx hf.hx (Eventually.of_forall fun n => hle n _ (by simp))
    · exact ih (fun n u hu => hle n u (List.mem_cons_of_mem _ hu)) u₀ mem

theorem ChainConv.pairwise_x_le {seq : ℕ → List DiskRec} {ds : List DiskRec}
    (h : ChainConv seq ds) (hord : ∀ n, ((seq n).map DiskRec.x).Pairwise (· ≤ ·)) :
    (ds.map DiskRec.x).Pairwise (· ≤ ·) := by
  induction h with
  | nil => simp
  | cons hd ht ih =>
    simp only [List.map_cons, List.pairwise_cons]
    refine ⟨?_, ih (fun n => (List.pairwise_cons.mp (hord n)).2)⟩
    intro x hx
    obtain ⟨u₀, hu₀, rfl⟩ := List.mem_map.mp hx
    exact ChainConv.x_le_of_head hd ht (fun n u hu =>
      (List.pairwise_cons.mp (hord n)).1 u.x (List.mem_map_of_mem hu)) u₀ hu₀

theorem ChainConv.mem_interval_bounds {seq : ℕ → List DiskRec} {ds : List DiskRec}
    {l r : ℕ → ℝ} {l₀ r₀ : ℝ}
    (h : ChainConv seq ds)
    (hl : Tendsto l atTop (𝓝 l₀)) (hr : Tendsto r atTop (𝓝 r₀))
    (hb : ∀ n, ∀ d ∈ seq n, l n ≤ d.x ∧ d.x ≤ r n) :
    ∀ d ∈ ds, l₀ ≤ d.x ∧ d.x ≤ r₀ := by
  induction h with
  | nil => intro _ hm; simp at hm
  | cons hd _ ih =>
    intro u hm
    rcases List.mem_cons.mp hm with rfl | mem
    · exact ⟨le_of_tendsto_of_tendsto hl hd.hx (Eventually.of_forall fun n => (hb n _ (by simp)).1),
             le_of_tendsto_of_tendsto hd.hx hr (Eventually.of_forall fun n => (hb n _ (by simp)).2)⟩
    · exact ih (fun n z hz => hb n z (List.mem_cons_of_mem _ hz)) u mem

theorem ChainRec.single_ends {d : DiskRec} {p q : Sites} (h : ChainRec [d] p q) :
    d.src = p ∧ d.dst = q := by
  cases h with
  | one _ => exact ⟨rfl, rfl⟩
  | cons _ hrest => exact (hrest.ne_nil rfl).elim

theorem ChainRec.cons_inv {d : DiskRec} {ds : List DiskRec} {p q : Sites}
    (h : ChainRec (d :: ds) p q) (hne : ds ≠ []) :
    d.src = p ∧ ChainRec ds d.dst q := by
  cases h with
  | one _ => exact (hne rfl).elim
  | cons _ hrest => exact ⟨rfl, hrest⟩

theorem ChainConv.preserves_chainRec {seq : ℕ → List DiskRec} {ds : List DiskRec}
    {p q : ℕ → Sites} {p₀ q₀ : Sites}
    (h : ChainConv seq ds)
    (hc : ∀ n, ChainRec (seq n) (p n) (q n))
    (hp : ∀ i, Tendsto (fun n => p n i) atTop (𝓝 (p₀ i)))
    (hq : ∀ i, Tendsto (fun n => q n i) atTop (𝓝 (q₀ i))) :
    ChainRec ds p₀ q₀ := by
  induction h generalizing p q p₀ q₀ with
  | nil => exact ((hc 0).ne_nil rfl).elim
  | @cons d d₀ tail ds₀ hd ht ih =>
    cases ht with
    | nil =>
      have hsrc : d₀.src = p₀ := funext fun i =>
        tendsto_nhds_unique (hd.tendsto_src i)
          ((hp i).congr' (Eventually.of_forall fun n => congrFun (hc n).single_ends.1.symm i))
      have hdst : d₀.dst = q₀ := funext fun i =>
        tendsto_nhds_unique (hd.tendsto_dst i)
          ((hq i).congr' (Eventually.of_forall fun n => congrFun (hc n).single_ends.2.symm i))
      rw [← hsrc, ← hdst]
      exact .one d₀
    | @cons e e₀ tail' ds₀' he ht' =>
      have hsrc : d₀.src = p₀ := funext fun i =>
        tendsto_nhds_unique (hd.tendsto_src i)
          ((hp i).congr' (Eventually.of_forall fun n =>
            congrFun ((hc n).cons_inv (by simp)).1.symm i))
      have htail : ∀ n, ChainRec (e n :: tail' n) (d n).dst (q n) := fun n =>
        ((hc n).cons_inv (by simp)).2
      have hrec := ih htail hd.tendsto_dst hq
      rw [← hsrc]
      exact .cons d₀ hrec

/-- 定长有界参数圆盘列表的紧性提取 -/
theorem compact_diskList {X B : ℝ} {N : ℕ} (seq : ℕ → List DiskRec)
    (hlen : ∀ n, (seq n).length = N)
    (hx_bd : ∀ n, ∀ d ∈ seq n, |(d.x)| ≤ X)
    (hr_bd : ∀ n, ∀ d ∈ seq n, d.r ≤ B) :
    ∃ (ds : List DiskRec) (j : ℕ → ℕ),
      ds.length = N ∧ StrictMono j ∧ ChainConv (seq ∘ j) ds := by
  induction N generalizing seq with
  | zero =>
    have hz : seq = fun _ => [] := funext fun n => List.length_eq_zero_iff.mp (hlen n)
    subst hz
    exact ⟨[], id, rfl, strictMono_id, .nil⟩
  | succ N ih =>
    have hnz (n) : seq n ≠ [] := by intro h; have := hlen n; simp [h] at this
    let a : ℕ → DiskRec := fun n => (seq n).head (hnz n)
    obtain ⟨d₀, k, hk, hd, _, _⟩ := compact_diskRec a
      (fun n => hx_bd n _ (List.head_mem (hnz n)))
      (fun n => hr_bd n _ (List.head_mem (hnz n)))
    obtain ⟨ds₀, j, hlen₀, hj, htail⟩ := ih (fun n => (seq (k n)).tail)
      (fun n => by simp [hlen])
      (fun n u hu => hx_bd (k n) u (List.mem_of_mem_tail hu))
      (fun n u hu => hr_bd (k n) u (List.mem_of_mem_tail hu))
    refine ⟨d₀ :: ds₀, k ∘ j, by simp [hlen₀], hk.comp hj, ?_⟩
    have heq : seq ∘ (k ∘ j) = fun n => a (k (j n)) :: (seq (k (j n))).tail :=
      funext fun n => (List.cons_head_tail (hnz (k (j n)))).symm
    rw [heq]
    exact .cons (hd.comp hj) htail

/-- 主定理 1：固定长度有界半径圆盘链序列的子列提取（无须 `r` 正下界，无须预设 `|d.x|` 界） -/
theorem compact_chain_subseq {N : ℕ} {B L₀ : ℝ} {l r : ℕ → ℝ} {l₀ r₀ : ℝ}
    (seq : ℕ → List DiskRec)
    (hlen : ∀ n, (seq n).length = N)
    (hchain : ∀ n, ChainRec (seq n) (pole (l n)) (pole (r n)))
    (hB : 0 ≤ B)
    (hr_bd : ∀ n, ∀ d ∈ seq n, d.r ≤ B)
    (hord : ∀ n, ((seq n).map DiskRec.x).Pairwise (· ≤ ·))
    (hl_bd : ∀ n, |l n| ≤ L₀)
    (hl : Tendsto l atTop (𝓝 l₀)) (hr : Tendsto r atTop (𝓝 r₀)) :
    ∃ (ds : List DiskRec) (j : ℕ → ℕ),
      ds.length = N ∧ StrictMono j ∧ ChainConv (seq ∘ j) ds ∧
      ChainRec ds (pole l₀) (pole r₀) ∧
      Measured (ds.map DiskRec.step) (ds.map DiskRec.x) (pole l₀) (pole r₀) ∧
      (ds.map DiskRec.x).Pairwise (· ≤ ·) ∧
      (∀ d ∈ ds, d.r ≤ B) ∧
      Tracks (fun n => (seq (j n)).map DiskRec.step) (ds.map DiskRec.step) ∧
      Tendsto (fun n => price ((seq (j n)).map DiskRec.step)) atTop
        (𝓝 (price (ds.map DiskRec.step))) := by
  have hx_bd : ∀ n, ∀ d ∈ seq n, |d.x| ≤ L₀ + (2 * (N : ℝ) + 1) * B := by
    intro n d hd
    have := (hchain n).center_bound_of_radius_bound hB (by simpa [pole] using hl_bd n) (hr_bd n) d hd
    rwa [hlen n] at this
  obtain ⟨ds, j, hlen₀, hj, hconv⟩ := compact_diskList seq hlen hx_bd hr_bd
  have hc₀ : ChainRec ds (pole l₀) (pole r₀) :=
    hconv.preserves_chainRec (fun n => hchain (j n))
      (tendsto_pole (hl.comp hj.tendsto_atTop))
      (tendsto_pole (hr.comp hj.tendsto_atTop))
  have hm₀ := hc₀.toMeasured
  have hord₀ := hconv.pairwise_x_le (fun n => hord (j n))
  have hr₀ := hconv.mem_bound_le (fun n => hr_bd (j n))
  exact ⟨ds, j, hlen₀, hj, hconv, hc₀, hm₀, hord₀, hr₀, hconv.tracks, hconv.tendsto_price⟩

/-! ## 四、从 `StrictRun` 到 `ChainRec` 与 `compact_strictRun_subseq` -/

theorem split_stop_bounds {p q : Sites} (d : DiskData p q) (hq : SplitGate q) :
    0 < d.r ∧ 0 < d.a ∧ d.a < π := by
  have hr : 0 < d.r := by
    rcases d.hr.eq_or_lt with h0 | hlt
    · have hy := hq.1; rw [d.stop true] at hy; simp [xyArc, ← h0] at hy
    · exact hlt
  have ha : 0 < d.a := by
    rcases d.ha.eq_or_lt with h0 | hlt
    · have hv_lo := (d.lo true).trans (d.order true)
      have hv_hi := d.hi true
      simp [radian, ← h0] at hv_lo hv_hi
      have hv : d.v true = 0 := le_antisymm hv_hi hv_lo
      have hy := hq.1; rw [d.stop true] at hy; simp [xyArc, radian, ← h0, hv] at hy
    · exact hlt
  have hapi : d.a < π := by
    rcases d.bound.eq_or_lt with hpi | hlt
    · have hv_lo := (d.lo false).trans (d.order false)
      have hv_hi := d.hi false
      simp [radian, hpi] at hv_lo hv_hi
      have hv : d.v false = 0 := le_antisymm hv_hi hv_lo
      have hy := hq.2; rw [d.stop false] at hy; simp [xyArc, radian, hpi, hv] at hy
    · exact hlt
  exact ⟨hr, ha, hapi⟩

theorem split_start_bounds {p q : Sites} (d : DiskData p q) (hp : SplitGate p) :
    0 < d.r ∧ 0 < d.a ∧ d.a < π := by
  have hr : 0 < d.r := by
    rcases d.hr.eq_or_lt with h0 | hlt
    · have hy := hp.1; rw [d.start true] at hy; simp [xyArc, ← h0] at hy
    · exact hlt
  have ha : 0 < d.a := by
    rcases d.ha.eq_or_lt with h0 | hlt
    · have hu_lo := d.lo true
      have hu_hi := (d.order true).trans (d.hi true)
      simp [radian, ← h0] at hu_lo hu_hi
      have hu : d.u true = 0 := le_antisymm hu_hi hu_lo
      have hy := hp.1; rw [d.start true] at hy; simp [xyArc, radian, ← h0, hu] at hy
    · exact hlt
  have hapi : d.a < π := by
    rcases d.bound.eq_or_lt with hpi | hlt
    · have hu_lo := d.lo false
      have hu_hi := (d.order false).trans (d.hi false)
      simp [radian, hpi] at hu_lo hu_hi
      have hu : d.u false = 0 := le_antisymm hu_hi hu_lo
      have hy := hp.2; rw [d.start false] at hy; simp [xyArc, radian, hpi, hu] at hy
    · exact hlt
  exact ⟨hr, ha, hapi⟩

theorem StrictTail_to_chainRec {x v : ℝ} {p : Sites} {ss : List Step}
    (hp : SplitGate p) (h : StrictTail x p ss v) :
    ∃ ds : List DiskRec,
      ChainRec ds p (pole v) ∧
      ds.map DiskRec.step = ss ∧
      (ds.map DiskRec.x).Pairwise (· < ·) ∧
      (∀ d ∈ ds, x < d.x ∧ d.x < v) ∧
      (∀ d ∈ ds, 0 < d.r ∧ 0 < d.a ∧ d.a < π) ∧
      1 ≤ ds.length := by
  induction h with
  | @last x p q d hxd hpx =>
    obtain ⟨hr, ha, hapi⟩ := split_start_bounds d hp
    have hlt_v : d.x < d.rightX := by
      unfold DiskData.rightX
      linarith [mul_pos hr (sin_pos_of_pos_of_lt_pi ha hapi)]
    let dr := DiskRec.ofDiskData d.resetRight
    have hsrc : dr.src = p := DiskRec.ofDiskData_src d.resetRight
    have hdst : dr.dst = pole d.rightX := DiskRec.ofDiskData_dst d.resetRight
    refine ⟨[dr], ?_, ?_, ?_, ?_, ?_, by simp⟩
    · have := ChainRec.one dr; rwa [hsrc, hdst] at this
    · simp [dr, DiskRec.ofDiskData_step_eq]
    · simp
    · intro u hu; have := List.mem_singleton.mp hu; subst this; exact ⟨hxd, hlt_v⟩
    · intro u hu; have := List.mem_singleton.mp hu; subst this; exact ⟨hr, ha, hapi⟩
  | @next x v p q ss d hxd hq hpx _ ih =>
    obtain ⟨hr, ha, hapi⟩ := split_stop_bounds d hq
    obtain ⟨ds, hc, hstep, hord, hbd, hpos, hlen⟩ := ih hq
    let dr := DiskRec.ofDiskData d
    have hsrc : dr.src = p := DiskRec.ofDiskData_src d
    have hdst : dr.dst = q := DiskRec.ofDiskData_dst d
    have hdx_lt_v : d.x < v := by
      cases ds with
      | nil => exact (hc.ne_nil rfl).elim
      | cons e _ => exact (hbd e (by simp)).1.trans (hbd e (by simp)).2 |>.trans_le (le_refl _)
    -- Note: (hbd e ...).1 : d.x < e.x, (hbd e ...).2 : e.x < v
    have hdx_v : d.x < v := by
      cases ds with
      | nil => exact (hc.ne_nil rfl).elim
      | cons e _ => exact (hbd e (by simp)).1.trans (hbd e (by simp)).2
    refine ⟨dr :: ds, ?_, ?_, ?_, ?_, ?_, by simp⟩
    · have := ChainRec.cons dr (hdst.symm ▸ hc); rwa [hsrc] at this
    · simp [dr, DiskRec.ofDiskData_step_eq, hstep]
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, hord⟩
      intro y hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      exact (hbd e he).1
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | mem
      · exact ⟨hxd, hdx_v⟩
      · exact ⟨hxd.trans (hbd u mem).1, (hbd u mem).2⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | mem
      · exact ⟨hr, ha, hapi⟩
      · exact hpos u mem

/-- `StrictRun` 严格导出 `ChainRec`、`Measured`、严格中心序与严格区间界 `L < d.x < R` -/
theorem StrictRun_to_chainRec {L R : ℝ} {ss : List Step} (h : StrictRun L ss R) :
    ∃ ds : List DiskRec,
      ChainRec ds (pole L) (pole R) ∧
      ds.map DiskRec.step = ss ∧
      (ds.map DiskRec.x).Pairwise (· < ·) ∧
      (∀ d ∈ ds, L < d.x ∧ d.x < R) ∧
      (∀ d ∈ ds, 0 < d.r ∧ 0 < d.a ∧ d.a < π) ∧
      2 ≤ ds.length := by
  cases h with
  | @first v p q ss d hq hlq htail =>
    obtain ⟨hr, ha, hapi⟩ := split_stop_bounds d hq
    obtain ⟨ds, hc, hstep, hord, hbd, hpos, hlen⟩ := StrictTail_to_chainRec hq htail
    let dr := DiskRec.ofDiskData d.resetLeft
    have hsrc : dr.src = pole d.leftX := DiskRec.ofDiskData_src d.resetLeft
    have hdst : dr.dst = q := DiskRec.ofDiskData_dst d.resetLeft
    have hl_lt_dx : d.leftX < d.x := by
      unfold DiskData.leftX
      linarith [mul_pos hr (sin_pos_of_pos_of_lt_pi ha hapi)]
    have hdx_lt_end : d.x < R := by
      cases ds with
      | nil => exact (hc.ne_nil rfl).elim
      | cons e _ => exact (hbd e (by simp)).1.trans (hbd e (by simp)).2
    refine ⟨dr :: ds, ?_, ?_, ?_, ?_, ?_, by simp; omega⟩
    · have := ChainRec.cons dr (hdst.symm ▸ hc); rwa [hsrc] at this
    · simp [dr, DiskRec.ofDiskData_step_eq, hstep]
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨?_, hord⟩
      intro y hy
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
      exact (hbd e he).1
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | mem
      · exact ⟨hl_lt_dx, hdx_lt_end⟩
      · exact ⟨hl_lt_dx.trans (hbd u mem).1, (hbd u mem).2⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | mem
      · exact ⟨hr, ha, hapi⟩
      · exact hpos u mem

/-- 主定理 2：`StrictRun` 定长有界半径序列的子列提取（直接保留 `[l₀, r₀]` 区间界、门、轴序与轨长） -/
theorem compact_strictRun_subseq {N : ℕ} {B : ℝ} {l r : ℕ → ℝ} {l₀ r₀ : ℝ}
    {ss : ℕ → List Step}
    (_hrun : ∀ n, StrictRun (l n) (ss n) (r n))
    (hlen : ∀ n, (ss n).length = N)
    (_hB : 0 ≤ B)
    (hbound : ∀ n, ∃ ds : List DiskRec,
      ChainRec ds (pole (l n)) (pole (r n)) ∧
      ds.map DiskRec.step = ss n ∧
      (ds.map DiskRec.x).Pairwise (· < ·) ∧
      (∀ d ∈ ds, l n < d.x ∧ d.x < r n) ∧
      (∀ d ∈ ds, d.r ≤ B))
    (hl : Tendsto l atTop (𝓝 l₀)) (hr : Tendsto r atTop (𝓝 r₀)) :
    ∃ (ds : List DiskRec) (j : ℕ → ℕ),
      ds.length = N ∧ StrictMono j ∧
      ChainRec ds (pole l₀) (pole r₀) ∧
      Measured (ds.map DiskRec.step) (ds.map DiskRec.x) (pole l₀) (pole r₀) ∧
      (ds.map DiskRec.x).Pairwise (· ≤ ·) ∧
      (∀ d ∈ ds, l₀ ≤ d.x ∧ d.x ≤ r₀) ∧
      (∀ d ∈ ds, d.r ≤ B) ∧
      Tracks (ss ∘ j) (ds.map DiskRec.step) ∧
      Tendsto (fun n => price (ss (j n))) atTop (𝓝 (price (ds.map DiskRec.step))) := by
  choose seq hchain hstep hord hx_in hrad using hbound
  have hlen_seq : ∀ n, (seq n).length = N := fun n => by
    rw [← List.length_map DiskRec.step, hstep n, hlen n]
  obtain ⟨Ml, hMl⟩ := isBounded_iff_forall_norm_le.mp hl.cauchySeq.isBounded_range
  obtain ⟨Mr, hMr⟩ := isBounded_iff_forall_norm_le.mp hr.cauchySeq.isBounded_range
  let X := max Ml Mr
  have hx_bd : ∀ n, ∀ d ∈ seq n, |d.x| ≤ X := fun n d hd => by
    have ⟨h1, h2⟩ := hx_in n d hd
    have ⟨hl1, hl2⟩ := abs_le.mp (show |l n| ≤ Ml by simpa [Real.norm_eq_abs] using hMl (l n) ⟨n, rfl⟩)
    have ⟨hr1, hr2⟩ := abs_le.mp (show |r n| ≤ Mr by simpa [Real.norm_eq_abs] using hMr (r n) ⟨n, rfl⟩)
    exact abs_le.mpr ⟨by linarith [le_max_left Ml Mr], by linarith [le_max_right Ml Mr]⟩
  obtain ⟨ds, j, hlen₀, hj, hconv⟩ := compact_diskList seq hlen_seq hx_bd hrad
  have hc₀ : ChainRec ds (pole l₀) (pole r₀) :=
    hconv.preserves_chainRec (fun n => hchain (j n))
      (tendsto_pole (hl.comp hj.tendsto_atTop))
      (tendsto_pole (hr.comp hj.tendsto_atTop))
  have hord₀ := hconv.pairwise_x_le (fun n => (hord (j n)).imp le_of_lt)
  have hint₀ := hconv.mem_interval_bounds (hl.comp hj.tendsto_atTop) (hr.comp hj.tendsto_atTop)
    (fun n d hd => ⟨(hx_in (j n) d hd).1.le, (hx_in (j n) d hd).2.le⟩)
  have hr₀ := hconv.mem_bound_le (fun n => hrad (j n))
  have htr : Tracks (ss ∘ j) (ds.map DiskRec.step) := by
    have heq : ss ∘ j = fun n => (seq (j n)).map DiskRec.step := funext fun n => (hstep (j n)).symm
    rw [heq]; exact hconv.tracks
  exact ⟨ds, j, hlen₀, hj, hc₀, hc₀.toMeasured, hord₀, hint₀, hr₀, htr, price_limit htr⟩

/-- 与 `Extremum.Boundary` 接口对齐：若 `Tracks ss xs` 已抽出且每项具有有界半径圆盘链，
    再取进一步子列并由极限唯一性得出 `Measured xs cs (pole l₀) (pole r₀)` -/
theorem tracks_comp {ss : ℕ → List Step} {xs : List Step} {j : ℕ → ℕ}
    (hj : StrictMono j) (h : Tracks ss xs) : Tracks (ss ∘ j) xs := by
  induction h with
  | nil => exact .nil
  | cons hd _ ih =>
    exact .cons ⟨hd.1.comp hj.tendsto_atTop, fun i => (hd.2 i).comp hj.tendsto_atTop⟩ ih

theorem tracks_nil_inv {ys : List Step} (h : Tracks (fun _ => []) ys) : ys = [] := by
  generalize heq : (fun _ : ℕ => ([] : List Step)) = f at h
  cases h with
  | nil => rfl
  | cons _ _ =>
    have := congrFun heq 0; simp at this

theorem tracks_cons_inv {s : ℕ → Step} {tail : ℕ → List Step} {ys : List Step}
    (h : Tracks (fun n => s n :: tail n) ys) :
    ∃ y zs, ys = y :: zs ∧ Converges s y ∧ Tracks tail zs := by
  generalize heq : (fun n => s n :: tail n) = f at h
  cases h with
  | nil =>
    have := congrFun heq 0; simp at this
  | @cons s' y tail' zs' hs ht =>
    have hs_eq : s = s' := funext fun n => (List.cons.inj (congrFun heq n)).1
    have ht_eq : tail = tail' := funext fun n => (List.cons.inj (congrFun heq n)).2
    subst hs_eq; subst ht_eq
    exact ⟨y, zs', rfl, hs, ht⟩

theorem tracks_unique {ss : ℕ → List Step} {xs ys : List Step}
    (h1 : Tracks ss xs) (h2 : Tracks ss ys) : xs = ys := by
  induction h1 generalizing ys with
  | nil => exact (tracks_nil_inv h2).symm
  | @cons s x tail tx hs _ ih =>
    obtain ⟨y, zs, rfl, hy, ht⟩ := tracks_cons_inv h2
    have hg : x.gate = y.gate := tendsto_nhds_unique hs.1 hy.1
    have hrail : x.rail = y.rail := funext fun i => tendsto_nhds_unique (hs.2 i) (hy.2 i)
    have hxy : x = y := by cases x; cases y; simp_all
    rw [hxy, ih ht]

theorem tracks_length_eq {ss : ℕ → List Step} {xs : List Step}
    (h : Tracks ss xs) : ∀ n, (ss n).length = xs.length := by
  induction h with
  | nil => intro _; rfl
  | cons _ _ ih => intro n; simp [ih n]

theorem tracks_limit_eq_of_subseq {ss : ℕ → List Step} {xs ys : List Step} {j : ℕ → ℕ}
    (hj : StrictMono j) (h1 : Tracks ss xs) (h2 : Tracks (ss ∘ j) ys) :
    xs = ys :=
  tracks_unique (tracks_comp hj h1) h2

theorem measured_of_tracks_and_chains {ss : ℕ → List Step} {xs : List Step}
    {B : ℝ} {l r : ℕ → ℝ} {l₀ r₀ : ℝ}
    (htr : Tracks ss xs)
    (_hB : 0 ≤ B)
    (hchains : ∀ n, ∃ ds : List DiskRec,
      ChainRec ds (pole (l n)) (pole (r n)) ∧
      ds.map DiskRec.step = ss n ∧
      (ds.map DiskRec.x).Pairwise (· ≤ ·) ∧
      (∀ d ∈ ds, l n ≤ d.x ∧ d.x ≤ r n) ∧
      (∀ d ∈ ds, d.r ≤ B))
    (hl : Tendsto l atTop (𝓝 l₀)) (hr : Tendsto r atTop (𝓝 r₀)) :
    ∃ ds : List DiskRec,
      ds.map DiskRec.step = xs ∧
      ChainRec ds (pole l₀) (pole r₀) ∧
      Measured xs (ds.map DiskRec.x) (pole l₀) (pole r₀) ∧
      (ds.map DiskRec.x).Pairwise (· ≤ ·) ∧
      (∀ d ∈ ds, l₀ ≤ d.x ∧ d.x ≤ r₀) ∧
      (∀ d ∈ ds, d.r ≤ B) := by
  choose seq hchain hstep hord hx_in hrad using hchains
  have hlen_seq : ∀ n, (seq n).length = xs.length := fun n => by
    rw [← List.length_map DiskRec.step, hstep n, tracks_length_eq htr n]
  obtain ⟨Ml, hMl⟩ := isBounded_iff_forall_norm_le.mp hl.cauchySeq.isBounded_range
  obtain ⟨Mr, hMr⟩ := isBounded_iff_forall_norm_le.mp hr.cauchySeq.isBounded_range
  let X := max Ml Mr
  have hx_bd : ∀ n, ∀ d ∈ seq n, |d.x| ≤ X := fun n d hd => by
    have ⟨h1, h2⟩ := hx_in n d hd
    have ⟨hl1, hl2⟩ := abs_le.mp (show |l n| ≤ Ml by simpa [Real.norm_eq_abs] using hMl (l n) ⟨n, rfl⟩)
    have ⟨hr1, hr2⟩ := abs_le.mp (show |r n| ≤ Mr by simpa [Real.norm_eq_abs] using hMr (r n) ⟨n, rfl⟩)
    exact abs_le.mpr ⟨by linarith [le_max_left Ml Mr], by linarith [le_max_right Ml Mr]⟩
  obtain ⟨ds, j, _, hj, hconv⟩ := compact_diskList seq hlen_seq hx_bd hrad
  have htr_j : Tracks (ss ∘ j) (ds.map DiskRec.step) := by
    have heq : ss ∘ j = fun n => (seq (j n)).map DiskRec.step := funext fun n => (hstep (j n)).symm
    rw [heq]; exact hconv.tracks
  have hxs : ds.map DiskRec.step = xs := (tracks_limit_eq_of_subseq hj htr htr_j).symm
  have hc₀ : ChainRec ds (pole l₀) (pole r₀) :=
    hconv.preserves_chainRec (fun n => hchain (j n))
      (tendsto_pole (hl.comp hj.tendsto_atTop))
      (tendsto_pole (hr.comp hj.tendsto_atTop))
  have hm₀ : Measured xs (ds.map DiskRec.x) (pole l₀) (pole r₀) := by
    have := hc₀.toMeasured; rwa [hxs] at this
  have hord₀ := hconv.pairwise_x_le (fun n => hord (j n))
  have hint₀ := hconv.mem_interval_bounds (hl.comp hj.tendsto_atTop) (hr.comp hj.tendsto_atTop)
    (fun n => hx_in (j n))
  have hr₀ := hconv.mem_bound_le (fun n => hrad (j n))
  exact ⟨ds, hxs, hc₀, hm₀, hord₀, hint₀, hr₀⟩

/-! ## 五、专项核查：极限半径 `r = 0` 时如何提供 `Measured`（绝不预设 `Boundary`） -/

/-- 零半径盘的完全坍缩性质：`src = dst = pole x`, `step = ⟨flat 0, 0⟩`, 非 `SplitGate` -/
theorem zero_radius_disk_collapse (d : DiskRec) (hr0 : d.r = 0) :
    d.src = pole d.x ∧
    d.dst = pole d.x ∧
    d.leftX = d.x ∧
    d.rightX = d.x ∧
    d.step = ⟨flat 0, 0⟩ ∧
    ¬ SplitGate d.src ∧
    ¬ SplitGate d.dst := by
  have hsrc : d.src = pole d.x := by
    funext i; apply PiLp.ext; intro k; fin_cases k <;> simp [DiskRec.src, xyArc, pole, hr0]
  have hdst : d.dst = pole d.x := by
    funext i; apply PiLp.ext; intro k; fin_cases k <;> simp [DiskRec.dst, xyArc, pole, hr0]
  have hlx : d.leftX = d.x := by simp [DiskRec.leftX, hr0]
  have hrx : d.rightX = d.x := by simp [DiskRec.rightX, hr0]
  have hstep : d.step = ⟨flat 0, 0⟩ := by
    unfold DiskRec.step
    rw [hdst]
    congr 1
    · funext i; simp [flat, hr0]
    · simp [toll, pole]
  have hns : ¬ SplitGate d.src := by
    rw [hsrc]; intro h; exact lt_irrefl (0 : ℝ) (by simpa [pole] using h.1)
  have hnd : ¬ SplitGate d.dst := by
    rw [hdst]; intro h; exact lt_irrefl (0 : ℝ) (by simpa [pole] using h.1)
  exact ⟨hsrc, hdst, hlx, hrx, hstep, hns, hnd⟩

/-- 即使 `r_n → 0` 且 `a_n, u_n, v_n` 在紧盒内任意震荡，仍提取出合法 `Measured` 极限 -/
theorem zero_radius_disk_provides_measured_limit {X : ℝ} (seq : ℕ → DiskRec)
    (hx_bd : ∀ n, |(seq n).x| ≤ X)
    (hr_zero : Tendsto (fun n => (seq n).r) atTop (𝓝 0)) :
    ∃ (d : DiskRec) (j : ℕ → ℕ),
      StrictMono j ∧ DiskConv (seq ∘ j) d ∧ d.r = 0 ∧
      d.src = pole d.x ∧ d.dst = pole d.x ∧ d.step = ⟨flat 0, 0⟩ ∧
      Measured [⟨flat 0, 0⟩] [d.x] (pole d.x) (pole d.x) ∧
      Converges (fun n => (seq (j n)).step) ⟨flat 0, 0⟩ := by
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp hr_zero.cauchySeq.isBounded_range
  have hB' : ∀ n, (seq n).r ≤ B := fun n => by
    have := hB (seq n).r ⟨n, rfl⟩
    rwa [Real.norm_eq_abs, abs_of_nonneg (seq n).hr] at this
  obtain ⟨d, j, hj, hconv, _, _⟩ := compact_diskRec seq hx_bd hB'
  have hdr0 : d.r = 0 := tendsto_nhds_unique hconv.hr (hr_zero.comp hj.tendsto_atTop)
  obtain ⟨hsrc, hdst, _, _, hstep, _, _⟩ := zero_radius_disk_collapse d hdr0
  have hm : Measured [⟨flat 0, 0⟩] [d.x] (pole d.x) (pole d.x) := by
    have := (ChainRec.one d).toMeasured
    simpa [hsrc, hdst, hstep] using this
  have hcs : Converges (fun n => (seq (j n)).step) ⟨flat 0, 0⟩ := by
    rw [← hstep]; exact hconv.converges_step
  exact ⟨d, j, hj, hconv, hdr0, hsrc, hdst, hstep, hm, hcs⟩

/-- 零半径盘迫使其前后紧邻链的端点落在轴上 `pole d.x` -/
theorem zero_radius_neighbor_axial_contact {ds₁ ds₂ : List DiskRec} {d : DiskRec} {p q : Sites}
    (h1 : ChainRec ds₁ p d.src) (h2 : ChainRec ds₂ d.dst q) (hr0 : d.r = 0) :
    ChainRec ds₁ p (pole d.x) ∧ ChainRec ds₂ (pole d.x) q := by
  obtain ⟨hsrc, hdst, _, _, _, _, _⟩ := zero_radius_disk_collapse d hr0
  exact ⟨hsrc ▸ h1, hdst ▸ h2⟩

/-- 当 `l < r` 时，圆盘链不可能全部退化为零半径 -/
theorem not_all_zero_radius_of_lt {ds : List DiskRec} {l r : ℝ}
    (h : ChainRec ds (pole l) (pole r)) (hlt : l < r) :
    ∃ d ∈ ds, 0 < d.r := by
  have hall_eq : ∀ {ds : List DiskRec} {p q : Sites},
      ChainRec ds p q → (∀ d ∈ ds, d.r = 0) → p = q := by
    intro ds p q hc hz
    induction hc with
    | one d =>
      obtain ⟨hsrc, hdst, _, _, _, _, _⟩ := zero_radius_disk_collapse d (hz d (by simp))
      exact hsrc.trans hdst.symm
    | cons d _ ih =>
      obtain ⟨hsrc, hdst, _, _, _, _, _⟩ := zero_radius_disk_collapse d (hz d (by simp))
      exact (hsrc.trans hdst.symm).trans (ih (fun u hu => hz u (List.mem_cons_of_mem _ hu)))
  by_contra hno
  push Not at hno
  have hz : ∀ d ∈ ds, d.r = 0 := fun d hd => le_antisymm (hno d hd) d.hr
  have heq := hall_eq h hz
  have hx := congrArg (fun s : Sites => s true 0) heq
  simp [pole] at hx
  linarith

theorem start_sign {p q : Sites} (d : DiskData p q) (openP : ∀ i, p i 1 ≠ 0) :
    SplitGate p := by
  have h (i : Bool) : 0 ≤ cos (d.u i) - cos (radian d.a i) := by
    rw [← cos_abs (d.u i)]
    exact sub_nonneg.mpr (cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (d.width i)
      (abs_le.mpr ⟨d.lo i, (d.order i).trans (d.hi i)⟩))
  constructor
  · apply lt_of_le_of_ne _ (openP true).symm
    rw [d.start]
    change 0 ≤ 1 * d.r * (cos (d.u true) - cos (radian d.a true))
    exact mul_nonneg (by simpa using d.hr) (h true)
  · apply lt_of_le_of_ne _ (openP false)
    rw [d.start]
    change -1 * d.r * (cos (d.u false) - cos (radian d.a false)) ≤ 0
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [d.hr]) (h false)

/-- 若超标 `Measured` 极限链含有任一零半径盘，则 `classify_violation` + `strict_restored`
    必输出盘数**严格更小**的 `StrictRun` -/
theorem zero_radius_reduces_strict_length {ds : List DiskRec} {l r U : ℝ}
    (hu : π / 2 ≤ U)
    (h : ChainRec ds (pole l) (pole r))
    (hord : (ds.map DiskRec.x).Pairwise (· ≤ ·))
    (fail : U * (r - l) < price (ds.map DiskRec.step))
    (hzero : ∃ d ∈ ds, d.r = 0) :
    ∃ L R ys, StrictRun L ys R ∧ ys.length < ds.length ∧ U * (R - L) < price ys := by
  rcases classify_violation hu h.toMeasured hord fail with
    ⟨ys, a, b, tape, clean, hcost, _, _⟩ |
    ⟨a, b, mid, tape, clean, _, hlt, hgt⟩
  · exfalso
    obtain ⟨d₀, hd₀, hr₀⟩ := hzero
    have hstep₀ : d₀.step = ⟨flat 0, 0⟩ := (zero_radius_disk_collapse d₀ hr₀).2.2.2.2.1
    have hmem : (⟨flat 0, 0⟩ : Step) ∈ ys.map Tile.bill := by
      rw [hcost, ← hstep₀]
      exact List.mem_map_of_mem hd₀
    obtain ⟨t, ht_mem, ht_eq⟩ := List.mem_map.mp hmem
    have hnot_zero : ∀ {w : List Tile} {x y : Port},
        Tape true w x y → Clean w → OpenPort x → ∀ v ∈ w, v.bill ≠ ⟨flat 0, 0⟩ := by
      intro w x y tp cl hopen v hv
      induction tp with
      | single z =>
        have hzv : v = z := List.mem_singleton.mp hv
        subst hzv
        have hsp : SplitGate v.src.pt := start_sign v.d hopen
        obtain ⟨hrz, _, _⟩ := split_start_bounds v.d hsp
        have hred : Reduced v := cl.2.1 v (by simp)
        intro hz
        have hrail_eq : ∀ i, v.d.r * (v.d.v i - v.d.u i) = 0 := fun i => by
          have := congrArg (fun s : Step => s.rail i) hz
          simpa [Tile.bill, DiskData.cost, flat] using this
        apply hred
        intro i
        have hsub : v.d.v i - v.d.u i = 0 := (mul_eq_zero.mp (hrail_eq i)).resolve_left hrz.ne'
        linarith
      | @cons z m' rest' op' tail' ih =>
        rcases List.mem_cons.mp hv with rfl | mem
        · intro hz
          have hg : toll v.dst.pt = 0 := congrArg Step.gate hz
          have h0 : v.dst.pt true = v.dst.pt false := dist_eq_zero.mp hg
          have hs := v.d.stop_sign (op' rfl)
          have : (0 : ℝ) < v.dst.pt false 1 := by rw [← h0]; exact hs.1
          linarith [hs.2]
        · exact ih (by
            refine ⟨(List.pairwise_cons.mp cl.1).2,
              fun w hw => cl.2.1 w (List.mem_cons_of_mem _ hw),
              fun w hw => cl.2.2 w (List.mem_cons_of_mem _ hw)⟩) (op' rfl) mem
    cases tape with
    | single u =>
      have hds_len : ds.length = 1 := by
        have := congrArg List.length hcost
        simp at this; omega
      have hsingle_eq : ds = [d₀] := by
        cases ds with
        | nil => simp at hds_len
        | cons x xs =>
          cases xs with
          | nil =>
            have : d₀ = x := List.mem_singleton.mp hd₀
            simp [this]
          | cons _ _ => simp at hds_len
      rw [hsingle_eq] at h
      obtain ⟨hsrc_eq, hdst_eq⟩ := h.single_ends
      obtain ⟨hsrc, hdst, _, _, hst, _, _⟩ := zero_radius_disk_collapse d₀ hr₀
      have hlx : l = d₀.x := by
        have := congrArg (fun s : Sites => s true 0) (hsrc_eq.symm.trans hsrc)
        simp [pole] at this; linarith
      have hrx : r = d₀.x := by
        have := congrArg (fun s : Sites => s true 0) (hdst_eq.symm.trans hdst)
        simp [pole] at this; linarith
      rw [hlx, hrx, sub_self, mul_zero] at fail
      simp [hsingle_eq, hst, price, finish, advance, flat] at fail
    | @cons u m rest op tail =>
      rcases List.mem_cons.mp ht_mem with rfl | mem
      · have hg : toll t.dst.pt = 0 := congrArg Step.gate ht_eq
        have h0 : t.dst.pt true = t.dst.pt false := dist_eq_zero.mp hg
        have hs := t.d.stop_sign (op rfl)
        have : (0 : ℝ) < t.dst.pt false 1 := by rw [← h0]; exact hs.1
        linarith [hs.2]
      · exact hnot_zero tail
          ⟨(List.pairwise_cons.mp clean.1).2,
            fun w hw => clean.2.1 w (List.mem_cons_of_mem _ hw),
            fun w hw => clean.2.2 w (List.mem_cons_of_mem _ hw)⟩
          (op rfl) t mem ht_eq
  · refine ⟨a.d.leftX, b.d.rightX, restore a b mid, strict_restored tape clean, ?_, hgt⟩
    simpa only [List.length_map] using hlt

/-- 零半径切割子链的合法实现谓词（仅由 `Measured` 与弱中心序定义，绝不预设 `Boundary`） -/
def MeasuredRealizes (ys : List Step) (D : ℝ) : Prop :=
  0 ≤ D ∧ ∃ cs, Measured ys cs (pole 0) (pole D) ∧ cs.Pairwise (· ≤ ·)

/-- 零半径盘 `s = ⟨flat 0, 0⟩` 本身是 `Pieces.free` 片段 -/
theorem zero_radius_step_free (L : Legal) (N : ℕ) (g : ℝ) :
    Pieces L N g [⟨flat 0, 0⟩] true true 0 :=
  Pieces.free (by intro s hs; have := List.mem_singleton.mp hs; subst this; rfl)

/-- 若 `ChainRec ds p q` 中含有零半径盘 `d`，可精确切分为 `pre ++ [d] ++ post` -/
theorem ChainRec.split_at_zero {ds : List DiskRec} {p q : Sites}
    (h : ChainRec ds p q) (hz : ∃ d ∈ ds, d.r = 0) :
    ∃ (pre post : List DiskRec) (d : DiskRec),
      ds = pre ++ d :: post ∧
      d.r = 0 ∧
      (pre = [] ∧ p = pole d.x ∨ ChainRec pre p (pole d.x)) ∧
      (post = [] ∧ pole d.x = q ∨ ChainRec post (pole d.x) q) := by
  induction h with
  | one d =>
    obtain ⟨u, hu, hr0⟩ := hz
    have eq : u = d := List.mem_singleton.mp hu
    subst eq
    have hc := zero_radius_disk_collapse u hr0
    exact ⟨[], [], u, rfl, hr0, .inl ⟨rfl, hc.1⟩, .inl ⟨rfl, hc.2.1.symm⟩⟩
  | @cons a rest q hc ih =>
    obtain ⟨u, hu, hr0⟩ := hz
    rcases List.mem_cons.mp hu with eq | mem
    · subst eq
      have hcol := zero_radius_disk_collapse u hr0
      refine ⟨[], rest, u, rfl, hr0, .inl ⟨rfl, hcol.1⟩, .inr ?_⟩
      rwa [← hcol.2.1]
    · obtain ⟨pre, post, d, heq, hdr0, hpre, hpost⟩ := ih ⟨u, mem, hr0⟩
      refine ⟨a :: pre, post, d, by simp [heq], hdr0, ?_, hpost⟩
      right
      rcases hpre with ⟨rfl, hda⟩ | hp
      · exact hda ▸ ChainRec.one a
      · exact ChainRec.cons a hp

/-- 构造 `Pieces.block` 的辅助引理：从 `ChainRec pre (pole l) (pole m)`（长度 `< N`） -/
theorem piece_of_chainRec {N : ℕ} {l m g : ℝ} {pre : List DiskRec}
    (hc : ChainRec pre (pole l) (pole m))
    (hord : (pre.map DiskRec.x).Pairwise (· ≤ ·))
    (hlm : l ≤ m) (hlen : pre.length < N) (hg : g = 0) :
    Pieces (AsChain MeasuredRealizes) N g (pre.map DiskRec.step) true true (m - l) := by
  subst hg
  have hne : pre.map DiskRec.step ≠ [] := by
    intro he; exact hc.ne_nil (List.map_eq_nil_iff.mp he)
  have hlast : ∀ s, (pre.map DiskRec.step).getLast? = some s → s.gate = 0 :=
    hc.last_gate_zero_of_pole
  have hext : extend (pre.map DiskRec.step) (flat 0) (flat 0) = pre.map DiskRec.step :=
    extend_flat_zero_of_last_gate_zero hlast
  have hreal : MeasuredRealizes (extend (pre.map DiskRec.step) (flat 0) (flat 0)) (m - l) := by
    rw [hext]
    refine ⟨sub_nonneg.mpr hlm, (pre.map DiskRec.x).map (fun x => x - l), ?_, ?_⟩
    · exact measured_shift_to_zero hc.toMeasured
    · exact hord.map (fun x => x - l) (fun a b hab => by linarith)
  have hexit : exitGate (pre.map DiskRec.step) 0 = 0 := by
    have aux : ∀ (ys : List Step) (g0 : ℝ), (∀ s, ys.getLast? = some s → s.gate = 0) →
        ys ≠ [] → exitGate ys g0 = 0 := by
      intro ys
      induction ys with
      | nil => intro _ _ h; exact (h rfl).elim
      | cons s ss ih =>
        intro g0 hlast _
        cases ss with
        | nil => exact hlast s rfl
        | cons t rest => exact ih s.gate (fun u hu => hlast u (by simpa [List.getLast?_cons_cons] using hu)) (by simp)
    exact aux _ 0 hlast hne
  exact Pieces.block (Erase.same _) ⟨le_rfl, le_rfl⟩ ⟨le_rfl, by rw [hexit]; exact le_rfl⟩
    (by simpa [List.length_map] using hlen)
    ⟨hne, hc.steps_gate_nonneg, hreal⟩

theorem exitGate_eq_zero_of_last_zero :
    ∀ (ys : List Step) (g0 : ℝ), ys ≠ [] →
      (∀ s, ys.getLast? = some s → s.gate = 0) → exitGate ys g0 = 0
  | [], _, h, _ => (h rfl).elim
  | [s], _, _, hlast => hlast s rfl
  | s :: t :: rest, _, _, hlast =>
    exitGate_eq_zero_of_last_zero (t :: rest) s.gate (by simp)
      (fun u hu => hlast u (by simpa [List.getLast?_cons_cons] using hu))

/-! ## 六、无需额外区间假设：任意 `Measured` 链中零半径盘横坐标必落于 `[l, r]` -/

theorem tape_true_split_le_mark {ys : List Tile} {p q : Port} {j : Bool}
    (t : Tape true ys p q) (hp : SplitGate p.pt) (hq : Mark q j) :
    atX p.pt ≤ q.pt j 0 := by
  induction t with
  | single d =>
    have hsp : OpenPort d.src := by
      intro i; cases i; exact hp.2.ne; exact hp.1.ne'
    have hR : d.dst.pt j = d.cell.R := d.cell.last_of_open hq hsp
    have hlt := (d.bounds.1 hp).2
    rw [hR]; change atX d.src.pt ≤ d.d.rightX; exact hlt.le
  | @cons d m rest op tail ih =>
    have hsd : SplitGate d.dst.pt := d.d.stop_sign (op rfl)
    have hord := (d.d.ordered_axis hp hsd).1
    exact hord.trans (ih hsd hq)

theorem tape_true_mark_le {ys : List Tile} {p q : Port} {i j : Bool}
    (t : Tape true ys p q) (hp : Mark p i) (hq : Mark q j) :
    p.pt i 0 ≤ q.pt j 0 := by
  cases t with
  | single d => exact d.cell.order hp hq
  | @cons d m rest op tail =>
    have hL : d.src.pt i = d.cell.L := d.cell.first_of_open hp (op rfl)
    have hsd : SplitGate d.dst.pt := d.d.stop_sign (op rfl)
    have h1 : d.d.leftX < atX d.dst.pt := (d.bounds.2 hsd).1
    have h2 : atX d.dst.pt ≤ q.pt j 0 := tape_true_split_le_mark tail hsd hq
    rw [hL]; change d.d.leftX ≤ q.pt j 0; linarith

theorem tape_false_mark_le {ys : List Tile} {p q : Port} {i j : Bool}
    (t : Tape false ys p q) (hp : Mark p i) (hq : Mark q j) :
    p.pt i 0 ≤ q.pt j 0 := by
  induction ys using WellFounded.induction (measure (fun s : List Tile => s.length)).wf
    generalizing p q i j with
  | h ys ih =>
    rcases splitTape t with htrue | ⟨a, b, m, k, heq, ha, hb, hm⟩
    · exact tape_true_mark_le htrue hp hq
    · have hA := List.length_pos_iff.mpr ha.ne
      have hB := List.length_pos_iff.mpr hb.ne
      have hltA : a.length < ys.length := by rw [heq, List.length_append]; omega
      have hltB : b.length < ys.length := by rw [heq, List.length_append]; omega
      have h1 := ih a hltA ha hp hm
      have h2 := ih b hltB hb hm hq
      exact h1.trans h2

/-- 任意 `ChainRec ds (pole l) (pole r)`（不需 `StrictRun`，不需 `cs.Pairwise`）必满足 `l ≤ r` -/
theorem chainRec_pole_le {ds : List DiskRec} {l r : ℝ} (h : ChainRec ds (pole l) (pole r)) :
    l ≤ r := by
  have zero : Gate (flat 0) (toll (pole l)) := by intro i; simp [flat, toll, pole]
  obtain ⟨ts, hz, chain, _, _, _⟩ := get_tape h.toMeasured (flat 0) zero
  have ml : Mark (portOf (pole l) (flat 0) zero) true := ⟨rfl, fun _ _ => le_rfl⟩
  have mr : Mark (portOf (pole r) (finish (ds.map DiskRec.step) (flat 0)) hz) true :=
    ⟨rfl, fun _ _ => le_rfl⟩
  exact tape_false_mark_le chain ml mr

/-- 推论：任意 `ChainRec ds (pole l) (pole r)` 中的零半径盘 `d` 必自动满足 `l ≤ d.x ∧ d.x ≤ r` -/
theorem zero_radius_abscissa_in_interval {ds : List DiskRec} {l r : ℝ}
    (h : ChainRec ds (pole l) (pole r)) (hz : ∃ d ∈ ds, d.r = 0) :
    ∃ (pre post : List DiskRec) (d : DiskRec),
      ds = pre ++ d :: post ∧ d.r = 0 ∧ l ≤ d.x ∧ d.x ≤ r := by
  obtain ⟨pre, post, d, hsplit, hr0, hpre, hpost⟩ := h.split_at_zero hz
  have hlo : l ≤ d.x := by
    rcases hpre with ⟨_, hp⟩ | hpc
    · have := congrArg (fun s : Sites => s true 0) hp; simp [pole] at this; linarith
    · exact chainRec_pole_le hpc
  have hhi : d.x ≤ r := by
    rcases hpost with ⟨_, hp⟩ | hpc
    · have := congrArg (fun s : Sites => s true 0) hp; simp [pole] at this; linarith
    · exact chainRec_pole_le hpc
  exact ⟨pre, post, d, hsplit, hr0, hlo, hhi⟩

/-- 强版本主定理 3（**不预设 `Boundary`，也不预设 `0 ≤ d.x ≤ 1`**）：
    任意含零半径盘的 `ChainRec ds (pole 0) (pole 1)`（且中心弱增）直接给出
    `Extremum.Boundary` 右支的完整 `Pieces (AsChain MeasuredRealizes)` 分解！ -/
theorem zero_radius_pieces_decomposition_unconditional {N : ℕ} {ds : List DiskRec}
    (hlen : ds.length = N)
    (hc : ChainRec ds (pole 0) (pole 1))
    (hord : (ds.map DiskRec.x).Pairwise (· ≤ ·))
    (hz : ∃ d ∈ ds, d.r = 0) :
    ∃ i j, Pieces (AsChain MeasuredRealizes) N 0 (ds.map DiskRec.step) i j 1 := by
  obtain ⟨pre, post, d, hsplit, hr0, hpre, hpost⟩ := hc.split_at_zero hz
  have hdx_lo : 0 ≤ d.x := by
    rcases hpre with ⟨_, hp⟩ | hpc
    · have := congrArg (fun s : Sites => s true 0) hp; simp [pole] at this; linarith
    · exact chainRec_pole_le hpc
  have hdx_hi : d.x ≤ 1 := by
    rcases hpost with ⟨_, hp⟩ | hpc
    · have := congrArg (fun s : Sites => s true 0) hp; simp [pole] at this; linarith
    · exact chainRec_pole_le hpc
  have hstep_d : d.step = ⟨flat 0, 0⟩ := (zero_radius_disk_collapse d hr0).2.2.2.2.1
  have hpre_len : pre.length < N := by
    have : ds.length = pre.length + 1 + post.length := by simp [hsplit]; omega
    omega
  have hpost_len : post.length < N := by
    have : ds.length = pre.length + 1 + post.length := by simp [hsplit]; omega
    omega
  have hpre_ord : (pre.map DiskRec.x).Pairwise (· ≤ ·) := by
    rw [hsplit, List.map_append, List.map_cons] at hord
    exact (List.pairwise_append.mp hord).1
  have hpost_ord : (post.map DiskRec.x).Pairwise (· ≤ ·) := by
    rw [hsplit, List.map_append, List.map_cons] at hord
    exact (List.pairwise_cons.mp (List.pairwise_append.mp hord).2.1).2
  have hmap : ds.map DiskRec.step =
      (pre.map DiskRec.step ++ [⟨flat 0, 0⟩]) ++ post.map DiskRec.step := by
    simp [hsplit, hstep_d]
  refine ⟨true, true, ?_⟩
  rw [hmap]
  rcases hpre with ⟨rfl, hp0⟩ | hpc
  · have hdx0 : d.x = 0 := by
      have := congrArg (fun s : Sites => s true 0) hp0; simp [pole] at this; linarith
    rcases hpost with ⟨rfl, hp1⟩ | hpostc
    · exfalso
      have := congrArg (fun s : Sites => s true 0) hp1; simp [pole, hdx0] at this
    · have hfree := zero_radius_step_free (AsChain MeasuredRealizes) N 0
      have hp := piece_of_chainRec hpostc hpost_ord (by linarith) hpost_len rfl
      have := Pieces.glue hfree hp
      simpa [hdx0, exitGate] using this
  · rcases hpost with ⟨rfl, hp1⟩ | hpostc
    · have hdx1 : d.x = 1 := by
        have := congrArg (fun s : Sites => s true 0) hp1; simp [pole] at this; linarith
      have hp := piece_of_chainRec hpc hpre_ord hdx_lo hpre_len rfl
      have hfree : Pieces (AsChain MeasuredRealizes) N (exitGate (pre.map DiskRec.step) 0)
          [⟨flat 0, 0⟩] true true 0 := zero_radius_step_free _ _ _
      have := Pieces.glue hp hfree
      simpa [hdx1] using this
    · have hp1 := piece_of_chainRec hpc hpre_ord hdx_lo hpre_len rfl
      have hfree : Pieces (AsChain MeasuredRealizes) N (exitGate (pre.map DiskRec.step) 0)
          [⟨flat 0, 0⟩] true true 0 := zero_radius_step_free _ _ _
      have hleft := Pieces.glue hp1 hfree
      have hlast_all : ∀ s : Step,
          (pre.map DiskRec.step ++ [(⟨flat 0, 0⟩ : Step)]).getLast? = some s → s.gate = 0 := by
        intro s hs; simp at hs; subst hs; rfl
      have hg_zero : exitGate (pre.map DiskRec.step ++ [(⟨flat 0, 0⟩ : Step)]) 0 = 0 :=
        exitGate_eq_zero_of_last_zero _ 0 (by simp) hlast_all
      have hp2 := piece_of_chainRec hpostc hpost_ord hdx_hi hpost_len hg_zero
      have hall := Pieces.glue hleft hp2
      have hsum : (d.x - 0 + 0) + (1 - d.x) = 1 := by ring
      rwa [hsum] at hall

/-- 端到端推论：定长有界半径归一化 `StrictRun`（`l=0, r=1`）序列抽取收敛子列保留门、轴序、轨长与 `Measured`；
    一旦极限含零半径盘，无需预设 `Boundary`，同时给出 `Pieces (AsChain MeasuredRealizes)` 与超标时盘数严格下降。 -/
theorem normalized_strictRun_limit_and_zero_radius {N : ℕ} {B : ℝ} {ss : ℕ → List Step}
    (hrun : ∀ n, StrictRun 0 (ss n) 1)
    (hlen : ∀ n, (ss n).length = N)
    (hB : 0 ≤ B)
    (hbound : ∀ n, ∃ ds : List DiskRec,
      ChainRec ds (pole 0) (pole 1) ∧
      ds.map DiskRec.step = ss n ∧
      (ds.map DiskRec.x).Pairwise (· < ·) ∧
      (∀ d ∈ ds, 0 < d.x ∧ d.x < 1) ∧
      (∀ d ∈ ds, d.r ≤ B)) :
    ∃ (ds : List DiskRec) (j : ℕ → ℕ),
      ds.length = N ∧ StrictMono j ∧
      ChainRec ds (pole 0) (pole 1) ∧
      Measured (ds.map DiskRec.step) (ds.map DiskRec.x) (pole 0) (pole 1) ∧
      (ds.map DiskRec.x).Pairwise (· ≤ ·) ∧
      (∀ d ∈ ds, 0 ≤ d.x ∧ d.x ≤ 1) ∧
      (∀ d ∈ ds, d.r ≤ B) ∧
      Tracks (ss ∘ j) (ds.map DiskRec.step) ∧
      Tendsto (fun n => price (ss (j n))) atTop (𝓝 (price (ds.map DiskRec.step))) ∧
      ((∃ d ∈ ds, d.r = 0) →
        (∃ i j', Pieces (AsChain MeasuredRealizes) N 0 (ds.map DiskRec.step) i j' 1) ∧
        (∀ U : ℝ, π / 2 ≤ U → U < price (ds.map DiskRec.step) →
          ∃ L R ys, StrictRun L ys R ∧ ys.length < N ∧ U * (R - L) < price ys)) := by
  obtain ⟨ds, j, hlen₀, hj, hc₀, hm₀, hord₀, hint₀, hrad₀, htr, hpr⟩ :=
    compact_strictRun_subseq hrun hlen hB hbound tendsto_const_nhds tendsto_const_nhds
  refine ⟨ds, j, hlen₀, hj, hc₀, hm₀, hord₀, hint₀, hrad₀, htr, hpr, ?_⟩
  intro hz
  refine ⟨zero_radius_pieces_decomposition_unconditional hlen₀ hc₀ hord₀ hz, ?_⟩
  intro U hU hbad
  have hbad' : U * (1 - 0) < price (ds.map DiskRec.step) := by simpa using hbad
  obtain ⟨L, R, ys, hsr, hlt, hgt⟩ := zero_radius_reduces_strict_length hU hc₀ hord₀ hbad' hz
  exact ⟨L, R, ys, hsr, hlt.trans_eq hlen₀, hgt⟩

#print axioms normalized_strictRun_limit_and_zero_radius
#print axioms ChainRec.center_bound_of_radius_bound
#print axioms tendsto_xyArc
#print axioms tendsto_toll
#print axioms tendsto_atX
#print axioms compact_diskRec
#print axioms compact_chain_subseq
#print axioms StrictRun_to_chainRec
#print axioms compact_strictRun_subseq
#print axioms measured_of_tracks_and_chains
#print axioms zero_radius_disk_collapse
#print axioms zero_radius_disk_provides_measured_limit
#print axioms zero_radius_neighbor_axial_contact
#print axioms not_all_zero_radius_of_lt
#print axioms zero_radius_reduces_strict_length
#print axioms chainRec_pole_le
#print axioms zero_radius_abscissa_in_interval
#print axioms zero_radius_pieces_decomposition_unconditional

end
end DT.Lean15E
