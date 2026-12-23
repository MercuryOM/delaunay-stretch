import TurnBase
open Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

/-! ## 1. 平面点、站点与步骤的镜像（y 取负，Bool 对换） -/

/-- 平面点关于横轴镜像：`y ↦ -y`。 -/
def flipV (p : V) : V := (p.1, -p.2)

@[simp] lemma flipV_fst (p : V) : (flipV p).1 = p.1 := rfl
@[simp] lemma flipV_snd (p : V) : (flipV p).2 = -p.2 := rfl

@[simp] lemma flipV_flipV (p : V) : flipV (flipV p) = p := by
  ext <;> simp [flipV]

@[simp] lemma flipV_axis (x : ℝ) : flipV (x, 0) = (x, 0) := by
  simp [flipV]

lemma dist2_flipV (p q : V) : DT.Lean15K.dist2 (flipV p) (flipV q) = DT.Lean15K.dist2 p q := by
  unfold DT.Lean15K.dist2 flipV
  congr 1
  ring

/-- `DT.P` 关于横轴镜像：`y ↦ -y`。 -/
def flipP (p : DT.P) : DT.P := toP (flipV (ofP p))

@[simp] lemma flipP_zero (p : DT.P) : flipP p 0 = p 0 := rfl
@[simp] lemma flipP_one (p : DT.P) : flipP p 1 = -p 1 := rfl

@[simp] lemma flipP_toP (p : V) : flipP (toP p) = toP (flipV p) := rfl
@[simp] lemma ofP_flipP (p : DT.P) : ofP (flipP p) = flipV (ofP p) := rfl

@[simp] lemma flipP_xy (x y : ℝ) : flipP (xy x y) = xy x (-y) := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

@[simp] lemma flipP_flipP (p : DT.P) : flipP (flipP p) = p := by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [flipP]

lemma dist_flipP (p q : DT.P) : dist (flipP p) (flipP q) = dist p q := by
  have hp : flipP p = toP (flipV (ofP p)) := rfl
  have hq : flipP q = toP (flipV (ofP q)) := rfl
  rw [hp, hq, dist_toP, dist2_flipV, ← dist_toP, toP_ofP, toP_ofP]

/-- 门站点镜像：`y ↦ -y`，同时对换上下轨标签 `Bool.not`。 -/
def flipSites (p : Sites) : Sites := fun i => flipP (p (!i))

@[simp] lemma flipSites_apply (p : Sites) (i : Bool) :
    flipSites p i = flipP (p (!i)) := rfl

@[simp] lemma flipSites_flipSites (p : Sites) : flipSites (flipSites p) = p := by
  funext i
  simp [flipSites]

@[simp] lemma flipSites_pole (x : ℝ) : flipSites (pole x) = pole x := by
  funext i
  simp [flipSites, pole]

@[simp] lemma toll_flipSites (p : Sites) : toll (flipSites p) = toll p := by
  simp only [toll, flipSites, Bool.not_true, Bool.not_false, dist_flipP, dist_comm]

@[simp] lemma atX_flipSites (p : Sites) : atX (flipSites p) = atX p := by
  unfold atX
  simp only [flipSites_apply, Bool.not_true, Bool.not_false, flipP_zero, flipP_one]
  ring

lemma SplitGate_flipSites {p : Sites} (h : SplitGate p) : SplitGate (flipSites p) := by
  unfold SplitGate at h ⊢
  simp only [flipSites_apply, Bool.not_true, Bool.not_false, flipP_one]
  constructor <;> linarith

lemma SplitGate_flipSites_iff (p : Sites) : SplitGate (flipSites p) ↔ SplitGate p :=
  ⟨fun h => by simpa only [flipSites_flipSites] using SplitGate_flipSites h,
   SplitGate_flipSites⟩

lemma Ends_flipSites {p : Sites} (h : Ends p) : Ends (flipSites p) := by
  rcases h with hs | ⟨x, rfl⟩
  · exact .inl (SplitGate_flipSites hs)
  · exact .inr ⟨x, flipSites_pole x⟩

lemma Ends_flipSites_iff (p : Sites) : Ends (flipSites p) ↔ Ends p :=
  ⟨fun h => by simpa only [flipSites_flipSites] using Ends_flipSites h,
   Ends_flipSites⟩

lemma Signed_flipSites {p : Sites} (h : Signed p) : Signed (flipSites p) := by
  unfold Signed at h ⊢
  simp only [flipSites_apply, Bool.not_true, Bool.not_false, flipP_one]
  constructor <;> linarith

lemma Signed_flipSites_iff (p : Sites) : Signed (flipSites p) ↔ Signed p :=
  ⟨fun h => by simpa only [flipSites_flipSites] using Signed_flipSites h,
   Signed_flipSites⟩

/-- 步长记录镜像：对换两轨弧长，门费保持不变。 -/
def flipStep (s : Step) : Step := ⟨fun i => s.rail (!i), s.gate⟩

@[simp] lemma flipStep_rail (s : Step) (i : Bool) : (flipStep s).rail i = s.rail (!i) := rfl
@[simp] lemma flipStep_gate (s : Step) : (flipStep s).gate = s.gate := rfl

@[simp] lemma flipStep_flipStep (s : Step) : flipStep (flipStep s) = s := by
  cases s
  simp [flipStep]

lemma flipStep_mulStep (d : ℝ) (s : Step) :
    flipStep (mulStep d s) = mulStep d (flipStep s) := by
  cases s
  rfl

lemma flipStep_trimArc (s : Step) (i : Bool) (δ : ℝ) :
    flipStep (trimArc s i δ) = trimArc (flipStep s) (!i) δ := by
  cases s
  unfold flipStep trimArc
  congr 1
  funext j
  cases i <;> cases j <;> simp

lemma flipStep_swapArc (s : Step) (i : Bool) (δ : ℝ) :
    flipStep (swapArc s i δ) = swapArc (flipStep s) (!i) δ := by
  cases s
  unfold flipStep swapArc
  congr 1
  funext j
  cases i <;> cases j <;> simp

/-- 步骤列表镜像。 -/
def flipSteps (ss : List Step) : List Step := ss.map flipStep

@[simp] lemma flipSteps_nil : flipSteps [] = [] := rfl
@[simp] lemma flipSteps_cons (s : Step) (ss : List Step) :
    flipSteps (s :: ss) = flipStep s :: flipSteps ss := rfl
@[simp] lemma flipSteps_append (xs ys : List Step) :
    flipSteps (xs ++ ys) = flipSteps xs ++ flipSteps ys := List.map_append
@[simp] lemma flipSteps_length (ss : List Step) :
    (flipSteps ss).length = ss.length := List.length_map _

@[simp] lemma flipSteps_flipSteps (ss : List Step) : flipSteps (flipSteps ss) = ss := by
  unfold flipSteps
  rw [List.map_map]
  have hcomp : flipStep ∘ flipStep = id := funext flipStep_flipStep
  rw [hcomp, List.map_id]

lemma flipSteps_mulStep (d : ℝ) (us : List Step) :
    flipSteps (us.map (mulStep d)) = (flipSteps us).map (mulStep d) := by
  induction us with
  | nil => rfl
  | cons s ss _ => simp [flipSteps, flipStep_mulStep]

lemma flipSteps_trimArc_at (xs ys : List Step) (s : Step) (i : Bool) (δ : ℝ) :
    flipSteps (xs ++ trimArc s i δ :: ys) =
      flipSteps xs ++ trimArc (flipStep s) (!i) δ :: flipSteps ys := by
  simp [flipStep_trimArc]

lemma flipSteps_swapArc_at (xs ys : List Step) (s : Step) (i : Bool) (δ : ℝ) :
    flipSteps (xs ++ swapArc s i δ :: ys) =
      flipSteps xs ++ swapArc (flipStep s) (!i) δ :: flipSteps ys := by
  simp [flipStep_swapArc]

/-! ## 2. 旋转 `spin` 与刚体变换关于镜像反号 -/

lemma flipV_rot2 (a : ℝ) (v : V) :
    flipV (DT.Lean15K.rot2 a v) = DT.Lean15K.rot2 (-a) (flipV v) := by
  ext
  · simp [flipV, DT.Lean15K.rot2, Real.cos_neg, Real.sin_neg]
  · simp [flipV, DT.Lean15K.rot2, Real.cos_neg, Real.sin_neg]; ring

lemma flipV_rotAround (o : V) (a : ℝ) (p : V) :
    flipV (rotAround o a p) = rotAround (flipV o) (-a) (flipV p) := by
  ext <;> (simp [flipV, rotAround, DT.Lean15K.rot2, Real.cos_neg, Real.sin_neg]; ring)

lemma flipV_rigidCS (c s : ℝ) (t p : V) :
    flipV (rigidCS c s t p) = rigidCS c (-s) (flipV t) (flipV p) := by
  ext
  · simp [flipV, rigidCS]
  · simp [flipV, rigidCS]; ring

lemma flipSites_spin (o : V) (a : ℝ) (p : Sites) :
    flipSites (spin o a p) = spin (flipV o) (-a) (flipSites p) := by
  funext i
  simp only [flipSites, spin, flipP_toP, flipV_rotAround, ofP_flipP]

lemma spin_flipSites (o : V) (a : ℝ) (p : Sites) :
    spin (flipV o) (-a) (flipSites p) = flipSites (spin o a p) :=
  (flipSites_spin o a p).symm

lemma flipSites_spin_eq (o : V) (a : ℝ) (p : Sites) :
    flipSites (spin o (-a) p) = spin (flipV o) a (flipSites p) := by
  simpa using flipSites_spin o (-a) p

lemma flipSites_act (a : ℝ) (t : V) (p : Sites) :
    flipSites (act a t p) = act (-a) (flipV t) (flipSites p) := by
  funext i
  simp only [flipSites, act, flipP_toP, flipV_rigidCS, Real.cos_neg, Real.sin_neg, ofP_flipP]

lemma flipV_endPt (b : V) (a : ℝ) :
    flipV (endPt b a) = endPt (flipV b) (-a) := by
  unfold endPt
  rw [flipV_rotAround, flipV_axis]

lemma span_flipV_neg (b : V) (a : ℝ) :
    span (flipV b) (-a) = span b a := by
  unfold span
  rw [← flipV_endPt, ← dist2_flipV (0, 0) (endPt b a), flipV_axis]

/-! ## 3. `DiskData` 镜像 -/

lemma radian_pi_sub (a : ℝ) (i : Bool) : radian (π - a) i = radian a (!i) := by
  cases i <;> simp [radian]

lemma flipP_xyArc (x r a : ℝ) (i : Bool) (t : ℝ) :
    flipP (xyArc x r a (!i) t) = xyArc x r (π - a) i t := by
  unfold xyArc
  rw [flipP_xy, radian_pi_sub]
  cases i <;> simp

/-- 镜像圆盘：`a ↦ π - a`（从而圆心 `y ↦ -y`），`u, v` 按 `Bool.not` 对换。 -/
def flipDisk {p q : Sites} (d : DiskData p q) :
    DiskData (flipSites p) (flipSites q) where
  x := d.x
  r := d.r
  a := π - d.a
  hr := d.hr
  ha := sub_nonneg.mpr d.bound
  bound := by linarith [d.ha]
  u := fun i => d.u (!i)
  v := fun i => d.v (!i)
  lo := fun i => by rw [radian_pi_sub]; exact d.lo (!i)
  order := fun i => d.order (!i)
  hi := fun i => by rw [radian_pi_sub]; exact d.hi (!i)
  start := fun i => by
    simp only [flipSites_apply, d.start (!i), flipP_xyArc]
  stop := fun i => by
    simp only [flipSites_apply, d.stop (!i), flipP_xyArc]

@[simp] lemma flipDisk_x {p q : Sites} (d : DiskData p q) : (flipDisk d).x = d.x := rfl
@[simp] lemma flipDisk_r {p q : Sites} (d : DiskData p q) : (flipDisk d).r = d.r := rfl
@[simp] lemma flipDisk_a {p q : Sites} (d : DiskData p q) : (flipDisk d).a = π - d.a := rfl
@[simp] lemma flipDisk_u {p q : Sites} (d : DiskData p q) (i : Bool) :
    (flipDisk d).u i = d.u (!i) := rfl
@[simp] lemma flipDisk_v {p q : Sites} (d : DiskData p q) (i : Bool) :
    (flipDisk d).v i = d.v (!i) := rfl

@[simp] lemma flipDisk_cost {p q : Sites} (d : DiskData p q) :
    (flipDisk d).cost = flipStep d.cost := by
  simp [DiskData.cost, flipDisk, flipStep]

@[simp] lemma flipDisk_leftX {p q : Sites} (d : DiskData p q) :
    (flipDisk d).leftX = d.leftX := by
  simp [DiskData.leftX, flipDisk, Real.sin_pi_sub]

@[simp] lemma flipDisk_rightX {p q : Sites} (d : DiskData p q) :
    (flipDisk d).rightX = d.rightX := by
  simp [DiskData.rightX, flipDisk, Real.sin_pi_sub]

@[simp] lemma flipDisk_center {p q : Sites} (d : DiskData p q) :
    center (flipDisk d) = flipV (center d) := by
  simp [center, flipV, flipDisk, Real.cos_pi_sub]

lemma Good_flipDisk {p q : Sites} {d : DiskData p q} (h : Good d) : Good (flipDisk d) := by
  simp only [Good, flipDisk_r, flipDisk_a] at h ⊢
  exact ⟨h.1, sub_pos.mpr h.2.2, by linarith [h.2.1]⟩

lemma Good_flipDisk_iff {p q : Sites} (d : DiskData p q) : Good (flipDisk d) ↔ Good d := by
  unfold Good
  simp only [flipDisk_r, flipDisk_a]
  constructor
  · rintro ⟨hr, h1, h2⟩; exact ⟨hr, by linarith, by linarith⟩
  · rintro ⟨hr, h1, h2⟩; exact ⟨hr, by linarith, by linarith⟩

@[simp] lemma flipDisk_resetLeft_cost {p q : Sites} (d : DiskData p q) :
    (flipDisk d).resetLeft.cost = flipStep d.resetLeft.cost := by
  simp [DiskData.cost, DiskData.resetLeft, flipDisk, flipStep, radian_pi_sub]

@[simp] lemma flipDisk_resetRight_cost {p q : Sites} (d : DiskData p q) :
    (flipDisk d).resetRight.cost = flipStep d.resetRight.cost := by
  simp [DiskData.cost, DiskData.resetRight, flipDisk, flipStep, radian_pi_sub, toll, pole]

/-- `flipDisk` 对合后的参数完全还原。 -/
lemma flipDisk_flipDisk_fields {p q : Sites} (d : DiskData p q) :
    (flipDisk (flipDisk d)).x = d.x ∧
    (flipDisk (flipDisk d)).r = d.r ∧
    (flipDisk (flipDisk d)).a = d.a ∧
    (flipDisk (flipDisk d)).u = d.u ∧
    (flipDisk (flipDisk d)).v = d.v := by
  refine ⟨rfl, rfl, by simp [flipDisk], ?_, ?_⟩ <;> funext i <;> simp [flipDisk]

/-! ## 4. `StrictTail`、`StrictRun`、`Slice`、`Fits`、`Raw`、`charge` 的镜像保持 -/

theorem StrictTail.flip {x v : ℝ} {p : Sites} {ss : List Step}
    (h : StrictTail x p ss v) :
    StrictTail x (flipSites p) (flipSteps ss) v := by
  induction h with
  | @last x p q d hx hrx =>
    have hlast := StrictTail.last (x := x) (flipDisk d)
      (by simpa using hx) (by simpa using hrx)
    simpa [flipSteps, flipDisk_resetRight_cost, flipDisk_rightX] using hlast
  | @next x v p q ss d hx hq hord _ ih =>
    have hnext := StrictTail.next (flipDisk d)
      (by simpa using hx)
      (SplitGate_flipSites hq)
      (by simpa using hord)
      ih
    simpa [flipSteps, flipDisk_cost] using hnext

theorem StrictTail_flip_iff (x v : ℝ) (p : Sites) (ss : List Step) :
    StrictTail x (flipSites p) (flipSteps ss) v ↔ StrictTail x p ss v :=
  ⟨fun h => by simpa only [flipSites_flipSites, flipSteps_flipSteps] using StrictTail.flip h,
   StrictTail.flip⟩

theorem StrictRun.flip {l r : ℝ} {ss : List Step} (h : StrictRun l ss r) :
    StrictRun l (flipSteps ss) r := by
  cases h with
  | @first v p q ss d hq hord ht =>
    have hfirst := StrictRun.first (flipDisk d)
      (SplitGate_flipSites hq)
      (by simpa using hord)
      (StrictTail.flip ht)
    simpa [flipSteps, flipDisk_resetLeft_cost, flipDisk_leftX] using hfirst

theorem StrictRun_flip_iff (l r : ℝ) (ss : List Step) :
    StrictRun l (flipSteps ss) r ↔ StrictRun l ss r :=
  ⟨fun h => by simpa only [flipSteps_flipSteps] using StrictRun.flip h,
   StrictRun.flip⟩

theorem Fits.flip {zs : List Step} {d : ℝ} (h : Fits zs d) :
    Fits (flipSteps zs) d := by
  obtain ⟨hd, us, hu, heq⟩ := h
  refine ⟨hd, flipSteps us, StrictRun.flip hu, ?_⟩
  rw [← flipSteps_mulStep, heq]

theorem Fits_flip_iff (zs : List Step) (d : ℝ) :
    Fits (flipSteps zs) d ↔ Fits zs d :=
  ⟨fun h => by simpa only [flipSteps_flipSteps] using Fits.flip h,
   Fits.flip⟩

theorem Slice.flip {l r : ℝ} {p z : Sites} {ss : List Step}
    (h : Slice l r p ss z) :
    Slice l r (flipSites p) (flipSteps ss) (flipSites z) := by
  induction h with
  | nil lt => exact Slice.nil lt
  | cons d ok lt endq _ ih =>
    have hcons := Slice.cons (flipDisk d)
      (Good_flipDisk ok)
      (by simpa using lt)
      (fun hne => SplitGate_flipSites (endq (by simpa [flipSteps] using hne)))
      ih
    simpa [flipSteps, flipDisk_cost] using hcons

theorem Slice_flip_iff (l r : ℝ) (p z : Sites) (ss : List Step) :
    Slice l r (flipSites p) (flipSteps ss) (flipSites z) ↔ Slice l r p ss z :=
  ⟨fun h => by
    simpa only [flipSites_flipSites, flipSteps_flipSteps] using Slice.flip h,
   Slice.flip⟩

lemma point_flipV (o : V) (r : ℝ) (i : Bool) (u : ℝ) :
    point (flipV o) r i u = flipV (point o r (!i) u) := by
  unfold point flipV
  cases i <;> simp <;> ring

theorem Raw.flip {p q : Sites} {o : V} {r : ℝ} {u v : Pair}
    (h : Raw p q o r u v) :
    Raw (flipSites p) (flipSites q) (flipV o) r (fun i => u (!i)) (fun i => v (!i)) where
  hr := h.hr
  cut := by simpa [flipV] using h.cut
  left := fun i => h.left (!i)
  right := fun i => h.right (!i)
  ord := fun i => h.ord (!i)
  src := fun i => by
    simp only [flipSites_apply, ofP_flipP, h.src (!i), point_flipV]
  dst := fun i => by
    simp only [flipSites_apply, ofP_flipP, h.dst (!i), point_flipV]

theorem Raw_flip_iff (p q : Sites) (o : V) (r : ℝ) (u v : Pair) :
    Raw (flipSites p) (flipSites q) (flipV o) r (fun i => u (!i)) (fun i => v (!i)) ↔
      Raw p q o r u v :=
  ⟨fun h => by
    have h' := Raw.flip h
    simpa only [flipSites_flipSites, flipV_flipV, Bool.not_not] using h',
   Raw.flip⟩

theorem charge.flip {s : Step} {r : ℝ} {u v : Pair} (h : charge s r u v) :
    charge (flipStep s) r (fun i => u (!i)) (fun i => v (!i)) :=
  fun i => h (!i)

theorem charge_flip_iff (s : Step) (r : ℝ) (u v : Pair) :
    charge (flipStep s) r (fun i => u (!i)) (fun i => v (!i)) ↔ charge s r u v :=
  ⟨fun h => by simpa only [flipStep_flipStep, Bool.not_not] using charge.flip h,
   charge.flip⟩

/-! ## 5. 从上接触结论推导下接触结论的便捷推论 -/

/-- 下接触盘镜像后成为上接触盘。 -/
lemma contact_upper_of_lower {p q : Sites} {d : DiskData p q}
    (h0 : d.cost.rail false = 0) (hpos : 0 < d.cost.rail true) :
    (flipDisk d).cost.rail true = 0 ∧ 0 < (flipDisk d).cost.rail false := by
  simp only [flipDisk_cost, flipStep_rail, Bool.not_true, Bool.not_false]
  exact ⟨h0, hpos⟩

/-- 若镜像后裁剪对换轨的链可适配缩放 `D`，则原链裁剪原轨也可适配缩放 `D`。 -/
theorem fits_trim_of_flip {xs ys : List Step} {s : Step} {i : Bool} {δ D : ℝ}
    (h : Fits (flipSteps xs ++ trimArc (flipStep s) (!i) δ :: flipSteps ys) D) :
    Fits (xs ++ trimArc s i δ :: ys) D := by
  rw [← flipSteps_trimArc_at] at h
  exact (Fits_flip_iff _ D).mp h

/-- 下接触裁剪上轨（`true`）直接归约到镜像后上接触裁剪下轨（`false`）。 -/
theorem fits_trim_lower_of_upper {xs ys : List Step} {s : Step} {δ D : ℝ}
    (h : Fits (flipSteps xs ++ trimArc (flipStep s) false δ :: flipSteps ys) D) :
    Fits (xs ++ trimArc s true δ :: ys) D :=
  fits_trim_of_flip (i := true) h

/-- 若镜像后双向交换对换轨的链可适配缩放 `D`，则原链交换原轨也可适配缩放 `D`。 -/
theorem fits_swap_of_flip {xs ys : List Step} {s : Step} {i : Bool} {δ D : ℝ}
    (h : Fits (flipSteps xs ++ swapArc (flipStep s) (!i) δ :: flipSteps ys) D) :
    Fits (xs ++ swapArc s i δ :: ys) D := by
  rw [← flipSteps_swapArc_at] at h
  exact (Fits_flip_iff _ D).mp h

#print axioms flipSites_spin
#print axioms span_flipV_neg
#print axioms flipDisk_cost
#print axioms flipDisk_center
#print axioms Good_flipDisk_iff
#print axioms StrictTail_flip_iff
#print axioms StrictRun_flip_iff
#print axioms Fits_flip_iff
#print axioms Slice_flip_iff
#print axioms Raw_flip_iff
#print axioms flipStep_trimArc
#print axioms flipStep_swapArc
#print axioms fits_trim_lower_of_upper
#print axioms fits_swap_of_flip

end
end DT.Turn
