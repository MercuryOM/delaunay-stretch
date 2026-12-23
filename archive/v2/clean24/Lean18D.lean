import TurnBase

open Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty

namespace DT.Turn

noncomputable section

lemma ofP_xyArc (x r a : ℝ) (i : Bool) (t : ℝ) :
    ofP (xyArc x r a i t) = point (x, -r * cos a) r i t := by
  cases i <;> simp [ofP, xyArc, point, radian, cos_pi_sub] <;> ring

lemma rotAround_point (o : V) (r a t : ℝ) (i : Bool) :
    rotAround o a (point o r i t) = point o r i (t + if i then -a else a) := by
  cases i <;> apply Prod.ext <;>
    simp [rotAround, DT.Lean15K.rot2, point, sin_add, cos_add] <;> ring

lemma ofP_spin_point {q : Sites} (o : V) (r a : ℝ) (v : Pair)
    (hq : ∀ i, ofP (q i) = point o r i (v i)) (i : Bool) :
    ofP (spin o a q i) = point o r i (v i + if i then -a else a) := by
  simp [spin, hq i, rotAround_point]

lemma radian_lt_pi {a : ℝ} (ha : 0 < a) (hb : a < π) (i : Bool) :
    radian a i < π := by
  cases i <;> simp [radian] <;> linarith

lemma abs_cos_lt_one_of_Ioo {a : ℝ} (ha : 0 < a) (hb : a < π) :
    |cos a| < 1 := by
  have h0 : cos a < cos 0 :=
    strictAntiOn_cos (Set.mem_Icc.mpr ⟨le_rfl, pi_pos.le⟩)
      (Set.mem_Icc.mpr ⟨ha.le, hb.le⟩) ha
  have hpi : cos π < cos a :=
    strictAntiOn_cos (Set.mem_Icc.mpr ⟨ha.le, hb.le⟩)
      (Set.mem_Icc.mpr ⟨pi_pos.le, le_rfl⟩) hb
  rw [cos_zero] at h0
  rw [cos_pi] at hpi
  exact abs_lt.mpr ⟨hpi, h0⟩

lemma charge_swapArc_true {p q : Sites} (d : DiskData p q) (a : ℝ) :
    charge (swapArc d.cost true (d.r * a)) d.r d.u (fun i => d.v i + if i then -a else a) := by
  intro i
  cases i <;> simp [swapArc, DiskData.cost] <;> ring

lemma swapArc_false_eq_true_neg (s : Step) (δ : ℝ) :
    swapArc s false δ = swapArc s true (-δ) := by
  cases s with
  | mk rail gate =>
    simp only [swapArc, Step.mk.injEq, and_true]
    funext j
    cases j <;> simp; ring

lemma charge_swapArc_false {p q : Sites} (d : DiskData p q) (a : ℝ) :
    charge (swapArc d.cost false (d.r * a)) d.r d.u (fun i => d.v i + if i then a else -a) := by
  rw [swapArc_false_eq_true_neg]
  simpa using charge_swapArc_true d (-a)

theorem ordinary_raw {p q : Sites} (d : DiskData p q) (g : Good d)
    (pos : ∀ i, 0 < d.cost.rail i) :
    ∀ᶠ a in 𝓝 (0 : ℝ),
      Raw p (spin (center d) a q) (center d) d.r d.u (fun i => d.v i + if i then -a else a) ∧
      charge (swapArc d.cost true (d.r * a)) d.r d.u (fun i => d.v i + if i then -a else a) := by
  rcases g with ⟨hr, ha, hb⟩
  have huv : ∀ i, d.u i < d.v i := by
    intro i
    have h := pos i
    change 0 < d.r * (d.v i - d.u i) at h
    exact sub_pos.mp (pos_of_mul_pos_right h hr.le)
  have hrad : ∀ i, radian d.a i < π := radian_lt_pi ha hb
  have hleft : ∀ i, d.u i ∈ Set.Ioo (-π) π := fun i =>
    ⟨by linarith [d.lo i, hrad i], by linarith [huv i, d.hi i, hrad i]⟩
  have hv : ∀ i, d.v i ∈ Set.Ioo (-π) π := fun i =>
    ⟨by linarith [d.lo i, huv i, hrad i], by linarith [d.hi i, hrad i]⟩
  have hcut : |(center d).2| < d.r := by
    simp only [center, abs_mul, abs_neg, abs_of_pos hr]
    calc d.r * |cos d.a| < d.r * 1 :=
        mul_lt_mul_of_pos_left (abs_cos_lt_one_of_Ioo ha hb) hr
      _ = d.r := mul_one d.r
  have hsrc : ∀ i, ofP (p i) = point (center d) d.r i (d.u i) := fun i => by
    rw [d.start i, ofP_xyArc]
    rfl
  have hdst0 : ∀ i, ofP (q i) = point (center d) d.r i (d.v i) := fun i => by
    rw [d.stop i, ofP_xyArc]
    rfl
  let δ : ℝ :=
    min (min (d.v true - d.u true) (d.v false - d.u false))
      (min (min (π - d.v true) (d.v true + π)) (min (π - d.v false) (d.v false + π)))
  have hδ : 0 < δ := by
    dsimp [δ]
    exact lt_min
      (lt_min (sub_pos.mpr (huv true)) (sub_pos.mpr (huv false)))
      (lt_min
        (lt_min (sub_pos.mpr (hv true).2) (by linarith [(hv true).1]))
        (lt_min (sub_pos.mpr (hv false).2) (by linarith [(hv false).1])))
  have hδ_uv_t : δ ≤ d.v true - d.u true := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_uv_f : δ ≤ d.v false - d.u false := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_hi_t : δ ≤ π - d.v true := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_lo_t : δ ≤ d.v true + π := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_hi_f : δ ≤ π - d.v false := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_lo_f : δ ≤ d.v false + π := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  filter_upwards [Ioo_mem_nhds (by linarith : -δ < (0 : ℝ)) hδ] with a ha_mem
  refine ⟨?_, charge_swapArc_true d a⟩
  refine
    { hr := hr
      cut := hcut
      left := hleft
      right := fun i => by
        cases i <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          constructor <;> linarith [ha_mem.1, ha_mem.2]
      ord := fun i => by
        cases i <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          linarith [ha_mem.1, ha_mem.2]
      src := hsrc
      dst := fun i => ofP_spin_point (center d) d.r a d.v hdst0 i }

/-- 两轨换号配套引理：旋转角取 `-a`，`swapArc` 作用在 `false` 轨。 -/
theorem ordinary_raw_false {p q : Sites} (d : DiskData p q) (g : Good d)
    (pos : ∀ i, 0 < d.cost.rail i) :
    ∀ᶠ a in 𝓝 (0 : ℝ),
      Raw p (spin (center d) (-a) q) (center d) d.r d.u (fun i => d.v i + if i then a else -a) ∧
      charge (swapArc d.cost false (d.r * a)) d.r d.u (fun i => d.v i + if i then a else -a) := by
  have h := (continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually (ordinary_raw d g pos)
  filter_upwards [h] with a ha
  simpa [swapArc_false_eq_true_neg] using ha

/-- 按轨道编号 `j : Bool` 统一表述的普通盘小转动引理。 -/
theorem ordinary_raw_dir {p q : Sites} (d : DiskData p q) (g : Good d)
    (pos : ∀ i, 0 < d.cost.rail i) (j : Bool) :
    ∀ᶠ a in 𝓝 (0 : ℝ),
      Raw p (spin (center d) (if j then a else -a) q) (center d) d.r d.u
        (fun i => d.v i + if i = j then -a else a) ∧
      charge (swapArc d.cost j (d.r * a)) d.r d.u
        (fun i => d.v i + if i = j then -a else a) := by
  cases j
  · have hfn : ∀ a : ℝ, (fun i : Bool => d.v i + if i = false then -a else a) =
        (fun i : Bool => d.v i + if i then a else -a) := by
      intro a; funext i; cases i <;> simp
    simpa [hfn] using ordinary_raw_false d g pos
  · simpa using ordinary_raw d g pos

/-- 同一邻域上同时给出两轨相反符号变分（`+a` 与 `-a`）的配套引理。 -/
theorem ordinary_raw_pair {p q : Sites} (d : DiskData p q) (g : Good d)
    (pos : ∀ i, 0 < d.cost.rail i) :
    ∀ᶠ a in 𝓝 (0 : ℝ),
      (Raw p (spin (center d) a q) (center d) d.r d.u (fun i => d.v i + if i then -a else a) ∧
        charge (swapArc d.cost true (d.r * a)) d.r d.u (fun i => d.v i + if i then -a else a)) ∧
      (Raw p (spin (center d) (-a) q) (center d) d.r d.u (fun i => d.v i + if i then a else -a) ∧
        charge (swapArc d.cost false (d.r * a)) d.r d.u (fun i => d.v i + if i then a else -a)) :=
  (ordinary_raw d g pos).and (ordinary_raw_false d g pos)

#print axioms ordinary_raw
#print axioms ordinary_raw_false
#print axioms ordinary_raw_dir
#print axioms ordinary_raw_pair

end

end DT.Turn
