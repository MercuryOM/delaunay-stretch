import Boxes22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Central22
noncomputable section

open DT.I22 DT.I22.B
variable {U X z a : ℝ} {x : ℝ → ℝ} {i j : B}


def piB : B := raw ⟨314159265358979323846,314159265358979323847⟩
def xB := raw XIv
def uB := raw UIv
def aB := piB / twoB - xB
def cB := unit 16000000000000000000
lemma piB_mem : piB.Mem π := by
  apply of_raw
  norm_num [Iv.mem,SR,S]
  constructor <;> linarith [pi_gt_d20,pi_lt_d20]
lemma cB_mem : cB.Mem prop3Slope := by
  unfold cB
  convert of_unit 16000000000000000000 using 1
  norm_num [SR,S,prop3Slope]
lemma aB_mem (b : Branch U X x) : aB.Mem (prop3A X) :=
  (piB_mem.div of_two).sub (of_raw (dottie_X_tight b.a.hx b.a.eq))

def estimate (i : B) : ℤ :=
  let t := (i.r.lo + i.r.hi) / 2 - 83171119357973597767
  83171119357973597767 - t + (43*t*t)/(100*S)

def inverse (b : ℤ) (v : B) : B :=
  let e := v - (unit b).sin
  ⟨⟨min b e.r.lo,max b e.r.hi⟩,e.ok && 0 ≤ b && b ≤ S⟩

lemma inv_mem {v : B} {b : ℤ} (h : v.Mem (a+sin a)) (ha : a ∈ Icc (0:ℝ) 1) :
    (inverse b v).Mem a := by
  intro hv
  simp only [inverse,Bool.and_eq_true,decide_eq_true_eq] at hv
  have w := h.sub (of_unit b).sin hv.1.1
  have b0 : (0:ℝ) ≤ b / SR := div_nonneg (by exact_mod_cast hv.1.2) SR_pos.le
  have b1 : (b:ℝ)/SR ≤ 1 := (div_le_one SR_pos).mpr (by unfold SR;exact_mod_cast hv.2)
  let e := v - (unit b).sin
  have lo : ((min b e.r.lo:ℤ):ℝ)/SR ≤ (b:ℝ)/SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast min_le_left b e.r.lo) SR_pos.le
  have hi : (b:ℝ)/SR ≤ ((max b e.r.hi:ℤ):ℝ)/SR :=
    div_le_div_of_nonneg_right (by exact_mod_cast le_max_left b e.r.hi) SR_pos.le
  have m : (inverse b v).r.mem (a + sin a - sin (b / SR)) :=
    Iv.mem_mono w (min_le_right ..) (le_max_right ..)
  have v₁ : a ∈ Icc (-(π/2)) (π/2) := ⟨by linarith [ha.1,pi_gt_three],by linarith [ha.2,pi_gt_three]⟩
  have v₂ : (b:ℝ)/SR ∈ Icc (-(π/2)) (π/2) := ⟨by linarith [pi_gt_three],by linarith [pi_gt_three]⟩
  rcases le_total a ((b:ℝ)/SR) with p|p
  · exact ⟨m.1.trans (by linarith [Real.strictMonoOn_sin.monotoneOn v₁ v₂ p]),p.trans hi⟩
  exact ⟨lo.trans p, (show a ≤ a + sin a - sin ((b:ℝ)/SR) by linarith [Real.strictMonoOn_sin.monotoneOn v₂ v₁ p]).trans m.2⟩

def beta (i : B) := inverse (estimate i) (piB - i - i.sin)
lemma beta_mem (ha : a ∈ Icc (4/5:ℝ) (9/10)) (u : i.Mem a) :
    (beta i).Mem (prop3Alpha a) := by
  obtain ⟨m,e⟩ := prop3Alpha_spec ha
  exact inv_mem (e.symm ▸ (piB_mem.sub u).sub u.sin) ⟨by linarith [m.1],by linarith [m.2]⟩

def bandB : Iv := ⟨middle - wz,middle + wz⟩
def bounds (i : B) : B :=
  let d := i.r.sub (Iv.ofIntScaled middle)
  let p := fun h f => evalZIv (coeff h f) d
  ⟨⟨min (p false false).lo (p false true).lo, max (p true false).hi (p true true).hi⟩,
    i.ok && bandB.lo ≤ i.r.lo && i.r.hi ≤ bandB.hi⟩
lemma bounds_mem (b : Branch U X x) (v : i.Mem z) : (bounds i).Mem (x z) := by
  intro h
  simp only [bounds,Bool.and_eq_true,decide_eq_true_eq] at h
  have m : bandB.mem z := Iv.mem_mono (v h.1.1) h.1.2 h.2
  have w : z ∈ band := by
    norm_num [bandB,middle,wz,SR,S,Iv.mem] at m
    rw [band,center_eq]
    exact ⟨by linarith [m.1],by linarith [m.2]⟩
  obtain ⟨f,p,q⟩ := sandwich b w
  have s := Iv.mem_sub (v h.1.1) (Iv.mem_ofIntScaled middle)
  have l := mem_evalZIv (coeff false f) _ s
  have r := mem_evalZIv (coeff true f) _ s
  have t : (⟨(evalZIv (coeff false f) (i.r.sub (Iv.ofIntScaled middle))).lo,
      (evalZIv (coeff true f) (i.r.sub (Iv.ofIntScaled middle))).hi⟩ : Iv).mem (x z) :=
    ⟨l.1.trans p,q.trans r.2⟩
  cases f
  · exact Iv.mem_mono t (min_le_left ..) (le_max_left ..)
  · exact Iv.mem_mono t (min_le_right ..) (le_max_right ..)
end
end DT.Central22
