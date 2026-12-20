import Permit25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean15G DT.Lean24H
set_option maxHeartbeats 1500000
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

def Winds (K : Set P) (x : P) (D : Room) : Prop :=
  ∃ (d : P) (r : ℝ), D.mem (d,r) ∧ Wind K x d r
def cloud (d : PBox) (r : Iv) : Room := (d.1,d.2,r)
def scaleB : ℕ → Iv
 | 0 => One
 | j+1 => (scaleB j).mul Lean20C.scaleIv
lemma scaleB_ok (p : Plan) (j : ℕ) : (scaleB j).mem (p.k^j) := by
  induction j with
  | zero => simpa [scaleB] using mem_one
  | succ j ih => rw [scaleB,pow_succ];exact Iv.mem_mul ih (Lean20C.scale_mem_of_ideal p.ideal)

namespace Beam
variable (plan : Plan)
lemma pos (b : Beam) : 0 < size plan b := by
  have m := Lean23E.plan_m_pos plan
  have k : 0 < plan.k := plan.ideal.k.1
  cases b <;> simp only [size] <;> positivity
noncomputable def rangeR (b : Beam) (j n : ℕ) := plan.k^j*(size plan b*((1.18:ℝ)^n)⁻¹)
noncomputable def direction (b : Beam) (j : ℕ) := simIterDir j (unitVec b.angle)
def vectorB (b : Beam) (j : ℕ) := flipP j (b.xcos,b.ysin)
def bound (b : Beam) (j l : ℕ) :=
  let v := (scaleB j).mul (b.sizeB.mul (ratioB l))
  Iv.mul (milli 180) v
def gust (b : Beam) (j l : ℕ) (back : Bool) :=
  cloud (signP back (b.vectorB j)) ⟨0,(b.bound j l).hi⟩

lemma r_pos (b : Beam) (j n : ℕ) : 0 < rangeR plan b j n := by
  have a : 0 < plan.k := plan.ideal.k.1
  have v := pos plan b
  unfold rangeR
  positivity
lemma r_next (b : Beam) (j n : ℕ) : rangeR plan b j (n+1)*1.18 = rangeR plan b j n := by
  simp only [rangeR,pow_succ,mul_inv]; ring
lemma r_anti (b : Beam) (j : ℕ) : Antitone (rangeR plan b j) := by
  intro l h m
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (inv_pow_118_antitone m) (pos plan b).le) (pow_nonneg plan.ideal.k.1.le _)
lemma r_tiny (b : Beam) (j l : ℕ) : rangeR plan b j (l+12) ≤ 0.18*rangeR plan b j l := by
  rw [rangeR,rangeR,pow_add,mul_inv]
  have h : ((1.18:ℝ)^12)⁻¹ ≤ 0.18 := by norm_num
  have k := mul_le_mul_of_nonneg_left h (r_pos plan b j l).le
  rw [rangeR] at k
  linarith only [k]
lemma diff (b : Beam) (j n : ℕ) :
    (plan.rep j (pts plan b n)).1-(plan.rep j (origin plan b)).1 = rangeR plan b j n • b.direction j := by
  simp only [Plan.rep,pts,DT.Layer20.guard,guardRayPt,simIter_formula,direction,simIterDir,rangeR]
  rw [add_sub_add_left_eq_sub]
  split
  · module
  · rw [← smul_sub,← conjY_sub]
    rw [show ((origin plan b).1 + (size plan b * ((1.18:ℝ)^n)⁻¹) • unitVec b.angle - plan.E) -
            ((origin plan b).1 - plan.E) = (size plan b * ((1.18:ℝ)^n)⁻¹) • unitVec b.angle by module]
    rw [Lean13E.conjY_smul]; module
lemma norm_dir (b : Beam) (j : ℕ) : ‖b.direction j‖ = 1 := by
  rw [direction,norm_simIterDir,norm_unitVec]
lemma vector_ok (b : Beam) (j : ℕ) : (b.vectorB j).mem (b.direction j) :=
  flipP_ok j (show PBox.mem (b.xcos,b.ysin) (unitVec b.angle) from
    ⟨by rw [unitVec_zero];exact b.cos_mem,by rw [unitVec_one];exact b.sin_mem⟩)

lemma gust_ok {b : Beam} {j l : ℕ} (back : Bool) {t : ℝ}
    (m : 0 < t) (v : t ≤ 0.18*rangeR plan b j l) :
    (b.gust j l back).mem ((if back then b.direction j else -b.direction j),t) := by
  have d := signP_ok back (b.vector_ok j)
  have a : (milli 180).mem 0.18 := by norm_num [milli,Iv.ofIntScaled,Iv.mem,SR,S]
  have e := Iv.mem_mul a (Iv.mem_mul (scaleB_ok plan j) (Iv.mem_mul (size_ok plan b) (ratio_ok l)))
  exact ⟨d.1,d.2,by simpa [gust,cloud] using m.le,v.trans e.2⟩

lemma germ_wind {b : Beam} {K : Set P} {j l n : ℕ} {back : Bool}
    (W : ∀ i, (plan.rep j (pts plan b i)).1 ∈ K) (h : l ≤ n)
    (z : back = false → 0 < l) :
    Winds K (plan.rep j (pts plan b n)).1 (b.gust j l back) := by
  have k := r_next plan b j n
  have r0 := r_pos plan b j (n+1)
  have r1 := r_anti plan b j h
  cases back
  · have hl := z rfl
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have a := r_next plan b j m
    have w := r_pos plan b j (m+1)
    have f := diff plan b j m
    have g := diff plan b j (m+1)
    have t : 0 < rangeR plan b j m-rangeR plan b j (m+1) := by linarith only [a,w]
    refine ⟨_,_,gust_ok plan false t (by linarith only [a,r1]),?_⟩
    refine wind_neighbor t ?_ (by simp [norm_dir]) (W m)
    change _ = _ • -b.direction j
    rw [smul_neg,sub_smul,← f,← g]
    module
  · have t : 0 < rangeR plan b j n-rangeR plan b j (n+1) := by linarith only [k,r0]
    refine ⟨_,_,gust_ok plan true t (by linarith only [k,r1,r0]),?_⟩
    refine wind_neighbor t ?_ (norm_dir _ _) (W (n+1))
    change _ = _ • b.direction j
    rw [sub_smul,← diff plan b j n,← diff plan b j (n+1)]
    module
lemma base_wind (b : Beam) (j l : ℕ) {K : Set P} (W : ∀ i, (plan.rep j (pts plan b i)).1 ∈ K) :
    Winds K (plan.rep j (origin plan b)).1 (b.gust j l false) := by
  have t := r_pos plan b j (l+12)
  refine ⟨_,_,gust_ok plan false t (r_tiny plan b j l),?_⟩
  refine wind_neighbor t ?_ (by simp [norm_dir]) (W (l+12))
  change _ = _ • -b.direction j
  rw [smul_neg,← diff]
  module
end Beam

def beamPerm (back : Bool) (q : Skip) (l h : ℕ) :=
  if back then q.first || decide (h < 46) else decide (0 < l)
lemma beam_wind {b : Beam} {x : Cell} {p : Plan} {u : Bool} {a : Skip}
    (k : x.s.allowed u = true) (e : x.s.key = .line b)
    {z : Site} (m : z ∈ x.port p a) (back : Bool)
    (j : beamPerm back a x.l x.h = true) :
    Winds (available p u) z.1 (b.gust x.s.shift x.l back) := by
  have W (n : ℕ) : (p.rep x.s.shift (Beam.pts p b n)).1 ∈ available p u := by
    apply source_in k
    rw [e]; exact Or.inr ⟨n,rfl⟩
  obtain ⟨h,i⟩ := m
  rw [Cell.set,e] at h
  obtain ⟨w,t,rfl⟩ := h
  rcases t with ⟨rfl,_,f⟩|⟨n,hn,_,rfl⟩
  · cases back
    · exact Beam.base_wind p b _ _ W
    simp only [beamPerm,ite_true,Bool.or_eq_true,decide_eq_true_eq] at j
    exact False.elim (i.1 (j.resolve_right (not_lt.mpr f)) (by rw [Source.pole,e];rfl))
  · refine Beam.germ_wind p W (hn.trans (min_le_left _ _)) ?_
    intro v
    simpa only [v,beamPerm,Bool.false_eq_true,ite_false,decide_eq_true_eq] using j
#print axioms beam_wind

end DT.Tiles25

