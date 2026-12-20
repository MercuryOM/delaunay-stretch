import Orbit25
import Breeze25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

set_option maxHeartbeats 1800000
set_option linter.constructorNameAsVariable false

def ivCross (a b : PBox) := (a.1.mul b.2).sub (a.2.mul b.1)
def ivDot (a b : PBox) := (a.1.mul b.1).add (a.2.mul b.2)
def fromZero (x : Iv) : Iv := ⟨0,x.hi⟩
def ivPow (a : Iv) := a.mul a
def gapConeZ (q d : PBox) (sig r : Iv) :=
  let x := (ivDot q q).sub One
  let y := (Sqr.mul r).mul (sig.sub (ivDot q d))
  let v := One.sub (ivPow sig)
  decide (0 ≤ v.lo) && decide (0 ≤ ((x.add y).add ((ivPow r).mul v)).lo)
def lockConeZ (q d : PBox) (r : Iv) :=
  let z := fromZero ((Beam.milli 2180).mul r)
  let a := ivCross q d
  let v := (One.add ((Beam.milli 1180).mul (ivPow r))).mul (ivPow a)
  let w := (((Sqr.mul a).mul (ivDot q q)).add ((ivCross q q).mul z)).mul a
  decide (0 < r.lo) && decide (v.hi < w.lo)

variable {q b d : P} {A B : PBox} {D E : Iv} {r t : ℝ}
lemma ivCross_ok (v : A.mem q) (w : B.mem d) : (ivCross A B).mem (cr q d) :=
  Iv.mem_sub (Iv.mem_mul v.1 w.2) (Iv.mem_mul v.2 w.1)
lemma ivDot_ok (v : A.mem q) (w : B.mem d) : (ivDot A B).mem ⟪q,d⟫ := by
  rw [dot2];exact Iv.mem_add (Iv.mem_mul v.1 w.1) (Iv.mem_mul v.2 w.2)
lemma fromZero_ok (m : D.mem r) (t₀ : t ∈ Icc (0:ℝ) r) : (fromZero D).mem t :=
  ⟨by simpa [fromZero] using t₀.1,t₀.2.trans m.2⟩
lemma ivPow_ok (m : D.mem r) : (ivPow D).mem (r^2) := by rw [sq];exact Iv.mem_mul m m
lemma iv_ge (m : D.mem r) (h : 0 ≤ D.lo) : 0 ≤ r :=
  (div_nonneg (by exact_mod_cast h) SR_pos.le).trans m.1
lemma iv_lt (m : D.mem r) (n : E.mem t) (k : D.hi < E.lo) : r < t :=
  m.2.trans_lt ((div_lt_div_of_pos_right (by exact_mod_cast k) SR_pos).trans_le n.1)
lemma gapConeZ_ok (v : A.mem q) (w : B.mem d) (s : D.mem t) (m : E.mem r)
    (k : gapConeZ A B D E = true) : t^2 ≤ 1 ∧ GapCone q d t r := by
  simp only [gapConeZ,Bool.and_eq_true,decide_eq_true_eq] at k
  have e := Iv.mem_sub mem_one (ivPow_ok s)
  refine ⟨sub_nonneg.mp (iv_ge e k.1),?_⟩
  have h := Iv.mem_add (Iv.mem_add (Iv.mem_sub (ivDot_ok v v) mem_one)
    (Iv.mem_mul (Iv.mem_mul mem_two m) (Iv.mem_sub s (ivDot_ok v w)))) (Iv.mem_mul (ivPow_ok m) e)
  rw [real_inner_self_eq_norm_sq] at h
  exact iv_ge h k.2

lemma lockConeZ_ok (v : A.mem q) (n : A.mem b) (w : B.mem d) (m : E.mem r)
    (k : lockConeZ A B E = true) : 0 < r ∧ LockCone q b d r := by
  simp only [lockConeZ,Bool.and_eq_true,decide_eq_true_eq] at k
  refine ⟨(div_pos (by exact_mod_cast k.1) SR_pos).trans_le m.1,?_⟩
  intro z hz
  have u : (Beam.milli 2180).mem 2.18 := by norm_num [Beam.milli,Iv.ofIntScaled,Iv.mem,SR,S]
  have a : (Beam.milli 1180).mem 1.18 := by norm_num [Beam.milli,Iv.ofIntScaled,Iv.mem,SR,S]
  have i := ivCross_ok n w
  have j := ivCross_ok v w
  have l := Iv.mem_mul (Iv.mem_add mem_one (Iv.mem_mul a (ivPow_ok m))) (ivPow_ok i)
  have f := Iv.mem_mul (Iv.mem_add (Iv.mem_mul (Iv.mem_mul mem_two j) (ivDot_ok v n))
    (Iv.mem_mul (ivCross_ok n v) (fromZero_ok (Iv.mem_mul u m) hz))) i
  exact iv_lt l f k.2

lemma cone_agrees {o x y : Site} {K : Set P} {u t σ ρ : ℝ} {F : RealConfigJointData}
    (v : A.mem q) (m : A.mem b) (w : B.mem d) (sig : D.mem σ) (h : E.mem ρ)
    (k : lockConeZ A B E = true) (g : gapConeZ A B D E = true)
    (i : x.1 = o.1+u • q) (j : y.1 = o.1+t • d)
    (e : |y.2-x.2| = |u-t*σ|) (hu : 0 < u) (ht : 0 < t)
    (nq : ‖q‖ ≤ 1) (nd : ‖d‖ = 1)
    (a : Wind K x.1 b 0) (a' : Wind K x.1 (-b) 0)
    (f : o.1 ∈ K) (f' : o.1+(1.18*t) • d ∈ K) :
    Agrees F K x y := by
  intro s z hs hgap
  have l := lockConeZ_ok v m w h k
  have r := gapConeZ_ok v w sig h g
  rw [i,j] at hs
  rw [i,j,e] at hgap
  rw [i] at a a'
  have u₀ := l.2.ratio l.1 hu ht nq nd a a' f f' hs
  exact False.elim (hgap.not_ge (r.2.metric nq r.1 l.1 hu u₀ nd))
#print axioms cone_agrees

end DT.Tiles25

