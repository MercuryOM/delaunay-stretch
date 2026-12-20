import Wind25
import Lean23I
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

set_option maxHeartbeats 2000000
set_option linter.constructorNameAsVariable false
def px (r : Iv) : Iv :=
  let c := readSeg (panel r)
  let a := r.sub (Iv.ofIntScaled c.m)
  ⟨(evalZIv c.pLo a).lo,(evalZIv c.pHi a).hi⟩

variable {p : Plan} {t z : ℝ} {A B : Iv}

lemma px_ok (k : inPanel A = true) (h : A.mem t) (m : t ∈ times p.X) :
    (px A).mem (p.s.x t) := by
  obtain ⟨l,r⟩ := panel_ok k h
  have j := abs_le.mp r
  unfold ctr mid W at j
  let c := readSeg (panel A)
  have m₁ : ((c.m-segWZ:ℤ):ℝ)/SR ≤ t := by
    rw [Int.cast_sub,sub_div];unfold c;linarith only [j.1]
  have m₂ : t ≤ ((c.m+segWZ:ℤ):ℝ)/SR := by
    rw [Int.cast_add,add_div];unfold c;linarith only [j.2]
  have d := Lean21A.ideal_seg_x_bounds p.ideal _ l c (Radial21.series l) m₁ m₂ m.1 m.2
  have u := Iv.mem_sub h (Iv.mem_ofIntScaled c.m)
  exact ⟨(mem_evalZIv c.pLo _ u).1.trans d.2.1, d.2.2.trans (mem_evalZIv c.pHi _ u).2⟩

def waist (u v : Iv) : Iv := ⟨u.lo,v.hi⟩
lemma waist_ok (u : A.mem t) (v : B.mem z) {a : ℝ} (l : t ≤ a) (h : a ≤ z) :
    (waist A B).mem a := ⟨u.1.trans l,h.trans v.2⟩

def newton (a : ℕ) : ℕ → ℕ
 | 0 => cap
 | n+1 => let b := newton a n; (b+a/b)/2
def roots (v : Iv) : ℕ × ℕ :=
  (newton (v.lo*S).toNat 8,newton (v.hi*S).toNat 8 + 1)
def canRoot (v : Iv) : Bool :=
  let w := roots v
  decide (0 ≤ v.lo) &&
  decide ((w.1:ℤ)*(w.1:ℤ) ≤ v.lo*S) && decide (v.hi*S ≤ (w.2:ℤ)*(w.2:ℤ))
def rooted (v : Iv) : Iv := ⟨(roots v).1,(roots v).2⟩
lemma rooted_ok (k : canRoot A = true) (h : A.mem t) : (rooted A).mem (sqrt t) := by
  simp only [canRoot,Bool.and_eq_true,decide_eq_true_eq] at k
  exact Iv.mem_sqrtWith _ k.1.1 k.1.2 k.2 h

def c2 (x : Iv) := One.sub (x.mul x)
def vel (top : Bool) (i x : Iv) : PBox :=
  let c := rooted (c2 x)
  let b := if top then c else c.neg
  let s := sine i
  let u := i.cosMac
  ((u.mul x).add (s.mul b), (s.mul x).sub (u.mul b))

lemma vel_ok (top : Bool) (h : A.mem t) (m : t ∈ times p.X)
    (a : B.mem (p.s.x t)) (e : canRoot (c2 B) = true) :
    (vel top A B).mem (p.s.tangent (if top then 1 else -1) t) := by
  have c := rooted_ok e (Iv.mem_sub mem_one (Iv.mem_mul a a))
  rw [← sq] at c
  have q := Ioo_subset_Icc_self (valid m)
  have v : p.s.x t ∈ Icc (-1:ℝ) 1 := ⟨by linarith [p.s.hx_lo _ q],by linarith [p.s.hx_hi _ q]⟩
  have s := sine_ok h
  have u := Iv.mem_cosMac h
  cases top <;> simp only [vel,Bool.false_eq_true,if_false,if_true,PBox.mem,StripData.tangent,
    railTangent,PiLp.smul_apply,smul_eq_mul,rot90_zero,rot90_one,eVec_zero,eVec_one,
    neg_mul,one_mul,sin_add,cos_add,sin_neg,cos_neg,Real.cos_arcsin,Real.sin_arcsin v.1 v.2,neg_neg]
  · constructor
    · convert Iv.mem_add (Iv.mem_mul u a) (Iv.mem_mul s (Iv.mem_neg c)) using 1
      all_goals first |rfl|ring
    · convert Iv.mem_sub (Iv.mem_mul s a) (Iv.mem_mul u (Iv.mem_neg c)) using 1
      all_goals first |rfl|ring
  · constructor
    · convert Iv.mem_add (Iv.mem_mul u a) (Iv.mem_mul s c) using 1
      all_goals first |rfl|ring
    · convert Iv.mem_sub (Iv.mem_mul s a) (Iv.mem_mul u c) using 1
      all_goals first |rfl|ring

def trail (u v : Iv) := waist (px v) (px u)
def velReady (u v : Iv) := inPanel u && inPanel v && canRoot (c2 (trail u v))
lemma velHold {l h : ℝ} (a : A.mem l) (b : B.mem h) (u : l ∈ times p.X) (v : h ∈ times p.X)
    (m : t ∈ Icc l h) (top : Bool) (f : velReady A B = true) :
    (vel top (waist A B) (trail A B)).mem (p.s.tangent (if top then 1 else -1) t) := by
  have z : t ∈ times p.X := ⟨u.1.trans m.1,m.2.trans v.2⟩
  simp only [velReady,Bool.and_eq_true] at f
  have r := Lean23I.plan_x_antitone_times p
  exact vel_ok top (waist_ok a b m.1 m.2) z (waist_ok (px_ok f.1.2 b v)
    (px_ok f.1.1 a u) (r z v m.2) (r u z m.1)) f.2
#print axioms velHold

end DT.Tiles25

