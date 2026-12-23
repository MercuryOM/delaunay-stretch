import Guard24
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

variable {r : Radix} {t : ℝ × ℝ × ℝ} {p q : Code} {a b : ℝ}

structure Seg where
  l : ℤ
  h : ℤ
  d : ℕ
  deriving Repr
noncomputable def Seg.atR (s : Seg) (x : ℝ) : ℝ := (s.l*(1-x)+s.h*x)/s.d
def seg (r : Radix) (i : Tr) (s : Seg) :=
  divide (joinSame (scaleZ s.l (face i)) (scaleZ s.h (point r i))) s.d

def sub (r : Radix) (p q : Code) := add r p (scaleZ (-1) q)
def frac (l : ℤ) (d : ℕ) := divide (scalar l) d
def hor {V : Type} (r : Radix) (X : Code) (k : V → Code) : List V → Code
  | [] => scalar 0
  | [a] => k a
  | a::b::l => add r (k a) (times X (hor r X k (b::l)))
def pol (r : Radix) (p : Code) (l : L) := hor r p scalar l
def hor2 (r : Radix) (p q : Code) (l : Mx) := hor r p (pol r q) l
def hor3 (r : Radix) (p q z : Code) (l : Safe23.Cube) := hor r p (hor2 r q z) l
def pp (r : Radix) (p q z : Code) :=
  divide (hor3 r (sub r (scalar 1) p) q z profPow3) (2^44)

lemma rep_seg {s : Seg} (d : 0 < s.d) (i : Tr) (x : ℝ)
    (a : wt t i (0,0,0) = 1-x) (b : wt t i i = x) :
    Represents r t (seg r i s) (s.atR x) := by
  have h := ((((rep_face (r:=r) (t:=t) i).scale s.l).join ((rep_point i).scale s.h) rfl rfl).divide d)
  rw [a,b] at h
  exact h
lemma seg_x {s : Seg} (d : 0 < s.d) : Represents r t (seg r first s) (s.atR t.1) :=
  rep_seg d _ _ (by simp [first,wt,col]) (by simp [first,wt,col])
lemma seg_y {s : Seg} (d : 0 < s.d) : Represents r t (seg r second s) (s.atR t.2.1) :=
  rep_seg d _ _ (by simp [second,wt,col]) (by simp [second,wt,col])
lemma seg_z {s : Seg} (d : 0 < s.d) : Represents r t (seg r third s) (s.atR t.2.2) :=
  rep_seg d _ _ (by simp [third,wt,col]) (by simp [third,wt,col])

lemma rep_one : Represents r t (scalar 1) 1 := by simpa using rep_scalar (r:=r) (t:=t) 1
lemma rep_zero : Represents r t (scalar 0) 0 := by simpa using rep_scalar (r:=r) (t:=t) 0
lemma Represents.sub (f : Represents r t p a) (g : Represents r t q b) :
    Represents r t (sub r p q) (a-b) := by
  simpa only [Int.cast_neg,Int.cast_one,neg_mul,one_mul,sub_eq_add_neg] using! f.add (g.scale (-1))
lemma rep_frac (l : ℤ) {d : ℕ} (m : 0 < d) :
    Represents r t (frac l d) (l/(d:ℝ)) := (rep_scalar l).divide m
lemma rep_hor {V : Type} (f : Represents r t p a) {k : V → Code} {K : V → ℝ}
    (g : ∀ v, Represents r t (k v) (K v)) (l : List V) :
    Represents r t (hor r p k l) (ev K a l) := by
  induction l with
  | nil => exact rep_zero
  | cons x l ih =>
    cases l with
    | nil => simpa only [hor,ev,mul_zero,add_zero] using g x
    | cons b l =>
      rw [hor,ev]
      exact (g x).add (f.times ih)
lemma rep_pol (f : Represents r t p a) (l : L) :
    Represents r t (pol r p l) (e a l) :=
  rep_hor f (K:=ofZ) rep_scalar l
lemma rep_hor2 (f : Represents r t p a) (g : Represents r t q b) (l : Mx) :
    Represents r t (hor2 r p q l) (mEval a b l) :=
  rep_hor f (rep_pol g) l
lemma rep_hor3 {z : Code} {c : ℝ} (f : Represents r t p a) (g : Represents r t q b)
    (h : Represents r t z c) (l : Safe23.Cube) :
    Represents r t (hor3 r p q z l) (Safe23.eval a b c l) :=
  rep_hor f (rep_hor2 g h) l
lemma rep_pp {z : Code} {c : ℝ} (f : Represents r t p a) (g : Represents r t q b)
    (h : Represents r t z c) :
    Represents r t (pp r p q z) (P_prof (π/2*a) (π/2*b) c) := by
  have v := (rep_hor3 (rep_one.sub f) g h profPow3).divide (show 0 < (2:ℕ)^44 by decide)
  rw [P_prof_eq_evalPow3, mul_div_cancel_left₀ _ (by positivity : (π:ℝ)/2 ≠ 0),
    mul_div_cancel_left₀ _ (by positivity : (π:ℝ)/2 ≠ 0)]
  rw [Safe23.equiv] at v
  norm_num [profDen] at v ⊢
  exact v
#print axioms rep_pp

end DT.Fast24

