import Model22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Mixed22
noncomputable section
variable {U X z w a b t P Q : ℝ} {x : ℝ → ℝ}

open DT.Half22 DT.Int22 DT.Path22

open DT.Lean17J.Data
def si : L := [0,39916800,0,-6652800,0,332640,0,-7920,0,110,0,-1]
def co : L := [39916800,0,-19958400,0,1663200,0,-55440,0,990,0,-11]
def multip : ℤ := den*fac*dU
def trig (p : L) := ms (den*nU*1000000) (liftX p)
def poly (p : L) := ms multip (liftX p)
def core := plus (plus (poly [1000021]) (trig si)) (ytimes [1,-1] (ms mulC base))
def f0 := ytimes [1,1] core
def f1 := ytimes [1,1] (trig co)
def ff := ms (-1) (plus (poly [68000]) core)
def m0 := mSub (poly [2307648,4710400,2430000]) f0
def m1 := mSub (poly [4710400,4860000]) f1
def r0 := mSub (poly [1544000,2100000]) f0
def r1 := mSub (poly [2100000]) f1
def loss := mSub (ms (972*big) m0) (ms 100 (mm m1 m1))
def endpoint (plusQ : Bool) :=
  plus (ms 1000 r0) (ms (if plusQ then 42 else -42) r1)

def cert (c : Mx) (l r u v : ℤ) : Tree → Bool
  | .Y => mTest c l r u v gridD
  | .R => false
  | .X a b => cert c l ((l+r)/2) u v a && cert c ((l+r)/2) r u v b
  | .Z a b => cert c l r u ((u+v)/2) a && cert c l r ((u+v)/2) v b

lemma cert_ok {c : Mx} {l r u v : ℤ} {a : Tree} (s : cert c l r u v a = true)
    (h : cover l r gridD z) (j : cover u v gridD w) :
    0 ≤ mEval z w c := by
  induction a generalizing l r u v with
  | Y => exact mTest_sound (by decide : 0 < gridD) s h j
  | R => contradiction
  | X p q ih ig =>
    simp only [cert,Bool.and_eq_true] at s
    rcases le_total (z*gridD) (((l+r)/2:ℤ):ℝ) with t|t
    · exact ih s.1 ⟨h.1,t⟩ j
    · exact ig s.2 ⟨t,h.2⟩ j
  | Z p q ih ig =>
    simp only [cert,Bool.and_eq_true] at s
    rcases le_total (w*gridD) (((u+v)/2:ℤ):ℝ) with t|t
    · exact ih s.1 h ⟨j.1,t⟩
    · exact ig s.2 h ⟨t,j.2⟩

end
end DT.Mixed22
