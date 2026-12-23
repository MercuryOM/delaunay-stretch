import Join22
open Real Set
namespace DT.Int22
noncomputable section

abbrev Mx := List L
def mEval (x y : ℝ) := ev (e y) x
def byY (c : Mx) : Mx := c.map (fun p => 0::p)
def shiftSum (c : Mx) : Mx := plus ([]::c) (byY c)
def liftSum : L → Mx
  | [] => []
  | k::p => plus [[k]] (shiftSum (liftSum p))
def ytimes (p : L) (q : Mx) := q.map (fun a => prod p a)
def mSub (c d : Mx) := plus c (scale (-1) d)
variable {x y : ℝ}

lemma mPlus (c d : Mx) : mEval x y (plus c d) = mEval x y c + mEval x y d :=
  ev_plus (e_reads y) x c d
lemma msub_eval (c d : Mx) : mEval x y (mSub c d) = mEval x y c - mEval x y d := by
  rw [mSub,mPlus,mEval,ev_scale (e_reads y)]
  push_cast;ring
lemma m_cons (v : L) (c : Mx) : mEval x y (v::c) = e y v + x * mEval x y c := rfl
lemma m_nil : mEval x y [] = 0 := rfl
lemma m_byY (c : Mx) : mEval x y (byY c) = y*mEval x y c := by
  induction c with
  | nil => simp [byY,m_nil]
  | cons v c ih =>
    change mEval x y ((0::v)::byY c) = _
    rw [m_cons,m_cons,ih,show e y (0::v) = y*e y v by simp [e,ev,ofZ]]
    ring
lemma m_shift (c : Mx) : mEval x y (shiftSum c) = (x+y)*mEval x y c := by
  rw [shiftSum,mPlus,m_cons,m_byY,show e y [] = 0 from rfl];ring
lemma m_lift (p : L) : mEval x y (liftSum p) = e (x+y) p := by
  induction p with
  | nil => rfl
  | cons v p ih =>
    rw [liftSum,mPlus,m_cons,m_nil,e_c,m_shift,ih]
    change _ = (v:ℝ)+(x+y)*e (x+y) p
    ring
lemma m_ytimes (p : L) (q : Mx) : mEval x y (ytimes p q) = e y p * mEval x y q := by
  induction q with
  | nil => simp [ytimes,m_nil]
  | cons v c ih =>
    change mEval x y (prod p v :: ytimes p c) = _
    rw [m_cons,m_cons,ih,e_prod];ring

def mTest (c : Mx) (l r a b s : ℤ) : Bool :=
  (pull l (r+1) s c).all (fun p => test p a (b+1) s)
def cover (l r s : ℤ) (z : ℝ) := (l:ℝ) ≤ z*s ∧ z*s ≤ (r:ℝ)
lemma mTest_sound {c : Mx} {l r a b s : ℤ} (hs : 0 < s) (t : mTest c l r a b s = true)
    (h : cover l r s x) (k : cover a b s y) : 0 ≤ mEval x y c := by
  refine positive_of_pull (r:=r+1) (e_reads y) hs c h.1 (by push_cast;linarith [h.2]) ?_
  intro z hz
  unfold mTest at t
  generalize pull l (r+1) s c = p at t ⊢
  induction p with
  | nil => exact le_rfl
  | cons v cs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at t
    rw [ev]
    exact add_nonneg (nn hs t.1 k.1 (by push_cast;linarith [k.2])) (mul_nonneg hz (ih t.2))
end
end DT.Int22

open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Half22
noncomputable section
variable {U X z w a b t P Q : ℝ} {x : ℝ → ℝ}

open DT.Int22

def np : L := [0,0,5333421929962635056,0,-2154067639633053004,0,54217939272183744]
def nq : L := [64000000000000000000,0,-43976807761299479504,0,7249005849853658148]
def matrix (p q : L) := mSub (times p (liftSum nq)) (ytimes q (liftSum np))
lemma np_eq (z : ℝ) : e z np = 64*e ((z/2)^2) num := by
  norm_num [np,num,e,ev,ofZ];ring
lemma nq_eq (z : ℝ) : e z nq = 64*e ((z/2)^2) denom := by
  norm_num [nq,denom,e,ev,ofZ];ring
lemma mat_eval (p q : L) (z w : ℝ) : mEval z w (matrix p q) =
    64*(e (((z+w)/2)^2) denom * e z p - e (((z+w)/2)^2) num * e w q) := by
  rw [matrix,msub_eval,m_ytimes,show mEval z w (times p (liftSum nq)) =
    e z p * mEval z w (liftSum nq) from ev_times (e_reads w) z p (liftSum nq)]
  rw [m_lift,m_lift,np_eq,nq_eq];ring

#print axioms mat_eval
end
end DT.Half22
