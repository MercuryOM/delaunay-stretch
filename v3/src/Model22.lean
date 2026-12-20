import MixScan22
open Real Set
namespace DT.Int22
noncomputable section

open DT.Lean17J
variable {V : Type} [Lin V] {f : V → ℝ}
omit [Lin V] in
lemma ev_sum (f : V → ℝ) (z : V) (s : ℝ) (p : List V) :
    ev f s p = ∑ i ∈ Finset.range p.length, f (p.getD i z) * s^i := by
  induction p with
  | nil => simp [ev]
  | cons a p ih =>
    rw [ev,ih,List.length_cons,Finset.sum_range_succ',Finset.mul_sum]
    simp only [List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
      pow_zero,mul_one]
    rw [add_comm (f a)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ];ring
lemma epow (p : L) (s : ℝ) : e s p = evalPow1 p s := ev_sum ofZ 0 _ _
lemma mpow (p : Mx) (s t : ℝ) : mEval s t p = evalPow2 p s t := by
  rw [mEval,ev_sum _ [],evalPow2];simp only [epow]
def additive : List Mx → Mx
  | [] => []
  | p::ps => plus p (additive ps)
lemma additive_val (p : List Mx) (s t : ℝ) :
    mEval s t (additive p) = evalPow3 p 1 s t := by
  induction p with
  | nil => simp [additive,m_nil,evalPow3]
  | cons p ps ih =>
    rw [additive,mPlus,ih,mpow,evalPow3,evalPow3,List.length_cons,Finset.sum_range_succ']
    simp [List.getD,add_comm]

def stretch (m n : ℤ) : List V → List V
  | [] => []
  | a::p => Lin.sc (n^p.length) a :: scale m (stretch m n p)
lemma stretch_val (r : Reads f) (m n : ℤ) (s : ℝ) (t : ℝ)
    (h : s * m = t * n) (p : List V) :
    ev f s (stretch m n p) * (n:ℝ) = (n:ℝ)^p.length * ev f t p := by
  induction p with
  | nil => simp [stretch,ev]
  | cons a p ih =>
    rw [stretch,ev,ev,r.scale,Int.cast_pow,ev_scale r,List.length_cons,pow_succ]
    rw [← mul_assoc s,h]
    linear_combination t * n * ih

def mp (c d : Mx) := plus c d
def ms (k : ℤ) (c : Mx) := scale k c
def liftX (p : L) : Mx := p.map (fun a => [a])
def mm : Mx → Mx → Mx
  | [],_ => []
  | a::p,q => plus (ytimes a q) ([]::mm p q)

lemma m_scale (x y : ℝ) (k : ℤ) (c : Mx) :
    mEval x y (ms k c) = (k:ℝ) * mEval x y c := ev_scale (e_reads y) x k c
lemma m_liftX (x y : ℝ) (p : L) : mEval x y (liftX p) = e x p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change mEval x y ([a]::liftX p) = _
    rw [m_cons,e_c,ih];rfl
lemma m_mul (x y : ℝ) (p q : Mx) :
    mEval x y (mm p q) = mEval x y p * mEval x y q := by
  induction p with
  | nil => rw [mm,m_nil,zero_mul]
  | cons a p ih =>
    rw [mm,mPlus,m_ytimes,m_cons,m_cons,ih,show e y [] = 0 from rfl];ring

end
end DT.Int22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Mixed22
noncomputable section
variable {U X z w a b t P Q : ℝ} {x : ℝ → ℝ}

open DT.Half22 DT.Int22 DT.Path22

open DT.Lean17J.Data
def fac : ℤ := 39916800
def I : ℤ := 6366197723675813
def J : ℤ := 10000000000000000
def nU : ℤ := 15934986
def dU : ℤ := 10000000
def den : ℤ := profDen*J^9
def mulC : ℤ := fac*dU*1000000
def big : ℤ := den*mulC
def base : Mx := stretch I J (additive profPow3)
def scaleI : ℝ := (I:ℝ)/J
def nominal (h v : ℝ) := evalPow3 profPow3 1 (h*scaleI) v / (profDen:ℝ)
lemma base_eq (h v : ℝ) : mEval h v base = (den:ℝ) * nominal h v := by
  have k := stretch_val (e_reads v) I J h (h*scaleI)
    (by unfold scaleI; field_simp [show (J:ℝ) ≠ 0 by norm_num [J]]) (additive profPow3)
  change mEval h v base * (J:ℝ) = (J:ℝ)^(additive profPow3).length *
    mEval (h*scaleI) v (additive profPow3) at k
  have nk : (additive profPow3).length = 10 := by rfl
  rw [nk,additive_val] at k
  unfold den nominal
  have j : (J:ℝ) ≠ 0 := by norm_num [J]
  have r : (profDen:ℝ) ≠ 0 := by norm_num [profDen]
  push_cast
  apply mul_right_cancel₀ j
  rw [k]
  field_simp
#print axioms base_eq
end
end DT.Mixed22
