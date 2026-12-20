import Algebra23
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

abbrev Tr := ℕ × ℕ × ℕ
structure Radix where
  n : Tr
  w : ℕ

def Radix.addr (r : Radix) (i : Tr) : ℕ :=
  i.1 * ((r.n.2.1+1)*(r.n.2.2+1)) + i.2.1 * (r.n.2.2+1) + i.2.2
def Radix.signif (r : Radix) (i : Tr) : ℤ := ((2:ℤ)^r.w) ^ (r.addr i)
def col (x : ℝ) (n i : ℕ) : ℝ := x^i * (1-x)^(n-i)
def wt (t : ℝ × ℝ × ℝ) (d i : Tr) : ℝ :=
  col t.1 d.1 i.1 * col t.2.1 d.2.1 i.2.1 * col t.2.2 d.2.2 i.2.2

structure Code where
  d : Tr
  den : ℕ
  mag : ℤ
  num : ℤ

def Represents (r : Radix) (t : ℝ × ℝ × ℝ) (p : Code) (a : ℝ) : Prop :=
  0 < p.den ∧ ∃ (α : Type) (_ : Fintype α) (e : α → Tr) (c : α → ℤ),
    (∀ i, e i ≤ p.d) ∧ (∑ i, |c i|) ≤ p.mag ∧
    (∑ i, c i * r.signif (e i)) = p.num ∧
    (∑ i, (c i:ℝ) * wt t p.d (e i)) = (p.den : ℝ)*a

def scalar (k : ℤ) : Code := ⟨(0,0,0),1,|k|,k⟩
def times (p q : Code) : Code :=
  ⟨p.d+q.d,p.den*q.den,p.mag*q.mag,p.num*q.num⟩
def scaleZ (k : ℤ) (p : Code) : Code :=
  ⟨p.d,p.den,|k| * p.mag,k*p.num⟩
def divide (p : Code) (n : ℕ) : Code :=
  ⟨p.d,n*p.den,p.mag,p.num⟩

variable {r : Radix} {t : ℝ × ℝ × ℝ} {p q : Code} {a b : ℝ}
lemma col_sum (x : ℝ) {d e i j : ℕ} (l : i ≤ d) (k : j ≤ e) :
    col x (d+e) (i+j) = col x d i * col x e j := by
  unfold col
  rw [show d+e-(i+j) = d-i+(e-j) by omega,pow_add,pow_add]
  ring
lemma wt_sum (t : ℝ × ℝ × ℝ) {d e i j : Tr} (l : i ≤ d) (k : j ≤ e) :
    wt t (d+e) (i+j) = wt t d i * wt t e j := by
  simp only [wt, Prod.fst_add, Prod.snd_add, col_sum _ l.1 k.1, col_sum _ l.2.1 k.2.1, col_sum _ l.2.2 k.2.2]
  ring
lemma sig_add (r : Radix) (i j : Tr) : r.signif (i+j) = r.signif i * r.signif j := by
  have eq : r.addr (i+j) = r.addr i + r.addr j := by
    simp only [Radix.addr,Prod.fst_add,Prod.snd_add]
    ring
  rw [Radix.signif,eq,pow_add]
  rfl

lemma rep_scalar (k : ℤ) : Represents r t (scalar k) (k:ℝ) := by
  refine ⟨by simp [scalar],Unit,inferInstance,fun _ => (0,0,0),fun _ => k,?_⟩
  simp [scalar,Radix.signif,Radix.addr,wt,col]

lemma Represents.mag_nonneg (f : Represents r t p a) : 0 ≤ p.mag := by
  obtain ⟨-,α,w,e,c,-,h,-⟩ := f
  exact le_trans (Finset.sum_nonneg fun _ _ => abs_nonneg _) h

lemma Represents.times (f : Represents r t p a) (g : Represents r t q b) :
    Represents r t (times p q) (a*b) := by
  have m := f.mag_nonneg
  obtain ⟨h,α,w,e,c,hu,hm,hi,hf⟩ := f
  obtain ⟨k,β,v,j,d,ku,km,ki,kf⟩ := g
  refine ⟨Nat.mul_pos h k,α × β,inferInstance,fun i => e i.1+j i.2,fun i => c i.1*d i.2,
    fun i => ⟨Nat.add_le_add (hu i.1).1 (ku i.2).1,Nat.add_le_add (hu i.1).2.1 (ku i.2).2.1,Nat.add_le_add (hu i.1).2.2 (ku i.2).2.2⟩,?_,?_,?_⟩
  · simp only [Fintype.sum_prod_type,abs_mul,← Finset.mul_sum,← Finset.sum_mul]
    exact mul_le_mul hm km (Finset.sum_nonneg fun _ _ => abs_nonneg _) m
  · rw [Fintype.sum_prod_type]
    change _ = p.num*q.num
    rw [← hi,← ki,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [sig_add]
    ring
  · rw [Fintype.sum_prod_type]
    change _ = ((p.den*q.den:ℕ):ℝ)*(a*b)
    rw [Nat.cast_mul,show (p.den:ℝ)*q.den*(a*b) = p.den*a*(q.den*b) by ring,← hf,← kf,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [DT.Fast24.times,Int.cast_mul,wt_sum t (hu i) (ku l)]
    ring

lemma Represents.scale (f : Represents r t p a) (n : ℤ) :
    Represents r t (scaleZ n p) (n*a) := by
  obtain ⟨h,α,w,e,c,hu,hm,hi,hf⟩ := f
  refine ⟨h,α,w,e,fun i => n*c i,hu,?_,?_,?_⟩
  · simp only [abs_mul,← Finset.mul_sum,scaleZ]
    exact mul_le_mul_of_nonneg_left hm (abs_nonneg n)
  · simp only [scaleZ,mul_assoc,← Finset.mul_sum,hi]
  · simp only [scaleZ,Int.cast_mul,mul_assoc,← Finset.mul_sum,hf];ring

lemma Represents.divide (f : Represents r t p a) {n : ℕ} (k : 0 < n) :
    Represents r t (divide p n) (a / n) := by
  obtain ⟨h,α,w,e,c,hu,hm,hi,hf⟩ := f
  refine ⟨Nat.mul_pos k h,α,w,e,c,hu,hm,hi,?_⟩
  simp only [DT.Fast24.divide,Nat.cast_mul,hf]
  have hn : (n:ℝ) ≠ 0 := by positivity
  field_simp


end DT.Fast24

