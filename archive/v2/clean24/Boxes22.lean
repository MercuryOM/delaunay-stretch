import Sandwich22
open Real Set DT.Anchored19
namespace DT.I22
noncomputable section

structure B where
  r : Iv
  ok : Bool := true

namespace B
def Mem (I : B) (x : ℝ) : Prop := I.ok = true → I.r.mem x
variable {I J : B} {x y : ℝ}

instance : Neg B := ⟨fun a => ⟨a.r.neg, a.ok⟩⟩
instance : Add B := ⟨fun a b => ⟨a.r.add b.r, a.ok && b.ok⟩⟩
instance : Sub B := ⟨fun a b => ⟨a.r.sub b.r, a.ok && b.ok⟩⟩
instance : Mul B := ⟨fun a b => ⟨a.r.mul b.r, a.ok && b.ok⟩⟩
instance : Div B := ⟨fun a b => ⟨a.r.div b.r, a.ok && b.ok && 0 < b.r.lo⟩⟩
def sq (a : B) : B := ⟨a.r.sq, a.ok⟩
def cube (a : B) : B := a.sq * a
def cos (a : B) : B := ⟨a.r.cosMac,a.ok⟩
def sin (a : B) : B :=
  if 0 ≤ a.r.lo then ⟨a.r.sinMacPos,a.ok⟩ else ⟨a.r.sinMacNeg, a.ok && a.r.hi ≤ 0⟩
def next (n x : ℕ) := (x + n/x)/2
def rt (n : ℤ) : ℕ :=
  let k := (n*S).toNat
  let y := (next k)^[8] S.toNat
  if k < y*y then y-1 else y
def root (a : B) : B :=
  let l := rt a.r.lo
  let u := rt a.r.hi + 1
  ⟨⟨l,u⟩,a.ok && 0 ≤ a.r.lo && (((l:ℤ)*l) ≤ a.r.lo*S) && (a.r.hi*S ≤ ((u:ℤ)*u))⟩
def nonpos (a : B) : Bool := a.ok && a.r.hi ≤ 0
def pos (a : B) : Bool := a.ok && 0 < a.r.lo
def raw (i : Iv) : B := ⟨i,true⟩
def unit (i : ℤ) := raw (.ofIntScaled i)
def oneB := unit S
def twoB := unit (2*S)
lemma of_raw {v : Iv} (p : v.mem x) : (raw v).Mem x := fun _ => p
lemma of_unit (i : ℤ) : (unit i).Mem ((i:ℝ)/SR) := of_raw (Iv.mem_ofIntScaled _)
lemma of_one : oneB.Mem 1 := by
  have h := of_unit S
  rwa [show ((S:ℤ):ℝ) / SR = 1 from div_self SR_ne] at h
lemma of_two : twoB.Mem 2 := by
  have h := of_unit (2*S)
  rwa [show (((2*S:ℤ):ℝ)) / SR = 2 by push_cast;change 2*SR/SR=2;field_simp [SR_ne]] at h
lemma Mem.neg (p : I.Mem x) : (-I).Mem (-x) := fun h => Iv.mem_neg (p h)
lemma Mem.add (p : I.Mem x) (q : J.Mem y) : (I+J).Mem (x+y) := by
  intro h
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (show (I.ok && J.ok) = true from h)
  exact Iv.mem_add (p u) (q v)
lemma Mem.sub (p : I.Mem x) (q : J.Mem y) : (I-J).Mem (x-y) := by
  intro h
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (show (I.ok && J.ok) = true from h)
  exact Iv.mem_sub (p u) (q v)
lemma Mem.mul (p : I.Mem x) (q : J.Mem y) : (I*J).Mem (x*y) := by
  intro h
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (show (I.ok && J.ok) = true from h)
  exact Iv.mem_mul (p u) (q v)
lemma Mem.div (p : I.Mem x) (q : J.Mem y) : (I/J).Mem (x/y) := by
  intro h
  change (I.ok && J.ok && decide (0 < J.r.lo)) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact Iv.mem_div_of_pos h.2 (p h.1.1) (q h.1.2)
lemma Mem.sq (p : I.Mem x) : I.sq.Mem (x^2) := fun h => Iv.mem_sq (p h)
lemma Mem.cube (p : I.Mem x) : I.cube.Mem (x^3) := by
  rw [pow_succ];exact p.sq.mul p
lemma Mem.cos (p : I.Mem x) : I.cos.Mem (Real.cos x) := fun h => Iv.mem_cosMac (p h)
lemma Mem.sin (p : I.Mem x) : I.sin.Mem (Real.sin x) := by
  unfold B.sin
  split
  · intro h
    rename_i v
    exact Iv.mem_sinMacPos ((div_nonneg (by exact_mod_cast v) SR_pos.le).trans (p h).1) (p h)
  intro h
  change (I.ok && decide (I.r.hi ≤ 0)) = true at h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  exact Iv.mem_sinMacNeg ((p h.1).2.trans (div_nonpos_of_nonpos_of_nonneg
    (by exact_mod_cast h.2) SR_pos.le)) (p h.1)
lemma Mem.root (p : I.Mem x) : I.root.Mem (Real.sqrt x) := by
  intro h
  simp only [B.root,Bool.and_eq_true,decide_eq_true_eq] at h
  exact Iv.mem_sqrtWith (rt I.r.lo, rt I.r.hi + 1) h.1.1.2 h.1.2 h.2 (p h.1.1.1)
lemma Mem.nonpos (p : I.Mem x) (h : I.nonpos = true) : x ≤ 0 := by
  simp only [B.nonpos,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (p h.1).2.trans (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h.2) SR_pos.le)
lemma Mem.pos (p : I.Mem x) (h : I.pos = true) : 0 < x := by
  simp only [B.pos,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (div_pos (by exact_mod_cast h.2) SR_pos).trans_le (p h.1).1
end B
end
end DT.I22
