import Narrow22
open Real Set DT DT.Anchored19 DT.Layer20 DT.Path19 DT.Lean13E
namespace DT.Path22
noncomputable section

def mono (p : List ℤ) : TM := ⟨p,0⟩
def mid (s : SegCert) := (s.m:ℝ)/SR
def Fit (u : ℝ) (t : TM) (x : ℝ) := t.cs.length ≤ DEG + 1 ∧ ∃ f, t.Denotes W f ∧ f u = x
variable {u x y : ℝ} {t r : TM} {p : List ℤ}

lemma Fit.add (a : Fit u t x) (b : Fit u r y) : Fit u (t.add r) (x+y) := by
  obtain ⟨l,f,h,rfl⟩ := a
  obtain ⟨m,g,k,rfl⟩ := b
  exact ⟨by simp [TM.add,TM.pad],_,TM.denotes_add l m h k,rfl⟩
lemma Fit.sub (a : Fit u t x) (b : Fit u r y) : Fit u (t.sub r) (x-y) := by
  obtain ⟨l,f,h,rfl⟩ := a
  obtain ⟨m,g,k,rfl⟩ := b
  exact ⟨by simp [TM.sub,TM.pad],_,TM.denotes_sub l m h k,rfl⟩
lemma Fit.mul (a : Fit u t x) (b : Fit u r y) : Fit u (TM.mul powers t r) (x*y) := by
  obtain ⟨l,f,h,rfl⟩ := a
  obtain ⟨m,g,k,rfl⟩ := b
  exact ⟨(TM.mul_length _ _ _).le,_,TM.denotes_mul powers_ok (by decide) l m h k,rfl⟩

lemma pure (u : ℝ) (l : p.length ≤ DEG+1) : Fit u (mono p) (evalZ p u) :=
  ⟨l,evalZ p,⟨le_rfl,by intro _ _; simp [mono]⟩,rfl⟩
lemma diff (u : ℝ) (l : p.length ≤ DEG+1) :
    Fit u (TM.deriv p) (evalZ (derivZ p) u) :=
  ⟨by simp [TM.deriv,TM.pad],_,TM.denotes_deriv W _ l,rfl⟩
lemma unit (u : ℝ) : Fit u (TM.const S) 1 := by
  have e : (S:ℝ)/SR = 1 := div_self SR_ne
  exact ⟨by simp [TM.const,TM.pad],_,TM.denotes_const W S,e⟩


lemma Fit.ge {u y : ℝ} {r : TM} (a : Fit u r y) (hu : |u| ≤ W) (h : 0 ≤ TM.lowerBound powers r) :
    0 ≤ y := by
  obtain ⟨q,f,d,rfl⟩ := a
  exact (div_nonneg (by exact_mod_cast h) SR_pos.le).trans (TM.lowerBound_le powers_ok q d hu)
lemma Fit.gt {u y : ℝ} {r : TM} (a : Fit u r y) (hu : |u| ≤ W) (h : 0 < TM.lowerBound powers r) :
    0 < y := by
  obtain ⟨q,f,d,rfl⟩ := a
  exact (div_pos (by exact_mod_cast h) SR_pos).trans_le (TM.lowerBound_le powers_ok q d hu)
lemma Fit.ge_upper {u y : ℝ} {r : TM} (a : Fit u r y) (hu : |u| ≤ W) (h : TM.upperBound powers r ≤ 0) :
    y ≤ 0 := by
  obtain ⟨q,f,d,rfl⟩ := a
  exact (TM.le_upperBound powers_ok q d hu).trans
    (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) SR_pos.le)
lemma ci (u : ℝ) (c : ℤ) : Fit u (TM.const c) ((c:ℝ)/SR) :=
  ⟨by simp [TM.const,TM.pad],_,TM.denotes_const W c,rfl⟩
lemma two (u : ℝ) : Fit u (TM.const (2*S)) 2 := by
  convert ci u (2*S) using 1
  push_cast
  change 2=2*SR/SR
  field_simp [SR_ne]
lemma ui {U : ℝ} (m : UIv.mem U) (u : ℝ) : Fit u (TM.constIv UIv) U :=
  ⟨by simp [TM.constIv,TM.pad],_,TM.denotes_constIv W m,rfl⟩

def sc (m : ℤ) (p q : List ℤ) : SegCert :=
  ⟨m, Iv.cosMac (Iv.ofIntScaled m),
     if m ≤ 0 then Iv.sinMacNeg (Iv.ofIntScaled m) else Iv.sinMacPos (Iv.ofIntScaled m),p,q⟩
def trigOk (s : SegCert) : Bool :=
  let v := sc s.m s.pLo s.pHi
  s.cm.lo ≤ v.cm.lo && v.cm.hi ≤ s.cm.hi && s.sm.lo ≤ v.sm.lo && v.sm.hi ≤ s.sm.hi
lemma trig_valid {s : SegCert} (v : trigOk s = true) :
    s.cm.mem (cos (mid s)) ∧ s.sm.mem (sin (mid s)) := by
  simp only [trigOk,Bool.and_eq_true,decide_eq_true_eq] at v
  refine ⟨Iv.mem_mono (Iv.mem_cosMac (Iv.mem_ofIntScaled s.m)) v.1.1.1 v.1.1.2,
    Iv.mem_mono ?_ v.1.2 v.2⟩
  simp only [sc]
  split
  · rename_i h
    exact Iv.mem_sinMacNeg (div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) SR_pos.le)
      (Iv.mem_ofIntScaled s.m)
  · rename_i h
    exact Iv.mem_sinMacPos (div_nonneg (by exact_mod_cast (not_le.mp h).le) SR_pos.le)
      (Iv.mem_ofIntScaled s.m)
lemma trig {s : SegCert} (v : trigOk s = true) (u : ℝ) :
    Fit u (TM.cosSinShift powers s.cm s.sm).1 (cos (mid s + u)) ∧
    Fit u (TM.cosSinShift powers s.cm s.sm).2 (sin (mid s + u)) := by
  have m := trig_valid v
  have w := TM.denotes_cosSinShift powers_ok w_nn w_le m.1 m.2
  exact ⟨⟨by simp [TM.cosSinShift,TM.sub,TM.pad],_,w.1,rfl⟩,
    ⟨by simp [TM.cosSinShift,TM.add,TM.pad],_,w.2,rfl⟩⟩

def hor (m : ℤ) : List ℤ → TM
  | [] => TM.const 0
  | a::p => TM.add (TM.const a) (TM.mul powers (mono [m,S]) (hor m p))
lemma hor_fit (m : ℤ) (u : ℝ) (p : List ℤ) : Fit u (hor m p) (evalZ p (m/SR+u)) := by
  have aff : Fit u (mono [m,S]) (m/SR+u) := by
    have v := pure (p:=[m,S]) u (by norm_num [DEG])
    rwa [show evalZ [m,S] u = (m:ℝ)/SR+u by simp [evalZ,show (S:ℝ)/SR=1 from div_self SR_ne]] at v
  induction p with
  | nil =>
    simpa [hor,evalZ] using ci u 0
  | cons a p ih =>
    exact (ci u a).add (aff.mul ih)
lemma scale_eq (p : List ℤ) (z : ℝ) : evalZ p z = DT.Int22.e z p / SR := by
  induction p with
  | nil => simp [evalZ,DT.Int22.e,DT.Int22.ev]
  | cons a p ih =>
    rw [evalZ,ih]
    change _ = ((a:ℝ)+z*DT.Int22.e z p)/SR
    ring
end
end DT.Path22