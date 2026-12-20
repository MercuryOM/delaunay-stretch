import Sides22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Path22
noncomputable section
variable {U X z w a b t P Q : ℝ} {x : ℝ → ℝ}

open DT.Int22

variable {s : SegCert} {fw : Bool}
def ride (s : SegCert) (p : L) (z : ℝ) := evalZ p (z-mid s)
def rd (s : SegCert) (p : L) (z : ℝ) := evalZ (derivZ p) (z-mid s)
lemma ride_d (s : SegCert) (p : L) (z : ℝ) : HasDerivAt (ride s p) (rd s p z) z :=
  DT.Radial21.shift _ _ _
def steer (s : SegCert) (p : L) (forward : Bool) : Bool :=
  let v := residualD s p
  p.length == DEG+1 && TM.upperBound powers v.1 < 0 &&
  (if forward then decide (0 < TM.lowerBound powers v.2)
   else decide (TM.upperBound powers v.2 < 0))
lemma steer_ok {p : L} (m : UIv.mem U) (v : trigOk s = true) (t : steer s p fw = true)
    (h : |z-mid s| ≤ W) :
    odeDen U z (ride s p z) < 0 ∧
    if fw then rd s p z < odeR U z (ride s p z) else odeR U z (ride s p z) < rd s p z := by
  simp only [steer,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at t
  have d := denotes_residualD m (sc:=s) (pcs:=p) t.1.1 (trig_valid v).1 (trig_valid v).2
  dsimp only at d
  have q := TM.le_upperBound powers_ok d.2.2.1 d.1 h
  change odeDen U (mid s+(z-mid s)) (ride s p z) ≤ _ at q
  rw [show mid s+(z-mid s)=z by ring] at q
  have a : odeDen U z (ride s p z) < 0 :=
    q.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast t.1.2) SR_pos)
  refine ⟨a,?_⟩
  split_ifs with b
  · rw [ite_eq_left b] at t
    have k := TM.lowerBound_le powers_ok d.2.2.2 d.2.1 h
    have y := lt_of_lt_of_le (div_pos (by exact_mod_cast of_decide_eq_true t.2) SR_pos) k
    change 0 < rd s p z*odeDen U (mid s+(z-mid s)) (ride s p z) -
      odeNum U (mid s+(z-mid s)) (ride s p z) at y
    rw [show mid s+(z-mid s)=z by ring] at y
    exact (lt_div_iff_of_neg a).mpr (sub_pos.mp y)
  rw [ite_eq_right b] at t
  have k := TM.le_upperBound powers_ok d.2.2.2 d.2.1 h
  have y := k.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast of_decide_eq_true t.2) SR_pos)
  change rd s p z*odeDen U (mid s+(z-mid s)) (ride s p z) -
    odeNum U (mid s+(z-mid s)) (ride s p z) < 0 at y
  rw [show mid s+(z-mid s)=z by ring] at y
  exact (div_lt_iff_of_neg a).mpr (sub_neg.mp y)

structure Tile where
  l : ℤ
  r : ℤ
  p : L
  q : L
  deriving Repr

def Closed (U : ℝ) (x : ℝ → ℝ) (z : ℝ) (t : Tile) : Prop :=
  (t.l:ℝ)/100 ≤ z ∧ z ≤ (t.r:ℝ)/100 ∧
  evalZ t.p z ≤ profile U x z - (1+U*sin z) ∧ profile U x z + (1+U*sin z) ≤ evalZ t.q z

def sound (fw : Bool) (s : SegCert) (t : Tile) : Bool :=
  trigOk s && steer s s.pLo fw && steer s s.pHi (!fw) &&
  goodSide s s.pLo t.p true && goodSide s s.pHi t.q false &&
  (-82*wz ≤ s.m) && (s.m ≤ 50*wz) &&
  (t.l*wz ≤ s.m-wz) && (s.m+wz ≤ t.r*wz)
def inside (s : SegCert) (z : ℝ) := |z-mid s| ≤ W
def enc (s : SegCert) (x : ℝ → ℝ) (z : ℝ) :=
  ride s s.pLo z ≤ x z ∧ x z ≤ ride s s.pHi z
variable {t₁ : Tile}
lemma includesZ (a : sound fw s t₁ = true) (h : inside s z) :
    z ∈ interior ZDom ∧ (t₁.l:ℝ)/100 ≤ z ∧ z ≤ (t₁.r:ℝ)/100 := by
  simp only [sound,Bool.and_eq_true,decide_eq_true_eq] at a
  have l := Int.cast_le (R:=ℝ) |>.mpr a.1.1.1.2
  have r := Int.cast_le (R:=ℝ) |>.mpr a.1.1.2
  have t := Int.cast_le (R:=ℝ) |>.mpr a.1.2
  have v := Int.cast_le (R:=ℝ) |>.mpr a.2
  norm_num [wz] at l r t v
  rw [inside,mid,W_eq,abs_le] at h
  norm_num [SR,S] at h
  rw [ZDom,interior_Icc]
  exact ⟨⟨by linarith [h.1],by linarith [h.2]⟩,by linarith [h.1],by linarith [h.2]⟩
lemma close (b : Branch U X x) (a : sound fw s t₁ = true) (h : inside s z)
    (v : enc s x z) : Closed U x z t₁ := by
  obtain ⟨u,l,r⟩ := includesZ a h
  refine ⟨l,r,?_⟩
  have t := interior_subset u
  have g := (DT.Lean20E.ode_convex_and_den_one_neg (is_wide b.a.u)
    (show z ∈ Icc (-891/1000:ℝ) (592/1000) from ⟨by linarith [t.1],t.2⟩)).1
  simp only [sound,Bool.and_eq_true,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨d,f⟩,j⟩,qa⟩,qb⟩ := a.1.1.1.1
  have fl : s.pLo.length = DEG+1 := by simp only [steer,Bool.and_eq_true,beq_iff_eq] at f;exact f.1.1
  have jl : s.pHi.length = DEG+1 := by simp only [steer,Bool.and_eq_true,beq_iff_eq] at j;exact j.1.1
  have wa := side b.a.u d fl.le true qa h
  have wb := side b.a.u d jl.le false qb h
  dsimp only [Bool.false_eq_true,ite_true,ite_false] at wa wb
  rw [show mid s+(z-mid s)=z by ring] at wa wb
  have low := odeK0_mono_of_den_neg g wa.1.1 v.1 (b.tr.range z t).2
    (steer_ok b.a.u d f h).1 (b.tr.den z t)
  have high := odeK0_mono_of_den_neg g (wa.1.1.trans_le v.1) v.2 wb.1.2
    (b.tr.den z t) (steer_ok b.a.u d j h).1
  exact ⟨le_sub_iff_add_le.mpr (wa.2.trans low),le_sub_iff_add_le.mp (high.trans wb.2)⟩

#print axioms close
end
end DT.Path22
