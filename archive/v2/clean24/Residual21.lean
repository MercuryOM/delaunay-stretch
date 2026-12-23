import Fit21
open Real Set DT DT.Anchored19 DT.Layer20 DT.Path19 DT.Lean13E
open scoped Classical
namespace DT.Radial21
noncomputable section


def der (p : List ℤ) (u : ℝ) := evalZ (derivZ p) u
structure Residual (c : Card) (u x z : ℝ) : Prop where
  rho : evalZ c.ρ u ∈ Icc (0.38:ℝ) 0.75
  v : der c.l u ∈ Icc (0.75:ℝ) 1.8
  eq : |der c.ρ u * x + evalZ c.ρ u| ≤ 0.000000000015
  speed : |(der c.l u)^2 * ((x*x)*(1-x*x)) - evalZ c.ρ u ^ 2| ≤ 0.00000000021
  e0 : |der c.a u - der c.l u * (x*cos z - (1-x*x)*sin z)| ≤ 0.0000000001
  e1 : |der c.b u - der c.l u * (x*sin z + (1-x*x)*cos z)| ≤ 0.0000000001

lemma square_fix {x w v r : ℝ} (hl : 0.55 < x) (hh : x < 0.89)
    (d : |v-w| ≤ 0.0000025)
    (f : |w*(v+(v-w))*((x*x)*(1-x*x)) - r*r| ≤ 0.0000000002) :
    |v^2*((x*x)*(1-x*x))-r^2| ≤ 0.00000000021 := by
  have a : (v-w)^2 ≤ 0.0000025^2 := by nlinarith [sq_abs (v-w),abs_nonneg (v-w)]
  have g : 0 ≤ x*x*(1-x*x) := mul_nonneg (by nlinarith) (by nlinarith)
  have k : x*x*(1-x*x) ≤ 1 := by nlinarith [sq_nonneg (x*x-1)]
  have l := mul_nonneg (sq_nonneg (v-w)) g
  have u := (mul_le_of_le_one_right (sq_nonneg (v-w)) k).trans a
  rw [abs_le] at f ⊢
  constructor <;> linarith only [l,u,f.1,f.2]

set_option maxHeartbeats 1200000 in
theorem residual {s : SegCert} {c : Card} (hs : checkSegBool s = true) (h : test s c = true)
    {x z : ℝ} (l : 0.55 < x) (r : x < 0.89) (m : |z - mid s| ≤ W)
    (hx : evalZ s.pLo (z-mid s) ≤ x ∧ x ≤ evalZ s.pHi (z-mid s)) :
    Residual c (z-mid s) x z := by
  let u := z-mid s
  obtain ⟨p,q,ct,st⟩ := trig hs u
  rw [show mid s+u=z by unfold u;ring] at ct st
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨i,j⟩,k⟩,n⟩,x0⟩,A⟩,B⟩,C⟩,D⟩,E⟩,F⟩,G⟩ := h
  have X : Fit u ⟨s.pLo,errX⟩ x := by
    have a := ((pure u q).sub (pure u p)).err m x0
    apply inflate p (by decide)
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]
    exact le_trans (sub_le_sub hx.2 le_rfl) ((le_abs_self _).trans a)
  have R := pure u i
  have V := diff u j
  have T := diff u (show (c.l.take 6).length ≤ DEG+1 by simp [DEG,List.length_take])
  have XX := X.mul X
  have CC := (unit u).sub XX
  have d := (V.sub T).err m D
  have e := (((T.mul (V.add (V.sub T))).mul (XX.mul CC)).sub (R.mul R)).err m E
  have a := R.band m A
  have b := V.band m B
  have c1 := (((diff u i).mul X).add R).err m C
  have f := ((diff u k).sub (V.mul ((X.mul ct).sub (CC.mul st)))).err m F
  have g := ((diff u n).sub (V.mul ((X.mul st).add (CC.mul ct)))).err m G
  constructor
  · rw [mem_Icc]; norm_num [SR,S] at a ⊢; exact a
  · rw [mem_Icc]; norm_num [SR,S] at b ⊢; exact b
  · convert c1 using 1 <;> norm_num [u,der,errR,SR,S]
  · apply square_fix (w:=evalZ (derivZ (c.l.take 6)) u) l r
    · convert d using 1 <;> norm_num [u,der,SR,S]
    · convert e using 1 <;> norm_num [u,der,errV,SR,S]
  · convert f using 1 <;> norm_num [u,der,errM,SR,S]
  · convert g using 1 <;> norm_num [u,der,errM,SR,S]
#print axioms residual
end
end DT.Radial21
