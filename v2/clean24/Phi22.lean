import Input22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Central22
noncomputable section

open DT.I22 DT.I22.B
variable {U X z a : ℝ} {x : ℝ → ℝ} {i j : B}

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

def k (z : B) :=
  let y := bounds z
  (oneB - twoB*y.sq + uB*(y.cube*z.cos + (oneB-y.sq)*z.sin))/(oneB-y.sq).root.cube
def d (z : B) :=
  let y := bounds z
  (uB*(z.cos + y*(oneB-y.sq)*z.sin)-y)/(oneB-y.sq).root.cube
def r (z : B) :=
  let y := bounds z
  ((twoB-y.sq)*uB*y*z.cos-oneB)/(oneB-y.sq).root.cube
def f1 (v w : B) := -oneB + uB*v.sin*w.cos + v.cos*k w
def f2 (v w : B) := uB*v.cos*w.sin + v.sin*d w
def f3 (v w : B) := uB*v.cos*w.cos - v.sin*k w
def f4 (v w : B) := -uB*v.sin*w.sin + v.cos*d w
def f5 (v w : B) := uB*v.cos*w.cos + v.sin*r w
def gp (i : B) := cB - i.cos
def bp (i : B) := -(oneB+i.cos)/(oneB+(beta i).cos)
def bpp (i : B) := (i.sin + (beta i).sin*(bp i).sq)/(oneB+(beta i).cos)
def hp (i : B) := -cB - (beta i).cos * bp i
def g (i : B) := cB * (i-aB) - i.sin
def h (i : B) := -cB * (i-aB) - (beta i).sin

def phi (i : B) : B :=
  let j := beta i
  let u := g i
  let v := h i
  (f3 i u + twoB*gp i*f4 i u + (gp i).sq*f5 i u + i.sin*f2 i u) +
  ((bp i).sq*f3 j v + twoB*bp i*hp i*f4 j v + (hp i).sq*f5 j v +
    bpp i*f1 j v + (j.sin*(bp i).sq - j.cos*bpp i)*f2 j v)

lemma k_mem (b : Branch U X x) (m : i.Mem z) : (k i).Mem (profile U x z) := by
  have v := bounds_mem b m
  have t := of_one.sub v.sq
  exact ((of_one.sub (of_two.mul v.sq)).add ((of_raw b.a.u).mul
    ((v.cube.mul m.cos).add (t.mul m.sin)))).div t.root.cube
lemma d_mem (b : Branch U X x) (m : i.Mem z) : (d i).Mem (D1 U x z) := by
  have v := bounds_mem b m
  have t := of_one.sub v.sq
  exact (((of_raw b.a.u).mul (m.cos.add ((v.mul t).mul m.sin))).sub v).div t.root.cube
lemma r_mem (b : Branch U X x) (m : i.Mem z) : (r i).Mem (D2 U x z) := by
  have v := bounds_mem b m
  exact (((((of_two.sub v.sq).mul (of_raw b.a.u)).mul v).mul m.cos).sub of_one).div
    (of_one.sub v.sq).root.cube
lemma f1_mem (b : Branch U X x) (u : i.Mem a) (v : j.Mem z) :
    (f1 i j).Mem (prop3F1 U (profile U x z) a z) :=
  (of_one.neg.add (((of_raw b.a.u).mul u.sin).mul v.cos)).add (u.cos.mul (k_mem b v))
lemma f2_mem (b : Branch U X x) (u : i.Mem a) (v : j.Mem z) :
    (f2 i j).Mem (prop3F2 U (D1 U x z) a z) :=
  (((of_raw b.a.u).mul u.cos).mul v.sin).add (u.sin.mul (d_mem b v))
lemma f3_mem (b : Branch U X x) (u : i.Mem a) (v : j.Mem z) :
    (f3 i j).Mem (prop3F3 U (profile U x z) a z) :=
  (((of_raw b.a.u).mul u.cos).mul v.cos).sub (u.sin.mul (k_mem b v))
lemma f4_mem (b : Branch U X x) (u : i.Mem a) (v : j.Mem z) :
    (f4 i j).Mem (prop3F4 U (D1 U x z) a z) :=
  (((of_raw b.a.u).neg.mul u.sin).mul v.sin).add (u.cos.mul (d_mem b v))
lemma f5_mem (b : Branch U X x) (u : i.Mem a) (v : j.Mem z) :
    (f5 i j).Mem (prop3F5 U (D2 U x z) a z) :=
  (((of_raw b.a.u).mul u.cos).mul v.cos).add (u.sin.mul (r_mem b v))

lemma phi_mem (b : Branch U X x) (ha : a ∈ Icc (4/5:ℝ) (9/10)) (u : i.Mem a) :
    (phi i).Mem (prop3PhiPP U (profile U x) (D1 U x) (D2 U x) prop3Slope X a) := by
  have w := beta_mem ha u
  have p : (bp i).Mem (prop3AlphaP a) := (of_one.add u.cos).neg.div (of_one.add w.cos)
  have q : (bpp i).Mem (prop3AlphaPP a) := (u.sin.add (w.sin.mul p.sq)).div (of_one.add w.cos)
  have s := cB_mem.sub u.cos
  have t := cB_mem.neg.sub (w.cos.mul p)
  have e := u.sub (aB_mem b)
  have l := (cB_mem.mul e).sub u.sin
  have y := (cB_mem.neg.mul e).sub w.sin
  have left := (((f3_mem b u l).add ((of_two.mul s).mul (f4_mem b u l))).add
    (s.sq.mul (f5_mem b u l))).add (u.sin.mul (f2_mem b u l))
  have right := ((((p.sq.mul (f3_mem b w y)).add (((of_two.mul p).mul t).mul (f4_mem b w y))).add
    (t.sq.mul (f5_mem b w y))).add (q.mul (f1_mem b w y))).add
    (((w.sin.mul p.sq).sub (w.cos.mul q)).mul (f2_mem b w y))
  exact left.add right

#print axioms phi_mem
end
end DT.Central22
