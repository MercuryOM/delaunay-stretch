import Tracked21
open Real Set DT DT.Anchored19 DT.Layer20 DT.Path19 DT.Lean13E
open scoped Classical
namespace DT.Radial21
noncomputable section


def spread (I : Iv) (n : ℤ) : Iv := ⟨I.lo-n,I.hi+n⟩
lemma widen {I : Iv} {n : ℤ} {x y : ℝ} (k : I.mem y) (e : |x-y| ≤ (n:ℝ)/SR) :
    (spread I n).mem x := by
  simp only [Iv.mem,spread,Int.cast_sub,Int.cast_add,sub_div,add_div]
  rw [abs_le] at e
  constructor <;> linarith [k.1,k.2,e.1,e.2]

structure Frame where
  r : Iv
  l : Iv
  a : Iv
  b : Iv
  deriving Repr
def Frame.Holds (f : Frame) (p : Plan) (z : ℝ) :=
    f.r.mem (rho p z) ∧ f.l.mem (Ht p z) ∧ f.a.mem (Mx p z) ∧ f.b.mem (My p z)
def frame (i : ℕ) (x : Iv) : Frame :=
  let u := x.sub (Iv.ofIntScaled (readSeg i).m)
  let c := card i
  ⟨spread (evalZIv c.ρ u) 2000000000,spread (evalZIv c.l u) 65000000000,
    spread (evalZIv c.a u) 65000000000,spread (evalZIv c.b u) 65000000000⟩

variable {p : Plan} {i : ℕ} {z : ℝ} {x : Iv}
lemma frame_ok (hi : i < 16) (m : z ∈ times p.X) (k : Window i z) (h : x.mem z) :
    (frame i x).Holds p z := by
  have u := Iv.mem_sub h (Iv.mem_ofIntScaled (readSeg i).m)
  obtain ⟨r,l,a,b⟩ := approximation hi m k
  refine ⟨widen (mem_evalZIv _ _ u) ?_,widen (mem_evalZIv _ _ u) ?_,
    widen (mem_evalZIv _ _ u) ?_,widen (mem_evalZIv _ _ u) ?_⟩
  · exact r.trans (by norm_num [SR,S])
  · exact l.trans (by norm_num [SR,S])
  · exact a.trans (by norm_num [SR,S])
  · exact b.trans (by norm_num [SR,S])

def intervalG : Iv := ⟨GGZ-Lean20A.rGZ,GGZ+Lean20A.rGZ⟩
def intervalH : Iv := ⟨Lean20A.h0MidZ-Lean20A.rHZ,Lean20A.h0MidZ+Lean20A.rHZ⟩
lemma goodG (p : Plan) : p.G ∈ times p.X ∧ Window 15 p.G ∧ intervalG.mem p.G := by
  obtain ⟨h,_,_,e,_⟩ := Lean20A.ideal_root_tight p.ideal
  have a := DT.dottie_X_bounds p.ideal.sel.a.hx p.ideal.sel.a.eq
  refine ⟨⟨by linarith [a.1,e.1],by linarith [e.2]⟩,?_,?_⟩
  · rw [Window,ctr_eq (by decide),w_eq,abs_le]
    norm_num;constructor <;> linarith [e.1,e.2]
  rw [abs_le] at h
  unfold GGR Lean20A.rGR at h
  simp only [Iv.mem,intervalG,Int.cast_sub,Int.cast_add,sub_div,add_div]
  constructor <;> linarith [h.1,h.2]
lemma goodH (p : Plan) : p.H ∈ times p.X ∧ Window 11 p.H ∧ intervalH.mem p.H := by
  obtain ⟨_,_,h,_,e⟩ := Lean20A.ideal_root_tight p.ideal
  have a := DT.dottie_X_bounds p.ideal.sel.a.hx p.ideal.sel.a.eq
  unfold Plan.H
  refine ⟨⟨by linarith [a.1,e.1],by linarith [e.2]⟩,?_,?_⟩
  · rw [Window,ctr_eq (by decide),w_eq,abs_le]
    norm_num;constructor <;> linarith [e.1,e.2]
  rw [abs_le] at h
  unfold Lean20A.h0MidR Lean20A.rHR at h
  simp only [Iv.mem,intervalH,Int.cast_sub,Int.cast_add,sub_div,add_div]
  constructor <;> linarith [h.1,h.2]
lemma frameG (p : Plan) : (frame 15 intervalG).Holds p p.G := by
  obtain ⟨a,b,c⟩ := goodG p
  exact frame_ok (by decide) a b c
lemma frameH (p : Plan) : (frame 11 intervalH).Holds p p.H := by
  obtain ⟨a,b,c⟩ := goodH p
  exact frame_ok (by decide) a b c

lemma labels (m : z ∈ times p.X) : p.u z = Ht p z+rho p z ∧ p.v z = Ht p z-rho p z := by
  have k := Ioo_subset_Icc_self (valid (entry p))
  have e : labelTop p.X (p.s.arcLen 1 (-p.X)) (-p.X) -
      labelBot (p.s.arcLen (-1) (-p.X)) (-p.X) = 2*p.s.r (-p.X)*p.s.x (-p.X) := by
    rw [mul_assoc,Lean21A.init_rx_eq_X p.ideal]
    simp [labelTop,labelBot]
  have t : p.u z-p.v z = 2*p.s.r z*p.s.x z :=
    (p.s.gate_label_diff_identity_on_Icc (fun _ h => Ioo_subset_Icc_self (valid (p:=p) h))
      (entry p) e (fun _ h => p.s.hasDerivAt_arcLen k (valid (p:=p) h))
      (fun _ h => p.s.hasDerivAt_arcLen k (valid (p:=p) h)) _ m).1
  unfold Ht rho
  constructor <;> linarith

lemma center (m : z ∈ times p.X) :
    p.s.O z 0 = Mx p z-p.s.r z*p.s.c z*cos z ∧ p.s.O z 1 = My p z-p.s.r z*p.s.c z*sin z := by
  have a := Ioo_subset_Icc_self (valid m)
  simp [Mx,My,StripData.rail,StripData.normal,StripData.normalAngle,eVec,vec2,
    cos_add,sin_add,p.s.sin_angle a,p.s.cos_angle a]
  constructor <;>ring
#print axioms labels
#print axioms center
end
end DT.Radial21
