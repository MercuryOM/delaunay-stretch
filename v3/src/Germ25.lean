import Test25
import Lean23P
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean23J DT.Lean24M
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1000000

def Germ (a x : Site) (D : Room) :=
  ∃ (r : ℝ) (d : Site), 0 ≤ r ∧ D.mem d ∧ x.1-a.1 = r • d.1 ∧ x.2-a.2 = r*d.2
variable {a b x y : Site} {A B C D : Room}
lemma Germ.refl (d : Site) (h : D.mem d) (x : Site) : Germ x x D :=
  ⟨0,d,le_rfl,h,by simp,by simp⟩

lemma rep_diff (p : Plan) (j : ℕ) (x a : Site) :
    (p.rep j x).2-(p.rep j a).2 = p.k^j * (x.2-a.2) := by
  simp only [Plan.rep,labelIter];ring

lemma Germ.shift (p : Plan) (m : Germ a x D) (n : ℕ) :
    Germ (p.rep n a) (p.rep n x) (repeatB n D) := by
  induction n with
  | zero => rw [Lean24M.rep_zero,Lean24M.rep_zero,repeatB];exact m
  | succ n ih =>
    rw [Lean23L.rep_succ p n a,Lean23L.rep_succ p n x,repeatB]
    obtain ⟨r,d,h,v,e,f⟩ := ih
    have w : Lean20C.scaleIv.mem p.k := Lean20C.scale_mem_of_ideal p.ideal
    refine ⟨r,(p.k • conjY d.1,p.k*d.2),h,?_,?_,?_⟩
    · simp only [turns,Box.mem,PiLp.smul_apply,smul_eq_mul,conjY_apply_zero,conjY_apply_one,mul_neg]
      exact ⟨Iv.mem_mul w v.1,Iv.mem_neg (Iv.mem_mul w v.2.1),Iv.mem_mul w v.2.2⟩
    · ext i
      have u := congrArg (fun z : P => z i) e
      change (simIter p.E p.k 1 (p.rep n x).1 - simIter p.E p.k 1 (p.rep n a).1) i = _
      rw [simIter_succ,simIter_succ,simIter_zero,simIter_zero]
      fin_cases i <;> simp [simStep,conjY_apply_zero,conjY_apply_one] at u ⊢
      · linear_combination p.k * u
      · linear_combination -p.k * u
    · rw [rep_diff,pow_one,f];ring

def Beam.vector (b : Beam) (n : ℕ) : Room := (b.xcos,b.ysin,b.sigB n)
def Beam.allDir (b : Beam) : Room := casesB b.vector 0 46
lemma Beam.dir_ok (b : Beam) (n : ℕ) :
    b.allDir.mem (unitVec b.angle,b.sig n) := by
  have k : (b.vector (min n 46)).mem (unitVec b.angle,b.sig n) :=
    ⟨by rw [unitVec_zero];exact b.cos_mem,by rw [unitVec_one];exact b.sin_mem,b.sig_ok n⟩
  exact cases_ok (f:=b.vector) (Nat.zero_le _) (min_le_right _ 46) k

lemma Beam.size_nn (p : Plan) (b : Beam) : 0 ≤ Beam.size p b := by
  have k := p.width.1
  have kp : 0 < p.k := by linarith
  have m : 0 ≤ p.m := dist_nonneg
  cases b <;> simp only [Beam.size] <;> positivity
lemma Beam.germ (p : Plan) (b : Beam) (h : x ∈ Beam.whole p b) :
    Germ (Beam.origin p b) x b.allDir := by
  rcases h with e|⟨n,rfl⟩
  · rw [e];exact Germ.refl _ (b.dir_ok 0) _
  · have i := Beam.size_nn p b
    exact ⟨Beam.size p b * ((1.18:ℝ)^n)⁻¹,_,by positivity,b.dir_ok n,
      by simp [DT.Layer20.guard,guardRayPt],by simp [DT.Layer20.guard]⟩

def Same (a b : Site) := dist a.1 b.1 = b.2-a.2
lemma Same.propagate (h : Same a b) (p : Plan) (j : ℕ) :
    Same (p.rep j a) (p.rep j b) := by
  rw [Same,rep_dist,rep_diff,h]
lemma sameBT (p : Plan) : Same p.botSite p.topSite := by
  rw [Same,dist_comm];exact DT.Lean23P.dist_T_bot_eq_label_diff p
lemma sameTW (p : Plan) : Same p.topSite p.exitSite := DT.Lean23P.dist_T_W_eq_label_diff p

def testDir (A B D : Room) : Bool :=
  let gap := (ZIv.ofIv B.2.2).sub (ZIv.ofIv A.2.2)
  let dx := (ZIv.ofIv B.1).sub (ZIv.ofIv A.1)
  let dy := (ZIv.ofIv B.2.1).sub (ZIv.ofIv A.2.1)
  ((gap.mul (ZIv.ofIv D.2.2)).sub
     ((dx.mul (ZIv.ofIv D.1)).add (dy.mul (ZIv.ofIv D.2.1)))).nonneg

def faces (a b x : Site) :=
  ⟪b.1-a.1,x.1-a.1⟫ ≤ (b.2-a.2)*(x.2-a.2)
lemma testDir_ok (p : Plan) (k : testDir A B D = true)
    (h : A.mem (offset p a)) (j : B.mem (offset p b)) (m : Germ a x D) : faces a b x := by
  obtain ⟨r,d,n,v,e,f⟩ := m
  have t := ((((ZIv.mem_ofIv j.2.2).sub (ZIv.mem_ofIv h.2.2)).mul (ZIv.mem_ofIv v.2.2)).sub
    ((((ZIv.mem_ofIv j.1).sub (ZIv.mem_ofIv h.1)).mul (ZIv.mem_ofIv v.1)).add
     (((ZIv.mem_ofIv j.2.1).sub (ZIv.mem_ofIv h.2.1)).mul (ZIv.mem_ofIv v.2.1)))).nonneg k
  have u : ⟪b.1-a.1,d.1⟫ ≤ (b.2-a.2)*d.2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos SR_pos)
    simp only [offset,PiLp.sub_apply] at t
    rw [dot2]; simp only [PiLp.sub_apply]
    linarith only [t]
  rw [faces,e,f,real_inner_smul_right]
  linarith only [mul_le_mul_of_nonneg_left u n]

lemma faces.self (a b : Site) : faces a b a := by simp [faces]
lemma Same.reach (h : Same a b) (w : a.2 < b.2)
    (e : faces a b x) (f : faces b a y) : y.2-x.2 ≤ dist x.1 y.1 := by
  have d : ‖b.1-a.1‖ = b.2-a.2 := by rw [← dist_eq_norm,dist_comm];exact h
  have c := real_inner_le_norm (b.1-a.1) (y.1-x.1)
  rw [d,← dist_eq_norm,dist_comm] at c
  have q : ⟪b.1-a.1,b.1-a.1⟫ = (b.2-a.2)^2 := by rw [real_inner_self_eq_norm_sq,d]
  have i : ⟪b.1-a.1,y.1-x.1⟫ =
      -⟪a.1-b.1,y.1-b.1⟫ + ⟪b.1-a.1,b.1-a.1⟫ - ⟪b.1-a.1,x.1-a.1⟫ := by
    simp only [inner_sub_left,inner_sub_right];ring
  rw [i,q] at c
  apply le_of_mul_le_mul_left _ (sub_pos.mpr w)
  unfold faces at e f
  linarith only [c,e,f]
#print axioms Same.reach

end DT.Tiles25

