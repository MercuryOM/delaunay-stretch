import Brace25
import Germ25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean23M DT.Lean24H
set_option maxHeartbeats 1700000
set_option linter.constructorNameAsVariable false
noncomputable def relative (o x : Site) : Site := (x.1-o.1,x.2-o.2)
def minusB (x y : Room) : Room := (x.1.sub y.1,x.2.1.sub y.2.1,x.2.2.sub y.2.2)
def pathDif (short top : Bool) (i : ℕ) :=
  let a := trackArg short i
  let x := minusB (railIv top (panel a) a) (railIv top 15 intervalG)
  if short then turns x else x
def rayDif (b : Beam) (i : ℕ) :=
  shiftBox (Zero,Zero,Zero) b.xcos b.ysin (b.sizeB.mul (beat i)) (b.sigB i)

variable {o x y : Site} {A B : Room}
lemma step_relative (o : Site) (k : Step x y) : Step (relative o x) (relative o y) := by
  simp only [Step,relative,dist_sub_right,sub_sub_sub_cancel_right]; exact k
lemma minusB_ok (h : A.mem x) (i : B.mem o) : (minusB A B).mem (relative o x) :=
  ⟨Iv.mem_sub h.1 i.1,Iv.mem_sub h.2.1 i.2.1,Iv.mem_sub h.2.2 i.2.2⟩
lemma relative_rep (p : Plan) (n : ℕ) (h : A.mem (relative o x)) :
    (repeatB n A).mem (relative (p.rep n o) (p.rep n x)) := by
  induction n with
  | zero => rw [Lean24M.rep_zero,Lean24M.rep_zero,repeatB];exact h
  | succ n ih =>
    rw [Lean23L.rep_succ p n o,Lean23L.rep_succ p n x,repeatB]
    have v : Lean20C.scaleIv.mem p.k := Lean20C.scale_mem_of_ideal p.ideal
    have e : ∀ a b : Site, relative (p.rep 1 a) (p.rep 1 b) =
      (p.k • conjY (b.1-a.1),p.k*(b.2-a.2)) := by
      intro a b
      rw [relative,rep_diff,pow_one]
      change (simIter p.E p.k 1 b.1 - simIter p.E p.k 1 a.1,_) = _
      rw [simIter_succ,simIter_succ,simIter_zero,simIter_zero,simStep,simStep,
        add_sub_add_left_eq_sub,← smul_sub,← conjY_sub,sub_sub_sub_cancel_right]
    rw [e]
    simp only [turns,Box.mem,PiLp.smul_apply,smul_eq_mul,conjY_apply_zero,conjY_apply_one,mul_neg]
    exact ⟨Iv.mem_mul v ih.1,Iv.mem_neg (Iv.mem_mul v ih.2.1),Iv.mem_mul v ih.2.2⟩

def railPath (short top : Bool) : Road :=
  if short then if top then .shortT else .shortB else if top then .top else .bot
lemma pathDif_ok (p : Plan) (s t : Bool) {i : ℕ} (n : i ≤ cap)
    (h : inPanel (trackArg s i) = true) :
    (pathDif s t i).mem (relative
      (Road.atRaw p (railPath s t) (Road.hi p (railPath s t))) (Road.atN p (railPath s t) (tau i))) := by
  have g := railIv_mem t (by decide : 15<16) (goodG p).1 (goodG p).2.1 (goodG p).2.2
  cases s
  · obtain ⟨u,v⟩ := panel_ok h (long_arg p i)
    have e := Road.times_main p (blend_mem (goodG p).1.1 (tau_unit n))
    have a := railIv_mem t u e v (long_arg p i)
    cases t <;> exact minusB_ok a g
  · obtain ⟨u,v⟩ := panel_ok h (short_arg p i)
    have e := Road.times_short p (blend_mem (show p.H ≤ p.G from Road.le p .shortB) (tau_unit n))
    have a := railIv_mem t u e v (short_arg p i)
    cases t <;> exact relative_rep p 1 (minusB_ok a g)

lemma rayDif_ok (p : Plan) (b : Beam) (n : ℕ) :
    (rayDif b (min n 46)).mem (relative (Beam.origin p b) (Beam.pts p b n)) := by
  have v : Box.mem (Zero,Zero,Zero) ((0:P),0) := ⟨mem_zero,mem_zero,mem_zero⟩
  have g := shiftBox_mem v b.cos_mem b.sin_mem
    (Iv.mem_mul (Beam.size_ok p b) (beat_mem n)) (b.sig_ok n)
  simpa only [rayDif,relative,Beam.pts,DT.Layer20.guard,guardRayPt,add_sub_cancel_left,zero_add] using! g
lemma rayDif0 (p : Plan) (b : Beam) : (rayDif b 46).mem ((0:P),0) := by
  have v : Box.mem (Zero,Zero,Zero) ((0:P),0) := ⟨mem_zero,mem_zero,mem_zero⟩
  have g := shiftBox_mem v b.cos_mem b.sin_mem
    (Iv.mem_mul (Beam.size_ok p b) beat_zero) (b.sig_ok 46)
  simpa only [min_self,rayDif,mul_zero,zero_smul,zero_add,zero_mul] using! g
#print axioms pathDif_ok
#print axioms rayDif_ok

end DT.Tiles25

