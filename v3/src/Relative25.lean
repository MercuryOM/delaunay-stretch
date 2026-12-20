import Road25
import Lean24H
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean24H DT.Lean23M
abbrev Room := Lean23N.Box
def Zero := Iv.ofIntScaled 0
def One := Iv.ofIntScaled S
def Sqr := Iv.ofIntScaled (2*S)
def turns (A : Room) : Room :=
  (Lean20C.scaleIv.mul A.1,(Lean20C.scaleIv.mul A.2.1).neg,Lean20C.scaleIv.mul A.2.2)
def repeatB : ℕ → Room → Room
 | 0,x => x
 | n+1,x => turns (repeatB n x)
def centerB (a : Room) : Room := (a.1.sub E0Iv,a.2.1.sub E1Iv,a.2.2.sub LIv)
def topCB : Room := centerB (topG0Iv,topG1Iv,uGIv)
def botCB : Room := centerB (botG0Iv,botG1Iv,vGIv)
def exitCB : Room := turns (centerB (upperIv 11 intervalH))
def BI : Iv := ⟨BBZ-Lean20A.rBZ,BBZ+Lean20A.rBZ⟩

lemma mem_one : One.mem 1 := by norm_num [One,Iv.mem,Iv.ofIntScaled,S,SR]
lemma mem_zero : Zero.mem 0 := by norm_num [Zero,Iv.mem,Iv.ofIntScaled,S,SR]
lemma mem_two : Sqr.mem 2 := by norm_num [Sqr,Iv.mem,Iv.ofIntScaled,S,SR]
lemma mem_X (p : Plan) : XIv.mem p.X :=
  dottie_X_tight p.ideal.sel.a.hx p.ideal.sel.a.eq
lemma mem_B (p : Plan) : BI.mem p.B := by
  have k := (Lean20A.ideal_root_tight p.ideal).2.1
  rw [abs_le] at k
  unfold BBR Lean20A.rBR at k
  simp only [BI,Iv.mem,Int.cast_sub,Int.cast_add,sub_div,add_div]
  constructor <;>linarith [k.1,k.2]

variable {p : Plan} {x : Site} {A : Room}
lemma one_turn (k : A.mem (offset p x)) : (turns A).mem (offset p (p.rep 1 x)) := by
  have v : Lean20C.scaleIv.mem p.k := Lean20C.scale_mem_of_ideal p.ideal
  have identity : offset p (p.rep 1 x) =
      (p.k • conjY (x.1-p.E),p.k*(x.2-p.L)) := by
    change (simIter p.E p.k 1 x.1-p.E,labelIter p.L p.k 1 x.2-p.L) = _
    rw [labelIter_sub_fix,pow_one,simIter_succ,simIter_zero,simStep,add_sub_cancel_left]
  rw [identity]
  simp only [turns,Box.mem,PiLp.smul_apply,smul_eq_mul,conjY_apply_zero,conjY_apply_one,mul_neg]
  exact ⟨Iv.mem_mul v k.1,Iv.mem_neg (Iv.mem_mul v k.2.1),Iv.mem_mul v k.2.2⟩
lemma repeat_ok (n : ℕ) (k : A.mem (offset p x)) : (repeatB n A).mem (offset p (p.rep n x)) := by
  induction n with
  | zero => rw [Lean24M.rep_zero,repeatB];exact k
  | succ n ih => rw [Lean23L.rep_succ,repeatB];exact one_turn ih
lemma center_ok (p : Plan) (k : A.mem x) : (centerB A).mem (offset p x) := by
  obtain ⟨a,b⟩ := E_mem p
  simp only [centerB,offset,Box.mem,PiLp.sub_apply]
  exact ⟨Iv.mem_sub k.1 a,Iv.mem_sub k.2.1 b,Iv.mem_sub k.2.2 (L_mem p)⟩
lemma top_ok (p : Plan) : topCB.mem (offset p p.topSite) :=
  center_ok p ⟨(topG_mem p).1,(topG_mem p).2,uG_mem p⟩
lemma bot_ok (p : Plan) : botCB.mem (offset p p.botSite) :=
  center_ok p ⟨(botG_mem p).1,(botG_mem p).2,vG_mem p⟩
lemma exit_ok (p : Plan) : exitCB.mem (offset p p.exitSite) := by
  rw [← Lean23L.rep_one_upperH_eq_exitSite]
  exact one_turn (center_ok p (upperIv_mem (by decide : 11 < 16) (goodH p).1 (goodH p).2.1 (goodH p).2.2))

def segBox (l h u : Iv) := l.add ((h.sub l).mul u)
lemma segBox_ok {A B U : Iv} {a b u : ℝ} (ha : A.mem a) (hb : B.mem b) (hu : U.mem u) :
    (segBox A B U).mem (blend a b u) :=
  Iv.mem_add ha (Iv.mem_mul (Iv.mem_sub hb ha) hu)
def lineI (short : Bool) := if short then intervalH else XIv.neg
def ivAt (n : ℕ) := Iv.ofIntScaled (n:ℤ)
noncomputable def tau (n : ℕ) := (n:ℝ)/SR
lemma tau_mem (n : ℕ) : (ivAt n).mem (tau n) := by
  simpa only [ivAt,tau,Int.cast_natCast] using! (Iv.mem_ofIntScaled (n:ℤ))
lemma tau_le {i j : ℕ} (h : i ≤ j) : tau i ≤ tau j :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) SR_pos.le
def cap : ℕ := 10^20
lemma tau0 : tau 0 = 0 := by simp [tau]
lemma tau1 : tau cap = 1 := by norm_num [tau,cap,SR,S]
lemma tau_unit {i : ℕ} (h : i ≤ cap) : tau i ∈ Icc (0:ℝ) 1 :=
  ⟨tau0.symm.le.trans (tau_le (Nat.zero_le i)), (tau_le h).trans tau1.le⟩
#print axioms exit_ok

end DT.Tiles25

