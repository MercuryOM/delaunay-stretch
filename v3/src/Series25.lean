import Beams25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean24H
set_option linter.constructorNameAsVariable false
def ratioB : ℕ → Iv
 | 0 => One
 | n+1 => (ratioB n).div (Beam.milli 1180)
lemma ratio_ok (n : ℕ) : (ratioB n).mem (((1.18:ℝ)^n)⁻¹) := by
  induction n with
  | zero => simpa [ratioB] using mem_one
  | succ n ih =>
    have v : (Beam.milli 1180).mem 1.18 := by norm_num [Beam.milli,Iv.mem,Iv.ofIntScaled,SR,S]
    have a := Iv.mem_div_of_pos (by decide : 0 < (Beam.milli 1180).lo) ih v
    rw [ratioB,pow_succ,mul_inv,← div_eq_mul_inv]
    exact a
def beat (n : ℕ) : Iv :=
  if n = 46 then ⟨0,(ratioB 46).hi⟩ else ratioB n
lemma beat_mem (n : ℕ) : (beat (min n 46)).mem (((1.18:ℝ)^n)⁻¹) := by
  rcases lt_or_ge n 46 with k|k
  · rw [min_eq_left k.le,beat,ite_eq_right k.ne];exact ratio_ok n
  · rw [min_eq_right k,beat,ite_eq_left rfl]
    exact ⟨by push_cast;simp;positivity,(inv_pow_118_antitone k).trans (ratio_ok 46).2⟩
lemma beat_zero : (beat 46).mem 0 := by
  rw [beat,ite_eq_left rfl]
  refine ⟨by simp,le_trans (by positivity) (ratio_ok 46).2⟩

def Beam.single (b : Beam) (n : ℕ) : Room :=
  shiftBox b.anch b.xcos b.ysin (b.sizeB.mul (beat n)) (b.sigB n)
lemma Beam.single_ok (p : Plan) (b : Beam) (n : ℕ) :
    (b.single (min n 46)).mem (offset p (Beam.pts p b n)) := by
  let s := offset p (Beam.origin p b)
  have m : b.anch.mem (s.1,s.2) := Beam.anch_ok p b
  have z := shiftBox_mem m (Beam.cos_mem b) (Beam.sin_mem b)
    (Iv.mem_mul (Beam.size_ok p b) (beat_mem n)) (Beam.sig_ok b n)
  rw [show offset p (Beam.pts p b n) =
    (s.1 + (Beam.size p b * ((1.18:ℝ)^n)⁻¹) • unitVec b.angle,
      s.2 + Beam.size p b * ((1.18:ℝ)^n)⁻¹*b.sig n) by
      simp only [Beam.pts,DT.Layer20.guard,offset,guardRayPt,s,sub_add_eq_add_sub]]
  exact z

lemma Beam.base_ok (p : Plan) (b : Beam) :
    (b.single 46).mem (offset p (Beam.origin p b)) := by
  let s := offset p (Beam.origin p b)
  have m : b.anch.mem (s.1,s.2) := Beam.anch_ok p b
  have z := shiftBox_mem m (Beam.cos_mem b) (Beam.sin_mem b)
    (Iv.mem_mul (Beam.size_ok p b) beat_zero) (Beam.sig_ok b 46)
  simpa only [min_self,mul_zero,zero_smul,add_zero,zero_mul] using! z

def enlarge (a : Room) (n : Iv) (b : Room) : Room :=
  (a.1.add (n.mul b.1),a.2.1.add (n.mul b.2.1),a.2.2.add (n.mul b.2.2))
def extraB (i : Fin 6) := enlarge exitCB mIv (extraBox i)
lemma extra_ok (p : Plan) (i : Fin 6) : (extraB i).mem (offset p (p.extra i)) := by
  have h := exit_ok p
  have m := m_mem p
  have a := extra_mem_extraBox i
  have e : offset p (p.extra i) =
      ((offset p p.exitSite).1+p.m • extraZ i,(offset p p.exitSite).2+p.m*extraSlope i) := by
    simp only [Plan.extra,Plan.exitSite,offset,sub_add_eq_add_sub]
  rw [e]
  simp only [extraB,enlarge,Box.mem,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  exact ⟨Iv.mem_add h.1 (Iv.mem_mul m a.1),Iv.mem_add h.2.1 (Iv.mem_mul m a.2.1),
    Iv.mem_add h.2.2 (Iv.mem_mul m a.2.2)⟩

def casesB (f : ℕ → Room) (n : ℕ) : ℕ → Room
 | 0 => f n
 | k+1 => fuse (casesB f n k) (f (n+(k+1)))
lemma cases_ok {f : ℕ → Room} {n m j : ℕ} {x : Site}
    (l : n ≤ j) (r : j ≤ m) (u : (f j).mem x) :
    (casesB f n (m-n)).mem x := by
  have z : j ≤ n+(m-n) := by omega
  generalize m-n=d at z ⊢
  induction d with
  | zero => rw [casesB,show n=j by omega];exact u
  | succ d ih =>
    rw [casesB]
    by_cases k : j ≤ n+d
    · exact fuse_l _ (ih k)
    · rw [show n+(d+1)=j by omega];exact fuse_r _ u
#print axioms Beam.single_ok
#print axioms extra_ok

end DT.Tiles25

