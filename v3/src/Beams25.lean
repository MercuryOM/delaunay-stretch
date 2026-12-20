import RayValues25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

set_option linter.constructorNameAsVariable false
open DT.Lean24H DT.Lean23E
inductive Beam
 | z | c | b | t | u | w | p | r
 deriving DecidableEq, Repr
namespace Beam
variable (p : Plan)
noncomputable section
def origin : Beam → Site
 | .z => (centralZ,0)
 | .c => (centralC p.X,2*p.X)
 | .b => p.botSite
 | .t => p.topSite
 | .u => p.rep 1 p.botSite
 | .w => p.exitSite
 | .p => p.rep 1 p.topSite
 | .r => p.rep 2 p.botSite

def angle : Beam → ℝ
 | .z => -(π/2)
 | .c => 0.21
 | .b | .r => -0.938
 | .t => 0.688
 | .u => 0.938
 | .w => -0.054
 | .p => -0.971

def size : Beam → ℝ
 | .z | .t => 0.18
 | .c | .b => 0.04
 | .u => 0.02*p.m/p.k
 | .w => 0.381308*p.m
 | .p => 0.329266*p.m
 | .r => 0.02*p.m

def sig : Beam → ℕ → ℝ
 | .z => fun _ => 0
 | .c => coeffC
 | .b => coeffB
 | .t => coeffT
 | .u => coeffU
 | .w => coeffW0
 | .p => coeffP0
 | .r => coeffR0

def pts (b : Beam) := guard (origin p b) b.angle (size p b) b.sig
def whole (b : Beam) : Part := ray (origin p b) b.angle (size p b) b.sig
end
def sigZ : Beam → List ℤ
 | .z => []
 | .c => intscoeffC
 | .b => intscoeffB
 | .t => intscoeffT
 | .u => intscoeffU
 | .w => intscoeffW0
 | .p => intscoeffP0
 | .r => intscoeffR0
def sigB (b : Beam) (n : ℕ) := Iv.ofIntScaled (b.sigZ.getD (min n 45) 0 * 100)
lemma sig_eq (b : Beam) (n : ℕ) :
    b.sig n = scaledReal (b.sigZ.getD (min n 45) 0) := by
  cases b with
  | z => simp [sig,sigZ,scaledReal,List.getD]
  | c => exact valC n
  | b => exact valB n
  | t => exact valT n
  | u => exact valU n
  | w => exact valW0 n
  | p => exact valP0 n
  | r => exact valR0 n
lemma sig_ok (b : Beam) (n : ℕ) : (b.sigB (min n 46)).mem (b.sig n) := by
  have h : min (min n 46) 45 = min n 45 := by omega
  rw [sigB,h,sig_eq,scaledReal]
  norm_num [Iv.mem,Iv.ofIntScaled,SR,S]
  <;> constructor <;> linarith

def anch : Beam → Room
 | .z => centerB (Zero,One.neg,Zero)
 | .c => hub One
 | .b => botCB
 | .t => topCB
 | .u => turns botCB
 | .w => exitCB
 | .p => turns topCB
 | .r => repeatB 2 botCB

lemma anch_ok (b : Beam) : b.anch.mem (offset p (origin p b)) := by
  cases b with
  | z => exact center_ok p ⟨mem_zero,Iv.mem_neg mem_one,mem_zero⟩
  | c =>
    have a := hub_ok p mem_one
    rw [centralArcPt_one,centralArcLabel,mul_one] at a
    exact a
  | t => exact top_ok p
  | b => exact bot_ok p
  | u => exact one_turn (bot_ok p)
  | w => exact exit_ok p
  | p => exact one_turn (top_ok p)
  | r => exact repeat_ok 2 (bot_ok p)
def theta : Beam → ℤ
 | .z => 0
 | .c => 210
 | .b | .r => -938
 | .t => 688
 | .u => 938
 | .w => -54
 | .p => -971
def milli (n : ℤ) := Iv.ofIntScaled (n*10^17)
def xcos (b : Beam) := if b = .z then Zero else (milli b.theta).cosMac
def ysin (b : Beam) := if b = .z then One.neg else sine (milli b.theta)
lemma ang_mem {b : Beam} (d : b ≠ .z) : (milli b.theta).mem b.angle := by
  cases b <;> first | contradiction | norm_num [angle,milli,theta,Iv.mem,Iv.ofIntScaled,S,SR]
lemma cos_mem (b : Beam) : b.xcos.mem (cos b.angle) := by
  by_cases d : b = .z
  · subst b;simpa [xcos,angle] using mem_zero
  · rw [xcos,if_neg d];exact Iv.mem_cosMac (ang_mem d)
lemma sin_mem (b : Beam) : b.ysin.mem (sin b.angle) := by
  by_cases d : b = .z
  · subst b;simpa [ysin,angle] using Iv.mem_neg mem_one
  · rw [ysin,if_neg d];exact sine_ok (ang_mem d)
def sizeB : Beam → Iv
 | .z | .t => milli 180
 | .b | .c => milli 40
 | .u => ((milli 20).mul mIv).div Lean20C.scaleIv
 | .w => wW0Iv.mul mIv
 | .p => wP0Iv.mul mIv
 | .r => (milli 20).mul mIv
lemma size_ok (b : Beam) : b.sizeB.mem (size p b) := by
  have h : (milli 20).mem (0.02:ℝ) := by norm_num [milli,Iv.mem,Iv.ofIntScaled,SR,S]
  cases b with
  | u => exact Iv.mem_div_of_pos (by decide : 0 < Lean20C.scaleIv.lo) (Iv.mem_mul h (m_mem p)) (Lean20C.scale_mem_of_ideal p.ideal)
  | w => exact Iv.mem_mul wW0_mem (m_mem p)
  | p => exact Iv.mem_mul (show wP0Iv.mem 0.329266 by norm_num [wP0Iv,Iv.mem,Iv.ofIntScaled,SR,S]) (m_mem p)
  | r => exact Iv.mem_mul h (m_mem p)
  | _ => norm_num [size,sizeB,milli,Iv.mem,Iv.ofIntScaled,S,SR]
#print axioms sig_ok
#print axioms anch_ok
#print axioms size_ok
end Beam

end DT.Tiles25

