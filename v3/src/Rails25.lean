import Relative25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean23M
def gapZ : ℤ := 2851000000000000000
def offsetZ : ℤ := 73910000000000000000
def panel (v : Iv) := ((v.lo + offsetZ)/gapZ).toNat
def inPanel (v : Iv) : Bool :=
  let j := panel v
  decide (j < 16) && decide (gapZ*(j:ℤ) ≤ v.lo+offsetZ) &&
    decide (v.hi + offsetZ ≤ gapZ*((j:ℤ)+1))
lemma panel_ok {v : Iv} {x : ℝ} (k : inPanel v = true) (h : v.mem x) :
    panel v < 16 ∧ Radial21.Window (panel v) x := by
  simp only [inPanel,Bool.and_eq_true,decide_eq_true_eq] at k
  have l : (gapZ:ℝ)*(panel v:ℝ) ≤ v.lo + (offsetZ:ℝ) := by exact_mod_cast k.1.2
  have u : (v.hi:ℝ) + offsetZ ≤ gapZ*((panel v:ℝ)+1) := by exact_mod_cast k.2
  refine ⟨k.1.1,?_⟩
  rw [Radial21.Window,w_eq,Radial21.ctr_eq k.1.1,abs_le]
  norm_num [Iv.mem,SR,S,gapZ,offsetZ] at l u h
  constructor <;> linarith [h.1,h.2]

def trackArg (s : Bool) (n : ℕ) := segBox (lineI s) intervalG (ivAt n)
def trackBox (s top : Bool) (n : ℕ) : Room :=
  let a := trackArg s n
  let b := centerB (railIv top (panel a) a)
  if s then turns b else b

lemma long_arg (p : Plan) (n : ℕ) :
    (trackArg false n).mem (blend (-p.X) p.G (tau n)) :=
  segBox_ok (Iv.mem_neg (mem_X p)) (goodG p).2.2 (tau_mem n)
lemma short_arg (p : Plan) (n : ℕ) :
    (trackArg true n).mem (blend p.H p.G (tau n)) :=
  segBox_ok (goodH p).2.2 (goodG p).2.2 (tau_mem n)

variable {n : ℕ}
lemma track_long_ok (p : Plan) (t : Bool) (h : n ≤ cap) (v : inPanel (trackArg false n) = true) :
    (trackBox false t n).mem (offset p (Road.atN p (if t then .top else .bot) (tau n))) := by
  obtain ⟨i,w⟩ := panel_ok v (long_arg p n)
  have z := Road.times_main p (blend_mem (goodG p).1.1 (tau_unit h))
  have m := railIv_mem t i z w (long_arg p n)
  cases t <;> exact center_ok p m
lemma track_short_ok (p : Plan) (t : Bool) (h : n ≤ cap) (v : inPanel (trackArg true n) = true) :
    (trackBox true t n).mem (offset p (Road.atN p (if t then .shortT else .shortB) (tau n))) := by
  obtain ⟨i,w⟩ := panel_ok v (short_arg p n)
  have z := Road.times_short p (blend_mem (show p.H ≤ p.G from Road.le p .shortT) (tau_unit h))
  have m := railIv_mem t i z w (short_arg p n)
  cases t <;> exact one_turn (center_ok p m)
#print axioms track_long_ok
#print axioms track_short_ok

end DT.Tiles25

