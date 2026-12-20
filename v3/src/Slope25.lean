import Edge25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean15G
set_option maxHeartbeats 2500000
set_option linter.constructorNameAsVariable false

noncomputable section
namespace Road
variable (p : Plan)
def dir : Road → ℝ → P
 | .top => p.s.tangent 1
 | .bot => p.s.tangent (-1)
 | .shortT => fun t => simIterDir 1 (p.s.tangent 1 t)
 | .shortB => fun t => simIterDir 1 (p.s.tangent (-1) t)
 | .arc => normalVec
 | _ => fun _ => 0

def has : Road → Bool
 | .cent | .apex => false
 | _ => true

lemma railReg {σ t : ℝ} (s : σ^2=1) (m : t ∈ times p.X) :
    Reg (p.s.rail σ) t (p.s.tangent σ t) := by
  have z := Ioo_subset_Icc_self (valid m)
  exact ⟨p.s.speed σ t,p.s.speed_pos s z,p.s.hasDerivAt_rail s z⟩

lemma regular {t : ℝ} {r : Road} (v : r.has = true) (m : t ∈ Icc (lo p r) (hi p r)) :
    Reg (fun w => (atRaw p r w).1) t (dir p r t) := by
  cases r with
  | cent | apex => contradiction
  | top => exact railReg p (σ:=1) (by norm_num) (times_main p m)
  | bot => exact railReg p (σ:=-1) (by norm_num) (times_main p m)
  | arc => exact ⟨p.R,p.rpos,hasDerivAt_switchArcPt _ p.rpos _⟩
  | shortT => exact (railReg p (σ:=1) (by norm_num) (times_short p m)).dup p 1
  | shortB => exact (railReg p (σ:=-1) (by norm_num) (times_short p m)).dup p 1

def sector (l h : ℕ) : Road → PBox
 | .top => vel true (waist (trackArg false l) (trackArg false h)) (trail (trackArg false l) (trackArg false h))
 | .bot => vel false (waist (trackArg false l) (trackArg false h)) (trail (trackArg false l) (trackArg false h))
 | .shortT => flipP 1 (vel true (waist (trackArg true l) (trackArg true h)) (trail (trackArg true l) (trackArg true h)))
 | .shortB => flipP 1 (vel false (waist (trackArg true l) (trackArg true h)) (trail (trackArg true l) (trackArg true h)))
 | .arc =>
    let t := segBox lowIv highIv (waist (ivAt l) (ivAt h))
    ((sine t).neg,t.cosMac)
 | _ => (Zero,Zero)
def tangentOK (l h : ℕ) : Road → Bool
 | .top | .bot => velReady (trackArg false l) (trackArg false h)
 | .shortT | .shortB => velReady (trackArg true l) (trackArg true h)
 | .arc => true
 | _ => false

lemma tangent_has {l h : ℕ} {r : Road} (z : tangentOK l h r = true) : r.has = true := by
  cases r <;> first |rfl|contradiction
lemma limits {l h : ℕ} {u : ℝ} (a : l ≤ h) (b : h ≤ cap) (w : u ∈ Icc (tau l) (tau h)) :
    u ∈ Icc (0:ℝ) 1 :=
  ⟨(tau_unit (a.trans b)).1.trans w.1,w.2.trans (tau_unit b).2⟩

lemma sector_mem {l h : ℕ} {r : Road} {u : ℝ}
    (a : l ≤ h) (b : h ≤ cap) (w : u ∈ Icc (tau l) (tau h)) (z : tangentOK l h r = true) :
    (sector l h r).mem (dir p r (blend (lo p r) (hi p r) u)) := by
  have top := le p .top
  have sh := le p .shortT
  have A := times_main p (blend_mem top (tau_unit (a.trans b)))
  have B := times_main p (blend_mem top (tau_unit b))
  have C := times_short p (blend_mem sh (tau_unit (a.trans b)))
  have D := times_short p (blend_mem sh (tau_unit b))
  cases r with
  | cent | apex => contradiction
  | top =>
    exact velHold (long_arg p l) (long_arg p h) A B
      ⟨blend_mono top w.1,blend_mono top w.2⟩ true z
  | bot =>
    exact velHold (long_arg p l) (long_arg p h) A B
      ⟨blend_mono top w.1,blend_mono top w.2⟩ false z
  | shortT =>
    exact flipP_ok 1 (velHold (short_arg p l) (short_arg p h) C D
      ⟨blend_mono sh w.1,blend_mono sh w.2⟩ true z)
  | shortB =>
    exact flipP_ok 1 (velHold (short_arg p l) (short_arg p h) C D
      ⟨blend_mono sh w.1,blend_mono sh w.2⟩ false z)
  | arc =>
    have e := segBox_ok (low_ok p) (high_ok p) (waist_ok (tau_mem l) (tau_mem h) w.1 w.2)
    exact ⟨Iv.mem_neg (sine_ok e),Iv.mem_cosMac e⟩

lemma active_pos {r : Road} : lo p r < hi p r := by
  obtain ⟨_,_,_,g,b⟩ := Lean20A.ideal_root_tight p.ideal
  have main : -p.X < p.G := by linarith [(DT.dottie_X_bounds p.ideal.sel.a.hx p.ideal.sel.a.eq).1,g.1]
  have small : p.H < p.G := by unfold Plan.H;linarith [b.2,g.1]
  cases r <;> simp only [lo,hi] <;> first | exact main | exact small | exact zero_lt_one | exact p.corners.1
end Road
end
#print axioms Road.regular
#print axioms Road.sector_mem

end DT.Tiles25

