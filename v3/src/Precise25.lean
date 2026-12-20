import Drift25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Lean23M
set_option maxHeartbeats 2200000
set_option linter.constructorNameAsVariable false

def half (x : Iv) := x.divPosNat 2
def dzSin (x d : Iv) := (Sqr.mul (half (x.add intervalG)).cosMac).mul (sine (half d))
def dzCos (x d : Iv) := ((Sqr.mul (sine (half (x.add intervalG)))).mul (sine (half d))).neg

variable {x d : Iv} {z : ℝ} {p : Plan}
lemma half_ok (m : x.mem z) : (half x).mem (z/2) := by
  simpa only [Nat.cast_ofNat] using! Iv.mem_divPosNat (by decide : 0 < 2) m
lemma dzSin_ok (m : x.mem z) (k : d.mem (z-p.G)) : (dzSin x d).mem (sin z-sin p.G) := by
  have g := Iv.mem_mul (Iv.mem_mul mem_two (Iv.mem_cosMac (half_ok (Iv.mem_add m (goodG p).2.2))))
    (sine_ok (half_ok k))
  convert g using 1
  · rfl
  have i := sin_add ((z+p.G)/2) ((z-p.G)/2)
  have j := sin_sub ((z+p.G)/2) ((z-p.G)/2)
  rw [show (z+p.G)/2+(z-p.G)/2=z by ring] at i
  rw [show (z+p.G)/2-(z-p.G)/2=p.G by ring] at j
  linarith only [i,j]
lemma dzCos_ok (m : x.mem z) (k : d.mem (z-p.G)) : (dzCos x d).mem (cos z-cos p.G) := by
  have g := Iv.mem_neg (Iv.mem_mul (Iv.mem_mul mem_two (sine_ok (half_ok (Iv.mem_add m (goodG p).2.2))))
    (sine_ok (half_ok k)))
  convert g using 1
  · rfl
  have i := cos_add ((z+p.G)/2) ((z-p.G)/2)
  have j := cos_sub ((z+p.G)/2) ((z-p.G)/2)
  rw [show (z+p.G)/2+(z-p.G)/2=z by ring] at i
  rw [show (z+p.G)/2-(z-p.G)/2=p.G by ring] at j
  linarith only [i,j]

def precise (top : Bool) (x d : Iv) : Room :=
  let t := deltaFrame d x intervalG
  let r := (frame 15 intervalG).r
  let e := (t.r.mul (sine x)).add (r.mul (dzSin x d))
  let f := (t.r.mul x.cosMac).add (r.mul (dzCos x d))
  if top then (t.a.sub e,t.b.add f,t.l.add t.r) else (t.a.add e,t.b.sub f,t.l.sub t.r)
lemma precise_ok (top : Bool) (h : z ∈ times p.X) (w : Radial21.Window 15 z)
    (n : z ≤ p.G) (m : x.mem z) (k : d.mem (z-p.G)) :
    (precise top x d).mem (relative (Road.atRaw p (railPath false top) p.G)
      (Road.atRaw p (railPath false top) z)) := by
  have i := deltaFrame_ok h w n k m
  obtain ⟨g,v,l⟩ := goodG p
  have j := (frame_ok (by decide : 15<16) g v l).1
  have e := Iv.mem_add (Iv.mem_mul i.r (sine_ok m)) (Iv.mem_mul j (dzSin_ok m k))
  have f := Iv.mem_add (Iv.mem_mul i.r (Iv.mem_cosMac m)) (Iv.mem_mul j (dzCos_ok m k))
  obtain ⟨s,t,b,c⟩ := rail_coords_of_frame h
  obtain ⟨S,T,B,C⟩ := rail_coords_of_frame g
  obtain ⟨u1,v1⟩ := labels h
  obtain ⟨u2,v2⟩ := labels g
  cases top <;> simp only [railPath,Bool.false_eq_true,ite_false,ite_true,relative,Road.atRaw,
    Box.mem,PiLp.sub_apply,s,t,b,c,S,T,B,C,u1,v1,u2,v2]
  · refine ⟨?_,?_,?_⟩
    · convert Iv.mem_add i.a e using 1
      all_goals first |rfl|ring
    · convert Iv.mem_sub i.b f using 1
      all_goals first |rfl|ring
    · convert Iv.mem_sub i.l i.r using 1
      all_goals first |rfl|ring
  · refine ⟨?_,?_,?_⟩
    · convert Iv.mem_sub i.a e using 1
      all_goals first |rfl|ring
    · convert Iv.mem_add i.b f using 1
      all_goals first |rfl|ring
    · convert Iv.mem_add i.l i.r using 1
      all_goals first |rfl|ring

def gapArg (i : ℕ) := (intervalG.sub intervalH).mul ((ivAt i).sub One)
lemma gapArg_ok (p : Plan) (i : ℕ) : (gapArg i).mem (blend p.H p.G (tau i) - p.G) := by
  convert Iv.mem_mul (Iv.mem_sub (goodG p).2.2 (goodH p).2.2)
    (Iv.mem_sub (tau_mem i) mem_one) using 1
  · rfl
  unfold blend;ring

def precisePath (s t : Bool) (i : ℕ) : Room :=
  if s && decide (panel (trackArg true i) = 15) then
    turns (precise t (trackArg true i) (gapArg i))
  else pathDif s t i
lemma precisePath_ok (p : Plan) (s t : Bool) {i : ℕ} (n : i ≤ cap)
    (h : inPanel (trackArg s i) = true) :
    (precisePath s t i).mem (relative
      (Road.atRaw p (railPath s t) (Road.hi p (railPath s t))) (Road.atN p (railPath s t) (tau i))) := by
  unfold precisePath
  split
  case isFalse => exact pathDif_ok p s t n h
  case isTrue a =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at a
    obtain ⟨rfl,hw⟩ := a
    have j := (panel_ok h (short_arg p i)).2
    rw [hw] at j
    have e := blend_mem (show p.H ≤ p.G from Road.le p .shortB) (tau_unit n)
    have w := relative_rep p 1 (precise_ok t (Road.times_short p e) j e.2 (short_arg p i) (gapArg_ok p i))
    cases t <;> exact w
#print axioms precisePath_ok

end DT.Tiles25

