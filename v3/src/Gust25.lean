import Breeze25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

set_option maxHeartbeats 1800000
set_option linter.constructorNameAsVariable false
def breeze (x : Cell) (back : Bool) : Room :=
  match x.s.key with
  | .path r => cloud (signP back (flipP x.s.shift (Road.sector x.l x.h r))) Zero
  | .line b => b.gust x.s.shift x.l back
  | .extras => (Zero,Zero,Zero)
def openAir (x : Cell) (u : Bool) (a : Skip) (back : Bool) : Bool :=
  x.s.allowed u && match x.s.key with
  | .path r => edgePerm back a x.l x.h && Road.tangentOK x.l x.h r
  | .line _ => beamPerm back a x.l x.h
  | .extras => false
variable {p : Plan} {x y : Cell} {a b : Skip} {u : Bool}
lemma breeze_ok (v : x.ok = true) {z : Site} (m : z ∈ x.port p a) {back : Bool}
    (k : openAir x u a back = true) :
    Winds (available p u) z.1 (breeze x back) := by
  rw [openAir,Bool.and_eq_true] at k
  obtain ⟨s,q⟩ := k
  unfold breeze
  cases e : x.s.key with
  | path r =>
    rw [e] at q
    obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp q
    obtain ⟨d,n,f⟩ := rail_wind s e v m back l h
    exact ⟨d,0,⟨n.1,n.2,mem_zero⟩,f⟩
  | line g => rw [e] at q;exact beam_wind s e m back q
  | extras => rw [e] at q;contradiction

abbrev PairZ := ZIv × ZIv
def PairZ.holds (o : PairZ) (f c : ℝ) := o.1.mem (SR^2*f) ∧ o.2.mem (SR^2*c)
def driveZ (lo hi : PBox) (d : Room) (left : Bool) : PairZ :=
  let dx := (ZIv.ofIv hi.1).sub (ZIv.ofIv lo.1)
  let dy := (ZIv.ofIv hi.2).sub (ZIv.ofIv lo.2)
  let a := ZIv.ofIv d.1
  let b := ZIv.ofIv d.2.1
  let q := (ZIv.ofIv d.2.2).mul (ZIv.ofIv One)
  let dot := (a.mul dx).add (b.mul dy)
  ((a.mul dy).sub (b.mul dx),if left then q.add dot else q.sub dot)

lemma driveZ_ok {A B : PBox} {D : Room} {l r d : P} {h : ℝ} (left : Bool)
    (v : A.mem l) (w : B.mem r) (k : D.mem (d,h)) :
    PairZ.holds (driveZ A B D left) (cr d (r-l))
      (⟪d,if left then r-l else l-r⟫+h) := by
  have dx := (ZIv.mem_ofIv w.1).sub (ZIv.mem_ofIv v.1)
  have dy := (ZIv.mem_ofIv w.2).sub (ZIv.mem_ofIv v.2)
  have a := ZIv.mem_ofIv k.1
  have b := ZIv.mem_ofIv k.2.1
  have P := (ZIv.mem_ofIv k.2.2).mul (ZIv.mem_ofIv mem_one)
  have g := (a.mul dx).add (b.mul dy)
  constructor
  · convert (a.mul dy).sub (b.mul dx) using 1
    all_goals first |rfl|simp only [cr,PiLp.sub_apply];ring
  cases left
  · convert P.sub g using 1
    all_goals first |rfl|simp only [Bool.false_eq_true,ite_false,dot2,PiLp.sub_apply];ring
  · convert P.add g using 1
    all_goals first |rfl|simp only [ite_true,dot2,PiLp.sub_apply];ring

inductive Sign
 | fixed (a : Dot)
 | left (back : Bool)
 | right (back : Bool)
 deriving Repr

def Sign.ok (u : Bool) (x y : Cell) (a b : Skip) : Sign → Bool
 | .fixed z => z.test u
 | .left m => openAir x u a m
 | .right m => openAir y u b m
def Sign.value (x y : Cell) : Sign → PairZ
 | .fixed z => (corner x.span.body.xy y.span.body.xy z.box,dotBox x.span.body.xy y.span.body.xy z.box)
 | .left m => driveZ x.span.body.xy y.span.body.xy (breeze x m) true
 | .right m => driveZ x.span.body.xy y.span.body.xy (breeze y m) false
def Accept (l r : P) (s : ℝ) (v : P) (d : PairZ) :=
  ∃ f c, d.holds f c ∧ Admit l r s v f c

lemma fixed_ok {s : ℝ} {v l r z : P} {K : Set P} (h : Support K l r s v) (j : z ∈ K) :
    Admit l r s v (turn l r z) (cp l r z) := by
  have t := (wind_point j l).left h
  have f : cr (l-z) (r-l) = turn l r z := by simp only [cr,turn,PiLp.sub_apply];ring
  have c : ⟪l-z,r-l⟫ + ‖l-z‖^2 = cp l r z := by
    rw [← real_inner_self_eq_norm_sq];simp only [dot2,cp,PiLp.sub_apply];ring
  rw [f,c] at t;exact t

lemma Sign.accept {s : ℝ} {v : P} {l r : Site} {d : Sign}
    (i : x.ok = true) (j : y.ok = true) (k : d.ok u x y a b = true)
    (e : l ∈ x.port p a) (f : r ∈ y.port p b)
    (h : Support (available p u) l.1 r.1 s v) :
    Accept l.1 r.1 s v (d.value x y) := by
  have g : x.span.body.xy.mem (l.1-p.E) := (Cell.inside p i e.1).1.xy
  have m : y.span.body.xy.mem (r.1-p.E) := (Cell.inside p j f.1).1.xy
  cases d with
  | fixed z =>
    obtain ⟨_,⟨w,hw,rfl⟩,hw'⟩ := Dot.in_bank (q:=z) p k
    have q := corner_ok g m hw'
    have t := dotBox_ok g m hw'
    rw [turn_offset] at q
    rw [cp_offset] at t
    exact ⟨_,_,⟨q,t⟩,fixed_ok h hw⟩
  | left n =>
    obtain ⟨d,r',hd,t⟩ := breeze_ok (u:=u) (back:=n) i e k
    have q := driveZ_ok true g m hd
    simp only [ite_true,sub_sub_sub_cancel_right] at q
    exact ⟨_,_,q,t.left h⟩
  | right n =>
    obtain ⟨d,r',hd,t⟩ := breeze_ok (u:=u) (back:=n) j f k
    have q := driveZ_ok false g m hd
    simp only [Bool.false_eq_true,ite_false,sub_sub_sub_cancel_right] at q
    exact ⟨_,_,q,t.right h⟩

def blockSign (l r : PairZ) :=
  l.1.pos && r.1.negB && ((l.1.mul r.2).sub (r.1.mul l.2)).negB
lemma gust (l r : Sign) (i : x.ok = true) (j : y.ok = true)
    (k : l.ok u x y a b = true) (m : r.ok u x y a b = true)
    (t : blockSign (l.value x y) (r.value x y) = true) : Partial p u x y a b := by
  intro z e w f s v h _
  obtain ⟨l₁,l₂,⟨L,H⟩,u⟩ := Sign.accept i j k e f h
  obtain ⟨r₁,r₂,⟨R,G⟩,q⟩ := Sign.accept i j m e f h
  simp only [blockSign,Bool.and_eq_true] at t
  apply False.elim
  refine Admit.excludes h u q (pos_of_mul_pos_right (L.pos t.1.1) (sq_nonneg _))
    (neg_of_mul_neg_right (R.negB t.1.2) (sq_nonneg _)) ?_
  have w' := ((L.mul G).sub (R.mul H)).negB t.2
  apply neg_of_mul_neg_right _ (show (0:ℝ) ≤ SR^4 by positivity)
  linarith only [w']
#print axioms gust

end DT.Tiles25

