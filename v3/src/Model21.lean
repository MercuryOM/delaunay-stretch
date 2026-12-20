import Plan20
open Real Set DT DT.Anchored19 DT.Layer20 DT.Path19 DT.Lean13E
open scoped Classical
namespace DT.Radial21
noncomputable section


structure Card where
  ρ : List ℤ
  l : List ℤ
  a : List ℤ
  b : List ℤ
  deriving Repr

def interval (t : TM) (l h : ℤ) : Bool :=
  decide (l ≤ TM.lowerBound wPowCeil t) && decide (TM.upperBound wPowCeil t ≤ h)
def small (t : TM) (e : ℤ) := interval t (-e) e
def mono (p : List ℤ) : TM := ⟨p,0⟩
def errX : ℤ := 1100000000
def errR : ℤ := 1500000000
def errV : ℤ := 20000000000
def errM : ℤ := 10000000000
def test (sc : SegCert) (c : Card) : Bool :=
  let x : TM := ⟨sc.pLo,errX⟩
  let r := mono c.ρ
  let v := TM.deriv c.l
  let w := TM.deriv (c.l.take 6)
  let (ct,st) := TM.cosSinShift wPowCeil sc.cm sc.sm
  let mm := TM.mul wPowCeil
  let xx := mm x x
  let cc := TM.sub (TM.const S) xx
  (c.ρ.length ≤ DEG+1) && (c.l.length ≤ DEG+1) &&
  (c.a.length ≤ DEG+1) && (c.b.length ≤ DEG+1) &&
  small (TM.sub (mono sc.pHi) (mono sc.pLo)) errX &&
  interval r 38000000000000000000 75000000000000000000 &&
  interval v 75000000000000000000 180000000000000000000 &&
  small (TM.add (mm (TM.deriv c.ρ) x) r) errR &&
  small (TM.sub v w) 250000000000000 &&
  small (TM.sub (mm (mm w (TM.add v (TM.sub v w))) (mm xx cc)) (mm r r)) errV &&
  small (TM.sub (TM.deriv c.a) (mm v (TM.sub (mm x ct) (mm cc st)))) errM &&
  small (TM.sub (TM.deriv c.b) (mm v (TM.add (mm x st) (mm cc ct)))) errM

def readSeg (i : ℕ) : SegCert := segs[i]?.getD ⟨0,⟨0,0⟩,⟨0,0⟩,[],[]⟩

end
end DT.Radial21
