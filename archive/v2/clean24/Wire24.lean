import Mixed22
open Real Set DT.Lean19J DT.Lean20H
namespace DT.Lanes24

set_option exponentiation.threshold 2000000
set_option shiftLeft.threshold 2000000
set_option maxRecDepth 65536

def W : ℕ := 88
def bBits : ℕ := 50
def B : ℕ := 2 ^ bBits
def BInt : ℤ := (B : ℤ)
def totalLanes : ℕ := 13090
def totalBits : ℕ := totalLanes * W
def laneMask : ℕ := 2 ^ W - 1
def twoPowW : ℕ := 2 ^ W
def twoPowB1 : ℕ := 2 ^ (bBits + 1)
def oneMask : ℕ := (2 ^ totalBits - 1) / laneMask
def signMask : ℕ := B * oneMask
def low : ℕ := twoPowB1 - 1
def lowMask : ℕ := low * oneMask
def getLane (x p : ℕ) : ℕ := (x / 2 ^ (p * W)) % twoPowW

def shape (a : Fin 3) : ℕ × ℕ × ℕ :=
  if a = 0 then (1,35,374) else if a = 1 then (35,34,11) else (1190,11,1)
def dim (a : Fin 3) := (shape a).2.1
def deg (a : Fin 3) := dim a - 1
def gap (a : Fin 3) := (shape a).2.2
def copies (a : Fin 3) := (shape a).1
def stride (a : Fin 3) := gap a * W
def mask (a : Fin 3) : ℕ :=
  let s := gap a
  let d := dim a
  let n := copies a
  (((2 ^ (1 * (s * W)) - 1) *
    ((2 ^ (n * (d * s * W)) - 1) / (2 ^ (d * s * W) - 1))) &&& lowMask)

def valid (x : ℕ) : Bool := x < 2^totalBits && (x &&& lowMask == x)

def accumulate (a : Fin 3) (x : ℕ) : ℕ → ℕ
  | 0 => x
  | r+1 =>
    let d := accumulate a x r
    d + (d >>> stride a)
def piece (a : Fin 3) (x : ℕ) (b : Bool) (r : ℕ) : ℕ :=
  let d := accumulate a x r >>> r
  if b then d &&& (mask a <<< ((deg a-r)*stride a))
  else (d &&& mask a) <<< (r*stride a)
def collect (a : Fin 3) (x : ℕ) (b : Bool) : ℕ → ℕ
  | 0 => 0
  | r+1 => collect a x b r ||| piece a x b r
def half (a : Fin 3) (x : ℕ) (b : Bool) := collect a x b (dim a)
inductive Cut
  | ok
  | div : Fin 3 → Cut → Cut → Cut

def test (x : ℕ) : Cut → Bool
  | .ok => (x &&& signMask) == signMask
  | .div a p q => valid x && test (half a x false) p && test (half a x true) q
def idx (i : Fin 35) (j : Fin 34) (k : Fin 11) := i.val*374+j.val*11+k.val
def decode (x : ℕ) : Tensor3 34 33 10 :=
  fun i j k => (getLane x (idx i j k) : ℤ) - BInt
def fits (x : ℕ) := ∀ p, getLane x p < twoPowB1

end DT.Lanes24
