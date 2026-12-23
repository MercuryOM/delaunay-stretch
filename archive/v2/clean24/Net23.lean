import Form23
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper
open DT.Int22
namespace DT.Safe23
noncomputable section

open DT.Lanes23
variable {V : Type} [Lin V]
def coeff (n j i : ℕ) : ℤ := (j.choose i * i.factorial * (n-i).factorial : ℕ)
def weighted (n j : ℕ) : List V → ℕ → V
  | [],_ => Lin.z
  | a::p,i => if i > j then Lin.z else
      Lin.add (Lin.sc (coeff n j i) a) (weighted n j p (i+1))
def transform (n : ℕ) (p : List V) := (List.range (n+1)).map fun k => weighted n k p 0
def bnet (p : Cube) : Cube := transform 24 (p.map fun t => transform 20 (t.map (transform 11)))
def scaleDen : ℤ := denom * Nat.factorial 24 * Nat.factorial 20 * Nat.factorial 11
def precision : ℤ := 2^44
def floorCell (v : ℤ) : ℤ := v * precision / scaleDen
def grid (p : Cube) : Cube := (bnet p).map (List.map (List.map floorCell))
def pRow (l : L) : ℕ := l.foldr (fun v t => (v+BInt).toNat + (t <<< W)) 0
def pPlane (l : Mx) : ℕ := l.foldr (fun v t => pRow v + (t <<< (12*W))) 0
def pCube (l : Cube) : ℕ := l.foldr (fun v t => pPlane v + (t <<< (252*W))) 0
def ready (l : Cube) : Bool :=
  (l.length == 25) && l.all fun plane =>
    (plane.length == 21) && plane.all fun row =>
      (row.length == 12) && row.all fun v => (-BInt ≤ v) && v < BInt
def packed (σ : ℤ) (x : ℕ) : Bool :=
  let p := output σ
  let c := grid p
  within p && ready c && pCube c == x
end
end DT.Safe23
