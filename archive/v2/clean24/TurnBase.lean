import Lean17E
import SmallTurn
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E
namespace DT.Turn
noncomputable section
abbrev V := ℝ × ℝ
def act (a : ℝ) (t : V) (p : Sites) : Sites :=
  fun i => toP (rigidCS (cos a) (sin a) t (ofP (p i)))
def spin (o : V) (a : ℝ) (p : Sites) : Sites :=
  fun i => toP (rotAround o a (ofP (p i)))
def center {p q : Sites} (d : DiskData p q) : V := (d.x,-d.r*cos d.a)
def Good {p q : Sites} (d : DiskData p q) := 0 < d.r ∧ 0 < d.a ∧ d.a < π
def Ends (p : Sites) := SplitGate p ∨ ∃ x, p = pole x
def Signed (p : Sites) := 0 ≤ p true 1 ∧ p false 1 ≤ 0

inductive Slice : ℝ → ℝ → Sites → List Step → Sites → Prop
| nil {l r : ℝ} {p : Sites} (lt : l < r) : Slice l r p [] p
| cons {l r : ℝ} {p q z : Sites} {ss : List Step} (d : DiskData p q)
    (ok : Good d) (lt : l < d.x) (endq : ss ≠ [] → SplitGate q)
    (rest : Slice d.x r q ss z) : Slice l r p (d.cost :: ss) z

def point (o : V) (r : ℝ) (i : Bool) (u : ℝ) : V :=
  (o.1 + r*sin u, o.2 + (if i then 1 else -1)*r*cos u)
structure Raw (p q : Sites) (o : V) (r : ℝ) (u v : Pair) : Prop where
  hr : 0 < r
  cut : |o.2| < r
  left : ∀ i, u i ∈ Set.Ioo (-π) π
  right : ∀ i, v i ∈ Set.Ioo (-π) π
  ord : ∀ i, u i ≤ v i
  src : ∀ i, ofP (p i) = point o r i (u i)
  dst : ∀ i, ofP (q i) = point o r i (v i)

def charge (s : Step) (r : ℝ) (u v : Pair) :=
  ∀ i, s.rail i = r*(v i-u i)
def endPt (b : V) (a : ℝ) := rotAround b a (1,0)
def span (b : V) (a : ℝ) := dist2 (0,0) (endPt b a)
end
end DT.Turn
