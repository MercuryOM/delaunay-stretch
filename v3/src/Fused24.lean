import Lean24C
import Lean24F
import Values24
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

noncomputable section

def L0 : ℝ := π/2
def eps : ℝ := 1/10^23
def margin : ℝ := 1/10^8
def quota : ℝ := 10^12
def ai : ℝ := (INV:ℝ)/R
def ah : ℝ := (PI:ℝ)/R
def trig (p : L) (x : ℝ) : ℝ := e x p / R

def fused (s u y p d₀ d₁ f₀ f₁ n₀ n₁ ia sa za sx cx zx : ℝ) : ℝ :=
  let t := u-s*(ia*sa)
  let D := d₀+t*d₁
  let F := f₀+t*f₁
  let N := (n₀+u*n₁)*sa-s*n₁*(ia*za)
  let A := s*(1+s*y)*p-1-UOut*sx
  D*A-s*cx*F+s*N*zx*(1-s*y)

def smallY (u v p q hh sx cx : ℝ) : ℝ :=
  let c := cx+1/1000
  let b := 2*p-1
  let a := 1+(1-v)*q
  let d := hh*u
  c*(b-a)+d*(UOut-sx*b)-26*(d*d)

def phi (l : L) (w : ℝ) := e w l/Q
def affQ (l h : L) (t w : ℝ) := phi l w + t*phi h w
def expr (s : ℤ) (q : Formula) (u x y : ℝ) :=
  let w := u+s*x
  fused s u y (P_prof (L0*u) (L0*x) y) (phi q.d₀ w) (phi q.d₁ w) (phi q.f₀ w)
    (phi q.f₁ w) (phi q.n₀ w) (phi q.n₁ w) ai (trig SA u) (trig ZA u)
    (trig SX x) (trig CX x) (trig ZX x) - margin

def exprD (q : Formula) (u x : ℝ) :=
  affQ q.d₀ q.d₁ (u-ai*trig SA u) (u+x) -
    (15/100)*(1+x+(15/100)*u)*(1-x-(6/10)*u) - margin

def exprY (u x v : ℝ) := smallY u v (P_prof (L0*u) (L0*x) 1)
    (P_prof 0 (L0*(-x-u)) v) ah (trig SX x) (trig CX x) - margin
end

end DT.Fast24

