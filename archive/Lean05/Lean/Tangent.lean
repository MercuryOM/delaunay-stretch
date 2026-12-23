import Fans
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
open Filter Topology
open scoped RealInnerProductSpace
namespace DT
noncomputable section

def Tangent (K : Set P) (p u : P) : Prop :=
  ∃ (f : ℝ → P) (x : ℝ), f x = p ∧ HasDerivAt f u x ∧ ∀ᶠ t in 𝓝 x, f t ∈ K

variable {p q u w v : P} {s : ℝ} {K : Set P}

theorem support_tangent (h : Support K p q s v) (tan : Tangent K p u) :
    s * ⟪p,u⟫ = ⟪v,u⟫ := by
  obtain ⟨f,x,rfl,der,localmem⟩ := tan
  have low : IsLocalMin (fun y => val s v (f y)) x := by
    exact localmem.mono fun y hy => h.2.2.2 _ hy
  have D := (der.norm_sq.const_mul s).sub
    (((hasDerivAt_const x v).inner ℝ der).const_mul 2)
  have eq := low.hasDerivAt_eq_zero D
  simp only [inner_zero_left,add_zero] at eq
  linarith

def det3 (a b c d e f g h i : ℝ) :=
  a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)

theorem singular (a b c d e f g h i x y z : ℝ)
    (A : a*x+b*y+c*z=0) (B : d*x+e*y+f*z=0) (C : g*x+h*y+i*z=0)
    (nz : ¬(x=0 ∧ y=0 ∧ z=0)) : det3 a b c d e f g h i = 0 := by
  by_contra n
  apply nz
  have X : det3 a b c d e f g h i*x=0 := by
    unfold det3
    linarith [congrArg (fun r => r*(e*i-f*h)) A,congrArg (fun r => r*(c*h-b*i)) B,
      congrArg (fun r => r*(b*f-c*e)) C]
  have Y : det3 a b c d e f g h i*y=0 := by
    unfold det3
    linarith [congrArg (fun r => r*(f*g-d*i)) A,congrArg (fun r => r*(a*i-c*g)) B,
      congrArg (fun r => r*(c*d-a*f)) C]
  have Z : det3 a b c d e f g h i*z=0 := by
    unfold det3
    linarith [congrArg (fun r => r*(d*h-e*g)) A,congrArg (fun r => r*(b*g-a*h)) B,
      congrArg (fun r => r*(a*e-b*d)) C]
  exact ⟨(mul_eq_zero.mp X).resolve_left n,(mul_eq_zero.mp Y).resolve_left n,
    (mul_eq_zero.mp Z).resolve_left n⟩

def tangentDet (p q u w : P) :=
  det3 (2*⟪p,u⟫) (u 0) (u 1) (2*⟪q,w⟫) (w 0) (w 1)
    (‖q‖^2-‖p‖^2) (q 0-p 0) (q 1-p 1)

theorem support_singular (h : Support K p q s v) (a : Tangent K p u)
    (b : Tangent K q w) : tangentDet p q u w = 0 := by
  have rev : Support K q p s v :=
    ⟨h.1,h.2.1,h.2.2.1.symm,fun z hz => h.2.2.1.symm.le.trans (h.2.2.2 _ hz)⟩
  have X := support_tangent h a
  have Y := support_tangent rev b
  have Z := h.2.2.1
  unfold val at Z
  rw [dot2 v u] at X
  rw [dot2 v w] at Y
  rw [dot2 v p,dot2 v q] at Z
  apply singular _ _ _ _ _ _ _ _ _ s (-2*v 0) (-2*v 1)
  · linarith
  · linarith
  · linarith
  · rintro ⟨rfl,v0,v1⟩
    have zero : v=0 := by
      apply PiLp.ext
      intro i
      fin_cases i
      · change v 0=0;linarith
      · change v 1=0;linarith
    have norm := h.2.1
    simp [zero] at norm
#print axioms support_singular
end
end DT
