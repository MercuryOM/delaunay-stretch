import Exact26
import Selection19

/-  Interface between the article and the archived Lean proof.
    The scalar is specified without quantifying over meshes. -/
open Real Set Filter Topology
namespace DT.Article
noncomputable section
open DT.Anchored19 DT.Path19

def bracket (u : ℝ) : Prop :=
  1.59349860184618149760 ≤ u ∧ u ≤ 1.59349860184618149764

def box (g b : ℝ) : Prop :=
  -0.283927624545 ≤ g ∧ g ≤ -0.283887624545 ∧
   0.712233165885 ≤ b ∧ b ≤ 0.712273165885

def field (u g x : ℝ) : ℝ :=
  (1-x^2)*(1-u*(x*cos g+sin g))/(1+2*x^2-u*(3*x*cos g+(1-x^2)*sin g))

def profile0 (u : ℝ) (f : ℝ → ℝ) (g : ℝ) : ℝ :=
  (1-2*(f g)^2+u*((f g)^3*cos g+(1-(f g)^2)*sin g)) / (Real.sqrt (1-(f g)^2))^3

def value (u : ℝ) (f : ℝ → ℝ) (g a : ℝ) : ℝ :=
  -a-u*cos a*cos g+sin a*profile0 u f g

/-- The auxiliary angle used in the contact functional. -/
theorem angle {g b : ℝ} (h : box g b) : ∀ a : ℝ,
    a ∈ Icc 0 0.5 ∧ a + sin a = b - sin b ↔ a = switchA b := by
  have k : b ∈ Icc (0.70:ℝ) 0.72 :=
    ⟨by linarith [h.2.2.1],by linarith [h.2.2.2]⟩
  intro a
  exact ⟨fun s => switchA_unique k s.1 s.2,fun e => e.symm ▸ switchA_spec k⟩

def difference (u : ℝ) (f : ℝ → ℝ) (g b : ℝ) :=
  value u f g b - value u f (-g-b+switchA b) (switchA b)

/-- Bracket, initial value problem and zero minimum. No geometric input. -/
def ZeroMinimum (u : ℝ) : Prop :=
  bracket u ∧ ∃ (X : ℝ) (f : ℝ → ℝ),
    X ∈ Ioo (0:ℝ) 1 ∧ cos X = X ∧
    f (-X) ∈ Ioo (0.875:ℝ) 0.879 ∧ profile0 u f (-X) = u*sin X-1 ∧
    (∀ g ∈ Icc (-X) (-0.283:ℝ), HasDerivAt f (field u g (f g)) g) ∧
    (∀ g b, box g b → 0 ≤ difference u f g b) ∧
    (∃ g b, box g b ∧ difference u f g b = 0)

lemma bracket_iff (u : ℝ) : bracket u ↔ UIv.mem u := by
  norm_num [bracket, UIv, Iv.mem, ULoZ, UHiZ, SR, S]

lemma box_iff (g b : ℝ) : box g b ↔ gBIv.mem g ∧ bBIv.mem b := by
  norm_num [box, gBIv, bBIv, Iv.mem, GGZ, BBZ, RBOXZ, SR, S, and_assoc]

theorem select (u : ℝ) :
    ZeroMinimum u ↔ ∃ (X G B : ℝ) (f : ℝ → ℝ), Selected u X f G B := by
  constructor
  · rintro ⟨hu,X,f,hX,eq,ix,init,ode,nonneg,g,b,m,zero⟩
    have a : Central u X f := ⟨(bracket_iff u).mp hu,hX,eq,ix,init,ode⟩
    obtain ⟨G,B,r⟩ := a.root
    have h1 : 0 ≤ M u f G B := nonneg G B ((box_iff G B).mpr ⟨r.1,r.2.1⟩)
    have k := (box_iff g b).mp m
    have h2 := valley_lower a.jet r k.1 k.2
    change M u f g b = 0 at zero
    refine ⟨X,G,B,f,a,r,?_⟩
    linarith [sq_nonneg (g-G),sq_nonneg (b-B)]
  rintro ⟨X,G,B,f,a⟩
  refine ⟨(bracket_iff u).mpr a.a.u,X,f,a.a.hx,a.a.eq,a.a.ix,a.a.init,a.a.ode,?_,
    G,B,(box_iff G B).mpr ⟨a.stat.1,a.stat.2.1⟩,a.zero⟩
  intro g b m
  have k := (box_iff g b).mp m
  exact (a.unique_min k.1 k.2).1

#print axioms angle
#print axioms select

open DT.Layer20 DT.Exact25

theorem characterization (u : ℝ) : ZeroMinimum u ↔ Sharp u :=
  (select u).trans (Exact25.equation_iff_sharp u)

theorem unique_scalar : ∃! u, ZeroMinimum u := by
  exact ⟨fixed.U,(select _).mpr Exact25.equation,
    fun u h => IsLeast.unique ((characterization u).mp h) Exact25.sharp⟩

/-- The theorem in the article, including the interval, sharpness, both suprema,
    and the convergence of shortest routes with two fixed, distinct endpoints. -/
theorem main :
    (∃! u : ℝ, ZeroMinimum u) ∧
    ∀ u : ℝ, ZeroMinimum u →
      1.59349860184618149760 < u ∧ u < 1.59349860184618149764 ∧
      (∀ v : ℝ, Universal v ↔ u ≤ v) ∧
      IsLUB Ratios u ∧ IsLUB GP26.RatiosGP u ∧
      (∃ (a b : P) (T : ℕ → Mesh) (w : ℕ → ℝ), a ≠ b ∧
        (∀ n, GP26.General (T n).sites ∧ a ∈ (T n).sites ∧ b ∈ (T n).sites ∧
           Shortest (T n) a b (w n)) ∧
        Tendsto (fun n => w n / dist a b) atTop (𝓝 u)) := by
  refine ⟨unique_scalar,?_⟩
  intro u h
  have k : u = fixed.U := IsLeast.unique ((characterization u).mp h) Exact25.sharp
  rw [k]
  refine ⟨fixed_bound.1,fixed_bound.2,Exact25.iff_bound,Exact25.best,GP26.best,?_⟩
  simpa only [Exact25.supremum] using GP26.common_endpoints

#print axioms characterization
#print axioms unique_scalar
#print axioms main
#check main
end
end DT.Article

