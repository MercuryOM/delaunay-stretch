import General26
open Real Set Filter Topology Metric DT
open scoped RealInnerProductSpace Classical
namespace DT.GP26
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1800000

open Polynomial
def Poly (f : ℝ → ℝ) := ∃ p : ℝ[X], ∀ t, p.eval t = f t
variable {f g : ℝ → ℝ}
lemma Poly.sub (h : Poly f) (i : Poly g) : Poly (fun x => f x-g x) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,i⟩ := i
  exact ⟨p-q,fun t => by rw [eval_sub,h,i]⟩
lemma Poly.add (h : Poly f) (i : Poly g) : Poly (fun x => f x+g x) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,i⟩ := i
  exact ⟨p+q,fun t => by rw [eval_add,h,i]⟩
lemma Poly.mul (h : Poly f) (i : Poly g) : Poly (fun x => f x*g x) := by
  obtain ⟨p,h⟩ := h
  obtain ⟨q,i⟩ := i
  exact ⟨p*q,fun t => by rw [eval_mul,h,i]⟩
lemma Poly.avoid (h : Poly f) (a : f 1 ≠ 0) : ∀ᶠ t in 𝓝[>] (0:ℝ), f t ≠ 0 := by
  obtain ⟨p,m⟩ := h
  have h : p ≠ 0 := by intro e;apply a;rw [← m,e,eval_zero]
  let S := {x | p.IsRoot x} \ {(0:ℝ)}
  have c : IsClosed S := (show S.Finite from (Polynomial.finite_setOfPred_isRoot h).sdiff).isClosed
  have d : (0:ℝ) ∈ Sᶜ := fun k => k.2 rfl
  have v : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Sᶜ := mem_nhdsWithin_of_mem_nhds (c.isOpen_compl.mem_nhds d)
  filter_upwards [v,self_mem_nhdsWithin] with t k ht
  intro j
  exact k ⟨(show p.eval t = 0 by rw [m,j]),(show t ≠ 0 from (show 0 < t from ht).ne')⟩

def slide (a b : P → P) (t : ℝ) (x : P) := a x + t • (b x-a x)
lemma slide_zero (a b : P → P) : slide a b 0 = a := by ext x; simp [slide]
lemma slide_one (a b : P → P) : slide a b 1 = b := by
  funext x;rw [slide,one_smul,add_sub_cancel]
lemma slide_lim (a b : P → P) (x : P) :
    Tendsto (fun t => slide a b t x) (𝓝[>] 0) (𝓝 (a x)) := by
  have m : Continuous (fun t => slide a b t x) := by unfold slide;fun_prop
  simpa only [slide_zero] using! (m.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))

variable (a b : P → P)
lemma slide_poly (p : P) (i : Fin 2) : Poly (fun t => slide a b t p i) :=
  ⟨C (a p i)+X*C (b p i-a p i),fun t => by simp [slide]⟩
lemma turn_poly (x y z : P) :
    Poly (fun t => turn (slide a b t x) (slide a b t y) (slide a b t z)) := by
  exact (((slide_poly a b y 0).sub (slide_poly a b x 0)).mul
    ((slide_poly a b z 1).sub (slide_poly a b x 1))).sub
    (((slide_poly a b y 1).sub (slide_poly a b x 1)).mul
    ((slide_poly a b z 0).sub (slide_poly a b x 0)))
lemma cp_poly (x y z : P) :
    Poly (fun t => Tiles25.cp (slide a b t x) (slide a b t y) (slide a b t z)) := by
  exact (((slide_poly a b x 0).sub (slide_poly a b z 0)).mul
    ((slide_poly a b y 0).sub (slide_poly a b z 0))).add
    (((slide_poly a b x 1).sub (slide_poly a b z 1)).mul
    ((slide_poly a b y 1).sub (slide_poly a b z 1)))
lemma inc_poly (x y z w : P) :
    Poly (fun t => inc (slide a b t x) (slide a b t y) (slide a b t z) (slide a b t w)) := by
  simp only [Tiles25.inc_by_dot]
  exact ((turn_poly a b x y z).mul (cp_poly a b x y w)).sub
     ((turn_poly a b x y w).mul (cp_poly a b x y z))

lemma eventually_safe {S : Finset P} (m : Safe S b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Safe S (slide a b t) := by
  apply Eventually.and
  · simp only [Finset.eventually_all]
    intro x hx y hy z hz
    by_cases i : x ≠ y ∧ x ≠ z ∧ y ≠ z
    · have k := (turn_poly a b x y z).avoid (by rw [slide_one]; exact m.1 x hx y hy z hz i.1 i.2.1 i.2.2)
      exact k.mono (fun _ h _ _ _ => h)
    exact Eventually.of_forall (fun _ j l r => (i ⟨j,l,r⟩).elim)
  · simp only [Finset.eventually_all]
    intro x hx y hy z hz w hw
    by_cases i : x ≠ y ∧ x ≠ z ∧ x ≠ w ∧ y ≠ z ∧ y ≠ w ∧ z ≠ w
    · obtain ⟨l,j,k,t,o,r⟩ := i
      have g := (inc_poly a b x y z w).avoid (by rw [slide_one];exact m.2 x hx y hy z hz w hw l j k t o r)
      exact g.mono (fun _ h _ _ _ _ _ _ => h)
    exact Eventually.of_forall (fun _ l j k t o r => (i ⟨l,j,k,t,o,r⟩).elim)
#print axioms eventually_safe

end
end DT.GP26

