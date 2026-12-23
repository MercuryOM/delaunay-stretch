import Sag
open Set
open scoped RealInnerProductSpace
namespace DT
noncomputable section
variable {p q n : P} {K : Set P}

-- A moving circle starts through q and ends through p and its gate mate.
-- Velocities are taken in the direction from the parameter of q to that of p.
def Sweep (p q n a : P) :=
  ∃ (d : ℝ) (O : ℝ → P) (r : ℝ → ℝ), 0 < d ∧
    ‖O 0-q‖^2=(r 0)^2 ∧ 0 < r d ∧ O d=p-r d • n ∧
    ‖O d-p‖^2=(r d)^2 ∧ ‖O d-a‖^2=(r d)^2 ∧ p ≠ a ∧
    ∀ t ∈ Icc 0 d, ∃ w v z,
      HasDerivAt O w t ∧ HasDerivAt r v t ∧
      ⟪O t-z,w⟫=r t*v ∧ (0 < t → 0 < ⟪z-q,w⟫)

theorem sweep_lower {a : P} (h : Sweep p q n a) :
    ⟪n,a-p⟫ * ‖q-p‖^2 < ⟪n,q-p⟫ * ‖a-p‖^2 := by
  obtain ⟨d,O,r,pos,start,R,e,hp,ha,ne,j⟩ := h
  have g := growth (f:=fun t => ‖O t-q‖^2-(r t)^2) pos (by
    intro t ht
    obtain ⟨w,v,z,W,V,A,B⟩ := j t ht
    refine ⟨_,(W.sub_const q).norm_sq.sub (V.pow 2),?_⟩
    intro lo _
    specialize B lo
    simp only [inner_sub_right,real_inner_comm w, Nat.cast_ofNat,
      show 2-1=1 from rfl,pow_one] at A B ⊢
    linarith)
  have idn (x : P) : ‖O d-x‖^2-‖O d-p‖^2 =
      ‖x-p‖^2+2*r d*⟪n,x-p⟫ := by
    rw [e,show p-r d • n-x= -((x-p)+r d • n) by module,
      show p-r d • n-p= -(r d • n) by module,norm_neg,norm_neg,norm_add_sq_real,
      real_inner_smul_right,real_inner_comm (x-p) n]
    ring
  have Q : 0 < ‖q-p‖^2+2*r d*⟪n,q-p⟫ := by linarith [idn q]
  have A : ‖a-p‖^2+2*r d*⟪n,a-p⟫ = 0 := by linarith [idn a]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*r d by positivity)
  linarith only [mul_pos Q (pow_pos (norm_sub_pos_iff.mpr ne.symm) 2),
    congrArg (fun z => z * ‖q-p‖^2) A]

def ArcData (p q n : P) (C : ℝ) :=
  ∃ (d : ℝ) (y u : ℝ → ℝ), 0 < d ∧ y 0 = 0 ∧ u 0 = 0 ∧ y d = ⟪n,q-p⟫ ∧
    (∀ t ∈ Icc 0 d, HasDerivAt y (u t) t) ∧
    (∀ t ∈ Icc 0 d, ∃ v, HasDerivAt u v t ∧ v < 2*C) ∧
    (C = 0 ∨ ∃ x : ℝ → ℝ, x 0=0 ∧ x d ≤ ‖q-p‖ ∧
      ∀ t ∈ Icc 0 d, ∃ v, HasDerivAt x v t ∧ 0.8 < v)

def Outer (K : Set P) (p q n : P) :=
  ⟪n,q-p⟫ < 0 ∨ ArcData p q n 0 ∨
    (ArcData p q n 1 ∧ ∃ a ∈ K, 2*‖a-p‖^2 < ⟪n,a-p⟫)

theorem strip_bracket (t : NormalAt K p n) (inward : ∃ a ∈ K, Sweep p q n a)
    (outward : Outer K p q n) : Bracket K p q := by
  obtain ⟨a,ha,h⟩ := inward
  refine ⟨n,t,?_,.inr ⟨a,ha,sweep_lower h⟩⟩
  rcases outward with l|⟨d,y,u,pos,y0,u0,E,D,V,_⟩|⟨⟨d,y,u,pos,y0,u0,E,D,V,X⟩,b,hb,H⟩
  · exact .inl l
  · exact .inl (by simpa [E] using sag pos y0 u0 D V)
  · obtain ⟨x,x0,xq,dx⟩ := X.resolve_left one_ne_zero
    have low := (length_proj pos x0 dx).trans_le xq
    have bd : ⟪n,q-p⟫ < 2*‖q-p‖^2 := by
      nlinarith [sag pos y0 u0 D V,sq_nonneg (‖q-p‖-0.8*d),mul_lt_mul_of_pos_left low pos]
    right
    refine ⟨b,hb,?_⟩
    have z : 0 < ‖q-p‖ := by linarith
    linarith only [mul_lt_mul_of_pos_left H (pow_pos z 2),
      mul_le_mul_of_nonneg_right bd.le (sq_nonneg ‖b-p‖)]
#print axioms strip_bracket
end
end DT
