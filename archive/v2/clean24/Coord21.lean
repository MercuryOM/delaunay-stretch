import Lean21A
import Model21
open Real Set DT DT.Anchored19 DT.Layer20 DT.Path19 DT.Lean13E
open scoped Classical
namespace DT.Radial21
noncomputable section

open scoped RealInnerProductSpace

def rho (p : Plan) (z : ℝ) := p.s.r z*p.s.x z
def Ht (p : Plan) (z : ℝ) := (p.u z+p.v z)/2
def Mx (p : Plan) (z : ℝ) := (p.s.rail 1 z 0+p.s.rail (-1) z 0)/2
def My (p : Plan) (z : ℝ) := (p.s.rail 1 z 1+p.s.rail (-1) z 1)/2
def vel (p : Plan) (z : ℝ) := p.s.r z / p.s.c z
def va (p : Plan) (z : ℝ) := vel p z * (p.s.x z * cos z - (1-p.s.x z*p.s.x z)*sin z)
def vb (p : Plan) (z : ℝ) := vel p z * (p.s.x z * sin z + (1-p.s.x z*p.s.x z)*cos z)

variable {p : Plan} {z : ℝ}
lemma valid (m : z ∈ times p.X) : z ∈ Ioo p.s.lo p.s.hi := by
  rw [p.ideal.lo,p.ideal.hi]
  exact ⟨by linarith [m.1],by linarith [m.2]⟩

lemma entry (p : Plan) : -p.X ∈ times p.X :=
  ⟨le_rfl,by linarith [(DT.dottie_X_bounds p.ideal.sel.a.hx p.ideal.sel.a.eq).1]⟩

lemma initial (p : Plan) : rho p (-p.X) = p.X ∧ Ht p (-p.X) = p.X ∧
    Mx p (-p.X) = p.X*sin p.X ∧ My p (-p.X) = -(sin p.X)^2 := by
  refine ⟨Lean21A.init_rx_eq_X p.ideal,?_,?_,?_⟩
  · simp [Ht,Plan.u,Plan.v,labelTop,labelBot]
  · unfold Mx; rw [p.ideal.top,p.ideal.bot]
    simp [centralC,centralZ,vec2,cos_pi_div_two_sub,sin_two_mul,p.ideal.sel.a.eq]
    ring
  · unfold My; rw [p.ideal.top,p.ideal.bot]
    simp [centralC,centralZ,vec2,sin_pi_div_two_sub,cos_two_mul']
    linarith [sin_sq_add_cos_sq p.X]

lemma rho_d (m : z ∈ times p.X) :
    HasDerivAt (rho p) (-(rho p z) / p.s.x z) z := by
  have j := Ioo_subset_Icc_self (valid m)
  have h := p.s.x_pos j
  convert (p.s.hd_r z j).mul (p.s.hd_x z j) using 1
  all_goals unfold rho;first | rfl | field_simp;ring

lemma ht_d (m : z ∈ times p.X) : HasDerivAt (Ht p) (vel p z) z := by
  have a := Ioo_subset_Icc_self (valid (entry p))
  have j := valid m
  have t := (p.s.hasDerivAt_arcLen (σ:=1) a j).const_add (2*p.X)
  have b := p.s.hasDerivAt_arcLen (σ:=-1) a j
  convert (t.add b).div_const 2 using 1
  all_goals first | rfl | unfold vel StripData.speed;ring

lemma comp0 {f : ℝ → P} {v : P} (h : HasDerivAt f v z) :
    HasDerivAt (fun t => f t 0) (v 0) z := by
  have a := h.inner ℝ (hasDerivAt_const z (vec2 1 0))
  simpa [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,vec2] using a
lemma comp1 {f : ℝ → P} {v : P} (h : HasDerivAt f v z) :
    HasDerivAt (fun t => f t 1) (v 1) z := by
  have a := h.inner ℝ (hasDerivAt_const z (vec2 0 1))
  simpa [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,vec2] using a

lemma mx_d (m : z ∈ times p.X) : HasDerivAt (Mx p) (va p z) z := by
  have j := Ioo_subset_Icc_self (valid m)
  have a := comp0 (p.s.hasDerivAt_rail (σ:=1) (by norm_num) j)
  have b := comp0 (p.s.hasDerivAt_rail (σ:=-1) (by norm_num) j)
  have hv := p.s.c_pos j
  convert (a.add b).div_const 2 using 1 <;> try rfl
  simp [va,vel,StripData.tangent,railTangent,StripData.speed,rot90,eVec,
    sin_add,show sin (arcsin (p.s.x z)) = p.s.x z from p.s.sin_angle j,
    show cos (arcsin (p.s.x z)) = p.s.c z from p.s.cos_angle j]
  field_simp
  linear_combination 2*p.s.r z * sin z * p.s.c_sq j

lemma my_d (m : z ∈ times p.X) : HasDerivAt (My p) (vb p z) z := by
  have j := Ioo_subset_Icc_self (valid m)
  have a := comp1 (p.s.hasDerivAt_rail (σ:=1) (by norm_num) j)
  have b := comp1 (p.s.hasDerivAt_rail (σ:=-1) (by norm_num) j)
  have hv := p.s.c_pos j
  convert (a.add b).div_const 2 using 1 <;> try rfl
  simp [vb,vel,StripData.tangent,railTangent,StripData.speed,rot90,eVec,
    cos_add,show sin (arcsin (p.s.x z)) = p.s.x z from p.s.sin_angle j,
    show cos (arcsin (p.s.x z)) = p.s.c z from p.s.cos_angle j]
  field_simp
  linear_combination -2*p.s.r z * cos z * p.s.c_sq j
end
end DT.Radial21
