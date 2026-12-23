import Limit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
open Filter Topology
namespace DT
noncomputable section
def turn (a b c : P) : ℝ :=
  (b 0-a 0)*(c 1-a 1) - (b 1-a 1)*(c 0-a 0)

variable {x y a b : P}
def Cuts (x y a b : P) :=
  0 < turn x y a ∧ turn x y b < 0 ∧ turn a b x < 0 ∧ 0 < turn a b y

theorem inside_at (ne : x ≠ y) {t : ℝ} (lo : 0 < t) (hi : t < 1) :
    Inside x (along x y t) y := by
  have e : dist x (along x y t) = t*dist x y := by
    rw [dist_eq_norm,dist_eq_norm,show x-along x y t=t • (x-y) by unfold along; module,
      norm_smul,Real.norm_eq_abs,abs_of_pos lo]
  have f : dist (along x y t) y = (1-t)*dist x y := by
    rw [dist_eq_norm,dist_eq_norm,show along x y t-y=(1-t) • (x-y) by unfold along; module,
      norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hi)]
  have d := dist_pos.mpr ne
  exact ⟨(dist_pos.mp (e.symm ▸ mul_pos lo d)).symm,
    dist_pos.mp (f.symm ▸ mul_pos (sub_pos.mpr hi) d),by unfold Between;rw [e,f];ring⟩

theorem cuts_intersect (h : Cuts x y a b) :
    ∃ z, Inside x z y ∧ Inside a z b := by
  obtain ⟨ha,hb,hx,hy⟩ := h
  let D := turn x y a-turn x y b
  have E : D = turn a b y-turn a b x := by unfold D turn;ring
  have pos : 0 < D := by unfold D;linarith
  let t := -turn a b x / D
  let u := turn x y a / D
  have T : 0 < t := div_pos (neg_pos.mpr hx) pos
  have U : 0 < u := div_pos ha pos
  have lt : t < 1 := (div_lt_one pos).mpr (by linarith)
  have lu : u < 1 := (div_lt_one pos).mpr (by unfold D;linarith)
  have nxy : x ≠ y := by intro e;rw [e] at hx;linarith
  have nab : a ≠ b := by intro e;rw [e] at ha;linarith
  refine ⟨_,inside_at nxy T lt,?_⟩
  have eq : along x y t = along a b u := by
    apply PiLp.ext
    intro i
    simp only [along,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,t,u]
    apply mul_left_cancel₀ pos.ne'
    have ht : D*(-turn a b x / D) = -turn a b x := mul_div_cancel₀ _ pos.ne'
    have hu : D*(turn x y a / D) = turn x y a := mul_div_cancel₀ _ pos.ne'
    have geom : D*x i + (-turn a b x)*(y i-x i) =
        D*a i + turn x y a*(b i-a i) := by
      fin_cases i <;> simp [D,turn] <;> ring
    linarith [congrArg (fun v : ℝ => v*(y i-x i)) ht,
      congrArg (fun v : ℝ => v*(b i-a i)) hu]
  rw [eq]
  exact inside_at nab U lu

theorem cuts_forbid {T : Mesh} (e : T.edge x y) (f : T.edge a b) (h : Cuts x y a b) :
    False := by
  obtain ⟨z,z1,z2⟩ := cuts_intersect h
  have hi := h.1
  rcases T.plane e f z z1 z2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp [turn] at hi
  · simp [turn,mul_comm] at hi
#print axioms cuts_forbid
end
end DT
