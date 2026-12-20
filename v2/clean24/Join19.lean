import Endpoints
import Lean19B
import Lean19A
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section

def boxI := Icc (-891 / 1000 : ℝ) (592/1000)
def P1 (U : ℝ) (K0 : ℝ → ℝ) :=
  ∀ a b z w : ℝ, 0 ≤ a → a ≤ b → b ≤ π/2 → z ∈ boxI → w ∈ boxI →
    z+sin a = w+sin b → F_0 U K0 a z ≤ F_0 U K0 b w
structure Edges (U : ℝ) (K0 : ℝ → ℝ) : Prop where
  one : ∀ y ∈ YDom, ∀ q ∈ QDom, B_prof U 0 gLo y ≤ D_q U K0 q gLo y
  two : ∀ y ∈ YDom, ∀ q ∈ QDom, B_prof U 0 gHi y ≤ D_q U K0 q gHi y
  three : ∀ g ∈ GDom, ∀ q ∈ QDom, B_prof U (max 0 (θLo-g)) g yLo ≤ D_q U K0 q g yLo

theorem edge_eq {U a g y : ℝ} {K0 : ℝ → ℝ} (e : Edges U K0) (box : DerivativeBox)
    (ha : a ∈ Icc 0 (π/2)) (hg : g ∈ GDom) (hy : y ∈ YDom)
    (boundary : g=gLo ∨ g=gHi ∨ y=yLo) :
    K_pw U K0 a g y = B_prof U a g y := by
  have r : g ∈ Ioo (-(π/2)) (π/2) := by
    unfold GDom gLo gHi at hg
    constructor <;> linarith [Real.two_le_pi,hg.1,hg.2]
  have y' : y ∈ Icc (-1:ℝ) 1 := ⟨by unfold YDom yLo at hy;linarith [hy.1],hy.2⟩
  have d := outer_anti box U g r
  rcases boundary with rfl|rfl|rfl
  · exact K_pw_eq_B_on_gLo_seam ha.1 ha.2 (d 0 a le_rfl ha.1 ha.2 y y') (e.one y hy)
  · exact K_pw_eq_B_on_gHi_seam ha.1 ha.2 (d 0 a le_rfl ha.1 ha.2 y y') (e.two y hy)
  exact K_pw_eq_B_on_yLo_seam ha.1 ha.2 (fun x u v => d x a u v ha.2 _ y') (e.three g hg)

def margin (θ Z t : ℝ) :=
  min (min (phase θ t-gLo) (gHi-phase θ t))
    (Z - cos t * sin (phase θ t) - yLo*(sin t*cos (phase θ t)))
lemma margin_eq (θ Z t : ℝ) :
    margin θ Z t = min (min (phase θ t-gLo) (gHi-phase θ t))
      (Z - cos t * sin (phase θ t) - yLo*(sin t*cos (phase θ t))) := rfl

lemma seam_cross {θ Z a b : ℝ} (arc : goodArc θ Z a b) (bhi : b ≤ π/2)
    (left : ¬ enableRegion a (phase θ a) (ht θ Z a))
    (right : enableRegion b (phase θ b) (ht θ Z b)) :
    ∃ t ∈ Icc a b, ∃ y ∈ YDom, enableRegion t (phase θ t) y ∧
       (phase θ t = gLo ∨ phase θ t = gHi ∨ y=yLo) ∧
       Z_inv t (phase θ t) y = Z ∧ (t = 0 ∨ ht θ Z t = y) := by
  have f (x : ℝ) (m : x ∈ Icc a b) :
      margin θ Z x = min (min (phase θ x-gLo) (gHi-phase θ x))
      ((ht θ Z x-yLo)*(sin x*cos (phase θ x))) := by
    have eq := (inv arc m).1
    unfold Z_inv at eq
    unfold margin
    congr 1
    linarith
  have ph (x : ℝ) : θLo ≤ phase θ x + sin x := by
    have a := right.2.2.2
    unfold phase at *;linarith
  have l : margin θ Z a ≤ 0 := by
    rw [f a ⟨le_rfl,arc.2.1.le⟩]
    by_contra! h
    rw [lt_min_iff,lt_min_iff] at h
    have d := mul_nonneg (sin_nonneg_of_nonneg_of_le_pi arc.1 (arc.2.1.le.trans arc.2.2.1))
      (cos_pos_ends arc ⟨le_rfl,arc.2.1.le⟩).le
    exact left ⟨(sub_pos.mp h.1.1).le,(sub_pos.mp h.1.2).le,
      (sub_pos.mp (pos_of_mul_pos_left h.2 d)).le,ph a⟩
  have r : 0 ≤ margin θ Z b := by
    rw [f b ⟨arc.2.1.le,le_rfl⟩,le_min_iff,le_min_iff]
    exact ⟨⟨sub_nonneg.mpr right.1,sub_nonneg.mpr right.2.1⟩,
      mul_nonneg (sub_nonneg.mpr right.2.2.1)
      (mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (arc.1.trans arc.2.1.le) arc.2.2.1)
        (cos_pos_ends arc ⟨arc.2.1.le,le_rfl⟩).le)⟩
  have c : Continuous (margin θ Z) := by unfold margin phase;fun_prop
  obtain ⟨t,m,e⟩ := intermediate_value_Icc arc.2.1.le c.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨l,r⟩)
  rw [f t m] at e
  have s := e.ge
  rw [le_min_iff,le_min_iff] at s
  have lo := sub_nonneg.mp s.1.1
  have hi := sub_nonneg.mp s.1.2
  have u := (inv arc m).1
  by_cases z : t=0
  · refine ⟨t,m,yLo,⟨le_rfl,by norm_num [yLo]⟩,⟨lo,hi,le_rfl,ph t⟩,.inr (.inr rfl),?_,.inl z⟩
    simpa [Z_inv,z] using u
  have d := mul_pos (sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne (arc.1.trans m.1) (Ne.symm z))
    (by linarith [m.2,Real.pi_pos])) (cos_pos_ends arc m)
  have y := sub_nonneg.mp (nonneg_of_mul_nonneg_left s.2 d)
  refine ⟨t,m,ht θ Z t,⟨y,(abs_le.mp (inv arc m).2).2⟩,⟨lo,hi,y,ph t⟩,?_,u,.inr rfl⟩
  by_contra! h
  have g := mul_pos (sub_pos.mpr (lt_of_le_of_ne y h.2.2.symm)) d
  exact (lt_irrefl (0:ℝ)) (lt_of_lt_of_eq (lt_min (lt_min (sub_pos.mpr (lo.lt_of_ne h.1.symm))
    (sub_pos.mpr (hi.lt_of_ne h.2.1))) g) e)
#print axioms seam_cross

end
end DT.Path19

