import Fan25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open Filter Topology
noncomputable section
set_option maxHeartbeats 1600000
def cr (d w : P) : ℝ := d 0*w 1-d 1*w 0
def beam (x v : P) (s : ℝ) := v-s • x
def Wind (K : Set P) (x d : P) (r : ℝ) : Prop :=
  ∀ ⦃y s v⦄, Support K x y s v → 0 ≤ s*r + 2*⟪beam x v s,d⟫

variable {K : Set P} {x y z d v : P} {s r : ℝ}
lemma wind_eq (s : ℝ) (v x z : P) :
    val s v z - val s v x = s*‖x-z‖^2 + 2*⟪beam x v s,x-z⟫ := by
  simp only [val,beam,inner_sub_left,inner_sub_right,real_inner_smul_left,norm_sub_sq_real,
    real_inner_self_eq_norm_sq]
  ring
lemma wind_point (h : z ∈ K) (x : P) : Wind K x (x-z) (‖x-z‖^2) := by
  intro y s v m
  rw [← wind_eq]
  exact sub_nonneg.mpr (m.2.2.2 _ h)

lemma Wind.shrink {l : ℝ} (h : 0 < l)
    (u : Wind K x (l • d) (l*r)) : Wind K x d r := by
  intro y s v m
  have i := u m
  rw [real_inner_smul_right] at i
  apply nonneg_of_mul_nonneg_right _ h
  linarith only [i]
lemma wind_neighbor {l : ℝ} (h : 0 < l) (e : x-z = l • d) (k : ‖d‖ = 1)
    (u : z ∈ K) : Wind K x d l := by
  have m : Wind K x (x-z) (‖x-z‖^2) := wind_point u x
  rw [e,norm_smul,k,mul_one,Real.norm_eq_abs,abs_of_pos h,sq] at m
  exact Wind.shrink h m
lemma wind_tangent (m : Tangent K x d) : Wind K x d 0 := by
  intro y s v h
  rw [beam,inner_sub_left,real_inner_smul_left,support_tangent h m]
  simp
lemma wind_tangent_neg (m : Tangent K x d) : Wind K x (-d) 0 := by
  intro y s v h
  rw [inner_neg_right,beam,inner_sub_left,real_inner_smul_left,support_tangent h m]
  simp

def Admit (x y : P) (s : ℝ) (v : P) (f c : ℝ) :=
  (x = y → f = 0) ∧
    0 ≤ s * ‖y-x‖^2 * c + 2 * cr (beam x v s) (y-x) * f

lemma planar (u d w : P) :
    ⟪u,d⟫ * ‖w‖^2 = ⟪u,w⟫ * ⟪d,w⟫ + cr u w * cr d w := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [dot2,cr];ring

lemma tie_inner (h : Support K x y s v) :
    2*⟪beam x v s,y-x⟫ = s*‖y-x‖^2 := by
  have k := wind_eq s v x y
  rw [h.2.2.1,sub_self,norm_sub_rev x y,← neg_sub y x,inner_neg_right] at k
  linarith only [k]

lemma Wind.left (m : Wind K x d r) (h : Support K x y s v) :
    Admit x y s v (cr d (y-x)) (⟪d,y-x⟫ + r) := by
  refine ⟨fun k => by simp [k,cr],?_⟩
  have e := mul_nonneg (m h) (sq_nonneg ‖y-x‖)
  have i := planar (beam x v s) d (y-x)
  have a := congrArg (fun z : ℝ => z*⟪d,y-x⟫) (tie_inner h)
  linarith only [e,i,a]

lemma Wind.right (m : Wind K y d r) (h : Support K x y s v) :
    Admit x y s v (cr d (y-x)) (⟪d,x-y⟫ + r) := by
  have a := m.left (support_swap h)
  have i : cr (beam y v s) (x-y) = -(cr (beam x v s) (y-x)) := by
    simp only [cr,beam,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul];ring
  have j : cr d (x-y) = -(cr d (y-x)) := by
    simp only [cr,PiLp.sub_apply];ring
  -- The orientation seen from y is reversed for a right witness.
  have h₀ := a.2
  rw [norm_sub_rev x y,i,j] at h₀
  exact ⟨fun k => by simp [k,cr],by linarith only [h₀]⟩

lemma Admit.excludes {f c g e : ℝ} (h : Support K x y s v)
    (l : Admit x y s v f c) (u : Admit x y s v g e)
    (a : 0 < f) (b : g < 0) (t : f*e-g*c < 0) : False := by
  have ne : y-x ≠ 0 := sub_ne_zero.mpr (fun z => a.ne' (l.1 z.symm))
  have l₁ := l.2
  have l₂ := u.2
  rcases h.1.eq_or_lt with hs|hs
  · subst s
    simp only [zero_mul,zero_add,beam,zero_smul,sub_zero] at l₁ l₂
    have zero : cr v (y-x) = 0 := by
      rcases lt_trichotomy (cr v (y-x)) 0 with g|g|g
      · exact False.elim ((mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) g) a).not_ge l₁)
      · exact g
      · exact False.elim ((mul_neg_of_pos_of_neg (mul_pos (by norm_num) g) b).not_ge l₂)
    have w := tie_inner h
    simp only [beam,zero_smul,sub_zero,zero_mul] at w
    have vi : ⟪v,y-x⟫ = 0 := by linarith
    have p := planar v v (y-x)
    rw [vi,zero,real_inner_self_eq_norm_sq] at p
    have q : ‖v‖ = 1 := by simpa using h.2.1
    rw [q] at p
    nlinarith only [p,sq_pos_of_pos (norm_pos_iff.mpr ne)]
  · have m := mul_neg_of_pos_of_neg (mul_pos hs (sq_pos_of_pos (norm_pos_iff.mpr ne))) t
    linarith only [m,mul_nonneg a.le l₂,mul_nonpos_of_nonpos_of_nonneg b.le l₁]
#print axioms Admit.excludes
end

end DT.Tiles25

