import Polys22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Mixed22
noncomputable section
variable {U X z w a b t P Q : ℝ} {x : ℝ → ℝ}

open DT.Half22 DT.Int22 DT.Path22

open DT.Lean17J.Data DT.Lean20J.Iv
def u0 : ℝ := (nU:ℝ)/dU
def s0 (h : ℝ) := u0 * DT.Lean20J.Iv.sinPS 5 h
def c0 (h : ℝ) := u0 * DT.Lean20J.Iv.cosPS 5 h
def block (h v : ℝ) := 1.000021 + s0 h + (1-v)*nominal h v
def value (h v q : ℝ) := (1+v)*(block h v + q*c0 h)
def first (h v : ℝ) := mid h - (1+v)*block h v
def slope (h v : ℝ) := 4.7104 + 4.86*h - (1+v)*c0 h
def next0 (h v : ℝ) := lin h - (1+v)*block h v
def next1 (h v : ℝ) := 2.1 - (1+v)*c0 h
lemma big_pos : (0:ℝ)<big := by norm_num [big,den,mulC,profDen,fac,dU,J]
lemma m_poly (p : L) (h v : ℝ) : mEval h v (poly p) = big*(e h p/1000000) := by
  rw [poly,m_scale,m_liftX]
  unfold big multip mulC;push_cast;ring
lemma m_trig (p : L) (h v : ℝ) : mEval h v (trig p) = big*(u0*(e h p/fac)) := by
  rw [trig,m_scale,m_liftX]
  unfold big mulC u0
  push_cast
  field_simp [show (fac:ℝ) ≠ 0 by norm_num [fac],show (dU:ℝ)≠0 by norm_num [dU]]

lemma m_s (h v : ℝ) : mEval h v (trig si) = big*s0 h := by
  rw [m_trig,s0]
  congr 2
  norm_num [e,ev,ofZ,si,fac,DT.Lean20J.Iv.sinPS,Nat.factorial]
  ring
lemma m_c (h v : ℝ) : mEval h v (trig co) = big*c0 h := by
  rw [m_trig,c0]
  congr 2
  norm_num [e,ev,ofZ,co,fac,DT.Lean20J.Iv.cosPS,Nat.factorial]
  ring
lemma ep (v : ℝ) : e v [1,1] = 1+v := by simp [e,ev,ofZ]
lemma en (v : ℝ) : e v [1,-1] = 1-v := by simp [e,ev,ofZ,sub_eq_add_neg]
lemma m_base (h v : ℝ) : mEval h v core = big*block h v := by
  rw [core,mPlus,mPlus,m_poly,m_s,m_ytimes,m_scale,base_eq,e_c,en]
  unfold big block;push_cast;ring
lemma m_f0 (h v : ℝ) : mEval h v f0 = big*((1+v)*block h v) := by
  rw [f0,m_ytimes,ep,m_base];ring
lemma m_f1 (h v : ℝ) : mEval h v f1 = big*((1+v)*c0 h) := by
  rw [f1,m_ytimes,ep,m_c];ring
lemma m_ff (h v : ℝ) : mEval h v ff = -big*(0.068+block h v) := by
  rw [ff,m_scale,mPlus,m_poly,e_c,m_base];push_cast;ring
lemma m_first (h v : ℝ) : mEval h v m0 = big*first h v := by
  rw [m0,msub_eval,m_f0,m_poly];norm_num [first,mid,e,ev,ofZ];ring
lemma m_slope (h v : ℝ) : mEval h v m1 = big*slope h v := by
  rw [m1,msub_eval,m_f1,m_poly];norm_num [slope,e,ev,ofZ];ring
lemma m_next0 (h v : ℝ) : mEval h v r0 = big*next0 h v := by
  rw [r0,msub_eval,m_f0,m_poly];norm_num [next0,lin,e,ev,ofZ];ring
lemma m_next1 (h v : ℝ) : mEval h v r1 = big*next1 h v := by
  rw [r1,msub_eval,m_f1,m_poly,e_c,next1];push_cast;ring
lemma m_loss (h v : ℝ) :
    mEval h v loss = 100*(big:ℝ)^2*(9.72*first h v - (slope h v)^2) := by
  rw [loss,msub_eval,m_scale,m_scale,m_mul,m_first,m_slope]
  push_cast;ring
lemma m_endpoint (b : Bool) (h v : ℝ) :
    mEval h v (endpoint b) = 1000*(big:ℝ)*(next0 h v + (if b then 0.042 else -0.042)*next1 h v) := by
  rw [endpoint,mPlus,m_scale,m_scale,m_next0,m_next1]
  cases b <;> norm_num <;> ring

#print axioms m_loss
end
end DT.Mixed22
