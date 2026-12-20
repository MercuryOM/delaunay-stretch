import Velocity25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open Filter Topology
open DT.Lean15G

variable {lo hi t : ℝ} {f : ℝ → P} {K : Set P} {d : P}
lemma support_slope (h : HasDerivAt f d t) (m : t ∈ Icc lo hi)
    (r : ∀ w ∈ Icc lo hi, f w ∈ K) (u : ℝ) (w : u ∈ Icc lo hi)
    {y v : P} {s : ℝ} (hs : Support K (f t) y s v) :
    0 ≤ (u-t)*(-2*⟪beam (f t) v s,d⟫) := by
  have j : IsMinOn (fun x => val s v (f x)) (Icc lo hi) t :=
    fun x hx => hs.2.2.2 (f x) (r _ hx)
  have i := (h.norm_sq.const_mul s).sub (((hasDerivAt_const t v).inner ℝ h).const_mul 2)
  have c : u-t ∈ posTangentConeAt (Icc lo hi) t :=
    sub_mem_posTangentConeAt_of_segment_subset ((convex_Icc lo hi).segment_subset m w)
  have z := j.isLocalMinOn.hasFDerivWithinAt_nonneg i.hasFDerivAt.hasFDerivWithinAt c
  simp only [inner_zero_left,add_zero] at z
  change 0 ≤ (u-t)*(s*(2*⟪f t,d⟫)-2*⟪v,d⟫) at z
  rw [beam,inner_sub_left,real_inner_smul_left]
  linarith only [z]
lemma wind_back (h : HasDerivAt f d t) (m : t ∈ Icc lo hi)
    (r : ∀ w ∈ Icc lo hi, f w ∈ K) (z : lo < t) :
    Wind K (f t) d 0 := by
  intro y s v hs
  have l := support_slope h m r lo ⟨le_refl _,m.1.trans m.2⟩ hs
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr z)
  linarith only [l]
lemma wind_forth (h : HasDerivAt f d t) (m : t ∈ Icc lo hi)
    (r : ∀ w ∈ Icc lo hi, f w ∈ K) (z : t < hi) :
    Wind K (f t) (-d) 0 := by
  intro y s v hs
  have l := support_slope h m r hi ⟨m.1.trans m.2,le_refl _⟩ hs
  rw [inner_neg_right]
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr z)
  linarith only [l]

lemma Wind.scale0 {x : P} {b : ℝ} (h : 0 < b) (m : Wind K x (b • d) 0) :
    Wind K x d 0 := Wind.shrink h (by rw [mul_zero];exact m)
def Reg (f : ℝ → P) (t : ℝ) (d : P) := ∃ b > (0:ℝ), HasDerivAt f (b • d) t
lemma Reg.dup (e : Reg f t d) (p : Plan) (j : ℕ) :
    Reg (fun a => simIter p.E p.k j (f a)) t (simIterDir j d) := by
  obtain ⟨b,h,z⟩ := e
  refine ⟨p.k^j * b,mul_pos (pow_pos p.ideal.k.1 j) h,?_⟩
  have v := hasDerivAt_simIter_comp p.E p.k j z
  rw [show simIterDir j (b • d) = b • simIterDir j d by
        unfold simIterDir;split <;> first |rfl|exact Lean13E.conjY_smul b d,← mul_smul] at v
  exact v

lemma Reg.wind (e : Reg f t d) (m : t ∈ Icc lo hi)
    (r : ∀ w ∈ Icc lo hi, f w ∈ K) (back : Bool)
    (z : if back then lo < t else t < hi) :
    Wind K (f t) (if back then d else -d) 0 := by
  obtain ⟨b,h,k⟩ := e
  apply Wind.scale0 h
  cases back
  · rw [ite_cond_eq_false _ _ (by decide),smul_neg];exact wind_forth k m r z
  exact wind_back k m r z

def flipP (n : ℕ) (q : PBox) : PBox := if n % 2 = 0 then q else (q.1,q.2.neg)
def signP (back : Bool) (q : PBox) : PBox := if back then q else (q.1.neg,q.2.neg)
lemma flipP_ok (n : ℕ) {q : PBox} (m : q.mem d) : (flipP n q).mem (simIterDir n d) := by
  unfold flipP simIterDir
  split
  · exact m
  · simp only [PBox.mem,conjY_apply_zero,conjY_apply_one];exact ⟨m.1,Iv.mem_neg m.2⟩
lemma signP_ok (b : Bool) {q : PBox} (m : q.mem d) :
    (signP b q).mem (if b then d else -d) := by
  cases b
  · exact ⟨Iv.mem_neg m.1,Iv.mem_neg m.2⟩
  exact m
#print axioms Reg.wind

end DT.Tiles25

