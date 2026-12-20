import Data22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Path22
noncomputable section
variable {U X z w a b t P Q : ℝ} {x : ℝ → ℝ}

open DT.Int22


def arc (d : Bool) (a b : ℝ) : Set ℝ := if d then Icc a b else Icc b a
def stride (d : Bool) (i : ℕ) : ℝ := -0.74 + (if d then 0.02 else -0.02)*i
def dest (d : Bool) (i : ℕ) := stride d i + (if d then W else -W)
def init (d : Bool) (X : ℝ) : ℕ → ℝ
  | 0 => -X
  | i+1 => dest d i
def view (d : Bool) (X : ℝ) (i : ℕ) := arc d (init d X i) (dest d i)
def Witness (U : ℝ) (x : ℝ → ℝ) (z : ℝ) := ∃ t ∈ book, Closed U x z t

variable {d : Bool} {i : ℕ} {s : SegCert} {c : Tile}
lemma index_eq (h : run d i = true) : mid (row d i).s = stride d i := by
  simp only [run,Bool.and_eq_true,beq_iff_eq] at h
  rw [mid,h.1.1.1.2]
  cases d <;> norm_num [wz,SR,S,stride] <;> ring
lemma zone (b : Branch U X x) (t : run d i = true) (m : z ∈ view d X i) :
    inside (row d i).s z := by
  rw [inside,index_eq t,abs_le,W_eq]
  cases i with
  | zero =>
    have a := dottie_X_tight b.a.hx b.a.eq
    norm_num [Iv.mem,XIv,XLoZ,XHiZ,SR,S] at a
    cases d <;> norm_num [view,arc,dest,init,stride,W_eq] at m ⊢ <;>
      constructor <;> linarith [a.1,a.2,m.1,m.2]
  | succ j =>
    cases d <;> norm_num [view,arc,dest,init,stride,W_eq] at m ⊢ <;>
      constructor <;> linarith [m.1,m.2]
lemma dest_mem (b : Branch U X x) (d : Bool) (i : ℕ) : dest d i ∈ view d X i := by
  cases i with
  | zero =>
    have a := dottie_X_tight b.a.hx b.a.eq
    norm_num [Iv.mem,XIv,XLoZ,XHiZ,SR,S] at a
    cases d <;> norm_num [view,arc,dest,init,stride,W_eq] <;> linarith [a.1,a.2]
  | succ j =>
    cases d <;> norm_num [view,arc,dest,init,stride,W_eq] <;> linarith

lemma initial_diff (b : Branch U X x) (t : run d i = true) :
    (startIv d i (row d i).s).mem (init d X i - mid (row d i).s) := by
  cases i with
  | zero => exact Iv.mem_sub (Iv.mem_neg (dottie_X_tight b.a.hx b.a.eq)) (Iv.mem_ofIntScaled _)
  | succ i =>
    rw [index_eq t]
    cases d <;> norm_num [startIv,tailIv,Iv.mem,Iv.ofIntScaled,init,dest,stride,W_eq,wz,SR,S] <;>
      constructor <;> linarith

lemma iv_step (b : Branch U X x) (t : run d i = true)
    (f : (input d i).mem (x (init d X i))) : enc (row d i).s x (init d X i) := by
  have y := initial_diff b t
  have l := mem_evalZIv (row d i).s.pLo _ y
  have r := mem_evalZIv (row d i).s.pHi _ y
  simp only [run,Bool.and_eq_true,decide_eq_true_eq] at t
  exact ⟨l.2.trans ((div_le_div_of_nonneg_right (Int.cast_le.mpr t.1.1.2) SR_pos.le).trans f.1),
    f.2.trans ((div_le_div_of_nonneg_right (Int.cast_le.mpr t.1.2) SR_pos.le).trans r.1)⟩

lemma output_iv (t : run d i = true) (m : enc (row d i).s x (dest d i)) :
    (input d (i+1)).mem (x (init d X (i+1))) := by
  have v : (tailIv d).mem (dest d i - mid (row d i).s) := by
    rw [index_eq t,dest,add_sub_cancel_left]
    cases d
    · simpa [tailIv,W,neg_div] using Iv.mem_ofIntScaled (-wz)
    · exact Iv.mem_ofIntScaled _
  exact ⟨(mem_evalZIv (row d i).s.pLo _ v).1.trans m.1,
    m.2.trans (mem_evalZIv (row d i).s.pHi _ v).2⟩
end
end DT.Path22
