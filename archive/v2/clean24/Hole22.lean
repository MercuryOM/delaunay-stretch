import Ratio22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Half22
noncomputable section
variable {U X z w a b t P Q : ℝ} {x : ℝ → ℝ}

open DT.Int22
def pocket (z w : ℝ) := z ∈ Icc (-0.2839186:ℝ) (-0.2838966) ∧
  w ∈ Icc (-0.3989923:ℝ) (-0.3989823)

lemma sin_lead : sin (0.712233165885:ℝ) + sin 0.029354365885 ≤ 0.6828788 := by
  have a := Iv.mem_sinMacPos (I:=Iv.ofIntScaled 71223316588500000000)
    (x:=0.712233165885) (by norm_num) (by norm_num [Iv.mem,Iv.ofIntScaled,SR,S])
  have b := Iv.mem_sinMacPos (I:=Iv.ofIntScaled 2935436588500000000)
    (x:=0.029354365885) (by norm_num) (by norm_num [Iv.mem,Iv.ofIntScaled,SR,S])
  have k : ((Iv.ofIntScaled 71223316588500000000).sinMacPos.hi +
      (Iv.ofIntScaled 2935436588500000000).sinMacPos.hi) ≤ 68287880000000000000 := by decide
  have p := add_le_add a.2 b.2
  rw [← add_div,← Int.cast_add] at p
  apply p.trans
  apply (div_le_iff₀ SR_pos).mpr
  apply (Int.cast_le.mpr k).trans
  norm_num [SR,S]
lemma sin_trail : 0.682911 ≤ sin (0.712273165885:ℝ) + sin 0.029362165885 := by
  have a := Iv.mem_sinMacPos (I:=Iv.ofIntScaled 71227316588500000000)
    (x:=0.712273165885) (by norm_num) (by norm_num [Iv.mem,Iv.ofIntScaled,SR,S])
  have b := Iv.mem_sinMacPos (I:=Iv.ofIntScaled 2936216588500000000)
    (x:=0.029362165885) (by norm_num) (by norm_num [Iv.mem,Iv.ofIntScaled,SR,S])
  have k : 68291100000000000000 ≤ ((Iv.ofIntScaled 71227316588500000000).sinMacPos.lo +
      (Iv.ofIntScaled 2936216588500000000).sinMacPos.lo) := by decide
  have p := add_le_add a.1 b.1
  rw [← add_div,← Int.cast_add] at p
  apply le_trans _ p
  apply (le_div_iff₀ SR_pos).mpr
  apply le_trans _ (Int.cast_le.mpr k)
  norm_num [SR,S]

theorem pocket_subset (r : b ≤ π/2) (h : 0 < a) (k : a < b)
    (root : a+sin a=b-sin b) (v : z+w = -(b-a)) (p : pocket z w) : (z,b) ∈ DT.Path19.Q := by
  have d : 0.6828788 < b-a ∧ b-a < 0.682911 := by
    constructor <;> linarith [p.1.1,p.1.2,p.2.1,p.2.2]
  have t : 0.712233165885 ≤ b := by
    by_contra! i
    have y := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_gt_three]) i.le
    have u := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (by linarith [pi_gt_three])
      (show a ≤ 0.029354365885 by linarith [d.1])
    linarith [sin_lead,d.1]
  have t' : b ≤ 0.712273165885 := by
    by_contra! i
    have y := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) r i.le
    have u := sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) (k.le.trans r)
      (show 0.029362165885 ≤ a by linarith [d.2])
    linarith [sin_trail,d.2]
  norm_num [DT.Path19.Q,gBIv,bBIv,GGZ,BBZ,RBOXZ,SR,S]
  constructor <;> constructor <;> linarith [p.1.1,p.1.2]

def Major (U : ℝ) (x : ℝ → ℝ) : Prop :=
  ∀ z ∈ ZDom, ∀ w ∈ ZOutDom, 0 < -(z+w) → -(z+w) ≤ 1.29 →
    ¬pocket z w → e (((z+w)/2)^2) num * land U x w ≤ e (((z+w)/2)^2) denom * enter U x z

theorem exterior_of (v : Branch U X x) (c : Major U x) : Exterior U (profile U x) := by
  intro b a z w _ r h k root angle m n out
  have w1 := d_mem r h k root
  have R := rational_bound r h k root (t:=-(z+w)/2) (by linarith)
  rw [neg_div,neg_sq] at R
  have s := c z m w n (by linarith) (by linarith [w1.2])
    (fun p => out (pocket_subset r h k root angle p))
  apply sub_nonneg.mp
  rw [split_angles root angle]
  exact sub_nonneg.mpr (compare r h k (enter_pos v m) R.1 R.2 s)
#print axioms exterior_of
end
end DT.Half22
