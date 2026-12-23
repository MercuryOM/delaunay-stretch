import Hits22
import Evaluation22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Mixed22
noncomputable section
variable {U X z w a b t P Q : ℝ} {x : ℝ → ℝ}

open DT.Half22 DT.Int22 DT.Path22

variable {h v q : ℝ}

lemma full_cover (t : v ∈ Icc (-1:ℝ) 1) : cover (-10000000) 10000000 gridD v := by
  norm_num [cover,gridD]
  constructor <;>linarith [t.1,t.2]

lemma far_sign (g : h ∈ Icc (-1.571:ℝ) (-0.84)) (t : v ∈ Icc (-1:ℝ) 1) :
    0.068+block h v ≤ 0 := by
  have k := cert_ok (z:=h) hit0 (by
    norm_num [cover,gridD]
    constructor <;>linarith [g.1,g.2]) (full_cover t)
  rw [m_ff,neg_mul,neg_nonneg] at k
  exact nonpos_of_mul_nonpos_right k big_pos

lemma mid_sign (g : h ∈ Icc (-0.84:ℝ) (-0.46)) (t : v ∈ Icc (-1:ℝ) 1) :
    value h v q ≤ mid (h+q) := by
  have k := cert_ok (z:=h) hit1 (by
    norm_num [cover,gridD]
    constructor <;>linarith [g.1,g.2]) (full_cover t)
  rw [m_loss] at k
  have p := nonneg_of_mul_nonneg_right k (mul_pos (by norm_num : (0:ℝ)<100) (sq_pos_of_pos big_pos))
  have u := add_nonneg p (sq_nonneg (slope h v + 4.86*q))
  unfold slope first mid at u
  unfold value mid
  linarith only [u]

lemma lin_sign (g : h ∈ Icc (-0.46:ℝ) 0.46) (t : v ∈ Icc (-1:ℝ) 0.24)
    (m : q ∈ QDom) : value h v q ≤ lin (h+q) := by
  have x : cover (-4600000) 4600000 gridD h := by
    norm_num [cover,gridD];constructor <;>linarith [g.1,g.2]
  have y : cover (-10000000) 2400000 gridD v := by
    norm_num [cover,gridD];constructor <;>linarith [t.1,t.2]
  have d := cert_ok hit2 x y
  have e := cert_ok hit3 x y
  rw [m_endpoint] at d e
  have p := mul_pos (by norm_num : (0:ℝ)<1000) big_pos
  have l : 0 ≤ next0 h v + (-0.042)*next1 h v := nonneg_of_mul_nonneg_right d p
  have r : 0 ≤ next0 h v + (0.042)*next1 h v := nonneg_of_mul_nonneg_right e p
  unfold QDom qMax at m
  have c : 0 ≤ next0 h v + q*next1 h v := by
    rcases le_total 0 (next1 h v) with s|s
    · exact l.trans (add_le_add_right (mul_le_mul_of_nonneg_right (by linarith [m.1]) s) _)
    exact r.trans (add_le_add_right (mul_le_mul_of_nonpos_right (by linarith [m.2]) s) _)
  unfold next0 next1 lin at c
  unfold value lin
  linarith only [c]

lemma left_side {r : Zone} (v : Branch U X x) (m : z ∈ ZDom)
    (a : allowed z w) (h : useful r w) (t : ∀ p ∈ inList, condition p r) :
    e (((z+w)/2)^2) num * evalZ r.v w ≤ e (((z+w)/2)^2) denom * enter U x z := by
  obtain ⟨p,k,n,b⟩ := enter_in v m
  have s := t p k z w n h a
  have g := all_ok_true
  simp only [all_ok,Bool.and_eq_true] at g
  have hi : ((z+w)/2)^2 < 0.417 := by
    have q : |(z+w)/2| ≤ 0.645 := abs_le.mpr ⟨by linarith [a.2],by linarith [a.1]⟩
    nlinarith [sq_abs ((z+w)/2), abs_nonneg ((z+w)/2)]
  have nq := positivity_on g.1.1.2 (sq_nonneg _) hi
  rw [e_minus,e_c] at nq
  rw [scale_eq] at b ⊢
  have t1 := div_le_div_of_nonneg_right s SR_pos.le
  rw [mul_div_assoc,mul_div_assoc] at t1
  exact t1.trans (mul_le_mul_of_nonneg_left b (by push_cast at nq;linarith only [nq]))
#print axioms mid_sign
#print axioms lin_sign
#print axioms left_side
end
end DT.Mixed22
