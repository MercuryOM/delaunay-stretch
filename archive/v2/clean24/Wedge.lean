import Corner
namespace DT
noncomputable section

theorem wedge {K : Set P} {p q o w : P} {s t r : ℝ}
    (ho : o ∈ K) (hw : w ∈ K) (hs : 0 < s) (ht : 0 < t)
    (lo : 0.55 * max s t ≤ r) (hi : r ≤ 0.65 * max s t)
    (pq : 0 < turn o p q) (angle : turn o p q ≤ 0.75*s*t)
    (pw : 0.78*s*r ≤ turn o p w) (wq : 0.78*t*r ≤ turn o w q)
    (np : 0.999*s^2 ≤ ‖p-o‖^2) (nq : 0.999*t^2 ≤ ‖q-o‖^2)
    (nw : ‖w-o‖^2 = r^2) : Four K p q := by
  have rs := (mul_le_mul_of_nonneg_left (le_max_left s t) (by norm_num : (0:ℝ) ≤ 0.55)).trans lo
  have rt := (mul_le_mul_of_nonneg_left (le_max_right s t) (by norm_num : (0:ℝ) ≤ 0.55)).trans lo
  have hr : 0 < r := by linarith
  have sum := hi.trans (mul_le_mul_of_nonneg_left (max_le (by linarith : s ≤ s+t)
    (by linarith : t ≤ s+t)) (by norm_num))
  have tri : turn p q w=turn o p q-turn o p w-turn o w q := by unfold turn;ring
  refine ⟨o,ho,w,hw,by rwa [show turn p q o = turn o p q by unfold turn;ring],?_,?_⟩
  · linarith only [tri,angle,pw,wq,mul_le_mul_of_nonneg_left rs ht.le,
      mul_le_mul_of_nonneg_left rt hs.le,mul_pos hs ht]
  · have cyc : inc p q o w = inc o p q w := by unfold inc turn;ring
    rw [cyc,translated_inc,nw,show turn o q w= -turn o w q by unfold turn;ring]
    have A := mul_le_mul pw nq (by positivity) (by linarith [show 0 < 0.78*s*r by positivity])
    have B := mul_le_mul wq np (by positivity) (by linarith [show 0 < 0.78*t*r by positivity])
    have h := mul_le_mul_of_nonneg_right sum (show 0 ≤ s*t*r by positivity)
    linarith only [A,B,h,mul_le_mul_of_nonneg_right angle (sq_nonneg r),
      show 0 < s*t*r*(s+t) by positivity]
open Filter Topology
theorem pick_guard {w m : ℝ} (pos : 0 < m) (first : 0.55*m ≤ w) :
    ∃ i : ℕ, 0.55*m ≤ w*(1/1.18:ℝ)^i ∧ w*(1/1.18:ℝ)^i ≤ 0.65*m := by
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/1.18) (by norm_num)
  have conv : Tendsto (fun i : ℕ => w*(1/1.18:ℝ)^i) atTop (𝓝 0) := by
    simpa using lim.const_mul w
  have ex : ∃ i : ℕ, w*(1/1.18:ℝ)^i ≤ 0.65*m :=
    (conv.eventually_le_const (by linarith : 0 < 0.65*m)).exists
  refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
  cases h : Nat.find ex with
  | zero => simpa using first
  | succ i =>
    have b : 0.65*m < w*(1/1.18:ℝ)^i := lt_of_not_ge (Nat.find_min ex (show i < Nat.find ex by omega))
    rw [pow_succ];linarith
#print axioms pick_guard
#print axioms wedge
end
end DT
