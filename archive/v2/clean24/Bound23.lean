import Bits23
open Real Set DT.Lean19J
namespace DT.Lanes23

variable {x : ℕ} {a : Fin 3}
lemma small : low < twoPowW := by decide
lemma valid_fits (h : valid x = true) : fits x := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  intro p
  by_cases q : p < totalLanes
  · have k := congrArg (fun z => getLane z p) h.2
    rw [getLane_and,lowMask,getLane_const_mul_oneMask small,if_pos q,
      low,twoPowB1,Nat.and_two_pow_sub_one_eq_mod] at k
    rw [← k];exact Nat.mod_lt _ (by positivity)
  rw [getLane_zero_of_lt h.1 (le_of_not_gt q)]
  decide

lemma sign_ok (h : ((x &&& signMask) == signMask) = true) :
    ∀ i j k, 0 ≤ decode x i j k := by
  intro i j k
  have y := beq_iff_eq.mp h
  have hl := congrArg (fun z => getLane z (idx i j k)) y
  have m : idx i j k < totalLanes := by unfold idx totalLanes;omega
  rw [getLane_and,signMask,getLane_const_mul_oneMask (by decide : B < twoPowW),if_pos m] at hl
  have e := congrArg (fun w => w.testBit bBits) hl
  simp only [Nat.testBit_and,B,Nat.testBit_two_pow_self,Bool.and_true] at e
  have v : B ≤ getLane x (idx i j k) := by
    by_contra! k0
    rw [Nat.testBit_lt_two_pow k0] at e
    contradiction
  exact sub_nonneg.mpr (Int.ofNat_le.mpr v)

lemma dim_pos (a : Fin 3) : 0 < dim a := by fin_cases a <;>decide
lemma dim_le (a : Fin 3) : dim a ≤ 25 := by fin_cases a <;>decide
lemma gap_pos (a : Fin 3) : 0 < gap a := by fin_cases a <;>decide
lemma room {s : ℕ} (h : s < dim a) : bBits+1+s < W := by
  unfold W bBits;have := dim_le a;omega

lemma bounded (hx : fits x) {s : ℕ} (hs : s < dim a) (p : ℕ) :
    getLane (accumulate a x s) p < 2^(bBits+1+s) := by
  induction s generalizing p with
  | zero => exact hx p
  | succ n ih =>
    have m : n < dim a := by omega
    have le : ∀ q, getLane (accumulate a x n) q +
        getLane (accumulate a x n >>> stride a) q < 2^(bBits+1+(n+1)) := by
      intro q
      rw [stride,getLane_shr_mul,← Nat.add_assoc,pow_succ]
      have := ih m q
      have := ih m (q+gap a)
      omega
    rw [accumulate,getLane_add (fun q => (le q).trans
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (room hs)))]
    exact le p

lemma accum_add (hx : fits x) {s : ℕ} (hs : s+1 < dim a) (p : ℕ) :
    getLane (accumulate a x (s+1)) p =
      getLane (accumulate a x s) p + getLane (accumulate a x s) (p+gap a) := by
  rw [accumulate,getLane_add,stride,getLane_shr_mul]
  intro q
  rw [stride,getLane_shr_mul]
  have m : s < dim a := by omega
  have g := bounded hx m q
  have e := bounded hx m (q+gap a)
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) (room hs).le)
  rw [← Nat.add_assoc,pow_succ];omega

lemma round_lane {r : ℕ} (hr : r < dim a) (p : ℕ)
    (g : getLane x p < 2^(bBits+1+r)) :
    getLane (x >>> r) p &&& low = getLane x p / 2^r := by
  rw [low,twoPowB1,Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases u : b < bBits+1
  · have l : b+r < W := by have := room hr;omega
    have j : b < W := by omega
    simp only [Nat.testBit_mod_two_pow,u,decide_true,Bool.true_and,testBit_getLane _ _ _ j,
      Nat.testBit_div_two_pow,Nat.testBit_shiftRight]
    rw [testBit_getLane _ _ _ l]
    congr 1;omega
  have e : getLane x p / 2^r < 2^(bBits+1) :=
    (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rwa [← pow_add])
  simp only [Nat.testBit_mod_two_pow,u,decide_false,Bool.false_and]
  exact (Nat.testBit_lt_two_pow (e.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt u)))).symm

end DT.Lanes23
