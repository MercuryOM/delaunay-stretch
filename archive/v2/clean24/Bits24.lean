import Wire24
open DT.Lean19J
namespace DT.Lanes24
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
lemma twoPowW_pos : 0 < twoPowW := by unfold twoPowW; positivity
lemma twoPowW_gt_one : 1 < twoPowW := by
  unfold twoPowW W; exact Nat.one_lt_two_pow (by decide)
lemma laneMask_pos : 0 < laneMask := by
  have := twoPowW_gt_one; unfold laneMask twoPowW at *; omega
lemma laneMask_ne_zero : (0 : ℕ) ≠ laneMask := by
  have := laneMask_pos; omega
lemma B_lt_twoPowW : B < twoPowW := by
  unfold B twoPowW bBits W; exact Nat.pow_lt_pow_right (by decide) (by decide)
lemma twoPowB1_lt_twoPowW : twoPowB1 < twoPowW := by
  unfold twoPowB1 twoPowW bBits W; exact Nat.pow_lt_pow_right (by decide) (by decide)
lemma laneMask_lt_twoPowW : laneMask < twoPowW := by
  have := twoPowW_pos; unfold laneMask twoPowW at *; omega
lemma two_pow_mul_sub_one (w m : ℕ) :
    2 ^ ((m + 1) * w) - 1 = (2 ^ w - 1) + 2 ^ w * (2 ^ (m * w) - 1) := by
  have h1 : 2 ^ ((m + 1) * w) = 2 ^ w * 2 ^ (m * w) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
  have h2 : 1 ≤ 2 ^ (m * w) := Nat.one_le_two_pow
  have h3 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  rw [h1, Nat.mul_sub_left_distrib, Nat.mul_one]
  have h4 : 2 ^ w ≤ 2 ^ w * 2 ^ (m * w) := Nat.le_mul_of_pos_right _ h2
  omega

lemma geom_dvd (w m : ℕ) : (2 ^ w - 1) ∣ (2 ^ (m * w) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [two_pow_mul_sub_one]
    exact Nat.dvd_add (dvd_refl _) (dvd_mul_of_dvd_right ih _)

lemma geom_step (w m : ℕ) (hw : 0 < w) :
    (2 ^ ((m + 1) * w) - 1) / (2 ^ w - 1) =
      1 + 2 ^ w * ((2 ^ (m * w) - 1) / (2 ^ w - 1)) := by
  have hpos : 0 < 2 ^ w - 1 := by
    have : 1 < 2 ^ w := Nat.one_lt_two_pow (Nat.ne_of_gt hw); omega
  rcases geom_dvd w m with ⟨t, ht⟩
  rw [two_pow_mul_sub_one, ht,
    show (2 ^ w - 1) + 2 ^ w * ((2 ^ w - 1) * t) = (2 ^ w - 1) * (1 + 2 ^ w * t) by ring,
    Nat.mul_div_right _ hpos, Nat.mul_div_right _ hpos]

lemma geom_mul_cancel (w m : ℕ) :
    (2 ^ (m * w) - 1) / (2 ^ w - 1) * (2 ^ w - 1) = 2 ^ (m * w) - 1 :=
  Nat.div_mul_cancel (geom_dvd w m)

lemma testBit_getLane (x p b : ℕ) (hb : b < W) :
    (getLane x p).testBit b = x.testBit (p * W + b) := by
  simp only [getLane, twoPowW, Nat.testBit_mod_two_pow, hb, decide_true, Bool.true_and,
    Nat.testBit_div_two_pow]
  rw [Nat.add_comm]

lemma getLane_zero_of_lt {x p : ℕ} (hx : x < 2 ^ totalBits) (hp : totalLanes ≤ p) :
    getLane x p = 0 := by
  have hle : 2 ^ totalBits ≤ 2 ^ (p * W) :=
    Nat.pow_le_pow_right (by decide) (by unfold totalBits; exact Nat.mul_le_mul_right W hp)
  simp [getLane, Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]

lemma getLane_and (x y p : ℕ) :
    getLane (x &&& y) p = getLane x p &&& getLane y p := by
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < W
  · simp [testBit_getLane _ _ _ hb, Nat.testBit_and]
  · simp [getLane, twoPowW, Nat.testBit_and, Nat.testBit_mod_two_pow, hb]

lemma getLane_or (x y p : ℕ) :
    getLane (x ||| y) p = getLane x p ||| getLane y p := by
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < W
  · simp [testBit_getLane _ _ _ hb, Nat.testBit_or]
  · simp [getLane, twoPowW, Nat.testBit_or, Nat.testBit_mod_two_pow, hb]

lemma getLane_shr_mul (x q p : ℕ) :
    getLane (x >>> (q * W)) p = getLane x (p + q) := by
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < W
  · rw [testBit_getLane _ _ _ hb, testBit_getLane _ _ _ hb, Nat.testBit_shiftRight]
    congr 1; rw [Nat.add_mul]; omega
  · simp [getLane, twoPowW, Nat.testBit_mod_two_pow, hb]

lemma getLane_shl_mul (x q p : ℕ) :
    getLane (x <<< (q * W)) p = if q ≤ p then getLane x (p - q) else 0 := by
  apply Nat.eq_of_testBit_eq; intro b
  by_cases hb : b < W
  · rw [testBit_getLane _ _ _ hb, Nat.testBit_shiftLeft]
    by_cases hqp : q ≤ p
    · simp only [hqp, ↓reduceIte, testBit_getLane _ _ _ hb]
      have hge : q * W ≤ p * W + b := le_trans (Nat.mul_le_mul_right W hqp) (Nat.le_add_right _ _)
      simp only [hge, decide_true, Bool.true_and]
      congr 1; rw [Nat.sub_mul]
      have hle' : q * W ≤ p * W := Nat.mul_le_mul_right W hqp
      omega
    · simp only [hqp, ↓reduceIte, Nat.zero_testBit]
      have hlt : p * W + b < q * W := by
        have hmul : (p + 1) * W ≤ q * W := Nat.mul_le_mul_right W (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      simp [not_le.mpr hlt]
  · split_ifs <;> simp [getLane, twoPowW, Nat.testBit_mod_two_pow, hb]

lemma div_add_of_lane_no_carry {x y : ℕ}
    (hfit : ∀ p, getLane x p + getLane y p < twoPowW) :
    ∀ p, (x + y) / 2 ^ (p * W) = x / 2 ^ (p * W) + y / 2 ^ (p * W) := by
  intro p; induction p with
  | zero => simp
  | succ p ih =>
    have hpow : 2 ^ ((p + 1) * W) = 2 ^ (p * W) * twoPowW := by
      simp [twoPowW, Nat.add_mul, Nat.pow_add]
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih]
    set X := x / 2 ^ (p * W); set Y := y / 2 ^ (p * W)
    have hrem : X % twoPowW + Y % twoPowW < twoPowW := hfit p
    have hX := Nat.div_add_mod X twoPowW
    have hY := Nat.div_add_mod Y twoPowW
    have heq : X + Y = twoPowW * (X / twoPowW + Y / twoPowW) + (X % twoPowW + Y % twoPowW) := by
      rw [Nat.mul_add]; omega
    rw [heq, Nat.mul_add_div twoPowW_pos, Nat.div_eq_of_lt hrem, Nat.add_zero]

lemma getLane_add {x y : ℕ}
    (hfit : ∀ p, getLane x p + getLane y p < twoPowW) (p : ℕ) :
    getLane (x + y) p = getLane x p + getLane y p := by
  unfold getLane; rw [div_add_of_lane_no_carry hfit p]
  have hrem := hfit p; unfold getLane at hrem
  rw [Nat.add_mod, Nat.mod_eq_of_lt hrem]

lemma getLane_const_mul_oneMask {c : ℕ} (hc : c < twoPowW) (p : ℕ) :
    getLane (c * oneMask) p = if p < totalLanes then c else 0 := by
  have hgen : ∀ m p, getLane (c * ((2 ^ (m * W) - 1) / (2 ^ W - 1))) p =
      if p < m then c else 0 := by
    intro m; induction m with
    | zero => intro p; simp [getLane]
    | succ m ih =>
      intro p
      rw [geom_step W m (by decide : 0 < W), Nat.mul_add, Nat.mul_one]
      have hcomm : c * (2 ^ W * ((2 ^ (m * W) - 1) / (2 ^ W - 1))) =
          twoPowW * (c * ((2 ^ (m * W) - 1) / (2 ^ W - 1))) := by unfold twoPowW; ring
      rw [hcomm]
      cases p with
      | zero =>
        simp only [getLane, Nat.zero_mul, pow_zero, Nat.div_one, Nat.zero_lt_succ, ↓reduceIte]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]
      | succ p' =>
        unfold getLane
        have hpow : 2 ^ ((p' + 1) * W) = twoPowW * 2 ^ (p' * W) := by
          unfold twoPowW; rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
        rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ twoPowW_pos,
          Nat.div_eq_of_lt hc, Nat.zero_add]
        have hlt_eq : p' + 1 < m + 1 ↔ p' < m := by omega
        simp only [hlt_eq]
        exact ih p'
  have h1 : oneMask = (2 ^ (totalLanes * W) - 1) / (2 ^ W - 1) := by
    unfold oneMask totalBits laneMask; rfl
  rw [h1]
  exact hgen totalLanes p

lemma getLane_blockMask (n blk step k : ℕ) (hstep : 0 < step) (hk : k ≤ blk) (p : ℕ) :
    getLane ((2 ^ (k * (step * W)) - 1) *
      ((2 ^ (n * (blk * step * W)) - 1) / (2 ^ (blk * step * W) - 1))) p =
      if p / (blk * step) < n ∧ (p % (blk * step)) / step < k then laneMask else 0 := by
  by_cases hblk : blk = 0
  · subst hblk; simp only [Nat.le_zero] at hk; subst hk; simp [getLane]
  have hblk_pos : 0 < blk := Nat.pos_of_ne_zero hblk
  set u := blk * step * W
  have hu_pos : 0 < u := Nat.mul_pos (Nat.mul_pos hblk_pos hstep) (by decide)
  set A := 2 ^ (k * (step * W)) - 1
  have hA_lt : A < 2 ^ u := by
    have hle : k * (step * W) ≤ u := by
      change k * (step * W) ≤ blk * step * W
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right W (Nat.mul_le_mul_right step hk)
    exact lt_of_lt_of_le (by
      have : 1 ≤ 2 ^ (k * (step * W)) := Nat.one_le_two_pow; change 2 ^ _ - 1 < 2 ^ _; omega)
      (Nat.pow_le_pow_right (by decide) hle)
  have hgeom : ∀ m p,
      getLane (A * ((2 ^ (m * u) - 1) / (2 ^ u - 1))) p =
        if p / (blk * step) < m ∧ (p % (blk * step)) / step < k then laneMask else 0 := by
    intro m; induction m with
    | zero => intro p; simp [getLane]
    | succ m ih =>
      intro p
      rw [geom_step u m hu_pos, Nat.mul_add, Nat.mul_one]
      set rest := (2 ^ (m * u) - 1) / (2 ^ u - 1)
      have hcomm : A * (2 ^ u * rest) = 2 ^ u * (A * rest) := by ring
      rw [hcomm]
      by_cases hp : p < blk * step
      · have hdp : p / (blk * step) = 0 := Nat.div_eq_of_lt hp
        have hmp : p % (blk * step) = p := Nat.mod_eq_of_lt hp
        have hdiv_lt : p * W + W ≤ u := by
          have := Nat.mul_le_mul_right W (show p + 1 ≤ blk * step by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; simpa [u, Nat.mul_assoc] using this
        have hu_split : 2 ^ u = 2 ^ (p * W) * (twoPowW * 2 ^ (u - (p * W + W))) := by
          unfold twoPowW; rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        unfold getLane
        have hdv : 2 ^ (p * W) ∣ 2 ^ u * (A * rest) :=
          ⟨twoPowW * 2 ^ (u - (p * W + W)) * (A * rest), by rw [hu_split]; ring⟩
        rw [Nat.add_div_of_dvd_left hdv,
          show 2 ^ u * (A * rest) / 2 ^ (p * W) =
            twoPowW * (2 ^ (u - (p * W + W)) * (A * rest)) by
            rw [hu_split, Nat.mul_assoc, Nat.mul_div_right _ (by positivity)]; ring,
          Nat.add_mul_mod_self_left]
        simp only [hdp, Nat.zero_lt_succ, true_and, hmp]
        by_cases hps : p / step < k
        · simp only [hps, ↓reduceIte]
          have hpw : p * W + W ≤ k * (step * W) := by
            have hdm := Nat.div_add_mod p step
            have hml := Nat.mod_lt p hstep
            have hmul : step * (p / step + 1) ≤ step * k := Nat.mul_le_mul_left step (by omega)
            rw [Nat.mul_add, Nat.mul_one] at hmul
            have hle_p : p + 1 ≤ k * step := by rw [Nat.mul_comm step k] at hmul; omega
            have := Nat.mul_le_mul_right W hle_p
            rw [Nat.add_mul, Nat.one_mul] at this; simpa [Nat.mul_assoc] using this
          apply Nat.eq_of_testBit_eq; intro b
          by_cases hb : b < W
          · rw [show twoPowW = 2 ^ W from rfl, Nat.testBit_mod_two_pow]
            simp only [hb, decide_true, Bool.true_and, Nat.testBit_div_two_pow,
              A, laneMask, Nat.testBit_two_pow_sub_one,
              show b + p * W < k * (step * W) by omega]
          · simp [twoPowW, laneMask, Nat.testBit_mod_two_pow, hb, Nat.testBit_two_pow_sub_one]
        · simp only [hps, ↓reduceIte]
          have hpw : k * (step * W) ≤ p * W := by
            have hdm := Nat.div_add_mod p step
            have hmul : step * k ≤ step * (p / step) := Nat.mul_le_mul_left step (Nat.le_of_not_lt hps)
            have hle_p : k * step ≤ p := by rw [Nat.mul_comm step k] at hmul; omega
            have := Nat.mul_le_mul_right W hle_p
            simpa [Nat.mul_assoc] using this
          have hA_le : A < 2 ^ (p * W) :=
            lt_of_lt_of_le (by
              have : 1 ≤ 2 ^ (k * (step * W)) := Nat.one_le_two_pow; change 2 ^ _ - 1 < 2 ^ _; omega)
              (Nat.pow_le_pow_right (by decide) hpw)
          rw [Nat.div_eq_of_lt hA_le, Nat.zero_mod]
      · have hge : blk * step ≤ p := Nat.le_of_not_lt hp
        set p' := p - blk * step
        have hpeq : p = blk * step + p' := by omega
        have hdp : p / (blk * step) = p' / (blk * step) + 1 := by
          rw [hpeq, Nat.add_div_left _ (Nat.mul_pos hblk_pos hstep)]
        have hmp : p % (blk * step) = p' % (blk * step) := by
          rw [hpeq, Nat.add_mod_left]
        have hcond : (p / (blk * step) < m + 1 ∧ (p % (blk * step)) / step < k) ↔
            (p' / (blk * step) < m ∧ (p' % (blk * step)) / step < k) := by
          rw [hdp, hmp]; omega
        have hlhs : getLane (A + 2 ^ u * (A * rest)) p = getLane (A * rest) p' := by
          unfold getLane
          have hpow : 2 ^ (p * W) = 2 ^ u * 2 ^ (p' * W) := by
            rw [hpeq, Nat.add_mul, Nat.pow_add]
          rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity : 0 < 2 ^ u),
            Nat.div_eq_of_lt hA_lt, Nat.zero_add]
        rw [hlhs, ih p']
        simp only [hcond]
  exact hgeom n p

end DT.Lanes24
