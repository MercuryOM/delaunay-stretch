import TrigFit23
open DT.Safe23 DT.Lean17J DT.Turn DT.Path19 DT.Lean18J DelaunayLean.ExactUpper Real Set

namespace DT.Lean23C
noncomputable section

private lemma abs_sign_eq_one {s : ℤ} (sg : DT.Safe23.sign s) : |(s : ℝ)| = 1 := by
  rcases sg with rfl | rfl <;> norm_num

private lemma abs_mul_sub_mul_le (a₁ a₀ b₁ b₀ : ℝ) :
    |a₁ * b₁ - a₀ * b₀| ≤ |a₁ - a₀| * |b₁| + |a₀| * |b₁ - b₀| := by
  have h : a₁ * b₁ - a₀ * b₀ = (a₁ - a₀) * b₁ + a₀ * (b₁ - b₀) := by ring
  rw [h]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])

private lemma abs_outerV_le {t p Y : ℝ} (ht : t ∈ Domain) (hp : |p| ≤ 2) (hY : |Y| ≤ 15) :
    |outerV (1 - 2 * t) p Y| ≤ 19 := by
  unfold outerV outerW
  have hy : |1 - 2 * t| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hw_eq : 1 - (1 - 2 * t) ^ 2 = 4 * t * (1 - t) := by ring
  have hw0 : 0 ≤ 4 * t * (1 - t) := by nlinarith [ht.1, ht.2]
  have hw1 : 4 * t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg (2 * t - 1)]
  have hw : |1 - (1 - 2 * t) ^ 2| ≤ 1 := by
    rw [hw_eq, abs_of_nonneg hw0]; exact hw1
  have h1 : |2 * (1 - 2 * t) * p| ≤ 4 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [abs_nonneg (1 - 2 * t), abs_nonneg p]
  have h2 : |(1 - (1 - 2 * t) ^ 2) * Y| ≤ 15 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (1 - (1 - 2 * t) ^ 2), abs_nonneg Y]
  linarith [abs_sub (2 * (1 - 2 * t) * p) ((1 - (1 - 2 * t) ^ 2) * Y)]

private lemma abs_one_sub_outerV_le {t p Y : ℝ} (ht : t ∈ Domain) (hp : |p| ≤ 2) (hY : |Y| ≤ 15) :
    |1 - outerV (1 - 2 * t) p Y| ≤ 20 := by
  have hv := abs_outerV_le ht hp hY
  have h := abs_sub (1 : ℝ) (outerV (1 - 2 * t) p Y)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1)] at h
  linarith

private lemma abs_outerN_le {t p Y : ℝ} (ht : t ∈ Domain) (hp : |p| ≤ 2) (hY : |Y| ≤ 15) :
    |outerN (1 - 2 * t) p Y| ≤ 32 := by
  unfold outerN
  have hcoeff_eq : 1 + (1 - 2 * t) = 2 * (1 - t) := by ring
  have hcoeff : |1 + (1 - 2 * t)| ≤ 2 := by
    rw [hcoeff_eq, abs_of_nonneg (by linarith [ht.2])]
    linarith [ht.1]
  have h2 : |(1 + (1 - 2 * t)) * Y| ≤ 30 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (1 + (1 - 2 * t)), abs_nonneg Y]
  linarith [abs_add_le p ((1 + (1 - 2 * t)) * Y)]

private lemma UOut_bounds : 0 ≤ UOut ∧ UOut ≤ 1.6 := by
  unfold UOut; norm_num

private lemma abs_inv_halfPi_le : |1 / halfPi| ≤ 0.7 := by
  have hpos : 0 < halfPi := by linarith [half_bounds.1]
  rw [abs_of_pos (div_pos one_pos hpos)]
  rw [div_le_iff₀ hpos]
  linarith [half_bounds.1]

private lemma abs_alpha_le : |alpha| ≤ 0.7 := by
  have h1 := alpha_tol
  have h3 := abs_sub_abs_le_abs_sub alpha (1 / halfPi)
  unfold tol at h1
  have hpos : 0 < halfPi := by linarith [half_bounds.1]
  have htight : |1 / halfPi| ≤ 2 / 3 := by
    rw [abs_of_pos (div_pos one_pos hpos), div_le_iff₀ hpos]
    linarith [half_bounds.1]
  linarith

private lemma abs_sz_le {x : ℝ} (hx : x ∈ Domain) : |sz x| ≤ 1.61 * x := by
  have h1 := (fitted hx).1
  have h2 := s_small hx
  have h3 := abs_sub_abs_le_abs_sub (sz x) (sin (halfPi * x))
  unfold tol at h1
  linarith [hx.1]

private lemma abs_cz_le {x : ℝ} (hx : x ∈ Domain) : |cz x| ≤ 1.01 := by
  have h1 := (fitted hx).2.1
  have h2 := abs_cos_le_one (halfPi * x)
  have h3 := abs_sub_abs_le_abs_sub (cz x) (cos (halfPi * x))
  have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
  unfold tol at h1
  linarith

private lemma abs_W0_le {u : ℝ} (hu : u ∈ Domain) :
    |sin (halfPi * u) * (1 - cos (halfPi * u))| ≤ 2.05 * u ^ 3 := by
  rw [abs_mul]
  have hu0 : 0 ≤ u := hu.1
  have hs := s_small hu
  have hc := c_small hu
  have h := mul_le_mul hs hc (abs_nonneg _) (by positivity)
  have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu0 3
  nlinarith

private lemma abs_X0_sub_W0_le {u : ℝ} (hu : u ∈ Domain) :
    |sin (halfPi * u) - sin (halfPi * u) * (1 - cos (halfPi * u))| ≤ 1.6 * u := by
  have hu0 : 0 ≤ u := hu.1
  have heq : sin (halfPi * u) - sin (halfPi * u) * (1 - cos (halfPi * u)) =
      sin (halfPi * u) * cos (halfPi * u) := by ring
  rw [heq, abs_mul]
  have h := mul_le_mul (s_small hu) (abs_cos_le_one (halfPi * u)) (abs_nonneg _) (by positivity)
  linarith

private lemma abs_Z0_le {u : ℝ} (hu : u ∈ Domain) :
    |sin (halfPi * u) ^ 2| ≤ 2.56 * u ^ 2 := by
  rw [abs_pow]
  have hs := s_small hu
  have h := pow_le_pow_left₀ (abs_nonneg _) hs 2
  nlinarith

private lemma term1_err {s : ℤ} (sg : DT.Safe23.sign s)
    {u z t p Y : ℝ} (hu : u ∈ Domain) (hz : z ∈ Domain) (ht : t ∈ Domain)
    (hp : |p| ≤ 2) (hY : |Y| ≤ 15) :
    let v := outerV (1 - 2 * t) p Y
    let X₁ := sz u; let W₁ := wz u; let d₁ := cz z
    let X₀ := sin (halfPi * u)
    let W₀ := sin (halfPi * u) * (1 - cos (halfPi * u))
    let d₀ := cos (halfPi * z)
    |(W₁ + 2 * t * (X₁ - W₁)) * (UOut + (s : ℝ) * d₁ * (1 - v)) -
     (W₀ + 2 * t * (X₀ - W₀)) * (UOut + (s : ℝ) * d₀ * (1 - v))| ≤
      tol * (63 * u ^ 3 + 108 * u * t) := by
  intro v X₁ W₁ d₁ X₀ W₀ d₀
  have hs : |(s : ℝ)| = 1 := abs_sign_eq_one sg
  have hfitu := fitted hu
  have hfitz := fitted hz
  have hv1 : |1 - v| ≤ 20 := abs_one_sub_outerV_le ht hp hY
  have hu0 : 0 ≤ u := hu.1
  have ht0 : 0 ≤ t := ht.1
  have htol0 : 0 ≤ tol := by unfold tol; norm_num
  have hz2 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  have hQdiff : |(W₁ + 2 * t * (X₁ - W₁)) - (W₀ + 2 * t * (X₀ - W₀))| ≤
      tol * (u ^ 3 + 2 * u * t) := by
    have heq : (W₁ + 2 * t * (X₁ - W₁)) - (W₀ + 2 * t * (X₀ - W₀)) =
        (1 - 2 * t) * (W₁ - W₀) + 2 * t * (X₁ - X₀) := by ring
    rw [heq]
    have h12t : |1 - 2 * t| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have h2t : |2 * t| = 2 * t := abs_of_nonneg (by linarith)
    have hW := hfitu.2.2.1
    have hX := hfitu.1
    calc |(1 - 2 * t) * (W₁ - W₀) + 2 * t * (X₁ - X₀)|
        ≤ |1 - 2 * t| * |W₁ - W₀| + |2 * t| * |X₁ - X₀| := by
            simpa only [abs_mul] using abs_add_le ((1 - 2 * t) * (W₁ - W₀)) (2 * t * (X₁ - X₀))
      _ ≤ 1 * (tol * u ^ 3) + (2 * t) * (tol * u) := by
            rw [h2t]
            exact add_le_add
              (mul_le_mul h12t hW (abs_nonneg _) (by norm_num))
              (mul_le_mul_of_nonneg_left hX (by linarith))
      _ = tol * (u ^ 3 + 2 * u * t) := by ring
  have hQ0 : |W₀ + 2 * t * (X₀ - W₀)| ≤ 2.05 * u ^ 3 + 3.2 * u * t := by
    have hW0 := abs_W0_le hu
    have hXW0 := abs_X0_sub_W0_le hu
    calc |W₀ + 2 * t * (X₀ - W₀)|
        ≤ |W₀| + |2 * t| * |X₀ - W₀| := by
            simpa only [abs_mul] using abs_add_le W₀ (2 * t * (X₀ - W₀))
      _ ≤ 2.05 * u ^ 3 + (2 * t) * (1.6 * u) := by
            rw [abs_of_nonneg (by linarith : 0 ≤ 2 * t)]
            exact add_le_add hW0 (mul_le_mul_of_nonneg_left hXW0 (by linarith))
      _ = 2.05 * u ^ 3 + 3.2 * u * t := by ring
  have hl1 : |UOut + (s : ℝ) * d₁ * (1 - v)| ≤ 22 := by
    have hU := UOut_bounds
    have hd1 := abs_cz_le hz
    calc |UOut + (s : ℝ) * d₁ * (1 - v)|
        ≤ |UOut| + |(s : ℝ)| * |d₁| * |1 - v| := by
            simpa only [abs_mul] using abs_add_le UOut ((s : ℝ) * d₁ * (1 - v))
      _ = UOut + |d₁| * |1 - v| := by rw [abs_of_nonneg hU.1, hs, one_mul]
      _ ≤ 1.6 + 1.01 * 20 := by
            exact add_le_add hU.2 (mul_le_mul hd1 hv1 (abs_nonneg _) (by norm_num))
      _ ≤ 22 := by norm_num
  have hldiff : |(UOut + (s : ℝ) * d₁ * (1 - v)) - (UOut + (s : ℝ) * d₀ * (1 - v))| ≤
      20 * tol * z ^ 2 := by
    have heq : (UOut + (s : ℝ) * d₁ * (1 - v)) - (UOut + (s : ℝ) * d₀ * (1 - v)) =
        (s : ℝ) * (d₁ - d₀) * (1 - v) := by ring
    rw [heq, abs_mul, abs_mul, hs, one_mul]
    have hd := hfitz.2.1
    calc |d₁ - d₀| * |1 - v|
        ≤ (tol * z ^ 2) * 20 := mul_le_mul hd hv1 (abs_nonneg _) (by positivity)
      _ = 20 * tol * z ^ 2 := by ring
  have hmul := abs_mul_sub_mul_le
    (W₁ + 2 * t * (X₁ - W₁)) (W₀ + 2 * t * (X₀ - W₀))
    (UOut + (s : ℝ) * d₁ * (1 - v)) (UOut + (s : ℝ) * d₀ * (1 - v))
  have hb1 : |(W₁ + 2 * t * (X₁ - W₁)) - (W₀ + 2 * t * (X₀ - W₀))| *
      |UOut + (s : ℝ) * d₁ * (1 - v)| ≤ (tol * (u ^ 3 + 2 * u * t)) * 22 :=
    mul_le_mul hQdiff hl1 (abs_nonneg _) (by positivity)
  have hb2 : |W₀ + 2 * t * (X₀ - W₀)| *
      |(UOut + (s : ℝ) * d₁ * (1 - v)) - (UOut + (s : ℝ) * d₀ * (1 - v))| ≤
      (2.05 * u ^ 3 + 3.2 * u * t) * (20 * tol * z ^ 2) :=
    mul_le_mul hQ0 hldiff (abs_nonneg _) (by positivity)
  have hz_drop : (2.05 * u ^ 3 + 3.2 * u * t) * (20 * tol * z ^ 2) ≤
      (2.05 * u ^ 3 + 3.2 * u * t) * (20 * tol) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith
  linarith

private lemma term2_err {s : ℤ} (sg : DT.Safe23.sign s)
    {u z t p A G Y : ℝ} (hu : u ∈ Domain) (hz : z ∈ Domain) (ht : t ∈ Domain)
    (hp : |p| ≤ 2) (hA : |A| ≤ 7) (hG : |G| ≤ 5) (hY : |Y| ≤ 15) :
    let v := outerV (1 - 2 * t) p Y
    let n := outerN (1 - 2 * t) p Y
    let X₁ := sz u; let D₁ := cz u; let W₁ := wz u; let Z₁ := zz u; let C₁ := sz z; let α₁ := alpha
    let X₀ := sin (halfPi * u); let D₀ := cos (halfPi * u)
    let W₀ := sin (halfPi * u) * (1 - cos (halfPi * u)); let Z₀ := sin (halfPi * u) ^ 2
    let C₀ := sin (halfPi * z); let α₀ := 1 / halfPi
    |C₁ * (-Z₁ + 4 * t ^ 2 * D₁ * n + (Z₁ + D₁ - 1) * v +
          4 * t * (1 - t) * α₁ * (X₁ * A + (s : ℝ) * (X₁ - W₁) * G)) -
     C₀ * (-Z₀ + 4 * t ^ 2 * D₀ * n + (Z₀ + D₀ - 1) * v +
          4 * t * (1 - t) * α₀ * (X₀ * A + (s : ℝ) * (X₀ - W₀) * G))| ≤
      tol * (261 * u * t + 128 * z * t ^ 2 + 345 * u ^ 2 * z) := by
  intro v n X₁ D₁ W₁ Z₁ C₁ α₁ X₀ D₀ W₀ Z₀ C₀ α₀
  have hs : |(s : ℝ)| = 1 := abs_sign_eq_one sg
  have hfitu := fitted hu
  have hfitz := fitted hz
  have hv : |v| ≤ 19 := abs_outerV_le ht hp hY
  have hn : |n| ≤ 32 := abs_outerN_le ht hp hY
  have hα0 : |α₀| ≤ 0.7 := abs_inv_halfPi_le
  have hα1 : |α₁| ≤ 0.7 := abs_alpha_le
  have hαd : |α₁ - α₀| ≤ tol := alpha_tol
  have hu0 : 0 ≤ u := hu.1
  have hz0 : 0 ≤ z := hz.1
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have htol0 : 0 ≤ tol := by unfold tol; norm_num
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
  have hu3_le_u : u ^ 3 ≤ u := by nlinarith [hu.1, hu.2, sq_nonneg u]
  -- 内部表达式 M₀, M₁ 的界与差
  set J₀ := X₀ * A + (s : ℝ) * (X₀ - W₀) * G
  set J₁ := X₁ * A + (s : ℝ) * (X₁ - W₁) * G
  set M₀ := -Z₀ + 4 * t ^ 2 * D₀ * n + (Z₀ + D₀ - 1) * v + 4 * t * (1 - t) * α₀ * J₀
  set M₁ := -Z₁ + 4 * t ^ 2 * D₁ * n + (Z₁ + D₁ - 1) * v + 4 * t * (1 - t) * α₁ * J₁
  have hJ0 : |J₀| ≤ 19.2 * u := by
    have hX0 := s_small hu
    have hXW0 := abs_X0_sub_W0_le hu
    calc |X₀ * A + (s : ℝ) * (X₀ - W₀) * G|
        ≤ |X₀| * |A| + |(s : ℝ)| * |X₀ - W₀| * |G| := by
            simpa only [abs_mul] using abs_add_le (X₀ * A) ((s : ℝ) * (X₀ - W₀) * G)
      _ = |X₀| * |A| + |X₀ - W₀| * |G| := by rw [hs, one_mul]
      _ ≤ (1.6 * u) * 7 + (1.6 * u) * 5 := by
            exact add_le_add
              (mul_le_mul hX0 hA (abs_nonneg _) (by positivity))
              (mul_le_mul hXW0 hG (abs_nonneg _) (by positivity))
      _ = 19.2 * u := by ring
  have hJdiff : |J₁ - J₀| ≤ 17 * tol * u := by
    have heq : J₁ - J₀ = (X₁ - X₀) * (A + (s : ℝ) * G) - (s : ℝ) * (W₁ - W₀) * G := by
      simp only [J₁, J₀]; ring
    have hAG : |A + (s : ℝ) * G| ≤ 12 := by
      have h := abs_add_le A ((s : ℝ) * G)
      rw [abs_mul, hs, one_mul] at h
      linarith
    rw [heq]
    calc |(X₁ - X₀) * (A + (s : ℝ) * G) - (s : ℝ) * (W₁ - W₀) * G|
        ≤ |X₁ - X₀| * |A + (s : ℝ) * G| + |(s : ℝ)| * |W₁ - W₀| * |G| := by
            simpa only [abs_mul] using abs_sub ((X₁ - X₀) * (A + (s : ℝ) * G)) ((s : ℝ) * (W₁ - W₀) * G)
      _ = |X₁ - X₀| * |A + (s : ℝ) * G| + |W₁ - W₀| * |G| := by rw [hs, one_mul]
      _ ≤ (tol * u) * 12 + (tol * u ^ 3) * 5 := by
            exact add_le_add
              (mul_le_mul hfitu.1 hAG (abs_nonneg _) (by positivity))
              (mul_le_mul hfitu.2.2.1 hG (abs_nonneg _) (by positivity))
      _ ≤ (tol * u) * 12 + (tol * u) * 5 := by
            gcongr
      _ = 17 * tol * u := by ring
  have hM0 : |M₀| ≤ 76 * u ^ 2 + 128 * t ^ 2 + 54 * u * t := by
    have hZ0 := abs_Z0_le hu
    have hD0 : |D₀| ≤ 1 := abs_cos_le_one (halfPi * u)
    have h1D0 : |1 - D₀| ≤ 1.28 * u ^ 2 := c_small hu
    have hterm_a : |-Z₀| ≤ 2.56 * u ^ 2 := by rw [abs_neg]; exact hZ0
    have hterm_b : |4 * t ^ 2 * D₀ * n| ≤ 128 * t ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * t ^ 2)]
      have hDn : |D₀| * |n| ≤ 32 := by nlinarith [abs_nonneg D₀, abs_nonneg n]
      nlinarith [sq_nonneg t]
    have hterm_c : |(Z₀ + D₀ - 1) * v| ≤ 72.96 * u ^ 2 := by
      rw [abs_mul]
      have hZD : |Z₀ + D₀ - 1| ≤ 3.84 * u ^ 2 := by
        have heq : Z₀ + D₀ - 1 = Z₀ - (1 - D₀) := by ring
        rw [heq]
        linarith [abs_sub Z₀ (1 - D₀)]
      have h := mul_le_mul hZD hv (abs_nonneg _) (by positivity)
      linarith
    have hterm_d : |4 * t * (1 - t) * α₀ * J₀| ≤ 53.76 * u * t := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ 4 * t * (1 - t))]
      have h4t : 4 * t * (1 - t) ≤ 4 * t := by nlinarith
      have haJ : |α₀| * |J₀| ≤ 0.7 * (19.2 * u) :=
        mul_le_mul hα0 hJ0 (abs_nonneg _) (by norm_num)
      have h := mul_le_mul h4t haJ (by positivity) (by linarith)
      linarith
    have htri : |M₀| ≤ |-Z₀| + |4 * t ^ 2 * D₀ * n| + |(Z₀ + D₀ - 1) * v| +
        |4 * t * (1 - t) * α₀ * J₀| := by
      simp only [M₀]
      linarith [abs_add_le (-Z₀ + 4 * t ^ 2 * D₀ * n + (Z₀ + D₀ - 1) * v)
                  (4 * t * (1 - t) * α₀ * J₀),
                abs_add_le (-Z₀ + 4 * t ^ 2 * D₀ * n) ((Z₀ + D₀ - 1) * v),
                abs_add_le (-Z₀) (4 * t ^ 2 * D₀ * n)]
    linarith [sq_nonneg u, mul_nonneg hu0 ht0]
  have hMdiff : |M₁ - M₀| ≤ tol * (167 * u ^ 2 + 128 * u * t) := by
    have heq : M₁ - M₀ =
        -(Z₁ - Z₀) + 4 * t ^ 2 * (D₁ - D₀) * n + ((Z₁ - Z₀) + (D₁ - D₀)) * v +
        4 * t * (1 - t) * (α₁ * J₁ - α₀ * J₀) := by
      simp only [M₁, M₀]; ring
    have hd_a : |-(Z₁ - Z₀)| ≤ tol * u ^ 2 := by rw [abs_neg]; exact hfitu.2.2.2
    have hd_b : |4 * t ^ 2 * (D₁ - D₀) * n| ≤ 128 * tol * u ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 4 * t ^ 2)]
      have hDn : |D₁ - D₀| * |n| ≤ (tol * u ^ 2) * 32 :=
        mul_le_mul hfitu.2.1 hn (abs_nonneg _) (by positivity)
      have h := mul_le_mul (show 4 * t ^ 2 ≤ 4 by linarith) hDn (by positivity) (by norm_num)
      linarith
    have hd_c : |((Z₁ - Z₀) + (D₁ - D₀)) * v| ≤ 38 * tol * u ^ 2 := by
      rw [abs_mul]
      have hZD : |(Z₁ - Z₀) + (D₁ - D₀)| ≤ 2 * tol * u ^ 2 := by
        linarith [abs_add_le (Z₁ - Z₀) (D₁ - D₀), hfitu.2.2.2, hfitu.2.1]
      have h := mul_le_mul hZD hv (abs_nonneg _) (by positivity)
      linarith
    have hd_d : |4 * t * (1 - t) * (α₁ * J₁ - α₀ * J₀)| ≤ 128 * tol * u * t := by
      rw [abs_mul, abs_of_nonneg (by nlinarith : 0 ≤ 4 * t * (1 - t))]
      have haJ : |α₁ * J₁ - α₀ * J₀| ≤ 32 * tol * u := by
        have hm' : |α₁ * J₁ - α₀ * J₀| ≤ |α₁ - α₀| * |J₀| + |α₁| * |J₁ - J₀| := by
          have hs : α₁ * J₁ - α₀ * J₀ = (α₁ - α₀) * J₀ + α₁ * (J₁ - J₀) := by ring
          rw [hs]
          exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
        have hb1 : |α₁ - α₀| * |J₀| ≤ tol * (19.2 * u) :=
          mul_le_mul hαd hJ0 (abs_nonneg _) htol0
        have hb2 : |α₁| * |J₁ - J₀| ≤ 0.7 * (17 * tol * u) :=
          mul_le_mul hα1 hJdiff (abs_nonneg _) (by norm_num)
        linarith [mul_nonneg htol0 hu0]
      have h4t : 4 * t * (1 - t) ≤ 4 * t := by nlinarith
      have h := mul_le_mul h4t haJ (abs_nonneg _) (by linarith)
      linarith
    have htri : |M₁ - M₀| ≤ |-(Z₁ - Z₀)| + |4 * t ^ 2 * (D₁ - D₀) * n| +
        |((Z₁ - Z₀) + (D₁ - D₀)) * v| + |4 * t * (1 - t) * (α₁ * J₁ - α₀ * J₀)| := by
      rw [heq]
      linarith [abs_add_le (-(Z₁ - Z₀) + 4 * t ^ 2 * (D₁ - D₀) * n + ((Z₁ - Z₀) + (D₁ - D₀)) * v)
                  (4 * t * (1 - t) * (α₁ * J₁ - α₀ * J₀)),
                abs_add_le (-(Z₁ - Z₀) + 4 * t ^ 2 * (D₁ - D₀) * n) (((Z₁ - Z₀) + (D₁ - D₀)) * v),
                abs_add_le (-(Z₁ - Z₀)) (4 * t ^ 2 * (D₁ - D₀) * n)]
    linarith
  have hmul : |C₁ * M₁ - C₀ * M₀| ≤ |C₁ - C₀| * |M₀| + |C₁| * |M₁ - M₀| := by
    have heq : C₁ * M₁ - C₀ * M₀ = (C₁ - C₀) * M₀ + C₁ * (M₁ - M₀) := by ring
    rw [heq]
    exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
  have hC1 : |C₁| ≤ 1.61 * z := abs_sz_le hz
  have hb1 : |C₁ - C₀| * |M₀| ≤ (tol * z) * (76 * u ^ 2 + 128 * t ^ 2 + 54 * u * t) :=
    mul_le_mul hfitz.1 hM0 (abs_nonneg _) (by positivity)
  have hb2 : |C₁| * |M₁ - M₀| ≤ (1.61 * z) * (tol * (167 * u ^ 2 + 128 * u * t)) :=
    mul_le_mul hC1 hMdiff (abs_nonneg _) (by positivity)
  have hutz : u * t * z ≤ u * t := by nlinarith [mul_nonneg hu0 ht0, hz.2]
  have hz_drop1 : (tol * z) * (54 * u * t) ≤ tol * (54 * u * t) := by
    have : 54 * (u * t * z) ≤ 54 * (u * t) := by linarith
    nlinarith
  have hz_drop2 : (1.61 * z) * (tol * (128 * u * t)) ≤ tol * (207 * u * t) := by
    have : 1.61 * 128 * (u * t * z) ≤ 207 * (u * t) := by nlinarith [mul_nonneg hu0 ht0]
    nlinarith
  linarith [mul_nonneg htol0 (mul_nonneg (sq_nonneg u) hz0)]

/-- 误差传播强绝对值界：对任意 `s = ±1`、`u, z, t ∈ [0, 1]` 及 `|p| ≤ 2, |A| ≤ 7, |G| ≤ 5, |Y| ≤ 15`，
有 `|approx s u z t p A G Y - exactF s u z t p A G Y| ≤ error u z t`。 -/
theorem abs_approx_sub_exactF_le
    (s : ℤ) (sg : DT.Safe23.sign s)
    (u z t : ℝ) (hu : u ∈ Domain) (hz : z ∈ Domain) (ht : t ∈ Domain)
    (p A G Y : ℝ) (hp : |p| ≤ 2) (hA : |A| ≤ 7) (hG : |G| ≤ 5) (hY : |Y| ≤ 15) :
    |approx s u z t p A G Y - exactF s u z t p A G Y| ≤ error u z t := by
  have h1 := term1_err sg hu hz ht hp hY
  have h2 := term2_err sg hu hz ht hp hA hG hY
  have hsplit : approx s u z t p A G Y - exactF s u z t p A G Y =
      ((wz u + 2 * t * (sz u - wz u)) * (UOut + (s : ℝ) * cz z * (1 - outerV (1 - 2 * t) p Y)) -
       (sin (halfPi * u) * (1 - cos (halfPi * u)) +
          2 * t * (sin (halfPi * u) - sin (halfPi * u) * (1 - cos (halfPi * u)))) *
        (UOut + (s : ℝ) * cos (halfPi * z) * (1 - outerV (1 - 2 * t) p Y))) +
      (sz z * (-zz u + 4 * t ^ 2 * cz u * outerN (1 - 2 * t) p Y +
          (zz u + cz u - 1) * outerV (1 - 2 * t) p Y +
          4 * t * (1 - t) * alpha * (sz u * A + (s : ℝ) * (sz u - wz u) * G)) -
       sin (halfPi * z) * (-sin (halfPi * u) ^ 2 +
          4 * t ^ 2 * cos (halfPi * u) * outerN (1 - 2 * t) p Y +
          (sin (halfPi * u) ^ 2 + cos (halfPi * u) - 1) * outerV (1 - 2 * t) p Y +
          4 * t * (1 - t) * (1 / halfPi) *
            (sin (halfPi * u) * A +
              (s : ℝ) * (sin (halfPi * u) - sin (halfPi * u) * (1 - cos (halfPi * u))) * G))) := by
    unfold approx exactF form; ring
  have htri : |approx s u z t p A G Y - exactF s u z t p A G Y| ≤
      tol * (63 * u ^ 3 + 369 * u * t + 128 * z * t ^ 2 + 345 * u ^ 2 * z) := by
    rw [hsplit]
    linarith [abs_add_le
      ((wz u + 2 * t * (sz u - wz u)) * (UOut + (s : ℝ) * cz z * (1 - outerV (1 - 2 * t) p Y)) -
       (sin (halfPi * u) * (1 - cos (halfPi * u)) +
          2 * t * (sin (halfPi * u) - sin (halfPi * u) * (1 - cos (halfPi * u)))) *
        (UOut + (s : ℝ) * cos (halfPi * z) * (1 - outerV (1 - 2 * t) p Y)))
      (sz z * (-zz u + 4 * t ^ 2 * cz u * outerN (1 - 2 * t) p Y +
          (zz u + cz u - 1) * outerV (1 - 2 * t) p Y +
          4 * t * (1 - t) * alpha * (sz u * A + (s : ℝ) * (sz u - wz u) * G)) -
       sin (halfPi * z) * (-sin (halfPi * u) ^ 2 +
          4 * t ^ 2 * cos (halfPi * u) * outerN (1 - 2 * t) p Y +
          (sin (halfPi * u) ^ 2 + cos (halfPi * u) - 1) * outerV (1 - 2 * t) p Y +
          4 * t * (1 - t) * (1 / halfPi) *
            (sin (halfPi * u) * A +
              (s : ℝ) * (sin (halfPi * u) - sin (halfPi * u) * (1 - cos (halfPi * u))) * G)))]
  have htol_cmp : tol * (63 * u ^ 3 + 369 * u * t + 128 * z * t ^ 2 + 345 * u ^ 2 * z) ≤
      error u z t := by
    unfold tol error
    have h1 : 0 ≤ u ^ 3 := pow_nonneg hu.1 3
    have h2 : 0 ≤ u * t := mul_nonneg hu.1 ht.1
    have h3 : 0 ≤ z * t ^ 2 := mul_nonneg hz.1 (sq_nonneg t)
    have h4 : 0 ≤ u ^ 2 * z := mul_nonneg (sq_nonneg u) hz.1
    linarith
  exact htri.trans htol_cmp

/-- 误差传播单侧界：`approx s u z t p A G Y - exactF s u z t p A G Y ≤ error u z t`。 -/
theorem approx_sub_exactF_le
    (s : ℤ) (sg : DT.Safe23.sign s)
    (u z t : ℝ) (hu : u ∈ Domain) (hz : z ∈ Domain) (ht : t ∈ Domain)
    (p A G Y : ℝ) (hp : |p| ≤ 2) (hA : |A| ≤ 7) (hG : |G| ≤ 5) (hY : |Y| ≤ 15) :
    approx s u z t p A G Y - exactF s u z t p A G Y ≤ error u z t :=
  (le_abs_self _).trans (abs_approx_sub_exactF_le s sg u z t hu hz ht p A G Y hp hA hG hY)

#print axioms abs_approx_sub_exactF_le
#print axioms approx_sub_exactF_le

end
end DT.Lean23C
