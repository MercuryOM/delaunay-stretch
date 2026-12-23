import Joint19
open Real Set DT DT.Anchored19 DT.Transfer19 DT.Path19

namespace DT.Lean20C
noncomputable section

/-! # Lean20C: 缩放比 `scale` 与换向半径 `switchRadius` 的严格区间验证

基于 `DT.Path19.Ideal U X G B s` 证明：
1. 精确恒等式 `scale s G B = (sin (switchA B) / sin B) * exp (log (r G * x G) - log (r H * x H))`
   以及 `d/dg (log (s.r g * s.x g)) = -1 / s.x g`。
2. 利用 `DT.Anchored19.ode_x_tight_enclosure` 的 `segs[11..15]` 与 5 次有理倒数多项式
   `qLo_i, qHi_i`（经纯整数 Bernstein 非负证书在 Lean 内核检验），加上 `exp` 交替 Taylor 界
   与 `Anchored19.mem_sinMacPos`，**无需任何 `s.r` 假设、无需重复 B 组 `r,O` 积分**即可证明：
   `0.037042626 < scale s G B < 0.037042637`（误差 `< 5e-9`，比目标 `1e-6` 紧 200× 以上），
   以及 `0.036 < scale s G B < 0.038`。
3. 同时导出关于任意 `s.r G`（及 `s.r H`）区间的通用参数化 `switchRadius` 与 `scale` 定理，
   并在严格覆盖 `Lean18N` 与论文精确值的保守盒上给出具体数值界。
-/

/-! ## 1. 整数多项式与 Bernstein 非负证书内核 -/

def evalZPoly (cs : List ℤ) (x : ℝ) : ℝ :=
  match cs with
  | [] => 0
  | c :: cs' => (c : ℝ) + x * evalZPoly cs' x

def evalBern (bs : List ℤ) (t : ℝ) : ℝ :=
  match bs with
  | [] => 0
  | b :: bs' => (b : ℝ) * (1 - t) ^ bs'.length + t * evalBern bs' t

def polyAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: polyAdd xs ys

def polySub (xs ys : List ℤ) : List ℤ := polyAdd xs (ys.map (-·))

def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | x :: xs, ys => polyAdd (ys.map (x * ·)) (0 :: polyMul xs ys)

def polyPow (p : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => polyMul p (polyPow p n)

def polyCompLin (p : List ℤ) (c0 c1 D : ℤ) : List ℤ :=
  match p with
  | [] => []
  | c :: cs => polyAdd [c * D ^ cs.length] (polyMul [c0, c1] (polyCompLin cs c0 c1 D))

def bernToMono : List ℤ → List ℤ
  | [] => []
  | b :: bs => polyAdd ((polyPow [1, -1] bs.length).map (b * ·)) (0 :: bernToMono bs)

def polyTrim : List ℤ → List ℤ
  | [] => []
  | x :: xs =>
    match polyTrim xs with
    | [] => if x = 0 then [] else [x]
    | ys => x :: ys

lemma evalZPoly_nil (x : ℝ) : evalZPoly [] x = 0 := rfl
lemma evalZPoly_cons (c : ℤ) (cs : List ℤ) (x : ℝ) :
    evalZPoly (c :: cs) x = (c : ℝ) + x * evalZPoly cs x := rfl

lemma evalZPoly_map_neg (xs : List ℤ) (x : ℝ) :
    evalZPoly (xs.map (-·)) x = -evalZPoly xs x := by
  induction xs with
  | nil => simp [evalZPoly]
  | cons a as ih => simp [evalZPoly, ih]; ring

lemma evalZPoly_map_mul (k : ℤ) (xs : List ℤ) (x : ℝ) :
    evalZPoly (xs.map (k * ·)) x = (k : ℝ) * evalZPoly xs x := by
  induction xs with
  | nil => simp [evalZPoly]
  | cons a as ih => simp [evalZPoly, ih]; ring

lemma evalZPoly_polyAdd (xs ys : List ℤ) (x : ℝ) :
    evalZPoly (polyAdd xs ys) x = evalZPoly xs x + evalZPoly ys x := by
  induction xs generalizing ys with
  | nil => simp [polyAdd, evalZPoly]
  | cons a as ih =>
    cases ys with
    | nil => simp [polyAdd, evalZPoly]
    | cons b bs => simp [polyAdd, evalZPoly, ih]; ring

lemma evalZPoly_polySub (xs ys : List ℤ) (x : ℝ) :
    evalZPoly (polySub xs ys) x = evalZPoly xs x - evalZPoly ys x := by
  rw [polySub, evalZPoly_polyAdd, evalZPoly_map_neg]; ring

lemma evalZPoly_polyMul (xs ys : List ℤ) (x : ℝ) :
    evalZPoly (polyMul xs ys) x = evalZPoly xs x * evalZPoly ys x := by
  induction xs with
  | nil => simp [polyMul, evalZPoly]
  | cons a as ih =>
    simp [polyMul, evalZPoly_polyAdd, evalZPoly_map_mul, evalZPoly, ih]; ring

lemma evalZPoly_polyPow (p : List ℤ) (n : ℕ) (x : ℝ) :
    evalZPoly (polyPow p n) x = (evalZPoly p x) ^ n := by
  induction n with
  | zero => simp [polyPow, evalZPoly]
  | succ n ih => simp [polyPow, evalZPoly_polyMul, ih, pow_succ']

lemma evalZPoly_polyTrim (xs : List ℤ) (x : ℝ) :
    evalZPoly (polyTrim xs) x = evalZPoly xs x := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [polyTrim]
    cases h : polyTrim as with
    | nil => rw [h] at ih; simp only [evalZPoly] at ih ⊢; by_cases ha : a = 0 <;> simp [ha, evalZPoly, ← ih]
    | cons b bs => rw [h] at ih; exact congrArg (fun z => (a : ℝ) + x * z) ih

lemma evalZPoly_eq_of_trim_eq {xs ys : List ℤ} (h : polyTrim xs = polyTrim ys) (x : ℝ) :
    evalZPoly xs x = evalZPoly ys x := by
  have h1 := evalZPoly_polyTrim xs x
  have h2 := evalZPoly_polyTrim ys x
  rw [← h1, ← h2, h]

lemma evalZPoly_bernToMono (bs : List ℤ) (t : ℝ) :
    evalZPoly (bernToMono bs) t = evalBern bs t := by
  induction bs with
  | nil => simp [bernToMono, evalZPoly, evalBern]
  | cons b bs ih =>
    simp only [bernToMono, evalBern, evalZPoly_polyAdd, evalZPoly_map_mul, evalZPoly_polyPow, evalZPoly, ih]
    ring

lemma evalBern_nonneg (bs : List ℤ) (h : bs.all (· ≥ 0) = true)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ evalBern bs t := by
  induction bs with
  | nil => simp [evalBern]
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [evalBern]
    have hb : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast h.1
    have h1 : 0 ≤ (1 - t) ^ bs.length := pow_nonneg (by linarith [ht.2]) _
    have h2 : 0 ≤ evalBern bs t := ih h.2
    nlinarith [ht.1]

lemma evalBern_pos (bs : List ℤ) (hne : bs ≠ []) (h : bs.all (· > 0) = true)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 0 < evalBern bs t := by
  induction bs with
  | nil => exact (hne rfl).elim
  | cons b bs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [evalBern]
    have hb : (0 : ℝ) < (b : ℝ) := by exact_mod_cast h.1
    cases bs with
    | nil => simp [evalBern]; exact h.1
    | cons b2 bs2 =>
      have hpos_rec : 0 < evalBern (b2 :: bs2) t := ih (List.cons_ne_nil _ _) (by simpa using h.2)
      by_cases ht0 : t = 0
      · subst ht0; simp; exact h.1
      · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        have h1 : 0 ≤ (1 - t) ^ (b2 :: bs2).length := pow_nonneg (by linarith [ht.2]) _
        nlinarith

lemma evalZPoly_polyCompLin (p : List ℤ) (c0 c1 D : ℤ) (hD : (D : ℝ) ≠ 0) (t : ℝ) :
    evalZPoly (polyCompLin p c0 c1 D) t =
      (D : ℝ) ^ (p.length - 1) * evalZPoly p (((c0 : ℝ) + (c1 : ℝ) * t) / (D : ℝ)) := by
  induction p with
  | nil => simp [polyCompLin, evalZPoly]
  | cons c cs ih =>
    cases cs with
    | nil => simp [polyCompLin, evalZPoly, polyAdd, polyMul]
    | cons c2 cs2 =>
      change evalZPoly (polyAdd [c * D ^ (c2 :: cs2).length] (polyMul [c0, c1] (polyCompLin (c2 :: cs2) c0 c1 D))) t = _
      rw [evalZPoly_polyAdd, evalZPoly_polyMul, ih]
      simp only [evalZPoly, List.length_cons, Nat.add_sub_cancel]
      push_cast; field_simp [hD]; ring

lemma evalZPoly_eq_evalZ (p : List ℤ) (u : ℝ) :
    evalZPoly p u = SR * evalZ p u := by
  induction p with
  | nil => simp [evalZPoly, evalZ]
  | cons a as ih => simp only [evalZPoly, evalZ, ih]; field_simp [SR_ne]

/-! ## 2. 精确常数与 `log (r * x)` 导数 / `exp` 交替 Taylor 界 -/

def QS : ℤ := 1000000000000
def QSR : ℝ := (QS : ℝ)
lemma QSR_pos : (0 : ℝ) < QSR := by unfold QSR QS; norm_num
lemma QSR_ne : QSR ≠ 0 := QSR_pos.ne'
def Du : ℤ := 200000
def Wn : ℤ := 2851
def DuR : ℝ := (Du : ℝ)
lemma DuR_pos : (0 : ℝ) < DuR := by unfold DuR Du; norm_num
lemma DuR_ne : DuR ≠ 0 := DuR_pos.ne'

lemma segWZ_div_SR : (segWZ : ℝ) / SR = (Wn : ℝ) / DuR := by
  unfold segWZ SR S Wn DuR Du; norm_num

def evalQ (cs : List ℤ) (u : ℝ) : ℝ := evalZPoly cs u / QSR

def polyIntCoeffs (cs : List ℤ) (k : ℕ) : List ℤ :=
  match cs with
  | [] => []
  | c :: cs' => (c * (60 / (k : ℤ))) :: polyIntCoeffs cs' (k + 1)

def evalQInt (cs : List ℤ) (u : ℝ) : ℝ :=
  u * evalZPoly (polyIntCoeffs cs 1) u / (60 * QSR)

lemma hasDerivAt_evalQInt5 (c0 c1 c2 c3 c4 c5 : ℤ) (u : ℝ) :
    HasDerivAt (fun x => evalQInt [c0, c1, c2, c3, c4, c5] x)
      (evalQ [c0, c1, c2, c3, c4, c5] u) u := by
  have hfun : (fun x : ℝ => evalQInt [c0, c1, c2, c3, c4, c5] x) =
      fun x : ℝ => ((((c0 * 60 : ℤ) : ℝ) * x + ((c1 * 30 : ℤ) : ℝ) * x ^ 2) +
        (((c2 * 20 : ℤ) : ℝ) * x ^ 3 + ((c3 * 15 : ℤ) : ℝ) * x ^ 4) +
        (((c4 * 12 : ℤ) : ℝ) * x ^ 5 + ((c5 * 10 : ℤ) : ℝ) * x ^ 6)) / (60 * QSR) := by
    ext x; simp only [evalQInt, polyIntCoeffs, evalZPoly]; norm_num; ring
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ => ((c0 * 60 : ℤ) : ℝ) * x) (((c0 * 60 : ℤ) : ℝ) * 1) u :=
    (hasDerivAt_id u).const_mul _
  have h2 : HasDerivAt (fun x : ℝ => ((c1 * 30 : ℤ) : ℝ) * x ^ 2) (((c1 * 30 : ℤ) : ℝ) * (2 * u ^ 1)) u :=
    (hasDerivAt_pow 2 u).const_mul _
  have h3 : HasDerivAt (fun x : ℝ => ((c2 * 20 : ℤ) : ℝ) * x ^ 3) (((c2 * 20 : ℤ) : ℝ) * (3 * u ^ 2)) u :=
    (hasDerivAt_pow 3 u).const_mul _
  have h4 : HasDerivAt (fun x : ℝ => ((c3 * 15 : ℤ) : ℝ) * x ^ 4) (((c3 * 15 : ℤ) : ℝ) * (4 * u ^ 3)) u :=
    (hasDerivAt_pow 4 u).const_mul _
  have h5 : HasDerivAt (fun x : ℝ => ((c4 * 12 : ℤ) : ℝ) * x ^ 5) (((c4 * 12 : ℤ) : ℝ) * (5 * u ^ 4)) u :=
    (hasDerivAt_pow 5 u).const_mul _
  have h6 : HasDerivAt (fun x : ℝ => ((c5 * 10 : ℤ) : ℝ) * x ^ 6) (((c5 * 10 : ℤ) : ℝ) * (6 * u ^ 5)) u :=
    (hasDerivAt_pow 6 u).const_mul _
  exact (((h1.add h2).add (h3.add h4)).add (h5.add h6)).div_const (60 * QSR) |>.congr_deriv (by
    simp only [evalQ, evalZPoly]; push_cast; field_simp [QSR_ne]; ring)

lemma hasDerivAt_log_rx (s : StripData) {z : ℝ} (hz : z ∈ Icc s.lo s.hi) :
    HasDerivAt (fun t => Real.log (s.r t * s.x t)) (-(1 / s.x z)) z := by
  have hr : 0 < s.r z := s.hr_pos z hz
  have hx : 0 < s.x z := s.x_pos hz
  have hmul : HasDerivAt (fun t => s.r t * s.x t) (-s.r z) z := by
    apply ((s.hd_r z hz).mul (s.hd_x z hz)).congr_deriv
    have hxne := hx.ne'; field_simp; ring
  exact (hmul.log (mul_pos hr hx).ne').congr_deriv (by field_simp [hr.ne', hx.ne'])

lemma log_rx_antitoneOn (s : StripData) :
    AntitoneOn (fun t => Real.log (s.r t * s.x t)) (Icc s.lo s.hi) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
  · exact fun z hz => (hasDerivAt_log_rx s hz).continuousAt.continuousWithinAt
  · exact fun z hz => (hasDerivAt_log_rx s (interior_subset hz)).differentiableAt.differentiableWithinAt
  · intro z hz
    rw [(hasDerivAt_log_rx s (interior_subset hz)).deriv]
    exact neg_nonpos.mpr (one_div_pos.mpr (s.x_pos (interior_subset hz))).le

lemma seg_log_rx_bounds (s : StripData) {m a b : ℝ}
    {c0 c1 c2 c3 c4 c5 d0 d1 d2 d3 d4 d5 : ℤ}
    (ha : s.lo ≤ a) (hb : b ≤ s.hi) (hab : a ≤ b)
    (hlo : ∀ g ∈ Icc a b, evalQ [c0, c1, c2, c3, c4, c5] (g - m) ≤ 1 / s.x g)
    (hhi : ∀ g ∈ Icc a b, 1 / s.x g ≤ evalQ [d0, d1, d2, d3, d4, d5] (g - m)) :
    -(evalQInt [d0, d1, d2, d3, d4, d5] (b - m) - evalQInt [d0, d1, d2, d3, d4, d5] (a - m)) ≤
      Real.log (s.r b * s.x b) - Real.log (s.r a * s.x a) ∧
    Real.log (s.r b * s.x b) - Real.log (s.r a * s.x a) ≤
      -(evalQInt [c0, c1, c2, c3, c4, c5] (b - m) - evalQInt [c0, c1, c2, c3, c4, c5] (a - m)) := by
  have hm : Icc a b ⊆ Icc s.lo s.hi := fun z hz => ⟨ha.trans hz.1, hz.2.trans hb⟩
  have hsh : ∀ g : ℝ, HasDerivAt (fun t => t - m) 1 g := fun g => (hasDerivAt_id g).sub_const m
  have hanti : AntitoneOn (fun t => Real.log (s.r t * s.x t) + evalQInt [c0, c1, c2, c3, c4, c5] (t - m)) (Icc a b) := by
    have hd : ∀ g ∈ Icc a b, HasDerivAt (fun t => Real.log (s.r t * s.x t) + evalQInt [c0, c1, c2, c3, c4, c5] (t - m))
        (-(1 / s.x g) + evalQ [c0, c1, c2, c3, c4, c5] (g - m)) g := fun g hg => by
      have hc := (hasDerivAt_evalQInt5 c0 c1 c2 c3 c4 c5 (g - m)).comp g (hsh g)
      rw [mul_one] at hc
      exact (hasDerivAt_log_rx s (hm hg)).add hc
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun g hg => (hd g hg).continuousAt.continuousWithinAt
    · exact fun g hg => (hd g (interior_subset hg)).differentiableAt.differentiableWithinAt
    · intro g hg; rw [(hd g (interior_subset hg)).deriv]; linarith [hlo g (interior_subset hg)]
  have hmono : MonotoneOn (fun t => Real.log (s.r t * s.x t) + evalQInt [d0, d1, d2, d3, d4, d5] (t - m)) (Icc a b) := by
    have hd : ∀ g ∈ Icc a b, HasDerivAt (fun t => Real.log (s.r t * s.x t) + evalQInt [d0, d1, d2, d3, d4, d5] (t - m))
        (-(1 / s.x g) + evalQ [d0, d1, d2, d3, d4, d5] (g - m)) g := fun g hg => by
      have hc := (hasDerivAt_evalQInt5 d0 d1 d2 d3 d4 d5 (g - m)).comp g (hsh g)
      rw [mul_one] at hc
      exact (hasDerivAt_log_rx s (hm hg)).add hc
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun g hg => (hd g hg).continuousAt.continuousWithinAt
    · exact fun g hg => (hd g (interior_subset hg)).differentiableAt.differentiableWithinAt
    · intro g hg; rw [(hd g (interior_subset hg)).deriv]; linarith [hhi g (interior_subset hg)]
  have h1 := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have h2 := hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  constructor <;> linarith

/-- `exp` 交替 Taylor 部分和 `∑_{k=0}^n x^k / k!`。 -/
def expT (n : ℕ) (x : ℝ) : ℝ :=
  (Finset.range (n + 1)).sum fun k => x ^ k / (k.factorial : ℝ)

lemma hasDerivAt_expT (n : ℕ) (x : ℝ) :
    HasDerivAt (expT (n + 1)) (expT n x) x := by
  unfold expT
  have hsum : (fun y : ℝ => (Finset.range (n + 2)).sum fun k => y ^ k / (k.factorial : ℝ)) =
      fun y : ℝ => 1 + (Finset.range (n + 1)).sum fun k => y ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    ext y; rw [Finset.sum_range_succ']; simp [add_comm]
  rw [hsum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      HasDerivAt (fun y : ℝ => y ^ (k + 1) / ((k + 1).factorial : ℝ)) (x ^ k / (k.factorial : ℝ)) x := by
    intro k _
    apply ((hasDerivAt_pow (k + 1) x).div_const ((k + 1).factorial : ℝ)).congr_deriv
    rw [Nat.factorial_succ]; push_cast
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hk1, hkf]
  have hd := (hasDerivAt_const x (1 : ℝ)).add (HasDerivAt.sum hterm)
  rw [zero_add] at hd
  have hfun : (fun y : ℝ => 1 + (Finset.range (n + 1)).sum fun k => y ^ (k + 1) / ((k + 1).factorial : ℝ)) =
      (fun x : ℝ => (1 : ℝ)) + (Finset.range (n + 1)).sum fun k (y : ℝ) => y ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    ext y; simp [Finset.sum_apply]
  rw [hfun]; exact hd

lemma expT_sandwich (n : ℕ) :
    (∀ x : ℝ, x ≤ 0 → if Even n then Real.exp x ≤ expT n x else expT n x ≤ Real.exp x) := by
  induction n with
  | zero =>
    intro x hx; simp [expT, Real.exp_le_one_iff.mpr hx]
  | succ n ih =>
    intro x hx
    have hhd : ∀ y : ℝ, HasDerivAt (fun t => Real.exp t - expT (n + 1) t) (Real.exp y - expT n y) y :=
      fun y => (Real.hasDerivAt_exp y).sub (hasDerivAt_expT n y)
    have h0 : Real.exp 0 - expT (n + 1) 0 = 0 := by
      simp [expT, Finset.sum_range_succ']
    by_cases he : Even n
    · have ho : ¬Even (n + 1) := by simpa [Nat.even_add_one] using he
      simp only [ho, ↓reduceIte]
      have hanti : AntitoneOn (fun t => Real.exp t - expT (n + 1) t) (Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0)
        · exact fun y _ => (hhd y).continuousAt.continuousWithinAt
        · exact fun y _ => (hhd y).differentiableAt.differentiableWithinAt
        · intro y hy; rw [(hhd y).deriv]; have := ih y (interior_subset hy); simp only [he, ↓reduceIte] at this; linarith
      have := hanti hx (Set.mem_Iic.mpr le_rfl) hx; linarith
    · have he1 : Even (n + 1) := by simpa [Nat.even_add_one] using he
      simp only [he1, ↓reduceIte]
      have hmono : MonotoneOn (fun t => Real.exp t - expT (n + 1) t) (Iic 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Iic 0)
        · exact fun y _ => (hhd y).continuousAt.continuousWithinAt
        · exact fun y _ => (hhd y).differentiableAt.differentiableWithinAt
        · intro y hy; rw [(hhd y).deriv]; have := ih y (interior_subset hy); simp only [he, ↓reduceIte] at this; linarith
      have := hmono hx (Set.mem_Iic.mpr le_rfl) hx; linarith

lemma expT7_le_exp {x : ℝ} (hx : x ≤ 0) : expT 7 x ≤ Real.exp x := by
  have := expT_sandwich 7 x hx; norm_num at this; exact this

lemma exp_le_expT8 {x : ℝ} (hx : x ≤ 0) : Real.exp x ≤ expT 8 x := by
  have := expT_sandwich 8 x hx; norm_num at this; exact this

lemma scale_eq_sin_ratio_mul_exp (s : StripData) {G B : ℝ}
    (hG : G ∈ Icc s.lo s.hi) (hH : hOf G B ∈ Icc s.lo s.hi) :
    scale s G B = (Real.sin (switchA B) / Real.sin B) *
      Real.exp (Real.log (s.r G * s.x G) - Real.log (s.r (hOf G B) * s.x (hOf G B))) := by
  have hg_pos : 0 < s.r G * s.x G := mul_pos (s.hr_pos G hG) (s.x_pos hG)
  have hh_pos : 0 < s.r (hOf G B) * s.x (hOf G B) := mul_pos (s.hr_pos _ hH) (s.x_pos hH)
  rw [Real.exp_sub, Real.exp_log hg_pos, Real.exp_log hh_pos]
  unfold scale glueScale switchRadius
  ring

/-! ## 3. `segs[11..15]` 的 5 次有理倒数与 Bernstein 证书 -/

/-- 通用引理：若 `1 - qLo*pHi ≥ 0`、`qHi*pLo - 1 ≥ 0`、`pLo > 0` 在 `[-w, w]` 上由 Bernstein 证书成立，
    且 `evalZ pLo u ≤ x ≤ evalZ pHi u`，则 `evalQ qLo u ≤ 1/x ≤ evalQ qHi u`。 -/
lemma recip_bounds_of_bern (pLo pHi qLo qHi b1 b2 b3 : List ℤ)
    (hpl : pLo.length = 11) (hph : pHi.length = 11)
    (hql : qLo.length = 6) (hqh : qHi.length = 6)
    (heq1 : polyTrim (polySub [S * QS * Du ^ 15]
              (polyMul (polyCompLin qLo (-Wn) (2 * Wn) Du) (polyCompLin pHi (-Wn) (2 * Wn) Du))) = polyTrim (bernToMono b1))
    (hnn1 : b1.all (· ≥ 0) = true)
    (heq2 : polyTrim (polySub
              (polyMul (polyCompLin qHi (-Wn) (2 * Wn) Du) (polyCompLin pLo (-Wn) (2 * Wn) Du)) [S * QS * Du ^ 15]) = polyTrim (bernToMono b2))
    (hnn2 : b2.all (· ≥ 0) = true)
    (heq3 : polyTrim (polyCompLin pLo (-Wn) (2 * Wn) Du) = polyTrim (bernToMono b3))
    (hne3 : b3 ≠ []) (hpos3 : b3.all (· > 0) = true)
    {u x : ℝ} (hu : u ∈ Icc (-(segWZ : ℝ) / SR) ((segWZ : ℝ) / SR))
    (hxl : evalZ pLo u ≤ x) (hxh : x ≤ evalZ pHi u) :
    evalQ qLo u ≤ 1 / x ∧ 1 / x ≤ evalQ qHi u := by
  have hw_eq : (segWZ : ℝ) / SR = (Wn : ℝ) / DuR := segWZ_div_SR
  set t : ℝ := (u * DuR + (Wn : ℝ)) / (2 * (Wn : ℝ))
  have hwn_pos : (0 : ℝ) < (Wn : ℝ) := by unfold Wn; norm_num
  have ht_mem : t ∈ Icc (0 : ℝ) 1 := by
    have h1 : -(Wn : ℝ) / DuR ≤ u := by
      have hh := hu.1; rwa [neg_div, hw_eq, ← neg_div] at hh
    have h2 : u ≤ (Wn : ℝ) / DuR := by
      have hh := hu.2; rwa [hw_eq] at hh
    have h1' : -(Wn : ℝ) ≤ u * DuR := by rwa [div_le_iff₀ DuR_pos] at h1
    have h2' : u * DuR ≤ (Wn : ℝ) := by rwa [le_div_iff₀ DuR_pos] at h2
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
  have hu_t : (((-Wn : ℤ) : ℝ) + ((2 * Wn : ℤ) : ℝ) * t) / (Du : ℝ) = u := by
    dsimp [t]; push_cast; change (-(Wn : ℝ) + 2 * (Wn : ℝ) * ((u * DuR + (Wn : ℝ)) / (2 * (Wn : ℝ)))) / DuR = u
    field_simp [hwn_pos.ne', DuR_ne]; ring
  have hpLo_pos : 0 < evalZ pLo u := by
    have h3 := evalZPoly_eq_of_trim_eq heq3 t
    rw [evalZPoly_bernToMono, evalZPoly_polyCompLin _ _ _ _ (by unfold Du; norm_num), hu_t, hpl] at h3
    have hpos := evalBern_pos b3 hne3 hpos3 ht_mem
    have hD10 : (0 : ℝ) < (Du : ℝ) ^ 10 := by unfold Du; norm_num
    have hz : 0 < evalZPoly pLo u := by
      have hmul : 0 < (Du : ℝ) ^ 10 * evalZPoly pLo u := by
        have : (11 - 1 : ℕ) = 10 := rfl; rw [this] at h3; linarith
      exact pos_of_mul_pos_right hmul hD10.le
    rw [evalZPoly_eq_evalZ] at hz; exact pos_of_mul_pos_right hz SR_pos.le
  have hx_pos : 0 < x := lt_of_lt_of_le hpLo_pos hxl
  have hpHi_pos : 0 < evalZ pHi u := lt_of_lt_of_le hx_pos hxh
  have hscale_pos : (0 : ℝ) < SR * QSR * (Du : ℝ) ^ 15 := by
    have : (0 : ℝ) < (Du : ℝ) ^ 15 := by unfold Du; norm_num
    exact mul_pos (mul_pos SR_pos QSR_pos) this
  have hqLo_mul : evalQ qLo u * evalZ pHi u ≤ 1 := by
    have h1 := evalZPoly_eq_of_trim_eq heq1 t
    rw [evalZPoly_bernToMono, evalZPoly_polySub, evalZPoly_polyMul,
        evalZPoly_polyCompLin _ _ _ _ (by unfold Du; norm_num),
        evalZPoly_polyCompLin _ _ _ _ (by unfold Du; norm_num), hu_t, hql, hph] at h1
    have hnn := evalBern_nonneg b1 hnn1 ht_mem
    have hconst : evalZPoly [S * QS * Du ^ 15] t = SR * QSR * (Du : ℝ) ^ 15 := by
      simp [evalZPoly, SR, QSR]
    rw [hconst] at h1
    have hmul : (Du : ℝ) ^ 15 * (evalZPoly qLo u * evalZPoly pHi u) ≤ SR * QSR * (Du : ℝ) ^ 15 := by
      have h5 : (6 - 1 : ℕ) = 5 := rfl; have h10 : (11 - 1 : ℕ) = 10 := rfl
      rw [h5, h10] at h1
      have : (Du : ℝ) ^ 5 * evalZPoly qLo u * ((Du : ℝ) ^ 10 * evalZPoly pHi u) =
          (Du : ℝ) ^ 15 * (evalZPoly qLo u * evalZPoly pHi u) := by ring
      linarith
    rw [evalZPoly_eq_evalZ pHi u] at hmul
    have hq_eq : evalZPoly qLo u = QSR * evalQ qLo u := by unfold evalQ; field_simp [QSR_ne]
    rw [hq_eq] at hmul
    have hsub : evalQ qLo u * evalZ pHi u * (SR * QSR * (Du : ℝ) ^ 15) ≤ 1 * (SR * QSR * (Du : ℝ) ^ 15) := by linarith
    exact le_of_mul_le_mul_right hsub hscale_pos
  have hqHi_mul : 1 ≤ evalQ qHi u * evalZ pLo u := by
    have h2 := evalZPoly_eq_of_trim_eq heq2 t
    rw [evalZPoly_bernToMono, evalZPoly_polySub, evalZPoly_polyMul,
        evalZPoly_polyCompLin _ _ _ _ (by unfold Du; norm_num),
        evalZPoly_polyCompLin _ _ _ _ (by unfold Du; norm_num), hu_t, hqh, hpl] at h2
    have hnn := evalBern_nonneg b2 hnn2 ht_mem
    have hconst : evalZPoly [S * QS * Du ^ 15] t = SR * QSR * (Du : ℝ) ^ 15 := by
      simp [evalZPoly, SR, QSR]
    rw [hconst] at h2
    have hmul : SR * QSR * (Du : ℝ) ^ 15 ≤ (Du : ℝ) ^ 15 * (evalZPoly qHi u * evalZPoly pLo u) := by
      have h5 : (6 - 1 : ℕ) = 5 := rfl; have h10 : (11 - 1 : ℕ) = 10 := rfl
      rw [h5, h10] at h2
      have : (Du : ℝ) ^ 5 * evalZPoly qHi u * ((Du : ℝ) ^ 10 * evalZPoly pLo u) =
          (Du : ℝ) ^ 15 * (evalZPoly qHi u * evalZPoly pLo u) := by ring
      linarith
    rw [evalZPoly_eq_evalZ pLo u] at hmul
    have hq_eq : evalZPoly qHi u = QSR * evalQ qHi u := by unfold evalQ; field_simp [QSR_ne]
    rw [hq_eq] at hmul
    have hsub : 1 * (SR * QSR * (Du : ℝ) ^ 15) ≤ evalQ qHi u * evalZ pLo u * (SR * QSR * (Du : ℝ) ^ 15) := by linarith
    exact le_of_mul_le_mul_right hsub hscale_pos
  constructor
  · have hstep1 : evalQ qLo u ≤ 1 / evalZ pHi u := (le_div_iff₀ hpHi_pos).mpr hqLo_mul
    have hstep2 : 1 / evalZ pHi u ≤ 1 / x := one_div_le_one_div_of_le hx_pos hxh
    exact hstep1.trans hstep2
  · have hstep1 : 1 / x ≤ 1 / evalZ pLo u := one_div_le_one_div_of_le hpLo_pos hxl
    have hstep2 : 1 / evalZ pLo u ≤ evalQ qHi u := (div_le_iff₀ hpLo_pos).mpr hqHi_mul
    exact hstep1.trans hstep2

-- Segment 11: m = -0.411235
private def qLo_11 : List ℤ := [1554444641054, 1598380463703, 1319010844028, 1156059590330, 985367638695, 771408529241]
private def qHi_11 : List ℤ := [1554444641104, 1598380463799, 1319010844464, 1156059591090, 985367639670, 771408530358]
private def b1_11 : List ℤ := [50956695023819974093394755207675304119232581164202404721252556147587552974660524393300011366092072347, 755174548288398916717446016551566758716775202131662456455211699932393685351511758202511677094744659489, 5703134536759892791478048399920378921573848300757360494894012592417638460332055641003074099495698298372, 28104245481856112537175281129698434301866235516696579671137821373161853083885042489812011362348323589780, 98470946239935155489277778298473521485080029522636569908017052024668646858803549753649450791399006914320, 256670818886207205410531582499477611568327088862803389688682899869924558277758376966765763821759713731384, 513060599781994064416746664019328814400929893052929387233775279382378457320397979054133444486742771934308, 803804712765370586303071586259137944259223571140868422386501027643883728911096740733581746350844665382484, 1001518206661534704556581273342291576490020565792336046169573654560139746188677328477128255412382931743790, 999785583799865057592049906362016521491878153046740098093276064897462124234804712439052002980509770656210, 799632421485561507676994296038895432505508102108583562258994038528835825771974297348941000863369929817516, 508615928381540039544601503599223647111716075768194166040933759504873356684912916866291600013302485665692, 253553476105356542022060275156379339792722526252256514472428104537209345133986051961647740178240286268616, 96934011983528454958401201089874924403521231264558985297818323487123148489392076552393257285503181885680, 27570869494984405307419159997266661138847936845310601280860239442506510260462822646636649434371385210220, 5576942562844604115330705542123359001418458864247331494248834270727020735216889577323185829069264901628, 736377602382130055969165544236599961197865544025755776736366375696242452391254592467084722631897740511, 49570194031762912740843053895991103332410333759364870946057252911815897581732616577920679567849527653]
private def b2_11 : List ℤ := [34278310955536011472403097299835530257275218566706529571372517943487357551956239960153994879677324414, 691344887361249222404802656131396723826832923985661409486281031779835589845423467183670195183461982618, 5849231396392059765883526003332789665681775836640958746670611625662040984908783979472076272864270255464, 29558715114542099970312541130089592020881566328163631305690547440552176829813680801469325303076996452360, 103003648858706406018419776605830975353290480187449267188478834980775673679488166286710044811562930471840, 266264846829984985690521680953371187143864212692638577231060978134916168681580580308670107167088168626608, 531015590370608530855944221730859407355335341534569893163202424444305883350052631582819442721029285286696, 834067735720898168199417471502693217784779396410893214701827715221962638406516741640340749693255429564808, 1042301748879105238532558232786766981661006163771400729978686226808209123553017843824555885514362264487980, 1040516539195938771521742021790818532958636038659416329410143912994797622870079986010550796456367316312020, 829797223517831202612597503876444848620381916365092723145119390268404929707160524727316734365285408835192, 526505761826570245964007163371156792313759455212113045041708803843972514415047933387087889241717453913304, 263114027677608809599171222640833271521251535213641136319005267743655617830607369399992420832911831373392, 101440934705065702615506981105425498075018149361527764450932077920357101646156953884052902282553959128160, 29009670750728367881664172323621323654076303989271205601735992845271836423263018309498164837259733147640, 5719577582863945696668368999734405350273295103611771021205255390763635332696004626948311732457624144536, 673240834096404176448591751010566638719207883367379327529878765771407113949705649675076649844598817382, 33204732807386573578619306579377628961053307650005427944428020898306228262695873696247928299589875586]
private def b3_11 : List ℤ := [6684402751518741872951639399879515092939159012391978190493297514635598017, 73334182589759717063101945886141042423381492558805969470046968806183217847, 365700812446240997270063846637852305213363808647482310881302321829017130595, 1094195536011777199861705407880488374434528283746084341052279577985727348725, 2182584042973454415397293229934816031618709422978648791761751353697831021530, 3047497265324047009639695879760351619257803421997332395056750405817256083286, 3039386279352829293494659444720889771684257263239888502231230628865304883286, 2165203332527957066114532692814121309362574262340582415054978750405252621530, 1079711566939424206816000665671737072003347913768799753877391466461702948725, 358941596289918583861587139205272307100278872712058505057655565588848730595, 71596087948287127986995973634825304387382432352788663057830931631508417847, 6491279668295206297341734453625347421433666645136374308288731396731998017]

private lemma seg_recip_11 {u x : ℝ}
    (hu : u ∈ Icc (-(segWZ : ℝ) / SR) ((segWZ : ℝ) / SR))
    (hxl : evalZ (segs[11]'(by decide)).pLo u ≤ x)
    (hxh : x ≤ evalZ (segs[11]'(by decide)).pHi u) :
    evalQ qLo_11 u ≤ 1 / x ∧ 1 / x ≤ evalQ qHi_11 u :=
  recip_bounds_of_bern (segs[11]'(by decide)).pLo (segs[11]'(by decide)).pHi
    qLo_11 qHi_11 b1_11 b2_11 b3_11
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    hu hxl hxh

-- Segment 12: m = -0.382725
private def qLo_12 : List ℤ := [1601114042365, 1676503411969, 1422878093126, 1274942776609, 1101725926102, 862087279209]
private def qHi_12 : List ℤ := [1601114042419, 1676503412095, 1422878093693, 1274942777617, 1101725927425, 862087280759]
private def b1_12 : List ℤ := [51734477971688592477935295658476960672103039592976196918847640316568177398678252912260367128931911434, 764254664609405169423582122252752194753056107464198242653112728014930075058005780792516349897531551358, 5763607881783482630318610627217216827004412722370569398198594292113936577151795140595183180195068468984, 28393451193973651892070607042058427212696211115968760595557173290584243258193250976993168149111072627160, 99492717777984463470989139980836366156881235903122945953434240152230711303163438382587369279607176003040, 259362654241328812180180131503418238439034179972964988534541087933241740513550261015360594199904858076048, 518455390410993981826785373522700083876079025015762888747071131866258508209462490764074098609003926161976, 812229636071666682393287208740357038051911483359956005353813837456025825750229846759791126850709053340248, 1011980361127853752766377030797560959302630197752052164669830437329858446773271078266062529970713107449380, 1010233372200786578834741929048346122355463500593128495403126685439445727455644673611949195267304022150620, 808018935624474990496212392567421635549062166295981928001889895980041505602493363846667790673256687459752, 513964503349838368634053378324631248411669926104707870376411714450853654451265309100029557512108784238024, 256211258831014744181305016470202803735221874342006084655288548148613615272926339131196653800095141923952, 97940242648099876974045374840199157317765779763605787266698259888002014733641143139680117433725419196960, 27855585856948216476481572929114058875758707548943473185729425031207555228037841009994126576127602572840, 5636321160942213086784107333933181766944236477085964638420765375863382116075488996342804231074544331016, 745132346671106395553080129288398716690277380166969191638879559359152856094975205909987543872358048642, 50288804450837671913833364803834249761626505117929588777363437968481646342020619060920006164714488566]
private def b2_12 : List ℤ := [32768720744371532120458494891075114180151711994230793110181601575311427989976710673445631474004248266, 669839501538746546816815564042550766646870212943470927160530908209139876692934084790728166245697572542, 5689475717664734914337998712550127554422378041561085391125200190526498866424281949468841799931289268216, 28773677900365506943068431745250204807649745546895149476745596386495033380489718421640770402055074650840, 100248431694492709321730910868909619744378864560441352916181684002959941266504387780480570623922830228960, 259070990335900631241647273676477718803077301598735785500948656723424326102577513201667826204946926462352, 516626293178491914971926578661923889160781820006961817814642796040242659392976814155828328336915527168824, 811523042269047715488169174302041749943432177535410581878410299507784942505451493259703766472730430008152, 1014207290602966085553314237565835352164581477333122571312969665692522540680622917728105438995008526579620, 1012453200268658887956644394242728808099239723340275073737162205452793615995611826997273717099174172620380, 807331149999478597414466973141718814740677821197976875513118010323051812436031629110414721338904171591848, 512205334198909639340817612615933745994154973139495399358237111873681116669945497388865724873862453631176, 255984087973381567426835427709689033445181195060855944161644150524434761740063945729096973795053073537648, 98716030643986460129554620569447128497939540819123707343146511246012667647769107466941127894179640171040, 28234283293218137554679928387090142164698089567528549232417066846623948436485365504445609333721555749160, 5562136908306268760775934869245090302349227780884656138099960225147828892483937772088693455671856331784, 652236907260262157191446777391945911098202519557572864791244778062525752900681331486070145069021627458, 31766060984524439109702734833002785510440026236175640089127676451328928977971407027645431133748551734]
private def b3_12 : List ℤ := [6491279668295155097282888039121113955350039080107826903592476621892482526, 71212064754206795939643519142827807472941136048546387552877621341108457266, 355101364349117986875797318943748085154861226356004487043325820981110488410, 1062430497737087983233752277218991788799061182619204565932416861647865410550, 2119120345488465819316892779434042592121967674121106180242231705339565027340, 2958740695479884464784092023581353633738265629102127966593312293122429333908, 2950721994217520898419362724885930851116883924724475662893977955960515733908, 2101937389532329585847599005610198594604921806775776631134264610648409827340, 1048111326642626286377827341648486168386230334747670656886020030228822210550, 348419055715337279590884349064362159632312781038015030365541620836435288410, 69493746950018842394372947048671189264706800970635186030852010868094057266, 6300354097198879085564825382266015752497464416329418421586992403751682526]

private lemma seg_recip_12 {u x : ℝ}
    (hu : u ∈ Icc (-(segWZ : ℝ) / SR) ((segWZ : ℝ) / SR))
    (hxl : evalZ (segs[12]'(by decide)).pLo u ≤ x)
    (hxh : x ≤ evalZ (segs[12]'(by decide)).pHi u) :
    evalQ qLo_12 u ≤ 1 / x ∧ 1 / x ≤ evalQ qHi_12 u :=
  recip_bounds_of_bern (segs[12]'(by decide)).pLo (segs[12]'(by decide)).pHi
    qLo_12 qHi_12 b1_12 b2_12 b3_12
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    hu hxl hxh

-- Segment 13: m = -0.354215
private def qLo_13 : List ℤ := [1650097987860, 1760849851545, 1537502213206, 1407846587229, 1231364171241, 957234293190]
private def qHi_13 : List ℤ := [1650097987917, 1760849851709, 1537502213950, 1407846588571, 1231364173045, 957234295349]
private def b1_13 : List ℤ := [49871423286469410483657032201870794989294033878795208519545065843100766423455899658345021168524578100, 732230233659155591221654157303336836807773471793930317940515429044415995406451171542638038799780484700, 5506933529686823901284894991012907854101951305247548946179281644006176786034737461989421619960667935600, 27111456634761870620322402251076649200532020825188046501494124951851060987160851201949109022142009694000, 95012080741485286649791979757734627051139613578340888860261114457251787878662394988569070601336163736000, 247725453626085051816308209826994277770805764981325012031310406949405002100584935161815702479172507143200, 495200521715554246033657906834559183935880794818796141262163968028835209325434358070066932580604546428400, 775718065881207668380085950500527346788586257711907558476277562504803422962084364044442543705676058673200, 966387044308754768757915160760094153983611917026983965979591929476529557016069086574235146928913053317000, 964689050541300894499719764451392337445045850684607066457683387518404520024056276080537202075215346683000, 771619607619912257586299915609413567321973014400280972371993230275508672014913745690939158286067141326800, 490821224864624376332150370388095107879519537202837182596225526981205139739236657471187620697377053571600, 244649850095299772001879568272278158488171252749862207605603404250078190259766331742134697520827492856800, 93498844333279135607148532069469972333521977571227802966077063204085277104788349505647843270364636264000, 26588565765659697405111495717102961798421116219707559990647923844724557838672783433030744364378790306000, 5383139854865235820971850614825342248261818512448947825202490258836064189179225273900842197470532064400, 713383968075966336719797345602568771711045866901919775039602957222748114023106139376483076743619515300, 48393197931899415215642060315629496918999038664452827788922202365096897502890088976498513782075421900]
private def b2_13 : List ℤ := [29902837954873271420493263279291639146426397994444659429588768074091660134799676177670241468378532490, 621526847696881339593399813623899634076946907528418306498569108139045263809452804256805594659303477630, 5303894929001650059882795491398572285061107823776867498861717357211022258137942375380932439258075669240, 26846617936947867935833116320257292891685935007679543837821260591636780535696773688214672359067943152600, 93505198899759209169262336782128882461928851488162875847507546130785558759762281998795824717559995794400, 241546584888863968356472655941206286986535305336341943447909322980196440050756967430945773647854109947280, 481599100677106593250880876545048069352577365733178880449954091047749514868185905346489124083576104226360, 756513556129885482574398381778449469089411281884300517819859373742191916424301925126935500472392520584280, 945481050767906843913540004801810536532409314768129915850084756310545821483728769562297800756683055339300, 943760189361231804730590103689330135450000991014384155817234623662454082443715960338919516686364766260700, 752406756596624377843624959760011926473127031714018226607820623910777083756152051699321448641511836215720, 477275839977378773293085505726403980833491586632020818162351554751038134700673919166453573753030214173640, 238530386159191973022211230480327200892129266449294369080145342056653478192283993405647250352145890052720, 92005997723280655347908036001327525818361863259912993359703200095985455248934561621680532588621703405600, 26317543028553567149066800356037372023664009341571631513623955243647690424513567079241492614646436047400, 5179041169849280259876471642542829382112187773036532421110257306390307338840809429690851298369593130760, 604510338138309913451012727958148339956626283872788492572379174555738597100688856648456153150228122370, 28990199102683755582839294858579914323902184795076827511837761967837993269630392902773599639845867510]
private def b3_13 : List ℤ := [6300354097198827885361453807535054874499442487497401069844928742060496490, 69114043188355857577778947832074025310976391884008976376276027632699931590, 344622018098710133052928202863006900212845650373712923149941219322162177150, 1031024633532560578871079365073420711795553715763614323067926147869061563250, 2056372747450839919281452117009032567706949780751355087427573120645713484100, 2870983536892469698995708969171554740308673059056817921823670710385723947420, 2863054012833152590503205098086870766316602061894903883292566246593459147420, 2039380887237242907320472762913143364351620823318925372502832615473179884100, 1016864711784080378615692335428789951781574829669037202548070379765193963250, 338014027852692951044777489525664013874134244071944386005326152368518577150, 67414836521757104892349592804764759107528234823493502512004104931410731590, 6111552082416960421171265484143144359041765904689020223968346270816096490]

private lemma seg_recip_13 {u x : ℝ}
    (hu : u ∈ Icc (-(segWZ : ℝ) / SR) ((segWZ : ℝ) / SR))
    (hxl : evalZ (segs[13]'(by decide)).pLo u ≤ x)
    (hxh : x ≤ evalZ (segs[13]'(by decide)).pHi u) :
    evalQ qLo_13 u ≤ 1 / x ∧ 1 / x ≤ evalQ qHi_13 u :=
  recip_bounds_of_bern (segs[13]'(by decide)).pLo (segs[13]'(by decide)).pHi
    qLo_13 qHi_13 b1_13 b2_13 b3_13
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    hu hxl hxh

-- Segment 14: m = -0.325705
private def qLo_14 : List ℤ := [1701582986430, 1852068571477, 1664147991225, 1556312219338, 1374653219211, 1052691868762]
private def qHi_14 : List ℤ := [1701582986493, 1852068571692, 1664147992203, 1556312221136, 1374653221683, 1052691871786]
private def b1_14 : List ℤ := [48749929026906845237842667050966519007702891061842103189836286140289061112949027367973987890604062274, 719072360755468809183595412524357153462573944084083167103022399694628096293040498142853250683434790438, 5420044308821048187931049866461140258221741969634184998304139741197801327276932557808522841830457532824, 26699160902414369678843290179622198216843669855680038318936685108534863536831834753954415423085350208760, 93557708289702233696618823504959788688512019492708436711204648004044238805680778264802801647365905273440, 243886516786702776233524196571234416984577648696955868175098364379252943515737290201010632739708929064528, 487491913467970298415363888404170417333266650862778412079353010263050462855476945748783912407951192267736, 763675059596384734234158387966577704623759063518577066098771360541230203776334606575383051050385523620728, 951442397517252311196757803431126094777721163235324002302463039696591716206906831188626592638852698148180, 949768780816388620723684463348592962480429578400261703625019142776531612767682056522385910734499048251820, 759627789231461123727188135400519169149518712430322344426812460545532782379269529207671878202910983579272, 483156706770829939151896433604770009775305245208181617822686287715400913544181238380035794430860121332264, 240838605821584472877530162009991883161057091082914224176361426896449312143140176645051063260291070935472, 92060580314847819444619417002674660409823019813855701204202974641981582545935823835554881965490411526560, 26183639448434725481127709369631014361425839415831796679346997967111494856972215876036044595384686591240, 5297929671448181378310447136046730160852420829643456509630652524737893700592469753436424181196497667176, 700156500244907325343030146089525751269078619424756522964440599881902364163641483851210417522401609562, 47197294726118098878213577956960194946779732760465078551509912635358516411639480096036224090683537726]
private def b2_14 : List ℤ := [29822062714534881995004303622565105767604037406433678972784722176438347256895969386015952940528469678, 614235957369531738678401863365879028963761599874398501375995995147274130890477642008470377317407094186, 5227112218762870177567805649573324223995066261444717065671834092231813854780652897249036226068837295528, 26440143075373296731845076401835474723149385338274278057663042109708066141092189644571414349976338683720, 92092429797280098061062049918650202403852200316941470503622518992740247534492629885436692023377611819680, 237927182335254388330547745888834247293237550637597345805462515457086985014903630368048859473252174874416, 474383456747957236313425149109595329782615224046501781653016821916521694119847244568090394807755462162792, 745092218018208295607845500280321385692010472735833324083435540018710791492378383746976427637822284655816, 931080274479827295261200612471218994297170027096655258006383010258065289677652002712933355742210846760460, 929319987377993041894098782698372106763573944693443130908956346258886423111062493624970358200445874039540, 740898114979400500198229473312920989440758246492868861296941594983953060506929770160792976476864273744184, 469977803792675451353900174178436261681560045482676784887011537064573385990475910975007562573807637037208, 234856482017794586260797875830196440704639076728686758980450153879167054735354849473325092526747825125584, 90563864593783233225643203688490954767627263024690468335056914448008555375484787641624430415900957780320, 25899070519533352332655211739393799329471380413876645944438526295461390730181239530333955162019070916280, 5099485676399728688683730539130390852536101057150355368424119309506515247269867700604060147993577104472, 597131324620544726562748544828354711731174605618072870502754859683010493504714802452481082015543705814, 28973320834050642253315341213299197341475430459914052613989338372003496442258656188416823483748730322]
private def b3_14 : List ℤ := [6111552082416909221013364444992767016904601634696609073993157066781225127, 67039309291415351035917060042583903962613341879120702561893175997996173857, 334258755549278086501898266813278506578242184458275645178850374945125279445, 999965964438486933491014920477757751179495359194742352266647978365142515475, 1994317443754436903207099610051800779264920258788952086677039723257004661430, 2784192679029320527856200588730458786267668085226398596588741523154330944666, 2776349444039345097904214680415822048924309503821221143000363724795188544666, 1977510490677530778635710206764529221611910145444667818854853694451167861430, 985960135284752598585937783987976536007949713247671602513956877544713715475, 327722677501507352713567627526513840393306063993339876016839466163608479445, 65358595128979578194428294286129362207673738049182913555796142391186573857, 5924804900948229882181596458156496585007004261730653711024161867754025127]

private lemma seg_recip_14 {u x : ℝ}
    (hu : u ∈ Icc (-(segWZ : ℝ) / SR) ((segWZ : ℝ) / SR))
    (hxl : evalZ (segs[14]'(by decide)).pLo u ≤ x)
    (hxh : x ≤ evalZ (segs[14]'(by decide)).pHi u) :
    evalQ qLo_14 u ≤ 1 / x ∧ 1 / x ≤ evalQ qHi_14 u :=
  recip_bounds_of_bern (segs[14]'(by decide)).pLo (segs[14]'(by decide)).pHi
    qLo_14 qHi_14 b1_14 b2_14 b3_14
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    hu hxl hxh

-- Segment 15: m = -0.297195
private def qLo_15 : List ℤ := [1755775107862, 1950884255924, 1804212714683, 1721881545657, 1531156844155, 1141040383086]
private def qHi_15 : List ℤ := [1755775107932, 1950884256206, 1804212715974, 1721881548078, 1531156847564, 1141040387343]
private def b1_15 : List ℤ := [45629006066572548066235213404949661061460498422983655830245073643958746899311398834393260162223336002, 682011311737712451322242333785045089890042287362139816679034086343222812491564876866630275223580231974, 5172278632496172349060679982371137857021381083431934433060491645622227156227673683145915573139170336152, 25515885268823460971560014048354920305927592872317463311317697097352362714386380146319777850300883039480, 89376559932744819572307601891912212489358849311738432982382440102463350183689481665016148360078282561120, 232846173538336956313569733403500708812664748366077936530484181379591251434846106840801434372525441790544, 465302097327869376374418742230151286007569077733550295164274642627054987531696030158257290654825263904728, 728942553081042362543684946015828743235364184944701677326961236817733568923113365139119241314391748193144, 908243137651528136269477317385576468479783345856994512521453966021096859158659660345941758463801248717140, 906561198271249794653822302598886694658683848726856280939571332761849461128851059061321008535908441682860, 724865217508617662318821991378830608926539961901800888721447101139643902714435741954892376686188871006856, 460920935334486621621294487288469256948090944753107255832105328383138763277247043675485948799350705695272, 229761718218858150933161414960586998736474997864428108708732510613012679922645735348224037627474558209456, 87864686938199538072160552370343622067771991645256619396898511360149340605274144617627102353378962238880, 24997618723535036057771599306862154566656899028173582338644555412093196547357414301027862303411281760520, 5049428229137341103307128578346554472024884217644502421234236344459509717025696713427614790549976863848, 662559397997036868471289842304183275534026721459261474174047365368838038388951144660217070919100168026, 43944426699175560835465554484454409581762186676124424748441769382519386764638929031241708370260263998]
private def b2_15 : List ℤ := [30421805717973978357320315877879622101750316755280094711646781132716801649370988682370842308658741399, 608436549267352783369567332789912785034085536703153567194044898933429106438045126619601940473346761813, 5131990727816398908048206116685927815159710270456992129191331864239532304501280999253584621147139546324, 25908963720760532156267486836677348990427942318683580170629711860800942496259817605787865784126992836260, 90272913188907006932751474708445283044168968886154986060175545120427280138408050498159495608170456783440, 233365594241479101662768391633520718925636957857376448758077971448120883408510535334985256248807821861528, 465368978142697336212821631027318641999656087785743404743805941145569364379845125753167293889400396269236, 730788683522141566187884528053560572884567680016829518842917511779448290562110336115828363113192800080228, 912983531275974351516884824443804243358784186422067036626242062466537031860829611088539766169198748599430, 911230565371256583286158686923126976389517864706866258441554939879208546251421628928799444526550877000570, 726622243149137544652612807841685478753471593075414230947195770476630630390430007103778143495307948719772, 461006734488196303740747021432994455918064408941489940740881902741046345548304620826565060087008218130764, 230329658344223585134272931773570432274135054857676372191272031124197027698051654514104151751192178138472, 88758214309846534854474952381024033106973944870522423367074372102197516946472893469377429018102490416560, 25370330061579064044785242381898205809952138697248290528784902706416962714910358647270699152372834363740, 5005027762914473406574174170874657283858996854203720781970058252590960869515858023826954525080201253676, 591857589035127772945544494713907322570509688483406678620768314849453711374540407044494470901638838187, 29704319225941075235174339431323715918118897324955329699487037653084810966264568210024756657251658601]
private def b3_15 : List ℤ := [5924804900948178682107340381451758409845318498689305207901007138475908157, 64987112691880761826506378552873690592417735338352933359795606698198426587, 324007853130521828053639181307141454993891365184574340306126276850803985495, 969243405777702140482323418318021478333442370159540118515955818195310088225, 1932932439524764933516548974877163302937269502397991316692810328327714934130, 2698337576813912729976945478852709732434075368869490974581614832172239057406, 2690577994085281451300765475787657714230547059926904773777099224024011857406, 1916304743609043963334435607924836580391230085347653529288691986634604534130, 955386961451572062300346962411561629257415900696243984106309622269423688225, 317541490705281013939173037273551697064344984390523507812021025545653585495, 63324326331034607838598465235024140171030853295596279909753541389569626587, 5740049826302452132622479078006821184489455894438936441920730753994308157]

private lemma seg_recip_15 {u x : ℝ}
    (hu : u ∈ Icc (-(segWZ : ℝ) / SR) ((segWZ : ℝ) / SR))
    (hxl : evalZ (segs[15]'(by decide)).pLo u ≤ x)
    (hxh : x ≤ evalZ (segs[15]'(by decide)).pHi u) :
    evalQ qLo_15 u ≤ 1 / x ∧ 1 / x ≤ evalQ qHi_15 u :=
  recip_bounds_of_bern (segs[15]'(by decide)).pLo (segs[15]'(by decide)).pHi
    qLo_15 qHi_15 b1_15 b2_15 b3_15
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
    hu hxl hxh

/-! ## 4. 精确 `Iv` 区间常量与 `Ideal` 无条件 `scale` 界 -/

def logDiffIv : Iv := ⟨-19271172001998216592, -19271159196656378225⟩
def expRatioIv : Iv := ⟨82471969000267317496, 82471979565803398997⟩
def sinAIv : Iv := ⟨2935405779258168211, 2935406083340578393⟩
def sinBIv : Iv := ⟨65354081427626481347, 65354084589022773673⟩
def sinRatioIv : Iv := ⟨4491541420429006939, 4491542102984440926⟩
def scaleIv : Iv := ⟨3704262647890376945, 3704263685362784380⟩
def xgDivSinBIv : Iv := ⟨85864711698800034799, 85864718274835334381⟩
def rGLean18NIv : Iv := ⟨68869100000000000000, 68870000000000000000⟩
def rHLean18NIv : Iv := ⟨73768700000000000000, 73769300000000000000⟩
def rGTightIv : Iv := ⟨68869500000000000000, 68869600000000000000⟩
def switchRadLean18NIv : Iv := ⟨59134254164558294765, 59135031475879094789⟩
def switchRadTightIv : Iv := ⟨59134597623405089965, 59134688017005995447⟩
def scaleLean18NIv : Iv := ⟨3704224908709551386, 3704304317401382724⟩

lemma ideal_root_tight {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s) :
    gTIv.mem G ∧ bTIv.mem B := by
  have h1 := abs_le.mp h.sel.stat.2.2.2.2.2.1
  have h2 := abs_le.mp h.sel.stat.2.2.2.2.2.2.1
  unfold GGR RTIGHTR at h1; unfold BBR RTIGHTR at h2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change ((GGZ - RTIGHTZ : ℤ) : ℝ) / SR ≤ G; rw [Int.cast_sub, sub_div]; linarith [h1.1]
  · change G ≤ ((GGZ + RTIGHTZ : ℤ) : ℝ) / SR; rw [Int.cast_add, add_div]; linarith [h1.2]
  · change ((BBZ - RTIGHTZ : ℤ) : ℝ) / SR ≤ B; rw [Int.cast_sub, sub_div]; linarith [h2.1]
  · change B ≤ ((BBZ + RTIGHTZ : ℤ) : ℝ) / SR; rw [Int.cast_add, add_div]; linarith [h2.2]

/-- 从 `Ideal` 提取 `sin (switchA B)` 与 `sin B` 的精确 `Iv` 界。 -/
theorem sin_switchA_mem_of_ideal {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s) :
    sinAIv.mem (Real.sin (switchA B)) := by
  have ha : aTIv.mem (switchA B) := h.sel.stat.2.2.2.2.2.2.2.2.1
  have hnn : 0 ≤ switchA B := le_trans (by unfold aTIv SR S; norm_num) ha.1
  have hm := Iv.mem_sinMacPos hnn ha
  exact Iv.mem_mono hm (by decide) (by decide)

theorem sin_B_mem_of_ideal {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s) :
    sinBIv.mem (Real.sin B) := by
  have hb : bTIv.mem B := (ideal_root_tight h).2
  have hnn : 0 ≤ B := le_trans (by unfold bTIv BBZ RTIGHTZ SR S; norm_num) hb.1
  have hm := Iv.mem_sinMacPos hnn hb
  exact Iv.mem_mono hm (by decide) (by decide)

theorem sin_ratio_mem_of_ideal {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s) :
    sinRatioIv.mem (Real.sin (switchA B) / Real.sin B) := by
  have ha := sin_switchA_mem_of_ideal h
  have hb := sin_B_mem_of_ideal h
  have hpos : 0 < sinBIv.lo := by decide
  have hm := Iv.mem_mul ha (Iv.mem_inv_of_pos hpos hb)
  rw [← div_eq_mul_inv] at hm
  exact Iv.mem_mono hm (by decide) (by decide)

/-- 从 `Ideal` 调用 `Anchored19.ode_x_tight_enclosure`，无条件给出 `log(rG*xG) - log(rH*xH) ∈ logDiffIv`。 -/
theorem log_rx_diff_mem_of_ideal {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s) :
    logDiffIv.mem (Real.log (s.r G * s.x G) - Real.log (s.r (hOf G B) * s.x (hOf G B))) := by
  have hc := h.sel.a
  have hXt := DT.Anchored19.dottie_X_tight hc.hx hc.eq
  have hXlo : (0.739 : ℝ) ≤ X := le_trans (by unfold XIv XLoZ SR S; norm_num) hXt.1
  have hs_lo : s.lo ≤ -X := by linarith [h.lo]
  have hs_hi : (-0.283 : ℝ) ≤ s.hi := by linarith [h.hi]
  have hx_ode : ∀ g ∈ Icc (-X) (-0.283 : ℝ), HasDerivAt s.x (DT.odeR U g (s.x g)) g := by
    intro g hg
    have hm : g ∈ Icc s.lo s.hi := ⟨hs_lo.trans hg.1, hg.2.trans hs_hi⟩
    exact (h.ode g hm) ▸ s.hd_x g hm
  have henc := DT.Anchored19.ode_x_tight_enclosure hc.u hc.hx hc.eq hc.ix hc.init rfl hx_ode
  have hgt := (ideal_root_tight h).1
  have hht : hTIv.mem (hOf G B) := h.sel.stat.2.2.2.2.2.2.2.2.2.1
  set hLoR : ℝ := (hTIv.lo : ℝ) / SR
  set hHiR : ℝ := (hTIv.hi : ℝ) / SR
  set gLoR : ℝ := (gTIv.lo : ℝ) / SR
  set gHiR : ℝ := (gTIv.hi : ℝ) / SR
  have hh_in : hLoR ≤ hOf G B ∧ hOf G B ≤ hHiR := hht
  have hg_in : gLoR ≤ G ∧ G ≤ gHiR := hgt
  -- Segment endpoints (direct numeric equalities avoid unfolding full segs list)
  set m11 : ℝ := ((segs[11]'(by decide)).m : ℝ) / SR
  set l11 : ℝ := (((segs[11]'(by decide)).m - segWZ : ℤ) : ℝ) / SR
  set r11 : ℝ := (((segs[11]'(by decide)).m + segWZ : ℤ) : ℝ) / SR
  have hm11_eq : m11 = (-41123500000000000000 : ℝ) / SR := by
    have : (segs[11]'(by decide)).m = -41123500000000000000 := by decide
    dsimp [m11]; rw [this]; push_cast; rfl
  have hl11_eq : l11 = (-42549000000000000000 : ℝ) / SR := by
    have : (segs[11]'(by decide)).m - segWZ = -42549000000000000000 := by decide
    dsimp [l11]; rw [this]; push_cast; rfl
  have hr11_eq : r11 = (-39698000000000000000 : ℝ) / SR := by
    have : (segs[11]'(by decide)).m + segWZ = -39698000000000000000 := by decide
    dsimp [r11]; rw [this]; push_cast; rfl
  set m12 : ℝ := ((segs[12]'(by decide)).m : ℝ) / SR
  set l12 : ℝ := (((segs[12]'(by decide)).m - segWZ : ℤ) : ℝ) / SR
  set r12 : ℝ := (((segs[12]'(by decide)).m + segWZ : ℤ) : ℝ) / SR
  have hm12_eq : m12 = (-38272500000000000000 : ℝ) / SR := by
    have : (segs[12]'(by decide)).m = -38272500000000000000 := by decide
    dsimp [m12]; rw [this]; push_cast; rfl
  have hl12_eq : l12 = (-39698000000000000000 : ℝ) / SR := by
    have : (segs[12]'(by decide)).m - segWZ = -39698000000000000000 := by decide
    dsimp [l12]; rw [this]; push_cast; rfl
  have hr12_eq : r12 = (-36847000000000000000 : ℝ) / SR := by
    have : (segs[12]'(by decide)).m + segWZ = -36847000000000000000 := by decide
    dsimp [r12]; rw [this]; push_cast; rfl
  set m13 : ℝ := ((segs[13]'(by decide)).m : ℝ) / SR
  set l13 : ℝ := (((segs[13]'(by decide)).m - segWZ : ℤ) : ℝ) / SR
  set r13 : ℝ := (((segs[13]'(by decide)).m + segWZ : ℤ) : ℝ) / SR
  have hm13_eq : m13 = (-35421500000000000000 : ℝ) / SR := by
    have : (segs[13]'(by decide)).m = -35421500000000000000 := by decide
    dsimp [m13]; rw [this]; push_cast; rfl
  have hl13_eq : l13 = (-36847000000000000000 : ℝ) / SR := by
    have : (segs[13]'(by decide)).m - segWZ = -36847000000000000000 := by decide
    dsimp [l13]; rw [this]; push_cast; rfl
  have hr13_eq : r13 = (-33996000000000000000 : ℝ) / SR := by
    have : (segs[13]'(by decide)).m + segWZ = -33996000000000000000 := by decide
    dsimp [r13]; rw [this]; push_cast; rfl
  set m14 : ℝ := ((segs[14]'(by decide)).m : ℝ) / SR
  set l14 : ℝ := (((segs[14]'(by decide)).m - segWZ : ℤ) : ℝ) / SR
  set r14 : ℝ := (((segs[14]'(by decide)).m + segWZ : ℤ) : ℝ) / SR
  have hm14_eq : m14 = (-32570500000000000000 : ℝ) / SR := by
    have : (segs[14]'(by decide)).m = -32570500000000000000 := by decide
    dsimp [m14]; rw [this]; push_cast; rfl
  have hl14_eq : l14 = (-33996000000000000000 : ℝ) / SR := by
    have : (segs[14]'(by decide)).m - segWZ = -33996000000000000000 := by decide
    dsimp [l14]; rw [this]; push_cast; rfl
  have hr14_eq : r14 = (-31145000000000000000 : ℝ) / SR := by
    have : (segs[14]'(by decide)).m + segWZ = -31145000000000000000 := by decide
    dsimp [r14]; rw [this]; push_cast; rfl
  set m15 : ℝ := ((segs[15]'(by decide)).m : ℝ) / SR
  set l15 : ℝ := (((segs[15]'(by decide)).m - segWZ : ℤ) : ℝ) / SR
  set r15 : ℝ := (((segs[15]'(by decide)).m + segWZ : ℤ) : ℝ) / SR
  have hm15_eq : m15 = (-29719500000000000000 : ℝ) / SR := by
    have : (segs[15]'(by decide)).m = -29719500000000000000 := by decide
    dsimp [m15]; rw [this]; push_cast; rfl
  have hl15_eq : l15 = (-31145000000000000000 : ℝ) / SR := by
    have : (segs[15]'(by decide)).m - segWZ = -31145000000000000000 := by decide
    dsimp [l15]; rw [this]; push_cast; rfl
  have hr15_eq : r15 = (-28294000000000000000 : ℝ) / SR := by
    have : (segs[15]'(by decide)).m + segWZ = -28294000000000000000 := by decide
    dsimp [r15]; rw [this]; push_cast; rfl
  have hhLo_eq : hLoR = (-39898729137099706624 : ℝ) / SR := by dsimp [hLoR]; unfold hTIv; norm_num
  have hhHi_eq : hHiR = (-39898723833148295000 : ℝ) / SR := by dsimp [hHiR]; unfold hTIv; norm_num
  have hgLo_eq : gLoR = (-28390763704500000000 : ℝ) / SR := by dsimp [gLoR]; unfold gTIv GGZ RTIGHTZ; norm_num
  have hgHi_eq : gHiR = (-28390761204500000000 : ℝ) / SR := by dsimp [gHiR]; unfold gTIv GGZ RTIGHTZ; norm_num
  -- Helper for segment bounds
  have hchain_seg : ∀ (i : ℕ) (hi : i < 16) (g : ℝ),
      (((segs[i]'hi).m - segWZ : ℤ) : ℝ) / SR ≤ g → g ≤ (((segs[i]'hi).m + segWZ : ℤ) : ℝ) / SR →
      -X ≤ g → g ≤ -0.283 →
      (g - ((segs[i]'hi).m : ℝ) / SR) ∈ Icc (-(segWZ : ℝ) / SR) ((segWZ : ℝ) / SR) ∧
      evalZ (segs[i]'hi).pLo (g - ((segs[i]'hi).m : ℝ) / SR) ≤ s.x g ∧
      s.x g ≤ evalZ (segs[i]'hi).pHi (g - ((segs[i]'hi).m : ℝ) / SR) := by
    intro i hi g hl hr h1 h2
    have hu : (g - ((segs[i]'hi).m : ℝ) / SR) ∈ Icc (-(segWZ : ℝ) / SR) ((segWZ : ℝ) / SR) := by
      rw [Int.cast_sub, sub_div] at hl; rw [Int.cast_add, add_div] at hr
      exact ⟨by rw [neg_div]; linarith, by linarith⟩
    have hb := henc i (segs[i]'hi) (List.getElem?_eq_getElem hi) g ⟨max_le h1 hl, le_min h2 hr⟩
    exact ⟨hu, hb.1, hb.2⟩
  -- Monotonicity of log(r*x) gives endpoint clamping on seg 11 and seg 15
  have hanti := log_rx_antitoneOn s
  have hF_in : ∀ {x : ℝ}, -X ≤ x → x ≤ -0.283 → x ∈ Icc s.lo s.hi := fun hx1 hx2 => ⟨hs_lo.trans hx1, hx2.trans hs_hi⟩
  have hl11_ge : -X ≤ hLoR := by rw [hhLo_eq]; unfold SR S; linarith
  have hhHi_le : hHiR ≤ -0.283 := by rw [hhHi_eq]; unfold SR S; norm_num
  have hg_lo_ge : -X ≤ gLoR := by rw [hgLo_eq]; unfold SR S; linarith
  have hg_hi_le : gHiR ≤ -0.283 := by rw [hgHi_eq]; unfold SR S; norm_num
  have hH_clamp_lo : Real.log (s.r hHiR * s.x hHiR) ≤ Real.log (s.r (hOf G B) * s.x (hOf G B)) :=
    hanti (hF_in (hl11_ge.trans hh_in.1) (hh_in.2.trans hhHi_le))
          (hF_in (hl11_ge.trans (hh_in.1.trans hh_in.2)) hhHi_le) hh_in.2
  have hH_clamp_hi : Real.log (s.r (hOf G B) * s.x (hOf G B)) ≤ Real.log (s.r hLoR * s.x hLoR) :=
    hanti (hF_in hl11_ge (hh_in.1.trans (hh_in.2.trans hhHi_le)))
          (hF_in (hl11_ge.trans hh_in.1) (hh_in.2.trans hhHi_le)) hh_in.1
  have hG_clamp_lo : Real.log (s.r gHiR * s.x gHiR) ≤ Real.log (s.r G * s.x G) :=
    hanti (hF_in (hg_lo_ge.trans hg_in.1) (hg_in.2.trans hg_hi_le))
          (hF_in (hg_lo_ge.trans (hg_in.1.trans hg_in.2)) hg_hi_le) hg_in.2
  have hG_clamp_hi : Real.log (s.r G * s.x G) ≤ Real.log (s.r gLoR * s.x gLoR) :=
    hanti (hF_in hg_lo_ge (hg_in.1.trans (hg_in.2.trans hg_hi_le)))
          (hF_in (hg_lo_ge.trans hg_in.1) (hg_in.2.trans hg_hi_le)) hg_in.1
  -- Segment seam equalities
  have hs11_12 : r11 = l12 := by rw [hr11_eq, hl12_eq]
  have hs12_13 : r12 = l13 := by rw [hr12_eq, hl13_eq]
  have hs13_14 : r13 = l14 := by rw [hr13_eq, hl14_eq]
  have hs14_15 : r14 = l15 := by rw [hr14_eq, hl15_eq]
  -- Apply seg_log_rx_bounds to each segment (lower: [hHiR, r11]..[l15, gLoR], upper: [hLoR, r11]..[l15, gHiR])
  have hlo_a_11_lo : l11 ≤ hHiR := by rw [hl11_eq, hhHi_eq]; unfold SR S; norm_num
  have hhi_b_11_lo : r11 ≤ r11 := le_rfl
  have hx_a_11_lo : -X ≤ hHiR := by rw [hhHi_eq]; unfold SR S; linarith
  have hx_b_11_lo : r11 ≤ -0.283 := by rw [hr11_eq]; unfold SR S; norm_num
  have hseg_11_lo := seg_log_rx_bounds s (m := m11) (a := hHiR) (b := r11)
    (c0 := (qLo_11[0]'(by decide))) (c1 := (qLo_11[1]'(by decide))) (c2 := (qLo_11[2]'(by decide)))
    (c3 := (qLo_11[3]'(by decide))) (c4 := (qLo_11[4]'(by decide))) (c5 := (qLo_11[5]'(by decide)))
    (d0 := (qHi_11[0]'(by decide))) (d1 := (qHi_11[1]'(by decide))) (d2 := (qHi_11[2]'(by decide)))
    (d3 := (qHi_11[3]'(by decide))) (d4 := (qHi_11[4]'(by decide))) (d5 := (qHi_11[5]'(by decide)))
    (hs_lo.trans hx_a_11_lo)
    (hx_b_11_lo.trans hs_hi)
    (by rw [hhHi_eq, hr11_eq]; unfold SR S; norm_num)
    (fun g hg => by
      obtain ⟨hu, hxl, hxh⟩ := hchain_seg 11 (by decide) g (hlo_a_11_lo.trans hg.1) (hg.2.trans hhi_b_11_lo) (hx_a_11_lo.trans hg.1) (hg.2.trans hx_b_11_lo)
      exact (seg_recip_11 hu hxl hxh).1)
    (fun g hg => by
      obtain ⟨hu, hxl, hxh⟩ := hchain_seg 11 (by decide) g (hlo_a_11_lo.trans hg.1) (hg.2.trans hhi_b_11_lo) (hx_a_11_lo.trans hg.1) (hg.2.trans hx_b_11_lo)
      exact (seg_recip_11 hu hxl hxh).2)
  have hlo_a_11_hi : l11 ≤ hLoR := by rw [hl11_eq, hhLo_eq]; unfold SR S; norm_num
  have hhi_b_11_hi : r11 ≤ r11 := le_rfl
  have hx_a_11_hi : -X ≤ hLoR := by rw [hhLo_eq]; unfold SR S; linarith
  have hx_b_11_hi : r11 ≤ -0.283 := by rw [hr11_eq]; unfold SR S; norm_num
  have hseg_11_hi := seg_log_rx_bounds s (m := m11) (a := hLoR) (b := r11)
    (c0 := (qLo_11[0]'(by decide))) (c1 := (qLo_11[1]'(by decide))) (c2 := (qLo_11[2]'(by decide)))
    (c3 := (qLo_11[3]'(by decide))) (c4 := (qLo_11[4]'(by decide))) (c5 := (qLo_11[5]'(by decide)))
    (d0 := (qHi_11[0]'(by decide))) (d1 := (qHi_11[1]'(by decide))) (d2 := (qHi_11[2]'(by decide)))
    (d3 := (qHi_11[3]'(by decide))) (d4 := (qHi_11[4]'(by decide))) (d5 := (qHi_11[5]'(by decide)))
    (hs_lo.trans hx_a_11_hi)
    (hx_b_11_hi.trans hs_hi)
    (by rw [hhLo_eq, hr11_eq]; unfold SR S; norm_num)
    (fun g hg => by
      obtain ⟨hu, hxl, hxh⟩ := hchain_seg 11 (by decide) g (hlo_a_11_hi.trans hg.1) (hg.2.trans hhi_b_11_hi) (hx_a_11_hi.trans hg.1) (hg.2.trans hx_b_11_hi)
      exact (seg_recip_11 hu hxl hxh).1)
    (fun g hg => by
      obtain ⟨hu, hxl, hxh⟩ := hchain_seg 11 (by decide) g (hlo_a_11_hi.trans hg.1) (hg.2.trans hhi_b_11_hi) (hx_a_11_hi.trans hg.1) (hg.2.trans hx_b_11_hi)
      exact (seg_recip_11 hu hxl hxh).2)
  have hlo_a_12 : l12 ≤ l12 := le_rfl
  have hhi_b_12 : r12 ≤ r12 := le_rfl
  have hx_a_12 : -X ≤ l12 := by rw [hl12_eq]; unfold SR S; linarith
  have hx_b_12 : r12 ≤ -0.283 := by rw [hr12_eq]; unfold SR S; norm_num
  have hseg_12 := seg_log_rx_bounds s (m := m12) (a := l12) (b := r12)
    (c0 := (qLo_12[0]'(by decide))) (c1 := (qLo_12[1]'(by decide))) (c2 := (qLo_12[2]'(by decide)))
    (c3 := (qLo_12[3]'(by decide))) (c4 := (qLo_12[4]'(by decide))) (c5 := (qLo_12[5]'(by decide)))
    (d0 := (qHi_12[0]'(by decide))) (d1 := (qHi_12[1]'(by decide))) (d2 := (qHi_12[2]'(by decide)))
    (d3 := (qHi_12[3]'(by decide))) (d4 := (qHi_12[4]'(by decide))) (d5 := (qHi_12[5]'(by decide)))
    (hs_lo.trans hx_a_12)
    (hx_b_12.trans hs_hi)
    (by rw [hl12_eq, hr12_eq]; unfold SR S; norm_num)
    (fun g hg => by
      obtain ⟨hu, hxl, hxh⟩ := hchain_seg 12 (by decide) g (hlo_a_12.trans hg.1) (hg.2.trans hhi_b_12) (hx_a_12.trans hg.1) (hg.2.trans hx_b_12)
      exact (seg_recip_12 hu hxl hxh).1)
    (fun g hg => by
      obtain ⟨hu, hxl, hxh⟩ := hchain_seg 12 (by decide) g (hlo_a_12.trans hg.1) (hg.2.trans hhi_b_12) (hx_a_12.trans hg.1) (hg.2.trans hx_b_12)
      exact (seg_recip_12 hu hxl hxh).2)
  have hlo_a_13 : l13 ≤ l13 := le_rfl
  have hhi_b_13 : r13 ≤ r13 := le_rfl
  have hx_a_13 : -X ≤ l13 := by rw [hl13_eq]; unfold SR S; linarith
  have hx_b_13 : r13 ≤ -0.283 := by rw [hr13_eq]; unfold SR S; norm_num
  have hseg_13 := seg_log_rx_bounds s (m := m13) (a := l13) (b := r13)
    (c0 := (qLo_13[0]'(by decide))) (c1 := (qLo_13[1]'(by decide))) (c2 := (qLo_13[2]'(by decide)))
    (c3 := (qLo_13[3]'(by decide))) (c4 := (qLo_13[4]'(by decide))) (c5 := (qLo_13[5]'(by decide)))
    (d0 := (qHi_13[0]'(by decide))) (d1 := (qHi_13[1]'(by decide))) (d2 := (qHi_13[2]'(by decide)))
    (d3 := (qHi_13[3]'(by decide))) (d4 := (qHi_13[4]'(by decide))) (d5 := (qHi_13[5]'(by decide)))
    (hs_lo.trans hx_a_13)
    (hx_b_13.trans hs_hi)
    (by rw [hl13_eq, hr13_eq]; unfold SR S; norm_num)
    (fun g hg => by
      obtain ⟨hu, hxl, hxh⟩ := hchain_seg 13 (by decide) g (hlo_a_13.trans hg.1) (hg.2.trans hhi_b_13) (hx_a_13.trans hg.1) (hg.2.trans hx_b_13)
      exact (seg_recip_13 hu hxl hxh).1)
    (fun g hg => by
      obtain ⟨hu, hxl, hxh⟩ := hchain_seg 13 (by decide) g (hlo_a_13.trans hg.1) (hg.2.trans hhi_b_13) (hx_a_13.trans hg.1) (hg.2.trans hx_b_13)
      exact (seg_recip_13 hu hxl hxh).2)
  have hlo_a_14 : l14 ≤ l14 := le_rfl
  have hhi_b_14 : r14 ≤ r14 := le_rfl
  have hx_a_14 : -X ≤ l14 := by rw [hl14_eq]; unfold SR S; linarith
  have hx_b_14 : r14 ≤ -0.283 := by rw [hr14_eq]; unfold SR S; norm_num
  have hseg_14 := seg_log_rx_bounds s (m := m14) (a := l14) (b := r14)
    (c0 := (qLo_14[0]'(by decide))) (c1 := (qLo_14[1]'(by decide))) (c2 := (qLo_14[2]'(by decide)))
    (c3 := (qLo_14[3]'(by decide))) (c4 := (qLo_14[4]'(by decide))) (c5 := (qLo_14[5]'(by decide)))
    (d0 := (qHi_14[0]'(by decide))) (d1 := (qHi_14[1]'(by decide))) (d2 := (qHi_14[2]'(by decide)))
    (d3 := (qHi_14[3]'(by decide))) (d4 := (qHi_14[4]'(by decide))) (d5 := (qHi_14[5]'(by decide)))
    (hs_lo.trans hx_a_14)
    (hx_b_14.trans hs_hi)
    (by rw [hl14_eq, hr14_eq]; unfold SR S; norm_num)
    (fun g hg => by
      obtain ⟨hu, hxl, hxh⟩ := hchain_seg 14 (by decide) g (hlo_a_14.trans hg.1) (hg.2.trans hhi_b_14) (hx_a_14.trans hg.1) (hg.2.trans hx_b_14)
      exact (seg_recip_14 hu hxl hxh).1)
    (fun g hg => by
      obtain ⟨hu, hxl, hxh⟩ := hchain_seg 14 (by decide) g (hlo_a_14.trans hg.1) (hg.2.trans hhi_b_14) (hx_a_14.trans hg.1) (hg.2.trans hx_b_14)
      exact (seg_recip_14 hu hxl hxh).2)
  have hlo_a_15_lo : l15 ≤ l15 := le_rfl
  have hhi_b_15_lo : gLoR ≤ r15 := by rw [hgLo_eq, hr15_eq]; unfold SR S; norm_num
  have hx_a_15_lo : -X ≤ l15 := by rw [hl15_eq]; unfold SR S; linarith
  have hx_b_15_lo : gLoR ≤ -0.283 := by rw [hgLo_eq]; unfold SR S; norm_num
  have hseg_15_lo := seg_log_rx_bounds s (m := m15) (a := l15) (b := gLoR)
    (c0 := (qLo_15[0]'(by decide))) (c1 := (qLo_15[1]'(by decide))) (c2 := (qLo_15[2]'(by decide)))
    (c3 := (qLo_15[3]'(by decide))) (c4 := (qLo_15[4]'(by decide))) (c5 := (qLo_15[5]'(by decide)))
    (d0 := (qHi_15[0]'(by decide))) (d1 := (qHi_15[1]'(by decide))) (d2 := (qHi_15[2]'(by decide)))
    (d3 := (qHi_15[3]'(by decide))) (d4 := (qHi_15[4]'(by decide))) (d5 := (qHi_15[5]'(by decide)))
    (hs_lo.trans hx_a_15_lo)
    (hx_b_15_lo.trans hs_hi)
    (by rw [hl15_eq, hgLo_eq]; unfold SR S; norm_num)
    (fun g hg => by
      obtain ⟨hu, hxl, hxh⟩ := hchain_seg 15 (by decide) g (hlo_a_15_lo.trans hg.1) (hg.2.trans hhi_b_15_lo) (hx_a_15_lo.trans hg.1) (hg.2.trans hx_b_15_lo)
      exact (seg_recip_15 hu hxl hxh).1)
    (fun g hg => by
      obtain ⟨hu, hxl, hxh⟩ := hchain_seg 15 (by decide) g (hlo_a_15_lo.trans hg.1) (hg.2.trans hhi_b_15_lo) (hx_a_15_lo.trans hg.1) (hg.2.trans hx_b_15_lo)
      exact (seg_recip_15 hu hxl hxh).2)
  have hlo_a_15_hi : l15 ≤ l15 := le_rfl
  have hhi_b_15_hi : gHiR ≤ r15 := by rw [hgHi_eq, hr15_eq]; unfold SR S; norm_num
  have hx_a_15_hi : -X ≤ l15 := by rw [hl15_eq]; unfold SR S; linarith
  have hx_b_15_hi : gHiR ≤ -0.283 := by rw [hgHi_eq]; unfold SR S; norm_num
  have hseg_15_hi := seg_log_rx_bounds s (m := m15) (a := l15) (b := gHiR)
    (c0 := (qLo_15[0]'(by decide))) (c1 := (qLo_15[1]'(by decide))) (c2 := (qLo_15[2]'(by decide)))
    (c3 := (qLo_15[3]'(by decide))) (c4 := (qLo_15[4]'(by decide))) (c5 := (qLo_15[5]'(by decide)))
    (d0 := (qHi_15[0]'(by decide))) (d1 := (qHi_15[1]'(by decide))) (d2 := (qHi_15[2]'(by decide)))
    (d3 := (qHi_15[3]'(by decide))) (d4 := (qHi_15[4]'(by decide))) (d5 := (qHi_15[5]'(by decide)))
    (hs_lo.trans hx_a_15_hi)
    (hx_b_15_hi.trans hs_hi)
    (by rw [hl15_eq, hgHi_eq]; unfold SR S; norm_num)
    (fun g hg => by
      obtain ⟨hu, hxl, hxh⟩ := hchain_seg 15 (by decide) g (hlo_a_15_hi.trans hg.1) (hg.2.trans hhi_b_15_hi) (hx_a_15_hi.trans hg.1) (hg.2.trans hx_b_15_hi)
      exact (seg_recip_15 hu hxl hxh).1)
    (fun g hg => by
      obtain ⟨hu, hxl, hxh⟩ := hchain_seg 15 (by decide) g (hlo_a_15_hi.trans hg.1) (hg.2.trans hhi_b_15_hi) (hx_a_15_hi.trans hg.1) (hg.2.trans hx_b_15_hi)
      exact (seg_recip_15 hu hxl hxh).2)
  -- Rewrite seam equalities
  rw [hs11_12] at hseg_11_lo hseg_11_hi
  rw [hs12_13] at hseg_12
  rw [hs13_14] at hseg_13
  rw [hs14_15] at hseg_14
  -- Simplify List.getElem literals so linarith matches evalQInt qLo_i / qHi_i directly
  have h11_lo_hi : Real.log (s.r l12 * s.x l12) - Real.log (s.r hHiR * s.x hHiR) ≤
      -(evalQInt qLo_11 (l12 - m11) - evalQInt qLo_11 (hHiR - m11)) := hseg_11_lo.2
  have h11_hi_lo : -(evalQInt qHi_11 (l12 - m11) - evalQInt qHi_11 (hLoR - m11)) ≤
      Real.log (s.r l12 * s.x l12) - Real.log (s.r hLoR * s.x hLoR) := hseg_11_hi.1
  have h12_lo : -(evalQInt qHi_12 (l13 - m12) - evalQInt qHi_12 (l12 - m12)) ≤
      Real.log (s.r l13 * s.x l13) - Real.log (s.r l12 * s.x l12) := hseg_12.1
  have h12_hi : Real.log (s.r l13 * s.x l13) - Real.log (s.r l12 * s.x l12) ≤
      -(evalQInt qLo_12 (l13 - m12) - evalQInt qLo_12 (l12 - m12)) := hseg_12.2
  have h13_lo : -(evalQInt qHi_13 (l14 - m13) - evalQInt qHi_13 (l13 - m13)) ≤
      Real.log (s.r l14 * s.x l14) - Real.log (s.r l13 * s.x l13) := hseg_13.1
  have h13_hi : Real.log (s.r l14 * s.x l14) - Real.log (s.r l13 * s.x l13) ≤
      -(evalQInt qLo_13 (l14 - m13) - evalQInt qLo_13 (l13 - m13)) := hseg_13.2
  have h14_lo : -(evalQInt qHi_14 (l15 - m14) - evalQInt qHi_14 (l14 - m14)) ≤
      Real.log (s.r l15 * s.x l15) - Real.log (s.r l14 * s.x l14) := hseg_14.1
  have h14_hi : Real.log (s.r l15 * s.x l15) - Real.log (s.r l14 * s.x l14) ≤
      -(evalQInt qLo_14 (l15 - m14) - evalQInt qLo_14 (l14 - m14)) := hseg_14.2
  have h15_lo_hi : Real.log (s.r gLoR * s.x gLoR) - Real.log (s.r l15 * s.x l15) ≤
      -(evalQInt qLo_15 (gLoR - m15) - evalQInt qLo_15 (l15 - m15)) := hseg_15_lo.2
  have h15_hi_lo : -(evalQInt qHi_15 (gHiR - m15) - evalQInt qHi_15 (l15 - m15)) ≤
      Real.log (s.r gHiR * s.x gHiR) - Real.log (s.r l15 * s.x l15) := hseg_15_hi.1
  -- Telescope the 5 segments and close rational sums
  constructor
  · have hsum_lo : (logDiffIv.lo : ℝ) / SR ≤
        -(evalQInt qHi_11 (l12 - m11) - evalQInt qHi_11 (hLoR - m11)) +
        -(evalQInt qHi_12 (l13 - m12) - evalQInt qHi_12 (l12 - m12)) +
        -(evalQInt qHi_13 (l14 - m13) - evalQInt qHi_13 (l13 - m13)) +
        -(evalQInt qHi_14 (l15 - m14) - evalQInt qHi_14 (l14 - m14)) +
        -(evalQInt qHi_15 (gHiR - m15) - evalQInt qHi_15 (l15 - m15)) := by
      rw [hm11_eq, hl12_eq, hm12_eq, hl13_eq, hm13_eq, hl14_eq, hm14_eq, hl15_eq, hm15_eq, hhLo_eq, hgHi_eq]
      simp only [logDiffIv, evalQInt, polyIntCoeffs, evalZPoly, qHi_11, qHi_12, qHi_13, qHi_14, qHi_15, QSR, QS, SR, S]
      norm_num
    linarith [hG_clamp_lo, hH_clamp_hi, h11_hi_lo, h12_lo, h13_lo, h14_lo, h15_hi_lo, hsum_lo]
  · have hsum_hi :
        -(evalQInt qLo_11 (l12 - m11) - evalQInt qLo_11 (hHiR - m11)) +
        -(evalQInt qLo_12 (l13 - m12) - evalQInt qLo_12 (l12 - m12)) +
        -(evalQInt qLo_13 (l14 - m13) - evalQInt qLo_13 (l13 - m13)) +
        -(evalQInt qLo_14 (l15 - m14) - evalQInt qLo_14 (l14 - m14)) +
        -(evalQInt qLo_15 (gLoR - m15) - evalQInt qLo_15 (l15 - m15)) ≤ (logDiffIv.hi : ℝ) / SR := by
      rw [hm11_eq, hl12_eq, hm12_eq, hl13_eq, hm13_eq, hl14_eq, hm14_eq, hl15_eq, hm15_eq, hhHi_eq, hgLo_eq]
      simp only [logDiffIv, evalQInt, polyIntCoeffs, evalZPoly, qLo_11, qLo_12, qLo_13, qLo_14, qLo_15, QSR, QS, SR, S]
      norm_num
    linarith [hG_clamp_hi, hH_clamp_lo, h11_lo_hi, h12_hi, h13_hi, h14_hi, h15_lo_hi, hsum_hi]

theorem exp_ratio_mem_of_ideal {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s) :
    expRatioIv.mem (Real.exp (Real.log (s.r G * s.x G) - Real.log (s.r (hOf G B) * s.x (hOf G B)))) := by
  have hl := log_rx_diff_mem_of_ideal h
  have hlo_np : (logDiffIv.lo : ℝ) / SR ≤ 0 := by unfold logDiffIv SR S; norm_num
  have hhi_np : (logDiffIv.hi : ℝ) / SR ≤ 0 := by unfold logDiffIv SR S; norm_num
  constructor
  · have h1 : (expRatioIv.lo : ℝ) / SR ≤ expT 7 ((logDiffIv.lo : ℝ) / SR) := by
      unfold expRatioIv logDiffIv expT SR S; norm_num [Finset.sum_range_succ, Nat.factorial]
    exact (h1.trans (expT7_le_exp hlo_np)).trans (Real.exp_le_exp.mpr hl.1)
  · have h2 : expT 8 ((logDiffIv.hi : ℝ) / SR) ≤ (expRatioIv.hi : ℝ) / SR := by
      unfold expRatioIv logDiffIv expT SR S; norm_num [Finset.sum_range_succ, Nat.factorial]
    exact (Real.exp_le_exp.mpr hl.2).trans ((exp_le_expT8 hhi_np).trans h2)

/-- **主定理 1（无任何 `r` 假设）**：由 `DT.Path19.Ideal` 直接推出 `scale s G B ∈ scaleIv`（总宽 `< 1e-8`）。 -/
theorem scale_mem_of_ideal {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s) :
    scaleIv.mem (scale s G B) := by
  have hc := h.sel.a
  have hXt := DT.Anchored19.dottie_X_tight hc.hx hc.eq
  have hXlo : (0.739 : ℝ) ≤ X := le_trans (by unfold XIv XLoZ SR S; norm_num) hXt.1
  have hgt := (ideal_root_tight h).1
  have hht : hTIv.mem (hOf G B) := h.sel.stat.2.2.2.2.2.2.2.2.2.1
  have hG : G ∈ Icc s.lo s.hi := ⟨by linarith [h.lo, hgt.1, (show (-0.284 : ℝ) ≤ (gTIv.lo : ℝ) / SR by unfold gTIv GGZ RTIGHTZ SR S; norm_num)],
                                   by linarith [h.hi, hgt.2, (show (gTIv.hi : ℝ) / SR ≤ (-0.283 : ℝ) by unfold gTIv GGZ RTIGHTZ SR S; norm_num)]⟩
  have hH : hOf G B ∈ Icc s.lo s.hi := ⟨by linarith [h.lo, hht.1, (show (-0.40 : ℝ) ≤ (hTIv.lo : ℝ) / SR by unfold hTIv SR S; norm_num)],
                                         by linarith [h.hi, hht.2, (show (hTIv.hi : ℝ) / SR ≤ (-0.39 : ℝ) by unfold hTIv SR S; norm_num)]⟩
  rw [scale_eq_sin_ratio_mul_exp s hG hH]
  exact Iv.mem_mono (Iv.mem_mul (sin_ratio_mem_of_ideal h) (exp_ratio_mem_of_ideal h)) (by decide) (by decide)

/-- **主定理 2（超紧小数界，无 `r` 假设）**：误差 `< 5e-9`（比目标 `1e-6` 紧 200× 以上）。 -/
theorem scale_tight_of_ideal {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s) :
    (0.037042626 : ℝ) < scale s G B ∧ scale s G B < (0.037042637 : ℝ) := by
  have hm := scale_mem_of_ideal h
  exact ⟨lt_of_lt_of_le (by unfold scaleIv SR S; norm_num) hm.1,
         lt_of_le_of_lt hm.2 (by unfold scaleIv SR S; norm_num)⟩

/-- **主定理 3（目标界 `0.036 < scale s G B < 0.038`，无 `r` 假设）**。 -/
theorem scale_bounds_of_ideal {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s) :
    (0.036 : ℝ) < scale s G B ∧ scale s G B < (0.038 : ℝ) := by
  have ht := scale_tight_of_ideal h
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-! ## 5. 可复用 `switchRadius` 与参数化 `r` 盒接口（供 B、D 组直接套用） -/

theorem xg_div_sinB_mem_of_ideal {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s) :
    xgDivSinBIv.mem (s.x G / Real.sin B) := by
  have hxg : xgTIv.mem (s.x G) := h.sel.stat.2.2.2.2.2.2.2.2.2.2.1
  have hsb := sin_B_mem_of_ideal h
  have hm := Iv.mem_mul hxg (Iv.mem_inv_of_pos (by decide) hsb)
  rw [← div_eq_mul_inv] at hm
  exact Iv.mem_mono hm (by decide) (by decide)

theorem switchRadius_mem_of_rG_mem {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s)
    {rGIv : Iv} (hrG : rGIv.mem (s.r G)) :
    (Iv.mul rGIv xgDivSinBIv).mem (switchRadius (s.r G) (s.x G) B) := by
  have heq : switchRadius (s.r G) (s.x G) B = s.r G * (s.x G / Real.sin B) := by
    unfold switchRadius; ring
  rw [heq]; exact Iv.mem_mul hrG (xg_div_sinB_mem_of_ideal h)

theorem switchRadius_bounds_of_rG_lean18n {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s)
    (hrG : s.r G ∈ Icc (0.688691 : ℝ) 0.688700) :
    (0.591342 : ℝ) < switchRadius (s.r G) (s.x G) B ∧
    switchRadius (s.r G) (s.x G) B < (0.591351 : ℝ) := by
  have hr : rGLean18NIv.mem (s.r G) := by
    exact ⟨le_trans (by unfold rGLean18NIv SR S; norm_num) hrG.1,
           le_trans hrG.2 (by unfold rGLean18NIv SR S; norm_num)⟩
  have hm := Iv.mem_mono (I := Iv.mul rGLean18NIv xgDivSinBIv) (J := switchRadLean18NIv) (switchRadius_mem_of_rG_mem h hr) (by decide) (by decide)
  exact ⟨lt_of_lt_of_le (by unfold switchRadLean18NIv SR S; norm_num) hm.1,
         lt_of_le_of_lt hm.2 (by unfold switchRadLean18NIv SR S; norm_num)⟩

theorem switchRadius_bounds_of_rG_tight {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s)
    (hrG : s.r G ∈ Icc (0.688695 : ℝ) 0.688696) :
    (0.5913459 : ℝ) < switchRadius (s.r G) (s.x G) B ∧
    switchRadius (s.r G) (s.x G) B < (0.5913469 : ℝ) := by
  have hr : rGTightIv.mem (s.r G) := by
    exact ⟨le_trans (by unfold rGTightIv SR S; norm_num) hrG.1,
           le_trans hrG.2 (by unfold rGTightIv SR S; norm_num)⟩
  have hm := Iv.mem_mono (I := Iv.mul rGTightIv xgDivSinBIv) (J := switchRadTightIv) (switchRadius_mem_of_rG_mem h hr) (by decide) (by decide)
  exact ⟨lt_of_lt_of_le (by unfold switchRadTightIv SR S; norm_num) hm.1,
         lt_of_le_of_lt hm.2 (by unfold switchRadTightIv SR S; norm_num)⟩

/-- 参数化 `r` 盒接口（供仅传入 `s.r G, s.r H` 界而不走积分路径的调用方复用）。 -/
theorem scale_mem_of_r_mem {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s)
    {rGIv rHIv : Iv} (hrG : rGIv.mem (s.r G)) (hrH : rHIv.mem (s.r (hOf G B)))
    (hposH : 0 < rHIv.lo) :
    (Iv.mul (Iv.mul rGIv (Iv.inv rHIv))
      (Iv.mul xgDivSinBIv (Iv.mul sinAIv (Iv.inv xhTIv)))).mem (scale s G B) := by
  have hxh : xhTIv.mem (s.x (hOf G B)) := h.sel.stat.2.2.2.2.2.2.2.2.2.2.2
  have hratio : scale s G B = (s.r G * (s.r (hOf G B))⁻¹) *
      ((s.x G / Real.sin B) * (Real.sin (switchA B) * (s.x (hOf G B))⁻¹)) := by
    unfold scale glueScale switchRadius; ring
  rw [hratio]
  exact Iv.mem_mul (Iv.mem_mul hrG (Iv.mem_inv_of_pos hposH hrH))
    (Iv.mem_mul (xg_div_sinB_mem_of_ideal h)
      (Iv.mem_mul (sin_switchA_mem_of_ideal h) (Iv.mem_inv_of_pos (by decide) hxh)))

theorem scale_bounds_of_r_lean18n {U X G B : ℝ} {s : StripData} (h : Ideal U X G B s)
    (hrG : s.r G ∈ Icc (0.688691 : ℝ) 0.688700)
    (hrH : s.r (hOf G B) ∈ Icc (0.737687 : ℝ) 0.737693) :
    (0.0370422 : ℝ) < scale s G B ∧ scale s G B < (0.0370431 : ℝ) := by
  have hG' : rGLean18NIv.mem (s.r G) :=
    ⟨le_trans (by unfold rGLean18NIv SR S; norm_num) hrG.1,
     le_trans hrG.2 (by unfold rGLean18NIv SR S; norm_num)⟩
  have hH' : rHLean18NIv.mem (s.r (hOf G B)) :=
    ⟨le_trans (by unfold rHLean18NIv SR S; norm_num) hrH.1,
     le_trans hrH.2 (by unfold rHLean18NIv SR S; norm_num)⟩
  have hm := Iv.mem_mono (J := scaleLean18NIv) (scale_mem_of_r_mem h hG' hH' (by decide)) (by decide) (by decide)
  exact ⟨lt_of_lt_of_le (by unfold scaleLean18NIv SR S; norm_num) hm.1,
         lt_of_le_of_lt hm.2 (by unfold scaleLean18NIv SR S; norm_num)⟩

/-! ## 6. 公理审计 -/

#print axioms hasDerivAt_log_rx
#print axioms log_rx_antitoneOn
#print axioms expT7_le_exp
#print axioms exp_le_expT8
#print axioms scale_eq_sin_ratio_mul_exp
#print axioms sin_switchA_mem_of_ideal
#print axioms sin_B_mem_of_ideal
#print axioms sin_ratio_mem_of_ideal
#print axioms log_rx_diff_mem_of_ideal
#print axioms exp_ratio_mem_of_ideal
#print axioms scale_mem_of_ideal
#print axioms scale_tight_of_ideal
#print axioms scale_bounds_of_ideal
#print axioms xg_div_sinB_mem_of_ideal
#print axioms switchRadius_mem_of_rG_mem
#print axioms switchRadius_bounds_of_rG_lean18n
#print axioms switchRadius_bounds_of_rG_tight
#print axioms scale_mem_of_r_mem
#print axioms scale_bounds_of_r_lean18n

end
end DT.Lean20C
