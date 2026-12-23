import Main
open scoped RealInnerProductSpace
namespace DT
noncomputable section
def along (a b : P) (t : ℝ) : P := (1-t) • a + t • b

theorem variance (a b z : P) (t : ℝ) :
    dist z (along a b t) ^ 2 =
    (1-t)*dist z a ^ 2+t*dist z b ^ 2-t*(1-t)*dist a b ^ 2 := by
  simp only [along,dist_eq_norm,norm_sub_sq_real,norm_add_sq_real,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  ring

theorem param {a z b : P} (h : Inside a z b) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ z = along a b t := by
  obtain ⟨ha,hb,h⟩ := h
  unfold Between at h
  rw [dist_comm a z] at h
  have u := dist_pos.mpr ha
  have v := dist_pos.mpr hb
  have d : 0 < dist a b := by linarith
  let t := dist z a / dist a b
  have ht : t * dist a b = dist z a := div_mul_cancel₀ _ d.ne'
  refine ⟨t,div_pos u d,(div_lt_one d).mpr (by linarith),?_⟩
  have hb' : dist z b = (1-t)*dist a b := by nlinarith
  have hz := variance a b z t
  rw [hb',← ht] at hz
  have eq : dist z (along a b t)^2 = 0 := by rw [hz]; ring
  exact dist_eq_zero.mp (by nlinarith)

structure Disk (T : Mesh) where
  center : P
  r2 : ℝ
  empty : ∀ z ∈ T.sites, r2 ≤ dist center z ^ 2
variable {T : Mesh}
def Disk.powr (C : Disk T) (p : P) : ℝ := dist C.center p ^ 2 - C.r2
def Disk.On (C : Disk T) (a b : P) : Prop := C.powr a = 0 ∧ C.powr b = 0

theorem exists_disk {a b : P} (e : T.edge a b) : ∃ C : Disk T, C.On a b := by
  obtain ⟨c,eq,h⟩ := T.empty e
  refine ⟨⟨c,dist c a ^ 2,fun z hz => ?_⟩,?_,?_⟩
  · exact pow_le_pow_left₀ dist_nonneg (h z hz) 2
  · exact sub_self _
  · show dist c b ^ 2 - dist c a ^ 2 = 0
    rw [eq,sub_self]

theorem power_affine (C D : Disk T) (a b : P) (t : ℝ) :
    C.powr (along a b t) - D.powr (along a b t) =
    (1-t)*(C.powr a-D.powr a)+t*(C.powr b-D.powr b) := by
  unfold Disk.powr
  rw [variance,variance]
  ring

theorem dominant {a b z : P} {C : Disk T} (D : Disk T) (e : T.edge a b)
    (h : C.On a b) (p : Inside a z b) : C.powr z ≤ D.powr z := by
  obtain ⟨t,lo,hi,rfl⟩ := param p
  have ha : 0 ≤ D.powr a := sub_nonneg.mpr (D.empty a (T.ends e).1)
  have hb : 0 ≤ D.powr b := sub_nonneg.mpr (D.empty b (T.ends e).2.1)
  have eq := power_affine C D a b t
  rw [h.1,h.2] at eq
  nlinarith [mul_nonneg (sub_nonneg.mpr hi.le) ha,mul_nonneg lo.le hb]

theorem power_slope (C D : Disk T) (x y : P) (t u : ℝ) :
    (C.powr (along x y u)-D.powr (along x y u)) -
    (C.powr (along x y t)-D.powr (along x y t)) =
      2*(u-t)*⟪D.center-C.center,y-x⟫ := by
  rw [power_affine,power_affine]
  simp only [Disk.powr,dist_eq_norm,norm_sub_sq_real,inner_sub_left,inner_sub_right]
  ring

theorem centers_ordered {a b c d x y : P} {C D : Disk T} {t u : ℝ}
    (e : T.edge a b) (f : T.edge c d) (hc : C.On a b) (hd : D.On c d)
    (p : Inside a (along x y t) b) (q : Inside c (along x y u) d) (lt : t < u) :
    0 ≤ ⟪D.center-C.center,y-x⟫ := by
  have h := dominant D e hc p
  have k := dominant C f hd q
  have eq := power_slope C D x y t u
  by_contra! neg
  have := mul_neg_of_pos_of_neg (show 0 < 2*(u-t) by linarith) neg
  linarith
theorem tie_on {a b z : P} {C D : Disk T} (e : T.edge a b)
    (h : C.On a b) (p : Inside a z b) (tie : C.powr z = D.powr z) :
    D.On a b := by
  obtain ⟨t,lo,hi,rfl⟩ := param p
  have ha : 0 ≤ D.powr a := sub_nonneg.mpr (D.empty a (T.ends e).1)
  have hb : 0 ≤ D.powr b := sub_nonneg.mpr (D.empty b (T.ends e).2.1)
  have eq := power_affine C D a b t
  rw [h.1,h.2,tie] at eq
  have na := mul_nonneg (sub_nonneg.mpr hi.le) ha
  have nb := mul_nonneg lo.le hb
  constructor
  · by_contra hne
    have := mul_pos (sub_pos.mpr hi) (lt_of_le_of_ne ha (Ne.symm hne))
    linarith
  · by_contra hne
    have := mul_pos lo (lt_of_le_of_ne hb (Ne.symm hne))
    linarith

theorem strict_or_common {a b c d x y : P} {C D : Disk T} {t u : ℝ}
    (e : T.edge a b) (f : T.edge c d) (hc : C.On a b) (hd : D.On c d)
    (p : Inside a (along x y t) b) (q : Inside c (along x y u) d) (lt : t < u) :
    0 < ⟪D.center-C.center,y-x⟫ ∨ (D.On a b ∧ C.On c d) := by
  rcases (centers_ordered e f hc hd p q lt).eq_or_lt with eq | pos
  · right
    have h := dominant D e hc p
    have k := dominant C f hd q
    have slope := power_slope C D x y t u
    rw [← eq,mul_zero] at slope
    exact ⟨tie_on e hc p (by linarith),tie_on f hd q (by linarith)⟩
  · exact Or.inl pos

theorem chord_interior {a b z : P} {C : Disk T} (e : T.edge a b)
    (h : C.On a b) (p : Inside a z b) : C.powr z < 0 := by
  obtain ⟨t,lo,hi,rfl⟩ := param p
  have pos := mul_pos (mul_pos lo (sub_pos.mpr hi))
    (pow_pos (dist_pos.mpr (T.ends e).2.2) 2)
  obtain ⟨u,v⟩ := h
  unfold Disk.powr at *
  rw [variance]
  nlinarith [congrArg (fun r : ℝ => t*r) u,congrArg (fun r : ℝ => t*r) v]

-- Every crossing disk projects strictly between the query endpoints.
theorem proj_pos {x y : P} {C : Disk T} {t : ℝ}
    (hx : x ∈ T.sites) (ht : 0 < t) (neg : C.powr (along x y t) < 0) :
    0 < ⟪C.center-x,y-x⟫ := by
  have eq : C.powr (along x y t) =
      C.powr x - 2*t*⟪C.center-x,y-x⟫ + (t*dist x y)^2 := by
    unfold Disk.powr
    rw [variance]
    simp only [dist_eq_norm,norm_sub_sq_real,inner_sub_left,inner_sub_right,
      real_inner_self_eq_norm_sq,mul_pow]
    ring
  have px : 0 ≤ C.powr x := sub_nonneg.mpr (C.empty x hx)
  by_contra! hn
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ht.le hn,sq_nonneg (t*dist x y)]
theorem crossing_disk {x y a b z : P} (hx : x ∈ T.sites) (hy : y ∈ T.sites)
    (e : T.edge a b) (p : Inside x z y) (q : Inside a z b) :
    ∃ C : Disk T, C.On a b ∧ C.powr z < 0 ∧
      0 < ⟪C.center-x,y-x⟫ ∧ 0 < ⟪C.center-y,x-y⟫ := by
  obtain ⟨C,hc⟩ := exists_disk e
  have neg := chord_interior e hc q
  have rev : Inside y z x := by
    obtain ⟨u,v,w⟩ := p
    refine ⟨v,u,?_⟩
    unfold Between at *
    rw [dist_comm y x,w,dist_comm x z,dist_comm z y,add_comm]
  obtain ⟨t,ht,_,et⟩ := param p
  obtain ⟨s,hs,_,es⟩ := param rev
  exact ⟨C,hc,neg,proj_pos hx ht (et ▸ neg),proj_pos hy hs (es ▸ neg)⟩
-- A single empty circle supporting two crossed edges supports every
-- intervening crossed edge, even when the triangulation is not unique.
theorem whole_block {a b c d f g x y : P} {C : Disk T} {s t u : ℝ}
    (e : T.edge a b) (m : T.edge c d) (l : T.edge f g)
    (h : C.On a b) (k : C.On f g)
    (p : Inside a (along x y s) b) (q : Inside c (along x y t) d)
    (r : Inside f (along x y u) g) (st : s < t) (tu : t < u) :
    C.On c d := by
  obtain ⟨D,hd⟩ := exists_disk m
  have left := centers_ordered e m h hd p q st
  have right := centers_ordered m l hd k q r tu
  rcases strict_or_common e m h hd p q st with pos | both
  · rw [inner_sub_left] at pos right
    linarith
  · exact both.2
#print axioms whole_block
#print axioms crossing_disk
#print axioms strict_or_common
#print axioms chord_interior
#print axioms proj_pos
#print axioms centers_ordered
end
end DT
