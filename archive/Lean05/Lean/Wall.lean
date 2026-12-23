import Axis
open Filter Topology
namespace DT
noncomputable section
def Wing (p : P) :=
  -1.18 < p 1 ∧ p 1 < 1 ∧ -1-p 1 < |p 0| ∧ 1 ≤ ‖p‖^2

def Spine (K : Set P) :=
  Wall K (-1.18) 1 ∧ Wall K (-1) 1 ∧
  ∃ f : ℕ → ℝ, f 0 = -1.18 ∧ Tendsto f atTop (𝓝 (-1)) ∧
    ∀ n, Wall K (f n) (f (n+1)) ∧ f n < f (n+1) ∧ f (n+1) < -1 ∧
      2*f (n+1)+1 ≤ f n

theorem spine_gap {K : Set P} {y : ℝ} (sp : Spine K)
    (low : -1.18 < y) (hy : y < -1) :
    ∃ l u, Wall K l u ∧ l < u ∧ u < -1 ∧ 2*u+1 ≤ l ∧ l ≤ y ∧ y ≤ u := by
  classical
  obtain ⟨_,_,f,f0,lim,edges⟩ := sp
  have ex : ∃ n, y < f n := (lim.eventually_const_lt hy).exists
  have nz : Nat.find ex ≠ 0 := by
    intro e
    have := Nat.find_spec ex
    rw [e,f0] at this
    linarith
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero nz
  have gt := Nat.find_spec ex
  rw [hi] at gt
  have le := le_of_not_gt (Nat.find_min ex (show i < Nat.find ex by omega))
  obtain ⟨wall,lt,top,wide⟩ := edges i
  exact ⟨_,_,wall,lt,top,wide,le,gt.le⟩

theorem outside_small {p : P} {l u : ℝ} (h : Wing p) (px : p 0 ≠ 0)
    (lt : l < u) (_top : u < -1) (wide : 2*u+1 ≤ l) : Beyond p l u := by
  unfold Beyond
  rw [norm2]
  have hsq : 0 < p 0*p 0 := mul_self_pos.mpr px
  rcases le_or_gt (p 1) l with a|a
  · nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr (a.trans lt.le))]
  rcases le_or_gt u (p 1) with b|b
  · nlinarith [mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr (lt.le.trans b))]
  have m := h.2.2.1
  have q : (p 1-l)*(u-p 1) < |p 0| * |p 0| := by
    exact (mul_lt_mul_of_pos_right (show p 1-l < |p 0| by linarith) (sub_pos.mpr b)).trans
      (mul_lt_mul_of_pos_left (by linarith) (abs_pos.mpr px))
  rw [← sq,sq_abs] at q
  nlinarith

theorem wing_tie {K : Set P} {p q v : P} {s : ℝ}
    (sp : Spine K) (a : Wing p) (b : Wing q)
    (p0 : p 0 < 0) (q0 : 0 < q 0) (h : Support K p q s v) :
    ‖p‖^2=1 ∧ ‖q‖^2=1 := by
  let t := -p 0/(q 0-p 0)
  let y := (1-t)*p 1+t*q 1
  have d : 0 < q 0-p 0 := by linarith
  have ta : 0 < t := div_pos (by linarith) d
  have tb : t < 1 := (div_lt_one d).mpr (by linarith)
  have zero : (1-t)*p 0+t*q 0=0 := by
    have eq : t*(q 0-p 0) = -p 0 := div_mul_cancel₀ _ d.ne'
    linarith
  have low : -1.18 < y := by
    unfold y
    linarith [mul_lt_mul_of_pos_left a.1 (sub_pos.mpr tb),mul_lt_mul_of_pos_left b.1 ta]
  have hi : y < 1 := by
    unfold y
    linarith [mul_lt_mul_of_pos_left a.2.1 (sub_pos.mpr tb),mul_lt_mul_of_pos_left b.2.1 ta]
  have pos := inner_axis h sp.1 low hi p0.ne zero (show (1-t)*p 1+t*q 1=y from rfl)
  rcases le_or_gt (-1) y with mid|below
  · have A := a.2.2.2
    have B := b.2.2.2
    have H := wall_le h sp.2.1 (by norm_num) mid hi.le
    rw [at_axis h zero (show (1-t)*p 1+t*q 1=y from rfl)] at H
    have bound : (1-t)*‖p‖^2+t*‖q‖^2 ≤ 1 := by
      apply le_of_mul_le_mul_left _ pos
      linarith
    constructor
    · by_contra bad
      linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne A (Ne.symm bad)) (sub_pos.mpr tb),
        mul_le_mul_of_nonneg_left B ta.le]
    · by_contra bad
      linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne B (Ne.symm bad)) ta,
        mul_le_mul_of_nonneg_left A (sub_nonneg.mpr tb.le)]
  · obtain ⟨l,u,wall,lt,top,wide,ml,mu⟩ := spine_gap sp low below
    have P1 := outside_small a p0.ne lt top wide
    have Q1 := outside_small b q0.ne' lt top wide
    exact (wall_stop h pos wall lt ml mu ta tb zero rfl
      (le_of_lt P1) (le_of_lt Q1) (.inl P1)).elim
def Zheight (n : ℕ) : ℝ := -1-0.18*(50/59:ℝ)^n
def Axial (K : Set P) (y : ℝ) := ∃ z ∈ K, z 0 = 0 ∧ z 1 = y

theorem spine_of_sites {K : Set P} (top : Axial K 1) (base : Axial K (-1))
    (guards : ∀ n, Axial K (Zheight n)) : Spine K := by
  have join {x y : ℝ} (a : Axial K x) (b : Axial K y) : Wall K x y := by
    obtain ⟨p,hp,hx,h1⟩ := a
    obtain ⟨q,hq,hy,h2⟩ := b
    exact ⟨p,hp,q,hq,hx,hy,h1,h2⟩
  have z0 : Zheight 0 = -1.18 := by norm_num [Zheight]
  have low := guards 0
  rw [z0] at low
  refine ⟨join low top,join base top,Zheight,z0,?_,?_⟩
  · have lim := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (50/59:ℝ)) (by norm_num) (by norm_num)
    unfold Zheight
    simpa using (lim.const_mul (0.18:ℝ)).const_sub (-1:ℝ)
  · intro n
    refine ⟨join (guards n) (guards (n+1)),?_⟩
    have pos : (0:ℝ)<(50/59:ℝ)^n := pow_pos (by norm_num) n
    simp only [Zheight,pow_succ]
    constructor
    · linarith
    constructor <;> linarith
#print axioms spine_of_sites
#print axioms wing_tie
end
end DT
