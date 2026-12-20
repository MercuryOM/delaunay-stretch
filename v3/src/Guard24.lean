import Sum24
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

open DT.Lanes24
def unitBits : ℤ := 2^40
def deltaZ (p : Code) (x w : ℕ) : ℤ :=
  unitBits * p.num - (p.den:ℤ) * wide x w
def byBlocks (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => byBlocks k n * k
lemma byBlocks_eq (k n : ℕ) : byBlocks k n = k^n := by
  induction n <;> simp_all [byBlocks,pow_succ]
def bigMask (w : ℕ) :=
  2 ^ (w - 1) * ((byBlocks (2 ^ (374*w)) 35 - 1) / (2^w - 1))
lemma bigMask_eq (w : ℕ) : bigMask w = Lean24A.mask totalLanes w := by
  unfold bigMask Lean24A.mask totalLanes
  rw [byBlocks_eq,← pow_mul,show 374*w*35 = 13090*w by ring]
def check (p : Code) (x w : ℕ) : Bool :=
  let z := deltaZ p x w
  decide (3 ≤ w) && decide (4 * (unitBits*p.mag + (p.den:ℤ)*2^165) < (2:ℤ)^w) &&
    decide (0 ≤ z) && (z.toNat &&& bigMask w == 0)
def confirm (w x : ℕ) (p : Code) : Bool :=
  decide (p.d ≤ dims) && check (ascend (radix w) dims p) x w

def inside (t : ℝ × ℝ × ℝ) :=
  t.1 ∈ Icc (0:ℝ) 1 ∧ t.2.1 ∈ Icc (0:ℝ) 1 ∧ t.2.2 ∈ Icc (0:ℝ) 1
lemma value_ge {t : ℝ × ℝ × ℝ} (m : inside t) (i : Tri) : 0 ≤ value t i := by
  have a (x : ℝ) (r : x ∈ Icc (0:ℝ) 1) (j k : ℕ) : 0 ≤ col x j k :=
    mul_nonneg (pow_nonneg r.1 _) (pow_nonneg (sub_nonneg.mpr r.2) _)
  exact mul_nonneg (mul_nonneg (a _ m.1 _ _) (a _ m.2.1 _ _)) (a _ m.2.2 _ _)

variable {t : ℝ × ℝ × ℝ} {a : ℝ} {p : Code} {x w : ℕ}
lemma passed (k : p.d = dims) (h : check p x w = true)
    (c : Green (decode x)) (u : inside t) (f : Represents (radix w) t p a) : 0 ≤ a := by
  simp only [check,bigMask_eq,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨m,q⟩,hz⟩,hm⟩ := h
  obtain ⟨r,hr,hi,ha⟩ := to_coeff f k
  let v := fun j : Tri => unitBits * r j - (p.den:ℤ) * raised x j
  have p0 : (0:ℤ) < unitBits := by decide
  have bv (j : Tri) : 4*|v j| < (2:ℤ)^w := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by decide)) q
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos p0,Int.abs_natCast]
    exact add_le_add (mul_le_mul_of_nonneg_left (hr j) p0.le)
      (mul_le_mul_of_nonneg_left (raised_bound x j) (by positivity))
  have vz : deltaZ p x w = ∑ j, v j * ((2:ℤ)^w)^(place j) := by
    unfold deltaZ
    rw [← hi,wide_eq]
    simp only [v,delta,Finset.mul_sum,← mul_assoc,sub_mul,Finset.sum_sub_distrib]
  have pos := Lean24A.nonneg_coeffs_of_mask_eq_zero totalLanes w m place place_inj
    (fun i => addr_bound i) v bv _ vz hz hm
  have c0 : 0 ≤ evalB3 (decode x) t.1 t.2.1 t.2.2 := c _ u.1 _ u.2.1 _ u.2.2
  have h0 : (p.den:ℝ)*evalB3 (decode x) t.1 t.2.1 t.2.2 ≤ (unitBits:ℝ)*((p.den:ℝ)*a) := by
    rw [← ha,← raised_real,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← mul_assoc,← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (value_ge u j)
    exact_mod_cast (sub_nonneg.mp (pos j))
  have pd : (0:ℝ) < p.den := by exact_mod_cast f.1
  have pu : (0:ℝ) < unitBits := by exact_mod_cast p0
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right
    ((mul_nonneg pd.le c0).trans h0) pu) pd

theorem safe (h : confirm w x p = true) (c : Green (decode x))
    (u : inside t) (f : Represents (radix w) t p a) : 0 ≤ a := by
  simp only [confirm,Bool.and_eq_true,decide_eq_true_eq] at h
  exact passed (ascend_dim h.1) h.2 c u (f.ascend _)
#print axioms safe

end DT.Fast24

