import Broad24
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

noncomputable section

structure Near (A a m e : ℝ) : Prop where
  big : |A| ≤ m
  ref : |a| ≤ m
  err : |A-a| ≤ e

namespace Near
variable {A B a b m n r s : ℝ}
lemma nn (d : Near A a m r) : 0 ≤ m := (abs_nonneg _).trans d.big
lemma same (f : |a| ≤ m) : Near a a m 0 := ⟨f,f,by simp⟩
lemma from_err (f : |a| ≤ m) (k : |A-a| ≤ r) {M : ℝ} (h : r+m ≤ M) :
    Near A a M r := by
  refine ⟨?_,f.trans ?_,k⟩
  · have v := (abs_add_le (A-a) a).trans ((add_le_add k f).trans h)
    simpa using v
  · linarith [(abs_nonneg _).trans k]
lemma add (d : Near A a m r) (f : Near B b n s) :
    Near (A+B) (a+b) (m+n) (r+s) := by
  refine ⟨(abs_add_le _ _).trans (add_le_add d.big f.big),
    (abs_add_le _ _).trans (add_le_add d.ref f.ref),?_⟩
  rw [show A+B-(a+b) = (A-a)+(B-b) by ring]
  exact (abs_add_le _ _).trans (add_le_add d.err f.err)
lemma sub (d : Near A a m r) (f : Near B b n s) :
    Near (A-B) (a-b) (m+n) (r+s) := by
  refine ⟨(abs_sub _ _).trans (add_le_add d.big f.big),
    (abs_sub _ _).trans (add_le_add d.ref f.ref),?_⟩
  rw [show A-B-(a-b) = (A-a)-(B-b) by ring]
  exact (abs_sub _ _).trans (add_le_add d.err f.err)
lemma mul (d : Near A a m r) (f : Near B b n s) :
    Near (A*B) (a*b) (m*n) (m*s+n*r) := by
  refine ⟨?_,?_,?_⟩
  · rw [abs_mul];exact mul_le_mul d.big f.big (abs_nonneg _) d.nn
  · rw [abs_mul];exact mul_le_mul d.ref f.ref (abs_nonneg _) d.nn
  rw [show A*B-a*b = A*(B-b)+b*(A-a) by ring]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  exact add_le_add (mul_le_mul d.big f.err (abs_nonneg _) d.nn)
    (mul_le_mul f.ref d.err (abs_nonneg _) f.nn)
lemma unit : Near 1 1 1 0 := same (by norm_num)
lemma two : Near 2 2 2 0 := same (by norm_num)
lemma base : Near UOut UOut 2 0 := same (by norm_num [UOut])
lemma eps2 (f : |a| ≤ 1) (h : |A-a| ≤ eps) : Near A a 2 eps :=
  from_err f h (by norm_num [eps])
end Near

lemma inv_near : Near ai (1/L0) 2 eps := by
  refine Near.eps2 ?_ (ai_near.trans (by norm_num [eps]))
  rw [abs_of_pos (one_div_pos.mpr L0_pos)]
  exact (one_div_le_one_div_of_le (by norm_num) L0_bounds.1.le).trans (by norm_num)
lemma half_near : Near ah L0 2 eps :=
  Near.from_err (show |L0| ≤ 16/10 by rw [abs_of_pos L0_pos];exact L0_bounds.2.le)
    (ah_near.trans (by norm_num [eps])) (by norm_num [eps])

variable {u x y : ℝ}
lemma si_near (l : 0 ≤ u) (h : u ≤ 3/2) :
    Near (trig SA u) (sin (L0*u)) 2 eps :=
  Near.eps2 (abs_sin_le_one _) (to_eps (fitted_sa l h))
lemma sx_near (a : |x| ≤ 1) : Near (trig SX x) (sin (L0*x)) 2 eps :=
  Near.eps2 (abs_sin_le_one _) (to_eps (fitted_sx a))
lemma cx_near (a : |x| ≤ 1) : Near (trig CX x) (cos (L0*x)) 2 eps :=
  Near.eps2 (abs_cos_le_one _) (to_eps (fitted_cx a))
lemma sq_unit (a : |x| ≤ 1) : |x^2| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) a
lemma za_near (l : 0 ≤ u) (h : u ≤ 3/2) :
    Near (trig ZA u) (sin (L0*u)^2) 2 eps :=
  Near.eps2 (sq_unit (abs_sin_le_one _)) (fitted_za l h)
lemma zx_near (a : |x| ≤ 1) : Near (trig ZX x) (cos (L0*x)^2) 2 eps :=
  Near.eps2 (sq_unit (abs_cos_le_one _)) (fitted_zx a)

variable {s p d₀ d₁ f₀ f₁ n₀ n₁ : ℝ}
set_option maxHeartbeats 1000000
theorem fused_safe (l : 0 ≤ u) (h : u ≤ 3/2) (hg : |x| ≤ 1)
    (hs : |s| ≤ 1) (hy : |y| ≤ 1) (hp : |p| ≤ 2)
    (hd : |d₀| ≤ quota) (hd' : |d₁| ≤ quota) (hf : |f₀| ≤ quota)
    (hf' : |f₁| ≤ quota) (hn : |n₀| ≤ quota) (hn' : |n₁| ≤ quota) :
    |fused s u y p d₀ d₁ f₀ f₁ n₀ n₁ ai (trig SA u) (trig ZA u) (trig SX x) (trig CX x)
        (trig ZX x) -
     fused s u y p d₀ d₁ f₀ f₁ n₀ n₁ (1/L0) (sin (L0*u)) ((sin (L0*u))^2) (sin (L0*x))
       (cos (L0*x)) ((cos (L0*x))^2)| ≤ margin := by
  have w := Near.same hs
  have v := Near.same (show |u| ≤ 3/2 by rw [abs_of_nonneg l];exact h)
  have t := v.sub (w.mul (inv_near.mul (si_near l h)))
  have d := (Near.same hd).add (t.mul (Near.same hd'))
  have f := (Near.same hf).add (t.mul (Near.same hf'))
  have n := (((Near.same hn).add (v.mul (Near.same hn'))).mul (si_near l h)).sub
    ((w.mul (Near.same hn')).mul (inv_near.mul (za_near l h)))
  have a := (((w.mul (Near.unit.add (w.mul (Near.same hy)))).mul (Near.same hp)).sub Near.unit).sub
    (Near.base.mul (sx_near hg))
  have b := ((d.mul a).sub ((w.mul (cx_near hg)).mul f)).add
    (((w.mul n).mul (zx_near hg)).mul (Near.unit.sub (w.mul (Near.same hy))))
  exact b.err.trans (by norm_num [eps,margin,quota])

lemma d_safe (l : 0 ≤ u) (h : u ≤ 3/2) (hd : |d₀| ≤ quota) (hk : |d₁| ≤ quota) :
    |(d₀+(u-ai*trig SA u)*d₁)-(d₀+(u-(1/L0)*sin (L0*u))*d₁)| ≤ margin := by
  have v := Near.same (show |u| ≤ 3/2 by rw [abs_of_nonneg l];exact h)
  have d := (Near.same hd).add ((v.sub (inv_near.mul (si_near l h))).mul (Near.same hk))
  exact d.err.trans (by norm_num [eps,margin,quota])
#print axioms fused_safe
#print axioms d_safe
end

end DT.Fast24

