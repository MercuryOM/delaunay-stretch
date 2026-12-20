import Fused24
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

noncomputable section
variable {r : Radix} {t : ℝ × ℝ × ℝ} {a b c : Code} {u x y : ℝ}
lemma up_eq : Represents r t up UOut := by
  simpa [UOut,show (10:ℝ)^8=100000000 by norm_num] using! rep_frac (r:=r) (t:=t) 159349859 (show 0 < 100000000 by decide)
lemma credit_eq : Represents r t credit margin := by
  simpa [margin,show (10:ℝ)^8=100000000 by norm_num] using! rep_frac (r:=r) (t:=t) 1 (show 0 < 100000000 by decide)
lemma invL_eq : Represents r t invL ai := rep_frac _ (by decide)
lemma halfL_eq : Represents r t halfL ah := rep_frac _ (by decide)
lemma tenth_eq : Represents r t tenth (15/100) := by
  simpa using! rep_frac (r:=r) (t:=t) 15 (show 0 < 100 by decide)
lemma phase_eq (l : L) (f : Represents r t a u) :
    Represents r t (phase r l a) (trig l u) :=
  (rep_pol f l).divide (show 0 < R by decide)
lemma wtQ_eq (l : L) (f : Represents r t a u) :
    Represents r t (wtQ r l a) (phi l u) :=
  (rep_pol f l).divide (show 0 < Q by decide)
lemma affine_eq (l h : L) (f : Represents r t a u) (g : Represents r t b x) :
    Represents r t (affine r l h a b) (affQ l h u x) :=
  (wtQ_eq l g).add (f.times (wtQ_eq h g))
lemma shift_eq (s : ℤ) (f : Represents r t a u) :
    Represents r t (shift r s a) (u-s*(ai*trig SA u)) :=
  f.sub ((invL_eq.times (phase_eq SA f)).scale s)
lemma sideP_eq (q : Formula) (s : ℤ) (f : Represents r t a u) (g : Represents r t b x)
    (h : Represents r t c y) : Represents r t (sideP r q s a b c) (expr s q u x y) := by
  have w := f.add (g.scale s)
  have k := shift_eq s f
  have D := affine_eq q.d₀ q.d₁ k w
  have F := affine_eq q.f₀ q.f₁ k w
  have N := ((affine_eq q.n₀ q.n₁ f w).times (phase_eq SA f)).sub
    (((wtQ_eq q.n₁ w).scale s).times (invL_eq.times (phase_eq ZA f)))
  have A := (((((rep_one.add (h.scale s)).scale s).times (rep_pp f g h))).sub rep_one).sub
    (up_eq.times (phase_eq SX g))
  exact (((D.times A).sub (((phase_eq CX g).scale s).times F)).add
    (((N.scale s).times (phase_eq ZX g)).times (rep_one.sub (h.scale s)))).sub credit_eq

lemma posP_eq (q : Formula) (f : Represents r t a u) (g : Represents r t b x) :
    Represents r t (posP r q a b) (exprD q u x) := by
  have sh : Represents r t (shift r 1 a) (u-ai*trig SA u) := by
    simpa only [Int.cast_one,one_mul] using shift_eq 1 f
  have k : Represents r t (frac 6 10) (6/10) := by
    simpa using! rep_frac (r:=r) (t:=t) 6 (show 0 < 10 by decide)
  have D := affine_eq q.d₀ q.d₁ sh (f.add g)
  have l := tenth_eq.times ((rep_one.add g).add (tenth_eq.times f))
  exact (D.sub (l.times ((rep_one.sub g).sub (k.times f)))).sub credit_eq

lemma tinyD_eq (f : Represents r t a u) (g : Represents r t b x) (h : Represents r t c y) :
    Represents r t (tinyD r a b c) (P_prof (L0*u) (L0*x) y+1/10) := by
  have l : Represents r t (frac 1 10) (1/10) := by
    simpa using! rep_frac (r:=r) (t:=t) 1 (show 0 < 10 by decide)
  exact (rep_pp f g h).add l
lemma tinyV_eq (f : Represents r t a u) (g : Represents r t b x) :
    Represents r t (tinyV r a b) (115/100-P_prof (L0*u) (L0*x) 1) := by
  have l : Represents r t (frac 115 100) (115/100) := by
    simpa using! rep_frac (r:=r) (t:=t) 115 (show 0 < 100 by decide)
  exact l.sub (rep_pp f g rep_one)
lemma tinyY_eq (f : Represents r t a u) (g : Represents r t b x) (h : Represents r t c y) :
    Represents r t (tinyY r a b c) (exprY u x y) := by
  have l : Represents r t (frac 1 1000) (1/1000) := by
    simpa using! rep_frac (r:=r) (t:=t) 1 (show 0 < 1000 by decide)
  have j := (phase_eq CX g).add l
  have k := ((rep_pp f g rep_one).scale 2).sub rep_one
  have w := (g.scale (-1)).sub f
  have A := rep_one.add ((rep_one.sub h).times (rep_pp rep_zero w h))
  have d := halfL_eq.times f
  have v := (((j.times (k.sub A)).add (d.times (up_eq.sub ((phase_eq SX g).times k)))).sub
    ((d.times d).scale 26)).sub credit_eq
  simp only [Int.cast_ofNat,Int.cast_neg,Int.cast_one,mul_zero,neg_mul,one_mul] at v
  exact v
#print axioms sideP_eq
#print axioms tinyY_eq
end

end DT.Fast24

