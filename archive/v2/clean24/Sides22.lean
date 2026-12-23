import Fits22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Path22
noncomputable section
variable {U X z w a b t P Q : ℝ} {x : ℝ → ℝ}

open DT.Int22

def goodSide (s : SegCert) (p poly : L) (lower : Bool) : Bool :=
  let (c,t) := TM.cosSinShift powers s.cm s.sm
  let mm := TM.mul powers
  let v := mono p
  let q := mm v v
  let r := TM.sub (TM.const S) q
  let u := TM.constIv UIv
  let num := TM.add (TM.sub (TM.const S) (mm (TM.const (2*S)) q))
    (mm u (TM.add (mm (mm q v) c) (mm r t)))
  let base := TM.add (TM.const S) (mm u t)
  let cap := if lower then TM.add (hor s.m poly) base else TM.sub (hor s.m poly) base
  let score := TM.sub (mm num num) (mm (mm cap cap) (mm (mm r r) r))
  (0 < TM.lowerBound powers v) && (TM.upperBound powers v < S) &&
    (0 < TM.lowerBound powers num) && (0 < TM.lowerBound powers cap) &&
    if lower then decide (0 ≤ TM.lowerBound powers score) else decide (TM.upperBound powers score ≤ 0)

def numerator (U z v : ℝ) := 1-2*(v*v)+U*(v*v*v*cos z+(1-v*v)*sin z)

lemma crossing {n m v : ℝ} (hv : v ∈ Ioo (0:ℝ) 1) (hn : 0 < n) (hm : 0 < m)
    (lo : Bool)
    (s : if lo then 0 ≤ n*n - m*m*((1-v*v)*(1-v*v)*(1-v*v))
         else n*n - m*m*((1-v*v)*(1-v*v)*(1-v*v)) ≤ 0) :
    if lo then m ≤ n/(√(1-v^2))^3 else n/(√(1-v^2))^3 ≤ m := by
  have q : 0 < 1-v^2 := by nlinarith [hv.1,hv.2]
  have w := pow_pos (sqrt_pos.mpr q) 3
  have c : (m*(√(1-v^2))^3)^2 = m*m*((1-v*v)*(1-v*v)*(1-v*v)) := by
    rw [mul_pow,← pow_mul,mul_comm (3:ℕ) 2,pow_mul,Real.sq_sqrt q.le]
    ring
  split_ifs at s ⊢
  · exact (le_div_iff₀ w).mpr (le_of_sq_le_sq (by rw [c]; linarith) hn.le)
  · exact (div_le_iff₀ w).mpr (le_of_sq_le_sq (by rw [c];linarith) (mul_pos hm w).le)

lemma Fit.lt_one {u y : ℝ} {r : TM} (a : Fit u r y) (hu : |u| ≤ W) (h : TM.upperBound powers r < S) :
    y < 1 := by
  obtain ⟨q,f,d,rfl⟩ := a
  exact (TM.le_upperBound powers_ok q d hu).trans_lt ((div_lt_one SR_pos).mpr
    (by unfold SR; exact_mod_cast h))

variable {s : SegCert} {p poly : L} {u : ℝ}
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
theorem side (m : UIv.mem U) (tr : trigOk s = true) (h : p.length ≤ DEG+1) (lo : Bool)
    (test : goodSide s p poly lo = true) (w : |u| ≤ W) :
    let v := evalZ p u
    let y := mid s + u
    v ∈ Ioo (0:ℝ) 1 ∧
    if lo then evalZ poly y + (1 + U*sin y) ≤ odeK0 U y v
    else odeK0 U y v ≤ evalZ poly y - (1 + U*sin y) := by
  obtain ⟨c,t⟩ := trig tr u
  have v := pure u h
  have k := ui m u
  have q := v.mul v
  have r := (unit u).sub q
  have n := ((unit u).sub ((two u).mul q)).add (k.mul (((q.mul v).mul c).add (r.mul t)))
  have d := (unit u).add (k.mul t)
  have e := hor_fit s.m u poly
  have eq : odeK0 U (mid s+u) (evalZ p u) =
      numerator U (mid s+u) (evalZ p u) / (√(1-(evalZ p u)^2))^3 := by
    unfold numerator odeK0;ring
  simp only [goodSide,Bool.and_eq_true,decide_eq_true_eq] at test
  have rng : evalZ p u ∈ Ioo (0:ℝ) 1 := ⟨v.gt w test.1.1.1.1,v.lt_one w test.1.1.1.2⟩
  have nt := n.gt w test.1.1.2
  refine ⟨rng,?_⟩
  rw [eq]
  cases lo
  · have cap := e.sub d
    have g := (n.mul n).sub ((cap.mul cap).mul ((r.mul r).mul r))
    exact crossing rng nt (cap.gt w test.1.2) false (g.ge_upper w (of_decide_eq_true test.2))
  · have cap := e.add d
    have g := (n.mul n).sub ((cap.mul cap).mul ((r.mul r).mul r))
    exact crossing rng nt (cap.gt w test.1.2) true (g.ge w (of_decide_eq_true test.2))

#print axioms side
end
end DT.Path22
