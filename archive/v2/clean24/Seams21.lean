import Through21
open Real Set DT DT.Anchored19 DT.Layer20 DT.Path19 DT.Lean13E
open scoped Classical
namespace DT.Radial21
noncomputable section


def close (I J : Iv) (n : ℤ) : Bool :=
  decide (-n ≤ I.lo-J.hi) && decide (I.hi-J.lo ≤ n)
def gap (I J : Iv) := close I J 20000000
def join (s t : Card) : Bool :=
  let k := fun p q => gap (evalZIv p (Iv.ofIntScaled segWZ)) (evalZIv q (Iv.neg (Iv.ofIntScaled segWZ)))
  k s.ρ t.ρ && k s.l t.l && k s.a t.a && k s.b t.b
def first : Bool :=
  let u := (Iv.neg XIv).sub (Iv.ofIntScaled (readSeg 0).m)
  let v := Iv.sinMacPos XIv
  let c := card 0
  gap XIv (evalZIv c.ρ u) && gap XIv (evalZIv c.l u) &&
  gap (XIv.mul v) (evalZIv c.a u) && gap (v.sq.neg) (evalZIv c.b u)

set_option maxRecDepth 4096 in
theorem first_ok : first = true := by rfl
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem joins {i : ℕ} (hi : i < 15) : join (card i) (card (i+1)) = true := by
  interval_cases i <;> rfl

lemma close_bound {I J : Iv} {x y : ℝ} {n : ℤ} (a : I.mem x) (b : J.mem y)
    (k : close I J n = true) : |x-y| ≤ (n:ℝ)/SR := by
  simp only [close,Bool.and_eq_true,decide_eq_true_eq] at k
  have h := Iv.mem_sub a b
  rw [abs_le,← neg_div,← Int.cast_neg]
  exact ⟨le_trans (div_le_div_of_nonneg_right (by exact_mod_cast k.1) SR_pos.le) h.1,
    h.2.trans (div_le_div_of_nonneg_right (by exact_mod_cast k.2) SR_pos.le)⟩

lemma gap_bound {I J : Iv} {x y : ℝ} (a : I.mem x) (b : J.mem y)
    (k : gap I J = true) : |x-y| ≤ 0.0000000000002 :=
  (close_bound a b k).trans (by norm_num [SR,S])

lemma begin_track (p : Plan) : Entry p 0 (-p.X) := by
  have x := dottie_X_tight p.ideal.sel.a.hx p.ideal.sel.a.eq
  have u := Iv.mem_sub (Iv.mem_neg x) (Iv.mem_ofIntScaled (readSeg 0).m)
  have v := Iv.mem_sinMacPos p.ideal.sel.a.hx.1.le x
  have k := first_ok
  simp only [first,Bool.and_eq_true] at k
  obtain ⟨r,t,a,b⟩ := initial p
  constructor
  · rw [r]; exact (gap_bound x (mem_evalZIv _ _ u) k.1.1.1).trans (by norm_num [er])
  · rw [t]; exact (gap_bound x (mem_evalZIv _ _ u) k.1.1.2).trans (by norm_num [em])
  · rw [a]; exact (gap_bound (Iv.mem_mul x v) (mem_evalZIv _ _ u) k.1.2).trans (by norm_num [em])
  · rw [b]; exact (gap_bound (Iv.mem_neg (Iv.mem_sq v)) (mem_evalZIv _ _ u) k.2).trans (by norm_num [em])

lemma transfer {p : Plan} {i : ℕ} {z : ℝ} (hi : i < 15)
    (e : z-ctr i=W) (f : z-ctr (i+1)= -W) (h : Exit p i z) : Entry p (i+1) z := by
  have j := joins hi
  simp only [join,Bool.and_eq_true] at j
  have helper (a b : List ℤ) (q : gap (evalZIv a (Iv.ofIntScaled segWZ))
      (evalZIv b (Iv.neg (Iv.ofIntScaled segWZ))) = true)
      {x d t : ℝ} (u : |x-evalZ a (z-ctr i)| ≤ d) (r : d+0.0000000000002 ≤ t) :
      |x-evalZ b (z-ctr (i+1))| ≤ t := by
    have w := Iv.mem_ofIntScaled segWZ
    have k := gap_bound (mem_evalZIv a _ w) (mem_evalZIv b _ (Iv.mem_neg w)) q
    rw [e] at u
    rw [f]
    exact (abs_sub_le _ _ _).trans ((add_le_add u k).trans r)
  exact ⟨helper _ _ j.1.1.1 h.r (by unfold er;push_cast;linarith),
    helper _ _ j.1.1.2 h.l (by unfold em;push_cast;linarith),
    helper _ _ j.1.2 h.a (by unfold em;push_cast;linarith),
    helper _ _ j.2 h.b (by unfold em;push_cast;linarith)⟩
#print axioms transfer
#print axioms begin_track
end
end DT.Radial21
