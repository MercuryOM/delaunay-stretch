import Model21
open Real Set DT DT.Anchored19 DT.Layer20 DT.Path19 DT.Lean13E
open scoped Classical
namespace DT.Radial21
noncomputable section


def W := (segWZ:ℝ)/SR
def mid (s : SegCert) := (s.m:ℝ)/SR
def Fit (u : ℝ) (t : TM) (x : ℝ) := t.cs.length ≤ DEG + 1 ∧ ∃ f, t.Denotes W f ∧ f u = x
variable {u x y : ℝ} {t r : TM} {p : List ℤ}

lemma Fit.add (a : Fit u t x) (b : Fit u r y) : Fit u (t.add r) (x+y) := by
  obtain ⟨l,f,h,rfl⟩ := a
  obtain ⟨m,g,k,rfl⟩ := b
  exact ⟨by simp [TM.add,TM.pad],_,TM.denotes_add l m h k,rfl⟩
lemma Fit.sub (a : Fit u t x) (b : Fit u r y) : Fit u (t.sub r) (x-y) := by
  obtain ⟨l,f,h,rfl⟩ := a
  obtain ⟨m,g,k,rfl⟩ := b
  exact ⟨by simp [TM.sub,TM.pad],_,TM.denotes_sub l m h k,rfl⟩
lemma Fit.mul (a : Fit u t x) (b : Fit u r y) : Fit u (TM.mul wPowCeil t r) (x*y) := by
  obtain ⟨l,f,h,rfl⟩ := a
  obtain ⟨m,g,k,rfl⟩ := b
  exact ⟨(TM.mul_length _ _ _).le,_,TM.denotes_mul wPowCeil_ok (by decide) l m h k,rfl⟩

lemma Fit.band (a : Fit u t x) (hu : |u| ≤ W) {l h : ℤ} (b : interval t l h = true) :
    (l:ℝ)/SR ≤ x ∧ x ≤ (h:ℝ)/SR := by
  obtain ⟨q,f,d,rfl⟩ := a
  simp only [interval,Bool.and_eq_true,decide_eq_true_eq] at b
  exact ⟨le_trans (div_le_div_of_nonneg_right (by exact_mod_cast b.1) SR_pos.le)
    (TM.lowerBound_le wPowCeil_ok q d hu),
    (TM.le_upperBound wPowCeil_ok q d hu).trans
      (div_le_div_of_nonneg_right (by exact_mod_cast b.2) SR_pos.le)⟩

lemma Fit.err (a : Fit u t x) (hu : |u| ≤ W) {e : ℤ} (b : small t e = true) :
    |x| ≤ (e:ℝ)/SR := by
  have k := a.band hu b
  rw [Int.cast_neg,neg_div] at k
  exact abs_le.mpr k

lemma pure (u : ℝ) (l : p.length ≤ DEG+1) : Fit u (mono p) (evalZ p u) :=
  ⟨l,evalZ p,⟨le_rfl,by intro; intro; simp [mono]⟩,rfl⟩
lemma diff (u : ℝ) (l : p.length ≤ DEG+1) :
    Fit u (TM.deriv p) (evalZ (derivZ p) u) :=
  ⟨by simp [TM.deriv,TM.pad],_,TM.denotes_deriv W _ l,rfl⟩
lemma unit (u : ℝ) : Fit u (TM.const S) 1 := by
  have e : (S:ℝ)/SR = 1 := div_self SR_ne
  exact ⟨by simp [TM.const,TM.pad],_,TM.denotes_const W S,e⟩

lemma inflate (l : p.length ≤ DEG+1) {e : ℤ} (he : 0 ≤ e)
    (h : |x-evalZ p u| ≤ (e:ℝ)/SR) : Fit u ⟨p,e⟩ x := by
  refine ⟨l,fun v => evalZ p v + (x-evalZ p u),⟨he,fun v _ => ?_⟩,by ring⟩
  change |evalZ p v + (x-evalZ p u) - evalZ p v| ≤ _
  rwa [add_sub_cancel_left]

lemma trig {s : SegCert} (h : checkSegBool s = true) (u : ℝ) :
    s.pLo.length ≤ DEG+1 ∧ s.pHi.length ≤ DEG+1 ∧
    Fit u (TM.cosSinShift wPowCeil s.cm s.sm).1 (cos (mid s + u)) ∧
    Fit u (TM.cosSinShift wPowCeil s.cm s.sm).2 (sin (mid s + u)) := by
  simp only [checkSegBool,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨l,r⟩,⟨a,b⟩⟩,⟨c,d⟩⟩,m⟩,_⟩,_⟩,_⟩,_⟩
  have z : (s.m:ℝ)/SR ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast m) SR_pos.le
  have hc := Iv.mem_mono (Iv.mem_cosMac (Iv.mem_ofIntScaled s.m)) a b
  have hs := Iv.mem_mono (Iv.mem_sinMacNeg z (Iv.mem_ofIntScaled s.m)) c d
  have w := TM.denotes_cosSinShift wPowCeil_ok (by decide)
    (by norm_num [segWZ,SR,S]) hc hs
  exact ⟨l.le,r.le,⟨by simp [TM.cosSinShift,TM.sub,TM.pad],_,w.1,rfl⟩,
    ⟨by simp [TM.cosSinShift,TM.add,TM.pad],_,w.2,rfl⟩⟩

end
end DT.Radial21
