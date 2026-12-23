import Cap21
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Central22
noncomputable section


def wz : ℤ := 2000000000000000000
def powers : List ℤ := [100000000000000000000, 2000000000000000000, 40000000000000000, 800000000000000, 16000000000000, 320000000000, 6400000000, 128000000, 2560000, 51200, 1024, 21, 1, 1, 1, 1, 1, 1, 1, 1, 1]

def powersOK : Bool :=
  (powers.length == 2 * DEG + 1) &&
  (List.range (2 * DEG + 1)).all (fun k =>
    let v := powers.getD k 0
    (0 ≤ v) && (if k = 0 then S ≤ v else wz ^ k ≤ v * S ^ (k - 1)))

theorem powersOK_true : powersOK = true := by decide

theorem powers_ok : TM.WPowOk wz powers := by
  have h := powersOK_true
  simp only [powersOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  refine ⟨h.1, fun k hk => ?_⟩
  have hk' := h.2 k (by omega)
  simp only [decide_eq_true_eq] at hk'
  refine ⟨hk'.1, ?_⟩
  by_cases h0 : k = 0
  · subst h0; simp only [ite_true] at hk'
    have h0v : S ≤ powers.getD 0 0 := of_decide_eq_true hk'.2
    rw [pow_zero]
    rw [show (1 : ℝ) = SR / SR by exact (div_self SR_ne).symm]
    exact div_le_div_of_nonneg_right (by change (S : ℝ) ≤ (powers.getD 0 0 : ℝ); exact_mod_cast h0v) SR_pos.le
  · rw [ite_eq_right h0] at hk'
    have hkv : wz ^ k ≤ powers.getD k 0 * S ^ (k - 1) := of_decide_eq_true hk'.2
    have h1 : (wz : ℝ) ^ k ≤ ((powers.getD k 0 : ℤ) : ℝ) * SR ^ (k - 1) := by
      have := (Int.cast_le (R := ℝ)).mpr hkv
      simpa [SR] using this
    rw [div_pow, div_le_div_iff₀ (pow_pos SR_pos k) SR_pos]
    have hpow : SR ^ k = SR ^ (k - 1) * SR := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hpow]
    nlinarith [SR_pos]

def residualD (sc : SegCert) (pcs : List ℤ) : TM × TM :=
  let (ct, st) := TM.cosSinShift powers sc.cm sc.sm
  let Ut := TM.constIv UIv
  let one := TM.const S
  let two := TM.const (2 * S)
  let three := TM.const (3 * S)
  let p : TM := ⟨pcs, 0⟩
  let dp := TM.deriv pcs
  let p2 := TM.mul powers p p
  let omp2 := TM.sub one p2
  let den := TM.sub
    (TM.add one (TM.mul powers two p2))
    (TM.mul powers Ut
      (TM.add (TM.mul powers (TM.mul powers three p) ct)
              (TM.mul powers omp2 st)))
  let num := TM.mul powers omp2
    (TM.sub one (TM.mul powers Ut (TM.add (TM.mul powers p ct) st)))
  (den, TM.sub (TM.mul powers dp den) num)

theorem denotes_residualD {U : ℝ} (hU : UIv.mem U)
    {sc : SegCert} {pcs : List ℤ} (hplen : pcs.length = DEG + 1)
    (hcm : sc.cm.mem (Real.cos ((sc.m : ℝ) / SR)))
    (hsm : sc.sm.mem (Real.sin ((sc.m : ℝ) / SR))) :
    let mR := (sc.m : ℝ) / SR
    let WR := (wz : ℝ) / SR
    let (den, F) := residualD sc pcs
    den.Denotes WR (fun u => odeDen U (mR + u) (evalZ pcs u)) ∧
    F.Denotes WR (fun u => evalZ (derivZ pcs) u * odeDen U (mR + u) (evalZ pcs u) -
      odeNum U (mR + u) (evalZ pcs u)) ∧
    den.cs.length ≤ DEG + 1 ∧ F.cs.length ≤ DEG + 1 := by
  have hwp := powers_ok
  have hw_nn : (0 : ℤ) ≤ wz := by decide
  have hw_sm : (wz : ℝ) / SR ≤ 0.02 := by unfold wz SR S; norm_num
  have hcs := TM.denotes_cosSinShift hwp hw_nn hw_sm hcm hsm
  set ct := (TM.cosSinShift powers sc.cm sc.sm).1
  set st := (TM.cosSinShift powers sc.cm sc.sm).2
  have hctL : ct.cs.length ≤ DEG + 1 := by
    simp [ct, TM.cosSinShift, TM.sub, TM.pad]
  have hstL : st.cs.length ≤ DEG + 1 := by
    simp [st, TM.cosSinShift, TM.add, TM.pad]
  have h1 : (TM.const S).Denotes ((wz : ℝ) / SR) (fun _ => (1 : ℝ)) := by
    have := TM.denotes_const ((wz : ℝ) / SR) S
    have heq : (S : ℝ) / SR = 1 := by change SR / SR = 1; exact div_self SR_ne
    simpa [heq] using this
  have h2 : (TM.const (2 * S)).Denotes ((wz : ℝ) / SR) (fun _ => (2 : ℝ)) := by
    have := TM.denotes_const ((wz : ℝ) / SR) (2 * S)
    have heq : ((2 * S : ℤ) : ℝ) / SR = 2 := by rw [Int.cast_mul]; change (2 : ℝ) * SR / SR = 2; field_simp [SR_ne]
    exact heq ▸ this
  have h3 : (TM.const (3 * S)).Denotes ((wz : ℝ) / SR) (fun _ => (3 : ℝ)) := by
    have := TM.denotes_const ((wz : ℝ) / SR) (3 * S)
    have heq : ((3 * S : ℤ) : ℝ) / SR = 3 := by rw [Int.cast_mul]; change (3 : ℝ) * SR / SR = 3; field_simp [SR_ne]
    exact heq ▸ this
  have hUt := TM.denotes_constIv ((wz : ℝ) / SR) hU
  have h1L : (TM.const S).cs.length ≤ DEG + 1 := by simp [TM.const, TM.pad]
  have h2L : (TM.const (2 * S)).cs.length ≤ DEG + 1 := by simp [TM.const, TM.pad]
  have h3L : (TM.const (3 * S)).cs.length ≤ DEG + 1 := by simp [TM.const, TM.pad]
  have hUtL : (TM.constIv UIv).cs.length ≤ DEG + 1 := by simp [TM.constIv, TM.pad]
  have hp : (⟨pcs, 0⟩ : TM).Denotes ((wz : ℝ) / SR) (evalZ pcs) := ⟨le_rfl, fun u _ => by simp⟩
  have hdp := TM.denotes_deriv ((wz : ℝ) / SR) pcs hplen.le
  have hdpL : (TM.deriv pcs).cs.length ≤ DEG + 1 := by simp [TM.deriv, TM.pad]
  have hp2 := TM.denotes_mul hwp hw_nn hplen.le hplen.le hp hp
  have hp2L : (TM.mul powers ⟨pcs, 0⟩ ⟨pcs, 0⟩).cs.length ≤ DEG + 1 := (TM.mul_length _ _ _).le
  have homp2 := TM.denotes_sub h1L hp2L h1 hp2
  have homp2L : (TM.sub (TM.const S) (TM.mul powers ⟨pcs, 0⟩ ⟨pcs, 0⟩)).cs.length ≤ DEG + 1 := by
    simp [TM.sub, TM.pad]
  have h3p := TM.denotes_mul hwp hw_nn h3L hplen.le h3 hp
  have h3p_ct := TM.denotes_mul hwp hw_nn (TM.mul_length _ _ _).le hctL h3p hcs.1
  have homp2_st := TM.denotes_mul hwp hw_nn homp2L hstL homp2 hcs.2
  have hden_sum := TM.denotes_add (TM.mul_length _ _ _).le (TM.mul_length _ _ _).le h3p_ct homp2_st
  have hden_sumL : (TM.add (TM.mul powers (TM.mul powers (TM.const (3 * S)) ⟨pcs, 0⟩) ct)
      (TM.mul powers (TM.sub (TM.const S) (TM.mul powers ⟨pcs, 0⟩ ⟨pcs, 0⟩)) st)).cs.length ≤ DEG + 1 := by
    simp [TM.add, TM.pad]
  have hU_sum := TM.denotes_mul hwp hw_nn hUtL hden_sumL hUt hden_sum
  have h2p2 := TM.denotes_mul hwp hw_nn h2L hp2L h2 hp2
  have h1_2p2 := TM.denotes_add h1L (TM.mul_length _ _ _).le h1 h2p2
  have h1_2p2L : (TM.add (TM.const S) (TM.mul powers (TM.const (2 * S)) (TM.mul powers ⟨pcs, 0⟩ ⟨pcs, 0⟩))).cs.length ≤ DEG + 1 := by
    simp [TM.add, TM.pad]
  have hden_tm := TM.denotes_sub h1_2p2L (TM.mul_length _ _ _).le h1_2p2 hU_sum
  have hden_fn : (fun u => (1 + 2 * (evalZ pcs u * evalZ pcs u)) -
      U * (3 * evalZ pcs u * Real.cos ((sc.m : ℝ) / SR + u) +
        (1 - evalZ pcs u * evalZ pcs u) * Real.sin ((sc.m : ℝ) / SR + u))) =
      (fun u => odeDen U ((sc.m : ℝ) / SR + u) (evalZ pcs u)) := by
    ext u; unfold odeDen; ring
  have hden : (residualD sc pcs).1.Denotes ((wz : ℝ) / SR)
      (fun u => odeDen U ((sc.m : ℝ) / SR + u) (evalZ pcs u)) := by
    rw [← hden_fn]; exact hden_tm
  have hdenL : (residualD sc pcs).1.cs.length ≤ DEG + 1 := by
    simp [residualD, TM.sub, TM.pad]
  have hpct := TM.denotes_mul hwp hw_nn hplen.le hctL hp hcs.1
  have hpct_st := TM.denotes_add (TM.mul_length _ _ _).le hstL hpct hcs.2
  have hpct_stL : (TM.add (TM.mul powers ⟨pcs, 0⟩ ct) st).cs.length ≤ DEG + 1 := by
    simp [TM.add, TM.pad]
  have hU_ps := TM.denotes_mul hwp hw_nn hUtL hpct_stL hUt hpct_st
  have h1_Ups := TM.denotes_sub h1L (TM.mul_length _ _ _).le h1 hU_ps
  have h1_UpsL : (TM.sub (TM.const S) (TM.mul powers (TM.constIv UIv) (TM.add (TM.mul powers ⟨pcs, 0⟩ ct) st))).cs.length ≤ DEG + 1 := by
    simp [TM.sub, TM.pad]
  have hnum_tm := TM.denotes_mul hwp hw_nn homp2L h1_UpsL homp2 h1_Ups
  have hnum_fn : (fun u => (1 - evalZ pcs u * evalZ pcs u) *
      (1 - U * (evalZ pcs u * Real.cos ((sc.m : ℝ) / SR + u) + Real.sin ((sc.m : ℝ) / SR + u)))) =
      (fun u => odeNum U ((sc.m : ℝ) / SR + u) (evalZ pcs u)) := by
    ext u; unfold odeNum; ring
  have hnum : (TM.mul powers (TM.sub (TM.const S) (TM.mul powers ⟨pcs, 0⟩ ⟨pcs, 0⟩))
      (TM.sub (TM.const S) (TM.mul powers (TM.constIv UIv) (TM.add (TM.mul powers ⟨pcs, 0⟩ ct) st)))).Denotes
      ((wz : ℝ) / SR) (fun u => odeNum U ((sc.m : ℝ) / SR + u) (evalZ pcs u)) := by
    rw [← hnum_fn]; exact hnum_tm
  have hdp_den := TM.denotes_mul hwp hw_nn hdpL hdenL hdp hden
  have hF := TM.denotes_sub (TM.mul_length _ _ _).le (TM.mul_length _ _ _).le hdp_den hnum
  have hFL : (residualD sc pcs).2.cs.length ≤ DEG + 1 := by
    simp [residualD, TM.sub, TM.pad]
  exact ⟨hden, hF, hdenL, hFL⟩


def middle : ℤ := -73908513000000000000
def center : ℝ := (middle : ℝ) / SR
def values : SegCert := ⟨middle,Iv.cosMac (Iv.ofIntScaled middle),Iv.sinMacNeg (Iv.ofIntScaled middle),[],[]⟩
def coeff (high fw : Bool) : List ℤ :=
  [if high then 87683697000000000000 else 87683687000000000000,
   if high == fw then -77000000000000000000 else -77100000000000000000,
   20200000000000000000,0,0,0,0,0,0,0,0]
def approx (h f : Bool) (z : ℝ) := evalZ (coeff h f) (z-center)
def rate (h f : Bool) (z : ℝ) := evalZ (derivZ (coeff h f)) (z-center)

def control (h f : Bool) : Bool :=
  let v := residualD values (coeff h f)
  (TM.upperBound powers v.1 < 0) &&
  (if h == f then decide (TM.upperBound powers v.2 < 0)
   else decide (0 < TM.lowerBound powers v.2))

set_option maxRecDepth 4096 in
theorem check (h f : Bool) : control h f = true := by
  cases h <;> cases f <;> rfl

lemma diff (h f : Bool) (z : ℝ) :
    HasDerivAt (approx h f) (rate h f z) z := DT.Radial21.shift _ _ _

lemma center_eq : center = -0.73908513 := by norm_num [center,middle,SR,S]
lemma width_eq : (wz:ℝ)/SR = 0.02 := by norm_num [wz,SR,S]
def band := Icc (center-0.02) (center+0.02)
lemma steer {U z : ℝ} (w : UIv.mem U) (h f : Bool) (m : z ∈ band) :
    if h = f then odeR U z (approx h f z) < rate h f z
    else rate h f z < odeR U z (approx h f z) := by
  have e : |z-center| ≤ (wz:ℝ)/SR := by rw [width_eq,abs_le];constructor <;>linarith [m.1,m.2]
  have a := denotes_residualD w (sc:=values) (pcs:=coeff h f) (by rfl)
    (Iv.mem_cosMac (Iv.mem_ofIntScaled middle))
    (Iv.mem_sinMacNeg (show center ≤ 0 by rw [center_eq];norm_num) (Iv.mem_ofIntScaled middle))
  dsimp only at a
  have k := check h f
  simp only [control,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at k
  have d := TM.le_upperBound powers_ok a.2.2.1 a.1 e
  change odeDen U (center+(z-center)) (approx h f z) ≤ _ at d
  rw [show center+(z-center)=z by ring] at d
  have nd : odeDen U z (approx h f z) < 0 :=
    d.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast k.1) SR_pos)
  split_ifs with j
  · rw [if_pos j] at k
    have t := TM.le_upperBound powers_ok a.2.2.2 a.2.1 e
    have r := t.trans_lt (div_neg_of_neg_of_pos (by exact_mod_cast of_decide_eq_true k.2) SR_pos)
    change rate h f z * odeDen U (center+(z-center)) (approx h f z)
      - odeNum U (center+(z-center)) (approx h f z) < 0 at r
    rw [show center+(z-center)=z by ring] at r
    exact (div_lt_iff_of_neg nd).mpr (sub_neg.mp r)
  · rw [if_neg j] at k
    have t := TM.lowerBound_le powers_ok a.2.2.2 a.2.1 e
    have r := lt_of_lt_of_le (div_pos (by exact_mod_cast of_decide_eq_true k.2) SR_pos) t
    change 0 < rate h f z * odeDen U (center+(z-center)) (approx h f z)
      - odeNum U (center+(z-center)) (approx h f z) at r
    rw [show center+(z-center)=z by ring] at r
    exact (lt_div_iff_of_neg nd).mpr (sub_pos.mp r)

#print axioms steer
end
end DT.Central22
