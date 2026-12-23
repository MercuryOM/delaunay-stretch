import Segments21
open Real Set Filter Topology DT.Lean17J DT.Lean17J.Data DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Lean20E DT.Lean18J DT.Anchored19
namespace DT.Outer21
noncomputable section

open DT.Lean20F
def surrogate (z : ℝ) := 1.00435+(1.5935:ℝ)*(z-z^3/6+z^5/120)

lemma safe_sine {z U : ℝ} (m : z ∈ ZDom) (h : U ∈ Icc UWideLo UWideHi) :
    1+U*sin z+4/1000 ≤ surrogate z := by
  have a : |z| ≤ 1 := abs_le.mpr ⟨by linarith [m.1],by linarith [m.2]⟩
  have c : |z|^9 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) a 9
  have d : |z^7| ≤ 1 := by rw [abs_pow];simpa using pow_le_pow_left₀ (abs_nonneg _) a 7
  have k : |U-1.5935| ≤ 0.000002 := by
    unfold UWideLo UWideHi at h
    rw [abs_le];constructor <;> linarith [h.1,h.2]
  have t : |(U-1.5935)*sin z| ≤ 0.000002 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one z)).trans k
  have b := (abs_le.mp (sin_taylor7_err_bound z)).2
  unfold sinHi7 at b
  unfold surrogate
  linarith only [b,c,(abs_le.mp d).1,(abs_le.mp t).2]

def Safe (s : OdeSegCert) := ∀ t ∈ Icc (0:ℝ) 1, surrogate (qVal s.g0+(qVal s.g1-qVal s.g0)*t) ≤
    evalPow1 s.klbNums t / (s.klbDen:ℝ)

set_option maxHeartbeats 2000000

lemma safe_0 : Safe odeSeg0 := by
  intro t h
  rw [← sub_nonneg]
  have e : evalPow1 odeSeg0.klbNums t/(odeSeg0.klbDen:ℝ) -
      surrogate (qVal odeSeg0.g0+(qVal odeSeg0.g1-qVal odeSeg0.g0)*t) =
        (17434664815088843871/80000000000000000000:ℝ)*t^0*(1-t)^5 +
        (339250572642419233/320000000000000000:ℝ)*t^1*(1-t)^4 +
        (6594514923532159/3200000000000000:ℝ)*t^2*(1-t)^3 +
        (384143343483971/192000000000000:ℝ)*t^3*(1-t)^2 +
        (7450376208733/7680000000000:ℝ)*t^4*(1-t)^1 +
        (144319236259/768000000000:ℝ)*t^5*(1-t)^0 := by
    norm_num [evalPow1,odeSeg0,surrogate,qVal,Finset.sum_range_succ,List.getD]
    ring
  rw [e]
  have ht := h.1
  have hl := sub_nonneg.mpr h.2
  positivity

lemma safe_1 : Safe odeSeg1 := by
  intro t h
  rw [← sub_nonneg]
  have e : evalPow1 odeSeg1.klbNums t/(odeSeg1.klbDen:ℝ) -
      surrogate (qVal odeSeg1.g0+(qVal odeSeg1.g1-qVal odeSeg1.g0)*t) =
        (154227050659/768000000000:ℝ)*t^0*(1-t)^5 +
        (377975940907/384000000000:ℝ)*t^1*(1-t)^4 +
        (926701653211/480000000000:ℝ)*t^2*(1-t)^3 +
        (2272759150003/1200000000000:ℝ)*t^3*(1-t)^2 +
        (5575460119219/6000000000000:ℝ)*t^4*(1-t)^1 +
        (13680747362587/75000000000000:ℝ)*t^5*(1-t)^0 := by
    norm_num [evalPow1,odeSeg1,surrogate,qVal,Finset.sum_range_succ,List.getD]
    ring
  rw [e]
  have ht := h.1
  have hl := sub_nonneg.mpr h.2
  positivity

lemma safe_2 : Safe odeSeg2 := by
  intro t h
  rw [← sub_nonneg]
  have e : evalPow1 odeSeg2.klbNums t/(odeSeg2.klbDen:ℝ) -
      surrogate (qVal odeSeg2.g0+(qVal odeSeg2.g1-qVal odeSeg2.g0)*t) =
        (13680732362587/75000000000000:ℝ)*t^0*(1-t)^5 +
        (263814905704241/300000000000000:ℝ)*t^1*(1-t)^4 +
        (5091982273726363/3000000000000000:ℝ)*t^2*(1-t)^3 +
        (98348697386480609/60000000000000000:ℝ)*t^3*(1-t)^2 +
        (1900532797817952187/2400000000000000000:ℝ)*t^4*(1-t)^1 +
        (36743489213274837041/240000000000000000000:ℝ)*t^5*(1-t)^0 := by
    norm_num [evalPow1,odeSeg2,surrogate,qVal,Finset.sum_range_succ,List.getD]
    ring
  rw [e]
  have ht := h.1
  have hl := sub_nonneg.mpr h.2
  positivity

lemma safe_3 : Safe odeSeg3 := by
  intro t h
  rw [← sub_nonneg]
  have e : evalPow1 odeSeg3.klbNums t/(odeSeg3.klbDen:ℝ) -
      surrogate (qVal odeSeg3.g0+(qVal odeSeg3.g1-qVal odeSeg3.g0)*t) =
        (36743489213274837041/240000000000000000000:ℝ)*t^0*(1-t)^5 +
        (2414118264327259541673/3200000000000000000000:ℝ)*t^1*(1-t)^4 +
        (1427633051900717729772521/960000000000000000000000:ℝ)*t^2*(1-t)^3 +
        (281441036922071571401306339/192000000000000000000000000:ℝ)*t^3*(1-t)^2 +
        (18495587049436555865516187467/25600000000000000000000000000:ℝ)*t^4*(1-t)^1 +
        (10940068727954361147150540037259/76800000000000000000000000000000:ℝ)*t^5*(1-t)^0 := by
    norm_num [evalPow1,odeSeg3,surrogate,qVal,Finset.sum_range_succ,List.getD]
    ring
  rw [e]
  have ht := h.1
  have hl := sub_nonneg.mpr h.2
  positivity

lemma safe_4 : Safe odeSeg4 := by
  intro t h
  rw [← sub_nonneg]
  have e : evalPow1 odeSeg4.klbNums t/(odeSeg4.klbDen:ℝ) -
      surrogate (qVal odeSeg4.g0+(qVal odeSeg4.g1-qVal odeSeg4.g0)*t) =
        (356100974127272039504047482463447/2500000000000000000000000000000000:ℝ)*t^0*(1-t)^5 +
        (1219559577676409445189306929/2000000000000000000000000000:ℝ)*t^1*(1-t)^4 +
        (4214204878860501843279/4000000000000000000000:ℝ)*t^2*(1-t)^3 +
        (43755519303339451/48000000000000000:ℝ)*t^3*(1-t)^2 +
        (151710539317/384000000000:ℝ)*t^4*(1-t)^1 +
        (65748631/960000000:ℝ)*t^5*(1-t)^0 := by
    norm_num [evalPow1,odeSeg4,surrogate,qVal,Finset.sum_range_succ,List.getD]
    ring
  rw [e]
  have ht := h.1
  have hl := sub_nonneg.mpr h.2
  positivity

lemma safe_5 : Safe odeSeg5 := by
  intro t h
  rw [← sub_nonneg]
  have e : evalPow1 odeSeg5.klbNums t/(odeSeg5.klbDen:ℝ) -
      surrogate (qVal odeSeg5.g0+(qVal odeSeg5.g1-qVal odeSeg5.g0)*t) =
        (13149803/192000000:ℝ)*t^0*(1-t)^5 +
        (132685447/480000000:ℝ)*t^1*(1-t)^4 +
        (53585033/120000000:ℝ)*t^2*(1-t)^3 +
        (21548233/60000000:ℝ)*t^3*(1-t)^2 +
        (8619899/60000000:ℝ)*t^4*(1-t)^1 +
        (4280903/187500000:ℝ)*t^5*(1-t)^0 := by
    norm_num [evalPow1,odeSeg5,surrogate,qVal,Finset.sum_range_succ,List.getD]
    ring
  rw [e]
  have ht := h.1
  have hl := sub_nonneg.mpr h.2
  positivity

lemma safe_6 : Safe odeSeg6 := by
  intro t h
  rw [← sub_nonneg]
  have e : evalPow1 odeSeg6.klbNums t/(odeSeg6.klbDen:ℝ) -
      surrogate (qVal odeSeg6.g0+(qVal odeSeg6.g1-qVal odeSeg6.g0)*t) =
        (8561881/375000000:ℝ)*t^0*(1-t)^5 +
        (17914571/200000000:ℝ)*t^1*(1-t)^4 +
        (166658417/1200000000:ℝ)*t^2*(1-t)^3 +
        (508839283/4800000000:ℝ)*t^3*(1-t)^2 +
        (508407089/12800000000:ℝ)*t^4*(1-t)^1 +
        (4485192013/768000000000:ℝ)*t^5*(1-t)^0 := by
    norm_num [evalPow1,odeSeg6,surrogate,qVal,Finset.sum_range_succ,List.getD]
    ring
  rw [e]
  have ht := h.1
  have hl := sub_nonneg.mpr h.2
  positivity

lemma safe_7 : Safe odeSeg7 := by
  intro t h
  rw [← sub_nonneg]
  have e : evalPow1 odeSeg7.klbNums t/(odeSeg7.klbDen:ℝ) -
      surrogate (qVal odeSeg7.g0+(qVal odeSeg7.g1-qVal odeSeg7.g0)*t) =
        (4485268813/768000000000:ℝ)*t^0*(1-t)^5 +
        (212855407/10240000000:ℝ)*t^1*(1-t)^4 +
        (434444417/15360000000:ℝ)*t^2*(1-t)^3 +
        (278993029/15360000000:ℝ)*t^3*(1-t)^2 +
        (56049203/10240000000:ℝ)*t^4*(1-t)^1 +
        (831617/1228800000:ℝ)*t^5*(1-t)^0 := by
    norm_num [evalPow1,odeSeg7,surrogate,qVal,Finset.sum_range_succ,List.getD]
    ring
  rw [e]
  have ht := h.1
  have hl := sub_nonneg.mpr h.2
  positivity

lemma safe_8 : Safe odeSeg8 := by
  intro t h
  rw [← sub_nonneg]
  have e : evalPow1 odeSeg8.klbNums t/(odeSeg8.klbDen:ℝ) -
      surrogate (qVal odeSeg8.g0+(qVal odeSeg8.g1-qVal odeSeg8.g0)*t) =
        (831617/1228800000:ℝ)*t^0*(1-t)^5 +
        (24693289/15360000000:ℝ)*t^1*(1-t)^4 +
        (7154621/3840000000:ℝ)*t^2*(1-t)^3 +
        (44697339/16000000000:ℝ)*t^3*(1-t)^2 +
        (1272856751/400000000000:ℝ)*t^4*(1-t)^1 +
        (33489773371/25000000000000:ℝ)*t^5*(1-t)^0 := by
    norm_num [evalPow1,odeSeg8,surrogate,qVal,Finset.sum_range_succ,List.getD]
    ring
  rw [e]
  have ht := h.1
  have hl := sub_nonneg.mpr h.2
  positivity

lemma safe_9 : Safe odeSeg9 := by
  intro t h
  rw [← sub_nonneg]
  have e : evalPow1 odeSeg9.klbNums t/(odeSeg9.klbDen:ℝ) -
      surrogate (qVal odeSeg9.g0+(qVal odeSeg9.g1-qVal odeSeg9.g0)*t) =
        (33489773371/25000000000000:ℝ)*t^0*(1-t)^5 +
        (64091429987/6250000000000:ℝ)*t^1*(1-t)^4 +
        (243454627603/7812500000000:ℝ)*t^2*(1-t)^3 +
        (2705778893321/58593750000000:ℝ)*t^3*(1-t)^2 +
        (9787948242149/292968750000000:ℝ)*t^4*(1-t)^1 +
        (69127141279937/7324218750000000:ℝ)*t^5*(1-t)^0 := by
    norm_num [evalPow1,odeSeg9,surrogate,qVal,Finset.sum_range_succ,List.getD]
    ring
  rw [e]
  have ht := h.1
  have hl := sub_nonneg.mpr h.2
  positivity

theorem safe_all {s : OdeSegCert} (m : s ∈ odeSegCerts) : Safe s := by
  simp only [odeSegCerts,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact safe_0
  · exact safe_1
  · exact safe_2
  · exact safe_3
  · exact safe_4
  · exact safe_5
  · exact safe_6
  · exact safe_7
  · exact safe_8
  · exact safe_9

lemma in_segment {z : ℝ} (h : z ∈ ZDom) :
    ∃ s ∈ odeSegCerts, z ∈ Icc (qVal s.g0) (qVal s.g1) := by
  unfold ZDom at h
  have lo := h.1
  have hi := h.2
  by_cases k0 : z ≤ -17/20
  · exact ⟨odeSeg0,by simp only [odeSegCerts,List.mem_cons]; tauto,by norm_num [qVal,odeSeg0];constructor <;> linarith⟩
  by_cases k1 : z ≤ -41/50
  · exact ⟨odeSeg1,by simp only [odeSegCerts,List.mem_cons]; tauto,by norm_num [qVal,odeSeg1];constructor <;> linarith⟩
  by_cases k2 : z ≤ -763/1000
  · exact ⟨odeSeg2,by simp only [odeSegCerts,List.mem_cons]; tauto,by norm_num [qVal,odeSeg2];constructor <;> linarith⟩
  by_cases k3 : z ≤ -147817/200000
  · exact ⟨odeSeg3,by simp only [odeSegCerts,List.mem_cons]; tauto,by norm_num [qVal,odeSeg3];constructor <;> linarith⟩
  by_cases k4 : z ≤ -1/2
  · exact ⟨odeSeg4,by simp only [odeSegCerts,List.mem_cons]; tauto,by norm_num [qVal,odeSeg4];constructor <;> linarith⟩
  by_cases k5 : z ≤ -1/5
  · exact ⟨odeSeg5,by simp only [odeSegCerts,List.mem_cons]; tauto,by norm_num [qVal,odeSeg5];constructor <;> linarith⟩
  by_cases k6 : z ≤ 1/20
  · exact ⟨odeSeg6,by simp only [odeSegCerts,List.mem_cons]; tauto,by norm_num [qVal,odeSeg6];constructor <;> linarith⟩
  by_cases k7 : z ≤ 1/4
  · exact ⟨odeSeg7,by simp only [odeSegCerts,List.mem_cons]; tauto,by norm_num [qVal,odeSeg7];constructor <;> linarith⟩
  by_cases k8 : z ≤ 21/50
  · exact ⟨odeSeg8,by simp only [odeSegCerts,List.mem_cons]; tauto,by norm_num [qVal,odeSeg8];constructor <;> linarith⟩
  exact ⟨odeSeg9,by simp only [odeSegCerts,List.mem_cons]; tauto,by norm_num [qVal,odeSeg9];constructor <;> linarith⟩

theorem gap {U X : ℝ} {x : ℝ → ℝ} (b : Branch U X x) : GapZ U x := by
  intro z h
  obtain ⟨s,m,l,r⟩ := in_segment h
  have d := (segment_ready b s m).2.2.2.2
  let t := (z-qVal s.g0)/(qVal s.g1-qVal s.g0)
  have u : t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr d.le),
    (div_le_one (sub_pos.mpr d)).mpr (sub_le_sub r le_rfl)⟩
  have w : qVal s.g0+(qVal s.g1-qVal s.g0)*t=z := by
    have v := sub_pos.mpr d;unfold t;field_simp;ring
  have e := safe_all m t u
  rw [w] at e
  exact (safe_sine h (is_wide b.a.u)).trans (e.trans (physical b s m z ⟨l,r⟩))
#print axioms gap
end
end DT.Outer21
