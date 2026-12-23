import BaseO21
namespace DT.Lean21O

open Set Real
open DT.Lean17J
open DT.Lean17J.Data
open DT.Lean18J
open DT.Lean20F
open DelaunayLean.ExactUpper

noncomputable section
theorem job3SinG_den_pos {u0 dz dq sgm cgm : Int × Nat}
    (hu0 : 0 < u0.2) (hdz : 0 < dz.2) (hdq : 0 < dq.2)
    (hsgm : 0 < sgm.2) (hcgm : 0 < cgm.2) (a bb : Nat) :
    0 < (job3SinG (buildBivarPows u0 dz dq 4) sgm cgm a bb).2 := by
  unfold job3SinG
  have hds : ∀ m, 0 < ([sgm, cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2)].getD (m % 4) (0, 1)).2 := by
    intro m; have : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases m % 4 <;> simpa
  exact (foldl_range_spQAdd_sound (n := 5)
    (f := fun m => spQMul (spQMul ([sgm, cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2)].getD (m % 4) (0, 1))
      (1, [1, 1, 2, 6, 24].getD m 1)) ((((buildBivarPows u0 dz dq 4).getD m []).getD a []).getD bb (0, 1)))
    (fun m hm => spQMul_den_pos (spQMul_den_pos (hds m) (facs_getD_pos m))
      (bivarPows_entry_den_pos hu0 hdz hdq (by omega)))).1

theorem job3CosG_den_pos {u0 dz dq sgm cgm : Int × Nat}
    (hu0 : 0 < u0.2) (hdz : 0 < dz.2) (hdq : 0 < dq.2)
    (hsgm : 0 < sgm.2) (hcgm : 0 < cgm.2) (a bb : Nat) :
    0 < (job3CosG (buildBivarPows u0 dz dq 4) sgm cgm a bb).2 := by
  unfold job3CosG
  have hdc : ∀ m, 0 < ([cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2), sgm].getD (m % 4) (0, 1)).2 := by
    intro m; have : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases m % 4 <;> simpa
  exact (foldl_range_spQAdd_sound (n := 5)
    (f := fun m => spQMul (spQMul ([cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2), sgm].getD (m % 4) (0, 1))
      (1, [1, 1, 2, 6, 24].getD m 1)) ((((buildBivarPows u0 dz dq 4).getD m []).getD a []).getD bb (0, 1)))
    (fun m hm => spQMul_den_pos (spQMul_den_pos (hdc m) (facs_getD_pos m))
      (bivarPows_entry_den_pos hu0 hdz hdq (by omega)))).1

theorem job3SinG_zero_of_gt4 {u0 dz dq sgm cgm : Int × Nat}
    (hu0 : 0 < u0.2) (hdz : 0 < dz.2) (hdq : 0 < dq.2)
    (hsgm : 0 < sgm.2) (hcgm : 0 < cgm.2) {a bb : Nat} (hab : 5 ≤ a + bb) :
    qVal (job3SinG (buildBivarPows u0 dz dq 4) sgm cgm a bb) = 0 := by
  unfold job3SinG
  have hds : ∀ m, 0 < ([sgm, cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2)].getD (m % 4) (0, 1)).2 := by
    intro m; have : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases m % 4 <;> simpa
  have h := foldl_range_spQAdd_sound (n := 5)
    (f := fun m => spQMul (spQMul ([sgm, cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2)].getD (m % 4) (0, 1))
      (1, [1, 1, 2, 6, 24].getD m 1)) ((((buildBivarPows u0 dz dq 4).getD m []).getD a []).getD bb (0, 1)))
    (fun m hm => spQMul_den_pos (spQMul_den_pos (hds m) (facs_getD_pos m))
      (bivarPows_entry_den_pos hu0 hdz hdq (by omega)))
  dsimp only at h; rw [h.2]
  apply Finset.sum_eq_zero; intro m hm
  have hm' := Finset.mem_range.mp hm
  have htri := ((buildBivarPows_sound hu0 hdz hdq 4 0 0).2 m (by omega)).1.2.2 a bb (by omega)
  rw [qVal_spQMul (spQMul_den_pos (hds m) (facs_getD_pos m)) (bivarPows_entry_den_pos hu0 hdz hdq (by omega)), htri]
  simp [qVal]

theorem job3CosG_zero_of_gt4 {u0 dz dq sgm cgm : Int × Nat}
    (hu0 : 0 < u0.2) (hdz : 0 < dz.2) (hdq : 0 < dq.2)
    (hsgm : 0 < sgm.2) (hcgm : 0 < cgm.2) {a bb : Nat} (hab : 5 ≤ a + bb) :
    qVal (job3CosG (buildBivarPows u0 dz dq 4) sgm cgm a bb) = 0 := by
  unfold job3CosG
  have hdc : ∀ m, 0 < ([cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2), sgm].getD (m % 4) (0, 1)).2 := by
    intro m; have : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
    interval_cases m % 4 <;> simpa
  have h := foldl_range_spQAdd_sound (n := 5)
    (f := fun m => spQMul (spQMul ([cgm, (-sgm.1, sgm.2), (-cgm.1, cgm.2), sgm].getD (m % 4) (0, 1))
      (1, [1, 1, 2, 6, 24].getD m 1)) ((((buildBivarPows u0 dz dq 4).getD m []).getD a []).getD bb (0, 1)))
    (fun m hm => spQMul_den_pos (spQMul_den_pos (hdc m) (facs_getD_pos m))
      (bivarPows_entry_den_pos hu0 hdz hdq (by omega)))
  dsimp only at h; rw [h.2]
  apply Finset.sum_eq_zero; intro m hm
  have hm' := Finset.mem_range.mp hm
  have htri := ((buildBivarPows_sound hu0 hdz hdq 4 0 0).2 m (by omega)).1.2.2 a bb (by omega)
  rw [qVal_spQMul (spQMul_den_pos (hdc m) (facs_getD_pos m)) (bivarPows_entry_den_pos hu0 hdz hdq (by omega)), htri]
  simp [qVal]

theorem job3TermPg_den_pos {P_g : SP1} {one_m_y2 g0 dz dq : Int × Nat}
    (hPg : 0 < P_g.2) (homy : 0 < one_m_y2.2) (hg0 : 0 < g0.2) (hdz : 0 < dz.2) (hdq : 0 < dq.2)
    (a bb : Nat) :
    0 < (job3TermPg P_g one_m_y2 (buildBivarPows g0 dz dq (P_g.1.length - 1)) a bb).2 := by
  unfold job3TermPg
  exact (foldl_range_spQSub_ite_sound (n := P_g.1.length)
    (p := fun m => (spQMul one_m_y2 (P_g.1.getD m 0, P_g.2)).1 == 0)
    (f := fun m => spQMul (spQMul one_m_y2 (P_g.1.getD m 0, P_g.2))
      ((((buildBivarPows g0 dz dq (P_g.1.length - 1)).getD m []).getD a []).getD bb (0, 1)))
    (fun m hm _ => spQMul_den_pos (spQMul_den_pos homy hPg)
      (bivarPows_entry_den_pos hg0 hdz hdq (by omega)))).1

theorem sum_job3TermPg_eq {P_g : SP1} {one_m_y2 g0 dz dq : Int × Nat} {nz nq : Nat}
    (hPg : 0 < P_g.2) (homy : 0 < one_m_y2.2) (hg0 : 0 < g0.2) (hdz : 0 < dz.2) (hdq : 0 < dq.2)
    (hPz : P_g.1.length ≤ nz) (hPq : P_g.1.length ≤ nq) (s t : ℝ) :
    ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
      qVal (job3TermPg P_g one_m_y2 (buildBivarPows g0 dz dq (P_g.1.length - 1)) a bb) * t ^ bb * s ^ a =
    -qVal one_m_y2 * spEval P_g (qVal g0 + qVal dz * s + qVal dq * t) := by
  set Gpow := buildBivarPows g0 dz dq (P_g.1.length - 1)
  have hG := buildBivarPows_sound hg0 hdz hdq (P_g.1.length - 1) s t
  dsimp only at hG
  have hterm : ∀ a bb,
      qVal (job3TermPg P_g one_m_y2 Gpow a bb) =
      -∑ m ∈ Finset.range P_g.1.length,
        qVal one_m_y2 * qVal (P_g.1.getD m 0, P_g.2) * qVal (((Gpow.getD m []).getD a []).getD bb (0, 1)) := by
    intro a bb
    unfold job3TermPg
    have h := foldl_range_spQSub_ite_sound (n := P_g.1.length)
      (p := fun m => (spQMul one_m_y2 (P_g.1.getD m 0, P_g.2)).1 == 0)
      (f := fun m => spQMul (spQMul one_m_y2 (P_g.1.getD m 0, P_g.2)) (((Gpow.getD m []).getD a []).getD bb (0, 1)))
      (fun m hm _ => spQMul_den_pos (spQMul_den_pos homy hPg) (bivarPows_entry_den_pos hg0 hdz hdq (by omega)))
    dsimp only at h; rw [h.2]; congr 1
    apply Finset.sum_congr rfl; intro m hm
    have hm' := Finset.mem_range.mp hm
    by_cases hc0 : (spQMul one_m_y2 (P_g.1.getD m 0, P_g.2)).1 = 0
    · simp only [hc0, beq_self_eq_true, ↓reduceIte]
      have hqv : qVal (spQMul one_m_y2 (P_g.1.getD m 0, P_g.2)) = 0 := by unfold qVal;rw [hc0];norm_num
      rw [qVal_spQMul homy hPg] at hqv; rw [hqv, zero_mul]
    · simp only [show ((spQMul one_m_y2 (P_g.1.getD m 0, P_g.2)).1 == 0) = false by exact beq_eq_false_iff_ne.mpr hc0,
        Bool.false_eq_true, ↓reduceIte]
      rw [qVal_spQMul (spQMul_den_pos homy hPg) (bivarPows_entry_den_pos hg0 hdz hdq (by omega)),
          qVal_spQMul homy hPg]
  simp_rw [hterm, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
  rw [Finset.sum_comm]
  calc -∑ bb ∈ Finset.range nq, ∑ a ∈ Finset.range nz, ∑ m ∈ Finset.range P_g.1.length,
          qVal one_m_y2 * qVal (P_g.1.getD m 0, P_g.2) * qVal (((Gpow.getD m []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a
      = -∑ m ∈ Finset.range P_g.1.length, qVal one_m_y2 * qVal (P_g.1.getD m 0, P_g.2) *
          ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
            qVal (((Gpow.getD m []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a := by
        congr 1; rw [Finset.sum_comm]
        trans ∑ a ∈ Finset.range nz, ∑ m ∈ Finset.range P_g.1.length, ∑ bb ∈ Finset.range nq,
            qVal one_m_y2 * qVal (P_g.1.getD m 0, P_g.2) * qVal (((Gpow.getD m []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a
        · apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
        · rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro m _
          simp_rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro bb _; ring
    _ = -∑ m ∈ Finset.range P_g.1.length, qVal one_m_y2 * qVal (P_g.1.getD m 0, P_g.2) *
          (qVal g0 + qVal dz * s + qVal dq * t) ^ m := by
        congr 1; apply Finset.sum_congr rfl; intro m hm
        have hm' := Finset.mem_range.mp hm
        have hm_nz : m + 1 ≤ nz := by omega
        have hm_nq : m + 1 ≤ nq := by omega
        obtain ⟨⟨hlen, hrow, htri⟩, hev⟩ := hG.2 m (by omega)
        congr 1
        rw [← hev]; unfold bivarEval; rw [hlen]
        symm
        calc ∑ a ∈ Finset.range (m + 1), (∑ bb ∈ Finset.range ((Gpow.getD m []).getD a []).length,
                qVal (((Gpow.getD m []).getD a []).getD bb (0, 1)) * t ^ bb) * s ^ a
            = ∑ a ∈ Finset.range (m + 1), ∑ bb ∈ Finset.range nq,
                qVal (((Gpow.getD m []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a := by
              apply Finset.sum_congr rfl; intro a ha
              rw [(hrow a (Finset.mem_range.mp ha)).1, Finset.sum_mul]
              apply Finset.sum_subset (Finset.range_mono hm_nq)
              intro bb _ hnot
              have hge : m + 1 ≤ bb := by simpa [Finset.mem_range] using hnot
              rw [htri a bb (by omega)]; simp [qVal]
          _ = ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
                qVal (((Gpow.getD m []).getD a []).getD bb (0, 1)) * t ^ bb * s ^ a := by
              apply Finset.sum_subset (Finset.range_mono hm_nz)
              intro a _ hnot
              have hge : m + 1 ≤ a := by simpa [Finset.mem_range] using hnot
              apply Finset.sum_eq_zero; intro bb _
              rw [htri a bb (by omega)]; simp [qVal]
    _ = -(qVal one_m_y2 * spEval P_g (qVal g0 + qVal dz * s + qVal dq * t)) := by
        rw [spEval_eq_sum (le_refl P_g.1.length), Finset.mul_sum]
        congr 1; apply Finset.sum_congr rfl; intro m _; ring

theorem sum_job3Sin_eq {u0 dz dq sgm cgm UQ y0 : Int × Nat} {nz nq : Nat}
    (hu0 : 0 < u0.2) (hdz : 0 < dz.2) (hdq : 0 < dq.2)
    (hsgm : 0 < sgm.2) (hcgm : 0 < cgm.2) (hUQ : 0 < UQ.2) (hy0 : 0 < y0.2)
    (h5z : 5 ≤ nz) (h5q : 5 ≤ nq) (s t : ℝ) :
    let Upow := buildBivarPows u0 dz dq 4
    ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
      qVal (if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then
        spQMul (spQMul (-UQ.1, UQ.2) y0) (job3SinG Upow sgm cgm a bb) else (0, 1)) * t ^ bb * s ^ a =
    -qVal UQ * qVal y0 * sinT4Approx (qVal sgm) (qVal cgm) (qVal u0 + qVal dz * s + qVal dq * t) := by
  dsimp only
  set Upow := buildBivarPows u0 dz dq 4
  have hev := eval_sinG_eq hu0 hdz hdq hsgm hcgm s t
  dsimp only at hev
  have hsub : ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
      qVal (if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then
        spQMul (spQMul (-UQ.1, UQ.2) y0) (job3SinG Upow sgm cgm a bb) else (0, 1)) * t ^ bb * s ^ a =
    ∑ a ∈ Finset.range 5, ∑ bb ∈ Finset.range 5,
      (-qVal UQ * qVal y0) * (qVal (job3SinG Upow sgm cgm a bb) * t ^ bb * s ^ a) := by
    symm
    trans ∑ a ∈ Finset.range 5, ∑ bb ∈ Finset.range nq,
        qVal (if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then
          spQMul (spQMul (-UQ.1, UQ.2) y0) (job3SinG Upow sgm cgm a bb) else (0, 1)) * t ^ bb * s ^ a
    · apply Finset.sum_congr rfl; intro a ha
      have ha' := Finset.mem_range.mp ha
      trans ∑ bb ∈ Finset.range 5,
          qVal (if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then
            spQMul (spQMul (-UQ.1, UQ.2) y0) (job3SinG Upow sgm cgm a bb) else (0, 1)) * t ^ bb * s ^ a
      · apply Finset.sum_congr rfl; intro bb hb
        have hb' := Finset.mem_range.mp hb
        by_cases hab : a + bb ≤ 4
        · simp only [Bool.and_eq_true,decide_eq_true_eq,show a ≤ 4 by omega,show bb ≤ 4 by omega,hab,true_and,↓reduceIte]
          have hm : 0 < ((-UQ.1,UQ.2) : Int × Nat).2 := hUQ
          rw [qVal_spQMul (spQMul_den_pos hm hy0) (job3SinG_den_pos hu0 hdz hdq hsgm hcgm a bb),
              qVal_spQMul hm hy0, qVal_neg UQ]; ring
        · have hf : (a ≤ 4 && bb ≤ 4 && a + bb ≤ 4) = false := by simp [show ¬(a + bb ≤ 4) by omega]
          simp only [hf, Bool.false_eq_true, ↓reduceIte]
          rw [job3SinG_zero_of_gt4 (a:=a) (bb:=bb) hu0 hdz hdq hsgm hcgm (by omega)];simp [qVal]
      · apply Finset.sum_subset (Finset.range_mono h5q)
        intro bb _ hnot
        have hge : 5 ≤ bb := by simpa [Finset.mem_range] using hnot
        have hf : (a ≤ 4 && bb ≤ 4 && a + bb ≤ 4) = false := by simp [show ¬(bb ≤ 4) by omega]
        simp [hf, qVal]
    · apply Finset.sum_subset (Finset.range_mono h5z)
      intro a _ hnot
      have hge : 5 ≤ a := by simpa [Finset.mem_range] using hnot
      apply Finset.sum_eq_zero; intro bb _
      have hf : (a ≤ 4 && bb ≤ 4 && a + bb ≤ 4) = false := by simp [show ¬(a ≤ 4) by omega]
      simp [hf, qVal]
  rw [hsub]; simp_rw [← Finset.mul_sum]; exact congrArg (fun t => -qVal UQ * qVal y0 * t) hev

theorem job3TermCs_den_pos {u0 dz dq sgm cgm UQ y0 : Int × Nat} {sin_q : SP1}
    (hu0 : 0 < u0.2) (hdz : 0 < dz.2) (hdq : 0 < dq.2)
    (hsgm : 0 < sgm.2) (hcgm : 0 < cgm.2) (hUQ : 0 < UQ.2) (hy0 : 0 < y0.2) (hsq : 0 < sin_q.2)
    (a bb : Nat) :
    0 < (job3TermCs UQ y0 (buildBivarPows u0 dz dq 4) sgm cgm sin_q a bb).2 := by
  unfold job3TermCs
  exact (foldl_range_spQAdd_ite_sound (n := min (bb + 1) 5)
    (p := fun b1 => decide (a ≤ 4) && decide (a + b1 ≤ 4) && decide (bb - b1 < sin_q.1.length))
    (f := fun b1 => spQMul (spQMul UQ y0) (spQMul (job3CosG (buildBivarPows u0 dz dq 4) sgm cgm a b1)
      (sin_q.1.getD (bb - b1) 0, sin_q.2)))
    (fun b1 _ _ => spQMul_den_pos (spQMul_den_pos hUQ hy0)
      (spQMul_den_pos (job3CosG_den_pos hu0 hdz hdq hsgm hcgm a b1) hsq))).1

theorem sum_job3TermCs_eq {u0 dz dq sgm cgm UQ y0 : Int × Nat} {sin_q : SP1} {nz nq : Nat}
    (hu0 : 0 < u0.2) (hdz : 0 < dz.2) (hdq : 0 < dq.2)
    (hsgm : 0 < sgm.2) (hcgm : 0 < cgm.2) (hUQ : 0 < UQ.2) (hy0 : 0 < y0.2) (hsq : 0 < sin_q.2)
    (h5z : 5 ≤ nz) (hlenq : 4 + sin_q.1.length ≤ nq) (s t : ℝ) :
    ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
      qVal (job3TermCs UQ y0 (buildBivarPows u0 dz dq 4) sgm cgm sin_q a bb) * t ^ bb * s ^ a =
    qVal UQ * qVal y0 * cosT4Approx (qVal sgm) (qVal cgm) (qVal u0 + qVal dz * s + qVal dq * t) * spEval sin_q t := by
  set Upow := buildBivarPows u0 dz dq 4
  have hev := eval_cosG_eq hu0 hdz hdq hsgm hcgm s t
  dsimp only at hev
  have hterm : ∀ a bb,
      qVal (job3TermCs UQ y0 Upow sgm cgm sin_q a bb) =
      ∑ b1 ∈ Finset.range 5, ∑ b2 ∈ Finset.range sin_q.1.length,
        if a ≤ 4 ∧ a + b1 ≤ 4 ∧ b1 + b2 = bb then
          qVal UQ * qVal y0 * qVal (job3CosG Upow sgm cgm a b1) * qVal (sin_q.1.getD b2 0, sin_q.2)
        else 0 := by
    intro a bb; unfold job3TermCs
    have h := foldl_range_spQAdd_ite_sound (n := min (bb + 1) 5)
      (p := fun b1 => decide (a ≤ 4) && decide (a + b1 ≤ 4) && decide (bb - b1 < sin_q.1.length))
      (f := fun b1 => spQMul (spQMul UQ y0) (spQMul (job3CosG Upow sgm cgm a b1) (sin_q.1.getD (bb - b1) 0, sin_q.2)))
      (fun b1 _ _ => spQMul_den_pos (spQMul_den_pos hUQ hy0)
        (spQMul_den_pos (job3CosG_den_pos hu0 hdz hdq hsgm hcgm a b1) hsq))
    dsimp only at h; rw [h.2]
    trans ∑ b1 ∈ Finset.range 5,
        (if b1 ≤ bb ∧ a ≤ 4 ∧ a + b1 ≤ 4 ∧ bb - b1 < sin_q.1.length then
          qVal UQ * qVal y0 * qVal (job3CosG Upow sgm cgm a b1) * qVal (sin_q.1.getD (bb - b1) 0, sin_q.2)
        else 0)
    · trans ∑ b1 ∈ Finset.range (min (bb + 1) 5),
          (if b1 ≤ bb ∧ a ≤ 4 ∧ a + b1 ≤ 4 ∧ bb - b1 < sin_q.1.length then
            qVal UQ * qVal y0 * qVal (job3CosG Upow sgm cgm a b1) * qVal (sin_q.1.getD (bb - b1) 0, sin_q.2)
          else 0)
      · apply Finset.sum_congr rfl; intro b1 hb1
        have hb1' := Finset.mem_range.mp hb1
        have hle_b : b1 ≤ bb := by omega
        by_cases hc : a ≤ 4 ∧ a + b1 ≤ 4 ∧ bb - b1 < sin_q.1.length
        · simp only [Bool.and_eq_true, decide_eq_true_eq, hc, hle_b, and_self, ↓reduceIte]
          rw [qVal_spQMul (spQMul_den_pos hUQ hy0) (spQMul_den_pos (job3CosG_den_pos hu0 hdz hdq hsgm hcgm a b1) hsq),
              qVal_spQMul hUQ hy0, qVal_spQMul (job3CosG_den_pos hu0 hdz hdq hsgm hcgm a b1) hsq]; ring
        · simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc, hc, hle_b, and_false, ↓reduceIte]
      · apply Finset.sum_subset (Finset.range_mono (min_le_right _ _))
        intro b1 hmem hnot
        have hh := Finset.mem_range.mp hmem
        have hge : min (bb + 1) 5 ≤ b1 := le_of_not_gt (fun h => hnot (Finset.mem_range.mpr h))
        have : ¬(b1 ≤ bb) := by omega
        simp [this]
    · apply Finset.sum_congr rfl; intro b1 _
      by_cases hcond : b1 ≤ bb ∧ a ≤ 4 ∧ a + b1 ≤ 4 ∧ bb - b1 < sin_q.1.length
      · obtain ⟨hle, ha4, hab4, hsub_lt⟩ := hcond
        simp only [hle, ha4, hab4, hsub_lt, and_self, true_and, ↓reduceIte]
        symm
        calc ∑ b2 ∈ Finset.range sin_q.1.length,
              (if b1 + b2 = bb then
                qVal UQ * qVal y0 * qVal (job3CosG Upow sgm cgm a b1) * qVal (sin_q.1.getD b2 0, sin_q.2)
              else 0)
            = ∑ b2 ∈ Finset.range sin_q.1.length,
              (if b2 = bb - b1 then
                qVal UQ * qVal y0 * qVal (job3CosG Upow sgm cgm a b1) * qVal (sin_q.1.getD b2 0, sin_q.2)
              else 0) := by
                apply Finset.sum_congr rfl; intro b2 _
                simp [show (b1 + b2 = bb) ↔ (b2 = bb - b1) by omega]
          _ = qVal UQ * qVal y0 * qVal (job3CosG Upow sgm cgm a b1) * qVal (sin_q.1.getD (bb - b1) 0, sin_q.2) := by
                rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hsub_lt)]
      · simp only [hcond, ↓reduceIte]; symm
        apply Finset.sum_eq_zero; intro b2 hb2
        have hb2' := Finset.mem_range.mp hb2
        have : ¬(a ≤ 4 ∧ a + b1 ≤ 4 ∧ b1 + b2 = bb) := fun ⟨ha4, hab4, heq⟩ =>
          hcond ⟨by omega, ha4, hab4, by omega⟩
        simp [this]
  simp_rw [hterm, Finset.sum_mul]
  trans ∑ a ∈ Finset.range 5, ∑ b1 ∈ Finset.range 5, ∑ b2 ∈ Finset.range sin_q.1.length,
      qVal UQ * qVal y0 * (qVal (job3CosG Upow sgm cgm a b1) * t ^ b1 * s ^ a) *
        (qVal (sin_q.1.getD b2 0, sin_q.2) * t ^ b2)
  · rw [← Finset.sum_subset (Finset.range_mono h5z) (fun a _ hnot => by
      have hge : 5 ≤ a := by simpa [Finset.mem_range] using hnot
      apply Finset.sum_eq_zero; intro bb _; apply Finset.sum_eq_zero; intro b1 _
      apply Finset.sum_eq_zero; intro b2 _; simp [show ¬(a ≤ 4) by omega])]
    apply Finset.sum_congr rfl; intro a ha
    have ha' := Finset.mem_range.mp ha
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b1 hb1
    have hb1' := Finset.mem_range.mp hb1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro b2 hb2
    have hb2' := Finset.mem_range.mp hb2
    by_cases hab4 : a + b1 ≤ 4
    · have hmem_nq : b1 + b2 < nq := by omega
      trans ∑ bb ∈ Finset.range nq,
          if bb = b1 + b2 then
            qVal UQ * qVal y0 * qVal (job3CosG Upow sgm cgm a b1) * qVal (sin_q.1.getD b2 0, sin_q.2) * t ^ bb * s ^ a
          else 0
      · apply Finset.sum_congr rfl; intro bb _
        by_cases heq : bb = b1 + b2
        · simp [heq, show a ≤ 4 by omega, hab4]
        · simp [heq, show b1 + b2 ≠ bb from Ne.symm heq]
      · rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hmem_nq), pow_add]; ring
    · rw [job3CosG_zero_of_gt4 hu0 hdz hdq hsgm hcgm (by omega)]; simp [hab4]
  · calc ∑ a ∈ Finset.range 5, ∑ b1 ∈ Finset.range 5, ∑ b2 ∈ Finset.range sin_q.1.length,
          qVal UQ * qVal y0 * (qVal (job3CosG Upow sgm cgm a b1) * t ^ b1 * s ^ a) *
            (qVal (sin_q.1.getD b2 0, sin_q.2) * t ^ b2)
        = qVal UQ * qVal y0 * (∑ a ∈ Finset.range 5, ∑ b1 ∈ Finset.range 5,
            qVal (job3CosG Upow sgm cgm a b1) * t ^ b1 * s ^ a) *
            (∑ b2 ∈ Finset.range sin_q.1.length, qVal (sin_q.1.getD b2 0, sin_q.2) * t ^ b2) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm (f:=fun b2 a => ∑ b1 ∈ Finset.range 5,
            qVal UQ * qVal y0 * (qVal (job3CosG Upow sgm cgm a b1) * t^b1 * s^a) *
              (qVal (sin_q.1.getD b2 0,sin_q.2) * t^b2))]
          apply Finset.sum_congr rfl; intro a _
          exact Finset.sum_comm
      _ = qVal UQ * qVal y0 * cosT4Approx (qVal sgm) (qVal cgm) (qVal u0 + qVal dz * s + qVal dq * t) *
            spEval sin_q t := by
          rw [spEval_eq_sum (le_refl sin_q.1.length) t]; exact congrArg (fun r => qVal UQ * qVal y0 * r * _) hev

theorem job3_poly_le_exact
    {P_g klb sin_q cos_q : SP1}
    {y0 one_m_y2 g0 dz dq u0 sgm cgm err_tot UQ : Int × Nat}
    {poly : List (List Int)} {sc : Nat} {s t : ℝ}
    (hPg : 0 < P_g.2) (hklb : 0 < klb.2) (hsq : 0 < sin_q.2) (hcq : 0 < cos_q.2)
    (hy0 : 0 < y0.2) (homy : 0 < one_m_y2.2) (hg0 : 0 < g0.2) (hdz : 0 < dz.2) (hdq : 0 < dq.2)
    (hu0 : 0 < u0.2) (hsgm : 0 < sgm.2) (hcgm : 0 < cgm.2) (herr : 0 < err_tot.2) (hUQ : 0 < UQ.2)
    (hsc : 0 < sc)
    (hsin_len : 1 ≤ sin_q.1.length) (hcos_len : cos_q.1.length ≤ 5)
    (hrect : ∀ a < poly.length, (poly.getD a []).length = (poly.getD 0 []).length)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t)
    (hcoeffs : ∀ a < max poly.length (max P_g.1.length (max klb.1.length 5)),
      ∀ bb < max ((poly.getD 0 []).length) (max P_g.1.length (4 + sin_q.1.length)),
      spQLe ((poly.getD a []).getD bb 0, sc)
        (spQAdd (spQAdd (spQAdd (spQAdd (spQAdd
          (job3TermPg P_g one_m_y2 (buildBivarPows g0 dz dq (P_g.1.length - 1)) a bb)
          (if bb == 0 then (klb.1.getD a 0, klb.2) else (0, 1)))
          (if a == 0 && bb == 0 then spQSub (spQSub (1, 1) y0) err_tot else (0, 1)))
          (if a == 0 then (-cos_q.1.getD bb 0, cos_q.2) else (0, 1)))
          (if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then
            spQMul (spQMul (-UQ.1, UQ.2) y0) (job3SinG (buildBivarPows u0 dz dq 4) sgm cgm a bb) else (0, 1)))
          (job3TermCs UQ y0 (buildBivarPows u0 dz dq 4) sgm cgm sin_q a bb)) = true) :
    evalPow2 poly s t / (sc : ℝ) ≤
      -qVal one_m_y2 * spEval P_g (qVal g0 + qVal dz * s + qVal dq * t) +
      spEval klb s + ((1 - qVal y0) - qVal err_tot) -
      spEval cos_q t -
      qVal UQ * qVal y0 * sinT4Approx (qVal sgm) (qVal cgm) (qVal u0 + qVal dz * s + qVal dq * t) +
      qVal UQ * qVal y0 * cosT4Approx (qVal sgm) (qVal cgm) (qVal u0 + qVal dz * s + qVal dq * t) * spEval sin_q t := by
  set nz := max poly.length (max P_g.1.length (max klb.1.length 5))
  set nq := max ((poly.getD 0 []).length) (max P_g.1.length (4 + sin_q.1.length))
  have h5z : 5 ≤ nz := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hlenq : 4 + sin_q.1.length ≤ nq := (le_max_right _ _).trans (le_max_right _ _)
  have h5q : 5 ≤ nq := by omega
  have hPz : P_g.1.length ≤ nz := (le_max_left _ _).trans (le_max_right _ _)
  have hPq : P_g.1.length ≤ nq := (le_max_left _ _).trans (le_max_right _ _)
  have hklb_nz : klb.1.length ≤ nz := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hcos_nq : cos_q.1.length ≤ nq := by omega
  have hrow_le : ∀ a < poly.length, (poly.getD a []).length ≤ nq := fun a ha => by
    rw [hrect a ha]; exact le_max_left _ _
  rw [evalPow2_div_eq_sum' (le_max_left _ _) hrow_le s t]
  have hterm : ∀ a ∈ Finset.range nz, ∀ bb ∈ Finset.range nq,
      qVal ((poly.getD a []).getD bb 0, sc) * t ^ bb * s ^ a ≤
        (qVal (job3TermPg P_g one_m_y2 (buildBivarPows g0 dz dq (P_g.1.length - 1)) a bb) +
         qVal (if bb == 0 then (klb.1.getD a 0, klb.2) else (0, 1)) +
         qVal (if a == 0 && bb == 0 then spQSub (spQSub (1, 1) y0) err_tot else (0, 1)) +
         qVal (if a == 0 then (-cos_q.1.getD bb 0, cos_q.2) else (0, 1)) +
         qVal (if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then
           spQMul (spQMul (-UQ.1, UQ.2) y0) (job3SinG (buildBivarPows u0 dz dq 4) sgm cgm a bb) else (0, 1)) +
         qVal (job3TermCs UQ y0 (buildBivarPows u0 dz dq 4) sgm cgm sin_q a bb)) * t ^ bb * s ^ a := by
    intro a ha bb hbb
    have h1d := job3TermPg_den_pos hPg homy hg0 hdz hdq a bb
    have h2d : 0 < (if bb == 0 then (klb.1.getD a 0, klb.2) else (0, 1)).2 := by split_ifs <;> [exact hklb; norm_num]
    have h3d : 0 < (if a == 0 && bb == 0 then spQSub (spQSub (1, 1) y0) err_tot else (0, 1)).2 := by
      split_ifs <;> [exact spQSub_den_pos (spQSub_den_pos (by norm_num) hy0) herr; norm_num]
    have h4d : 0 < (if a == 0 then (-cos_q.1.getD bb 0, cos_q.2) else (0, 1)).2 := by split_ifs <;> [exact hcq; norm_num]
    have h5d : 0 < (if a ≤ 4 && bb ≤ 4 && a + bb ≤ 4 then
        spQMul (spQMul (-UQ.1, UQ.2) y0) (job3SinG (buildBivarPows u0 dz dq 4) sgm cgm a bb) else (0, 1)).2 := by
      split_ifs <;> [exact spQMul_den_pos (spQMul_den_pos hUQ hy0) (job3SinG_den_pos hu0 hdz hdq hsgm hcgm a bb); norm_num]
    have h6d := job3TermCs_den_pos hu0 hdz hdq hsgm hcgm hUQ hy0 hsq a bb
    have hs1 := spQAdd_den_pos h1d h2d
    have hs2 := spQAdd_den_pos hs1 h3d
    have hs3 := spQAdd_den_pos hs2 h4d
    have hs4 := spQAdd_den_pos hs3 h5d
    have hle := (spQLe_iff hsc (spQAdd_den_pos hs4 h6d)).mp
      (hcoeffs a (Finset.mem_range.mp ha) bb (Finset.mem_range.mp hbb))
    rw [qVal_spQAdd hs4 h6d, qVal_spQAdd hs3 h5d, qVal_spQAdd hs2 h4d, qVal_spQAdd hs1 h3d, qVal_spQAdd h1d h2d] at hle
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (pow_nonneg ht0 bb)) (pow_nonneg hs0 a)
  have hS_klb : ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
      qVal (if bb == 0 then (klb.1.getD a 0, klb.2) else (0, 1)) * t ^ bb * s ^ a = spEval klb s := by
    rw [spEval_eq_sum hklb_nz s]
    apply Finset.sum_congr rfl; intro a _
    have : ∑ bb ∈ Finset.range nq,
        qVal (if bb == 0 then (klb.1.getD a 0, klb.2) else (0, 1)) * t ^ bb * s ^ a =
        ∑ bb ∈ Finset.range nq, if bb = 0 then qVal (klb.1.getD a 0, klb.2) * s ^ a else 0 := by
      apply Finset.sum_congr rfl; intro bb _; by_cases h0 : bb = 0 <;> simp [h0, qVal]
    rw [this, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
  have hS_const : ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
      qVal (if a == 0 && bb == 0 then spQSub (spQSub (1, 1) y0) err_tot else (0, 1)) * t ^ bb * s ^ a =
      (1 - qVal y0) - qVal err_tot := by
    have : ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
        qVal (if a == 0 && bb == 0 then spQSub (spQSub (1, 1) y0) err_tot else (0, 1)) * t ^ bb * s ^ a =
        ∑ a ∈ Finset.range nz, if a = 0 then qVal (spQSub (spQSub (1, 1) y0) err_tot) else 0 := by
      apply Finset.sum_congr rfl; intro a _
      by_cases ha0 : a = 0
      · subst ha0; simp only [beq_self_eq_true, Bool.true_and, ↓reduceIte]
        have : ∑ bb ∈ Finset.range nq,
            qVal (if bb == 0 then spQSub (spQSub (1, 1) y0) err_tot else (0, 1)) * t ^ bb * s ^ 0 =
            ∑ bb ∈ Finset.range nq, if bb = 0 then qVal (spQSub (spQSub (1, 1) y0) err_tot) else 0 := by
          apply Finset.sum_congr rfl; intro bb _; by_cases h0 : bb = 0 <;> simp [h0, qVal]
        rw [this, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
      · simp only [ha0, ↓reduceIte]; apply Finset.sum_eq_zero; intro bb _; simp [ha0, qVal]
    rw [this, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega)),
        qVal_spQSub (spQSub_den_pos (by norm_num) hy0) herr, qVal_spQSub (by norm_num) hy0]
    unfold qVal; norm_num
  have hS_cos : ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
      qVal (if a == 0 then (-cos_q.1.getD bb 0, cos_q.2) else (0, 1)) * t ^ bb * s ^ a = -spEval cos_q t := by
    have : ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
        qVal (if a == 0 then (-cos_q.1.getD bb 0, cos_q.2) else (0, 1)) * t ^ bb * s ^ a =
        ∑ a ∈ Finset.range nz, if a = 0 then -spEval cos_q t else 0 := by
      apply Finset.sum_congr rfl; intro a _
      by_cases ha0 : a = 0
      · subst ha0; simp only [beq_self_eq_true, ↓reduceIte, pow_zero, mul_one]
        rw [spEval_eq_sum hcos_nq t, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro bb _; rw [qVal_neg (cos_q.1.getD bb 0,cos_q.2)]; ring
      · simp only [ha0, ↓reduceIte]; apply Finset.sum_eq_zero; intro bb _; simp [ha0, qVal]
    rw [this, Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr (by omega))]
  calc ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq,
          qVal ((poly.getD a []).getD bb 0, sc) * t ^ bb * s ^ a
      ≤ ∑ a ∈ Finset.range nz, ∑ bb ∈ Finset.range nq, _ :=
        Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun bb hbb => hterm a ha bb hbb
    _ = _ := by
        simp_rw [add_mul, Finset.sum_add_distrib]
        rw [sum_job3TermPg_eq hPg homy hg0 hdz hdq hPz hPq s t,
            hS_klb, hS_const, hS_cos,
            sum_job3Sin_eq hu0 hdz hdq hsgm hcgm hUQ hy0 h5z h5q s t,
            sum_job3TermCs_eq hu0 hdz hdq hsgm hcgm hUQ hy0 hsq h5z hlenq s t]
        ring

theorem job3_real_gap_pos
    {U UQ UErr K0_val P_val P_app P_err klb_val cq_val err_cq sg_app cg_app sq_val err_gt err_sq err_tot
     poly_val g q y : ℝ}
    (hy : |y| ≤ 1) (h1my : 0 ≤ 1 - y ^ 2 ∧ 1 - y ^ 2 ≤ 1)
    (hUQ_nn : 0 ≤ UQ) (hUErr_nn : 0 ≤ UErr)
    (hU_err : |U - UQ| ≤ UErr)
    (hP_err : |P_val - P_app| ≤ P_err)
    (hklb : klb_val ≤ K0_val)
    (hcq : |cos q - cq_val| ≤ err_cq)
    (hsg : |sin g - sg_app| ≤ err_gt)
    (hcg : |cos g - cg_app| ≤ err_gt)
    (hsq : |sin q - sq_val| ≤ err_sq)
    (herr_tot : err_tot = P_err + err_cq + UQ * (2 * err_gt + err_sq) + 2 * UErr + UQ * (err_gt * err_sq))
    (hpos : 0 < poly_val)
    (hle : poly_val ≤ -(1 - y ^ 2) * P_app + klb_val + ((1 - y) - err_tot) -
      cq_val - UQ * y * sg_app + UQ * y * cg_app * sq_val) :
    y * (1 + U * sin g) + (1 - y ^ 2) * P_val <
      K0_val + U * cos g * y * sin q + (1 - cos q) := by
  have hPg_term : (1 - y ^ 2) * (P_val - P_app) ≤ P_err := by
    have h1 := (abs_le.mp hP_err).2
    have hPerr_nn : 0 ≤ P_err := (abs_nonneg _).trans hP_err
    nlinarith
  have hcosq_term : cos q - cq_val ≤ err_cq := (abs_le.mp hcq).2
  have hUsin_term : U * y * sin g - UQ * y * sg_app ≤ UErr + UQ * err_gt := by
    have h1 : U * y * sin g - UQ * y * sg_app = (U - UQ) * y * sin g + UQ * y * (sin g - sg_app) := by ring
    rw [h1]
    have ha : (U - UQ) * y * sin g ≤ UErr := by
      have := le_abs_self ((U - UQ) * y * sin g); rw [abs_mul, abs_mul] at this
      have hb1 := mul_le_mul hU_err hy (abs_nonneg _) hUErr_nn
      have hb2 := mul_le_mul hb1 (abs_sin_le_one g) (abs_nonneg _) (by linarith)
      linarith
    have hb : UQ * y * (sin g - sg_app) ≤ UQ * err_gt := by
      have := le_abs_self (UQ * y * (sin g - sg_app)); rw [abs_mul, abs_mul, abs_of_nonneg hUQ_nn] at this
      have h2 := mul_le_mul hy hsg (abs_nonneg _) (by norm_num)
      have h3 := mul_le_mul_of_nonneg_left h2 hUQ_nn
      linarith
    linarith
  have hUcs_term : UQ * y * cg_app * sq_val - U * cos g * y * sin q ≤
      UErr + UQ * (err_gt + err_sq + err_gt * err_sq) := by
    have hsplit : UQ * y * cg_app * sq_val - U * cos g * y * sin q =
        (UQ - U) * y * cos g * sin q +
        UQ * y * ((cg_app - cos g) * sin q + cos g * (sq_val - sin q) + (cg_app - cos g) * (sq_val - sin q)) := by ring
    rw [hsplit]
    have ha : (UQ - U) * y * cos g * sin q ≤ UErr := by
      have := le_abs_self ((UQ - U) * y * cos g * sin q)
      rw [abs_mul, abs_mul, abs_mul, abs_sub_comm] at this
      have h1 := mul_le_mul hU_err hy (abs_nonneg _) hUErr_nn
      have h2 := mul_le_mul h1 (abs_cos_le_one g) (abs_nonneg _) (by linarith)
      have h3 := mul_le_mul h2 (abs_sin_le_one q) (abs_nonneg _) (by linarith)
      linarith
    have hcs_bd : |(cg_app - cos g) * sin q + cos g * (sq_val - sin q) + (cg_app - cos g) * (sq_val - sin q)| ≤
        err_gt + err_sq + err_gt * err_sq := by
      have hgt_bd : |cg_app - cos g| ≤ err_gt := by rw [abs_sub_comm]; exact hcg
      have hsq_bd : |sq_val - sin q| ≤ err_sq := by rw [abs_sub_comm]; exact hsq
      have hgt_nn : 0 ≤ err_gt := (abs_nonneg _).trans hgt_bd
      have hsq_nn : 0 ≤ err_sq := (abs_nonneg _).trans hsq_bd
      have h1 : |(cg_app - cos g) * sin q| ≤ err_gt := by
        rw [abs_mul]; have := mul_le_mul hgt_bd (abs_sin_le_one q) (abs_nonneg _) hgt_nn; linarith
      have h2 : |cos g * (sq_val - sin q)| ≤ err_sq := by
        rw [abs_mul]; have := mul_le_mul (abs_cos_le_one g) hsq_bd (abs_nonneg _) (by norm_num); linarith
      have h3 : |(cg_app - cos g) * (sq_val - sin q)| ≤ err_gt * err_sq := by
        rw [abs_mul]; exact mul_le_mul hgt_bd hsq_bd (abs_nonneg _) hgt_nn
      calc |(cg_app - cos g) * sin q + cos g * (sq_val - sin q) + (cg_app - cos g) * (sq_val - sin q)|
          ≤ |(cg_app - cos g) * sin q + cos g * (sq_val - sin q)| + |(cg_app - cos g) * (sq_val - sin q)| := abs_add_le _ _
        _ ≤ |(cg_app - cos g) * sin q| + |cos g * (sq_val - sin q)| + |(cg_app - cos g) * (sq_val - sin q)| := by
            linarith [abs_add_le ((cg_app - cos g) * sin q) (cos g * (sq_val - sin q))]
        _ ≤ err_gt + err_sq + err_gt * err_sq := by linarith
    have hb : UQ * y * ((cg_app - cos g) * sin q + cos g * (sq_val - sin q) + (cg_app - cos g) * (sq_val - sin q)) ≤
        UQ * (err_gt + err_sq + err_gt * err_sq) := by
      have := le_abs_self (UQ * y * ((cg_app - cos g) * sin q + cos g * (sq_val - sin q) + (cg_app - cos g) * (sq_val - sin q)))
      rw [abs_mul, abs_mul, abs_of_nonneg hUQ_nn] at this
      have h2 := mul_le_mul hy hcs_bd (abs_nonneg _) (by norm_num)
      have h3 := mul_le_mul_of_nonneg_left h2 hUQ_nn
      linarith
    linarith
  linarith

theorem job3_err_tot_sound {P_err err_cq UQ err_gt err_sq UErr : Int × Nat}
    (h1 : 0 < P_err.2) (h2 : 0 < err_cq.2) (h3 : 0 < UQ.2)
    (h4 : 0 < err_gt.2) (h5 : 0 < err_sq.2) (h6 : 0 < UErr.2) :
    let tot := spQAdd (spQAdd (spQAdd (spQAdd P_err err_cq)
      (spQMul UQ (spQAdd (spQMul (2, 1) err_gt) err_sq))) (spQMul (2, 1) UErr))
      (spQMul UQ (spQMul err_gt err_sq))
    0 < tot.2 ∧
      qVal tot = qVal P_err + qVal err_cq + qVal UQ * (2 * qVal err_gt + qVal err_sq) +
        2 * qVal UErr + qVal UQ * (qVal err_gt * qVal err_sq) := by
  dsimp only
  have h2gt : 0 < (spQMul (2, 1) err_gt).2 := spQMul_den_pos (by norm_num) h4
  have h2gt_sq : 0 < (spQAdd (spQMul (2, 1) err_gt) err_sq).2 := spQAdd_den_pos h2gt h5
  have hUterm : 0 < (spQMul UQ (spQAdd (spQMul (2, 1) err_gt) err_sq)).2 := spQMul_den_pos h3 h2gt_sq
  have h12 : 0 < (spQAdd P_err err_cq).2 := spQAdd_den_pos h1 h2
  have h123 : 0 < (spQAdd (spQAdd P_err err_cq) (spQMul UQ (spQAdd (spQMul (2, 1) err_gt) err_sq))).2 :=
    spQAdd_den_pos h12 hUterm
  have h2U : 0 < (spQMul (2, 1) UErr).2 := spQMul_den_pos (by norm_num) h6
  have h1234 : 0 < (spQAdd (spQAdd (spQAdd P_err err_cq) (spQMul UQ (spQAdd (spQMul (2, 1) err_gt) err_sq)))
      (spQMul (2, 1) UErr)).2 := spQAdd_den_pos h123 h2U
  have hgtsq : 0 < (spQMul err_gt err_sq).2 := spQMul_den_pos h4 h5
  have h5t : 0 < (spQMul UQ (spQMul err_gt err_sq)).2 := spQMul_den_pos h3 hgtsq
  refine ⟨spQAdd_den_pos h1234 h5t, ?_⟩
  rw [qVal_spQAdd h1234 h5t, qVal_spQAdd h123 h2U, qVal_spQAdd h12 hUterm, qVal_spQAdd h1 h2,
      qVal_spQMul h3 h2gt_sq, qVal_spQAdd h2gt h5, qVal_spQMul (by norm_num) h4,
      qVal_spQMul (by norm_num) h6, qVal_spQMul h3 hgtsq, qVal_spQMul h4 h5]
  unfold qVal; push_cast; ring


end
end DT.Lean21O
