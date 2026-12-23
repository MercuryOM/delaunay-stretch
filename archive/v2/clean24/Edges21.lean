import Segments21
import ShortG21
import FastO21
open Real Set Filter Topology DT.Lean17J DT.Lean17J.Data DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Lean20E DT.Lean18J DT.Anchored19
namespace DT.Outer21
noncomputable section

open DT.Lean20F
variable {U X : ℝ} {x : ℝ → ℝ} {v : Int × Nat} {b : Job12Cert}

lemma read_meta (h : Lean20G.checkJob12Meta v b = true) :
    b.segIdx < odeSegCerts.length ∧
    spQLe (odeSegCerts.getD b.segIdx odeSeg0).g0 (spQSub v b.q1) = true ∧
    spQLe (spQSub v b.q0) (odeSegCerts.getD b.segIdx odeSeg0).g1 = true := by
  unfold Lean20G.checkJob12Meta at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.1.1.1.2,h.1.1.1.1.1.1.1.1.1.2⟩

lemma as_coordinate {q a b : ℝ} (k : a < b) (m : q ∈ Icc a b) :
    let r := (q-a)/(b-a)
    0 ≤ r ∧ r ≤ 1 ∧ a+(b-a)*r=q := by
  have w := sub_pos.mpr k
  exact ⟨div_nonneg (sub_nonneg.mpr m.1) w.le,(div_le_one w).mpr (by linarith [m.2]),
    by field_simp;ring⟩

attribute [local irreducible] spQSub spQMul spQLe spNorm spAdd spSub spMul spScale spEvalKlbSub spSinBounds spCosBounds spSinQBound spCosQBound
set_option maxHeartbeats 1200000 in
lemma env_of (a : Branch U X x) (h : Lean20G.checkJob12Meta v b = true) :
    Lean20G.Job12Env U (profile U x) v b := by
  have u := Lean20G.job12Meta_of_check h
  have d := u.hgD
  have hc := Lean20F.spCosBounds_sound (g0:=v) (g1:=v) 0 d d
  have hs := Lean20F.spSinBounds_sound (g0:=v) (g1:=v) (s:=0) d d le_rfl le_rfl zero_le_one
  dsimp only at hc hs
  simp only [sub_self,zero_mul,add_zero] at hc hs
  have qlt : qVal b.q0 < qVal b.q1 := Lean21O.qVal_lt_of_cross u.hq0D u.hq1D u.hqLt
  refine ⟨is_wide a.a.u,?_,?_,?_,?_,?_⟩
  · simp only [Lean20F.spEval_zero] at hc
    exact hc.2.2.2.2
  · simp only [Lean20F.spEval_zero] at hs
    exact hs.2.2
  · intro q hq
    have r := as_coordinate qlt hq
    have e := (Lean20F.spSinQBound_sound u.hq0D u.hq1D r.1 r.2.1).2.2.2.2.1
    rw [r.2.2] at e
    exact e
  · intro q hq
    have r := as_coordinate qlt hq
    have e := (Lean20F.spCosQBound_sound u.hq0D u.hq1D r.1 r.2.1).2.2.2.2.1
    rw [r.2.2] at e
    exact e
  intro q hq
  let s := odeSegCerts.getD b.segIdx odeSeg0
  obtain ⟨i,l,r⟩ := read_meta h
  have j : s ∈ odeSegCerts := by
    simp only [s,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i,Option.getD_some]
    exact List.getElem_mem i
  have lo := (Lean20F.spQLe_iff u.hsg0D (Lean20F.spQSub_den_pos d u.hq1D)).mp l
  have hi := (Lean20F.spQLe_iff (Lean20F.spQSub_den_pos d u.hq0D) u.hsg1D).mp r
  rw [qVal_spQSub d u.hq1D] at lo
  rw [qVal_spQSub d u.hq0D] at hi
  exact (segment_ready a s j).1 (qVal v-q)
    ⟨lo.trans (sub_le_sub le_rfl hq.2), (sub_le_sub le_rfl hq.1).trans hi⟩

theorem edges (a : Branch U X x) : Edges U (profile U x) :=
  Lean21O.mkEdges_of_segKlb (is_wide a.a.u) (unitKlb a)
    (Lean20G.edges_one_of_certs (fun b hb => env_of a (List.all_eq_true.mp Lean20G.job1Certs_meta b hb)))
    (Lean20G.edges_two_of_certs (fun b hb => env_of a (List.all_eq_true.mp Lean20G.job2Certs_meta b hb)))

#print axioms edges
end
end DT.Outer21
