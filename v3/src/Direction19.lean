import Family19
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section
open DT.Anchored19

variable {U t p q : ℝ} {x g b : ℝ → ℝ}
def KF (U : ℝ) (x : ℝ → ℝ) (g b : ℝ) := F_0 U (profile U x) b g
def KB (U : ℝ) (x : ℝ → ℝ) (g b : ℝ) := F1 U g b (profile U x g)
def KG (U : ℝ) (x : ℝ → ℝ) (g b : ℝ) := F2 U g b (D1 U x g)
lemma f_jet (a : LocalJet U x) (m : g t ∈ coreI)
    (dg : HasDerivAt g p t) (db : HasDerivAt b q t) :
    HasDerivAt (fun s => KF U x (g s) (b s)) (p*KG U x (g t) (b t)+q*KB U x (g t) (b t)) t ∧
    HasDerivAt (fun s => KG U x (g s) (b s))
      (p*F5 U (g t) (b t) (D2 U x (g t))+q*F4 U (g t) (b t) (D1 U x (g t))) t ∧
    HasDerivAt (fun s => KB U x (g s) (b s))
      (p*F4 U (g t) (b t) (D1 U x (g t))+q*F3 U (g t) (b t) (profile U x (g t))) t := by
  obtain ⟨d1,d2⟩ := a _ m
  have dk := d1.comp t dg
  have dl := d2.comp t dg
  unfold KF KG KB F_0 F1 F2 F3 F4 F5
  refine ⟨?_,?_,?_⟩
  · exact ((db.neg.sub ((db.cos.const_mul U).mul dg.cos)).add (db.sin.mul dk)).congr_deriv (by simp only [Function.comp_apply]; ring)
  · exact (((db.cos.const_mul U).mul dg.sin).add (db.sin.mul dl)).congr_deriv (by simp only [Function.comp_apply]; ring)
  · exact ((((db.sin.const_mul U).mul dg.cos).const_add (-1)).add (db.cos.mul dk)).congr_deriv (by simp only [Function.comp_apply]; ring)

def M (U : ℝ) (x : ℝ → ℝ) (g b : ℝ) := KF U x g b - KF U x (hOf g b) (switchA b)
def MD (U : ℝ) (x : ℝ → ℝ) (p q g b : ℝ) := p*mgFn U x g b + q*mbFn U x g b
def MDD (U : ℝ) (x : ℝ → ℝ) (p q g b : ℝ) :=
  mggFn U x g b*p^2 + 2*mgbFn U x g b*p*q + mbbFn U x g b*q^2

set_option maxHeartbeats 1500000 in
lemma m_jet (a : LocalJet U x) (m : g t ∈ coreI) (n : hOf (g t) (b t) ∈ coreI)
    (i : b t ∈ Ioo (0.70 : ℝ) 0.72) (dg : HasDerivAt g p t) (db : HasDerivAt b q t) :
    HasDerivAt (fun s => M U x (g s) (b s)) (MD U x p q (g t) (b t)) t ∧
    HasDerivAt (fun s => MD U x p q (g s) (b s)) (MDD U x p q (g t) (b t)) t := by
  let h := fun s => hOf (g s) (b s)
  let α := fun s => switchA (b s)
  have da : HasDerivAt α (switchAP (b t)*q) t := (hasDerivAt_switchA i).comp t db
  have dp : HasDerivAt (fun s => switchAP (b s)) (switchAR (b t)*q) t := (hasDerivAt_switchAP i).comp t db
  have dh : HasDerivAt h (-p-q+switchAP (b t)*q) t := (dg.neg.sub db).add da
  obtain ⟨j,k,l⟩ := f_jet a m dg db
  obtain ⟨u,v,w⟩ := f_jet (g:=h) (b:=α) a n dh da
  constructor
  · apply (j.sub u).congr_deriv
    simp only [MD,mgFn,mbFn,h,α,KG,KB,profile,D1,prop3OdeD0,odeD0]
    ring
  · apply (((k.add v).const_mul p).add (((l.sub (dp.mul w)).sub ((dp.sub_const 1).mul v)).const_mul q)).congr_deriv
    simp only [MDD,mggFn,mgbFn,mbbFn,h,α,KB,KG,profile,D1,D2,prop3OdeD0,prop3OdeH0,odeD0,odeH0]
    ring

end
end DT.Path19


