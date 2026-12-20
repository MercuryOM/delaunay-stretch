import Template20
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section
open DT.Lean13E DT.Path19 DT.Anchored19

abbrev Site := P × ℝ
abbrev Part := Set Site
def ground (A : Part) := Prod.fst '' A
def assign (A : Part) (h : P → ℝ) := ∀ p ∈ A, h p.1 = p.2
def atAxis (A : Part) := ∀ p ∈ A, p.1 0 = 0 → p.2 = 0
def liftCopy (D : RealConfigJointData) (z : ℝ) (j : ℕ) (p : Site) : Site :=
  (simIter D.E D.k j p.1,labelIter z D.k j p.2)
def Agrees (D : RealConfigJointData) (W : Set P) (x y : Site) :=
  ∀ s v, Support W x.1 y.1 s v → dist x.1 y.1 < |y.2-x.2| →
    x.1 ≠ y.1 ∧ rightTag D x.1 y.1
def Tiles (D : RealConfigJointData) (W : Set P) (A B : Part) :=
  ∀ x ∈ A, ∀ y ∈ B, Agrees D W x y
structure Tests (D : RealConfigJointData) (z : ℝ) (A B : Part) (lag : ℕ) : Prop where
  pos : 0 < lag
  a : ground A = D.Core
  b : ground B = D.T0
  guards : FourGuards (rightPool D) D.E D.m
  base : Tiles D D.K A A
  start : ∀ i < 4, Tiles D D.K A (liftCopy D z i '' B)
  early : ∀ i < lag, ∀ d < 5, Tiles D D.K (liftCopy D z i '' B) (liftCopy D z (i+d) '' B)
  periodic : ∀ d < 5, Tiles D (rightPool D) (liftCopy D z lag '' B) (liftCopy D z (lag+d) '' B)

variable {D : RealConfigJointData} {W : Set P} {A B : Part} {z : ℝ} {lag : ℕ}
lemma self_support (W : Set P) (p : P) : ∃ s v, Support W p p s v := by
  let s := (1+‖p‖)⁻¹
  have pos : 0 < s := inv_pos.mpr (by linarith [norm_nonneg p])
  refine ⟨s,s • p,pos.le,?_,rfl,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos]
    have id : s*(1+‖p‖)=1 := inv_mul_cancel₀ (by linarith [norm_nonneg p])
    linarith
  · intro w _
    rw [score,score,dist_self]
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (dist p w)]) pos.le

lemma Agrees.coincide {x y : Site} (a : Agrees D W x y) (e : x.1 = y.1) : x.2 = y.2 := by
  by_contra b
  obtain ⟨s,v,k⟩ := self_support W x.1
  have w : Support W x.1 y.1 s v := by rw [← e];exact k
  exact (a _ _ w (by rw [e,dist_self];exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm b)))).1 e

lemma labels_of_diagonal (cmp : IsCompact A) (ok : Tiles D W A A) :
    ∃ h, assign A h ∧ ContinuousOn h (ground A) := by
  have ok1 : ∀ p ∈ ground A, ∃ r, (p,r) ∈ A := by
    rintro _ ⟨⟨p,t⟩,m,rfl⟩;exact ⟨t,m⟩
  choose! h w using ok1
  have set : assign A h := fun p hp => (ok _ (w _ ⟨p,hp,rfl⟩) p hp).coincide rfl
  refine ⟨h,set,continuousOn_iff_isClosed.mpr ?_⟩
  intro V c
  refine ⟨Prod.fst '' (A ∩ Prod.snd ⁻¹' V),
    ((cmp.inter_right (c.preimage continuous_snd)).image continuous_fst).isClosed,?_⟩
  ext p
  constructor
  · rintro ⟨v,m⟩;exact ⟨⟨(p,h p),⟨w p m,v⟩,rfl⟩,m⟩
  · rintro ⟨⟨q,⟨a,b⟩,rfl⟩,k⟩
    exact ⟨show h q.1 ∈ V by rw [set q a];exact b,k⟩

lemma Tiles.cell {h : P → ℝ} (a : Tiles D W A B) (c : assign A h) (d : assign B h) :
    CellOK W (rightTag D) h (ground A) (ground B) := by
  rintro _ ⟨p,l,rfl⟩ _ ⟨q,r,rfl⟩ s v e k
  rw [c p l,d q r] at k
  exact (a p l q r _ _ e k).2

@[simp] lemma lift_zero (D : RealConfigJointData) (z : ℝ) (p : Site) : liftCopy D z 0 p = p := by
  simp [liftCopy,simIter_zero]
@[simp] lemma lift_set_zero (D : RealConfigJointData) (z : ℝ) (B : Part) :
    liftCopy D z 0 '' B = B := by simp
lemma ground_layer (b : ground B = D.T0) (i : ℕ) : ground (liftCopy D z i '' B) = layer D i := by
  unfold layer;rw [← b];simp only [ground,image_image];rfl
lemma Tests.self_tpl (t : Tests D z A B lag) : Tiles D D.K B B := by
  simpa using t.early 0 t.pos 0 (by decide)
lemma Tests.blocks (t : Tests D z A B lag) {h : P → ℝ} (u : assign A h)
    (v : ∀ j, assign (liftCopy D z j '' B) h) : Blocks D h lag := by
  refine ⟨t.guards,?_,?_,?_,?_⟩
  · rw [← t.a];exact t.base.cell u u
  · intro i hi
    rw [← t.a,← ground_layer (z:=z) t.b]
    exact (t.start i hi).cell u (v i)
  · intro i hi d hd
    rw [← ground_layer (z:=z) t.b,← ground_layer (z:=z) t.b]
    exact (t.early i hi d hd).cell (v i) (v (i+d))
  · intro d hd
    rw [← ground_layer (z:=z) t.b,← ground_layer (z:=z) t.b]
    exact (t.periodic d hd).cell (v lag) (v (lag+d))
#print axioms Tests.blocks
end
end DT.Layer20
