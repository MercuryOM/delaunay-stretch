import Faces20
open Real Set Filter Topology DT DT.Lean13K DT.Lean16H DT.CoverageLedger
open scoped RealInnerProductSpace Classical
namespace DT.Layer20
noncomputable section
open DT.Lean13E DT.Path19 DT.Anchored19
open DT.Lean20M

variable {a : P} {r : ℝ} {A B T V : Set P}
lemma merge (h : CircleEmptyWithBoundary a r T A) (k : CircleEmptyWithBoundary a r T B) :
    CircleEmptyWithBoundary a r T (A ∪ B) := by
  constructor
  · rintro z (m|m)
    · exact h.1 _ m
    · exact k.1 _ m
  rintro z (m|m)
  · exact h.2 _ m
  · exact k.2 _ m
lemma enlarge (h : CircleEmptyWithBoundary a r T A) (k : T ⊆ V) :
    CircleEmptyWithBoundary a r V A :=
  ⟨h.1,fun _ m q => k (h.2 _ m q)⟩
namespace Plan
variable {p : Plan} {j : ℕ}
lemma clear.touch (c : p.clear j A) : p.touch j A :=
  ⟨fun z m => (c _ m).le,fun z m q => ((c z m).ne' q).elim⟩
lemma touch.union (u : p.touch j A) (v : p.touch j B) : p.touch j (A ∪ B) := merge u v
lemma clear.union (u : p.clear j A) (v : p.clear j B) : p.clear j (A ∪ B) := by
  rintro z (m|m)
  · exact u z m
  · exact v z m
lemma touch.full (u : p.touch j A) : CircleEmptyWithBoundary (p.pt j p.O) (p.k^j*p.R) (p.fan j) A :=
  enlarge u (image_mono p.ends_subset)
lemma touch.base (u : p.touch 0 A) : CircleEmptyWithBoundary p.O p.R p.ends A := by
  unfold touch apexes pt at u
  rwa [simIter_zero,pow_zero,one_mul,simIter_zero_image] at u

lemma poolBand.union (u : p.poolBand A) (v : p.poolBand B) : p.poolBand (A ∪ B) := by
  rintro z (m|m)
  · exact u z m
  · exact v z m
lemma coreBand.union (u : p.coreBand A) (v : p.coreBand B) : p.coreBand (A ∪ B) := by
  rintro z (m|m)
  · exact u z m
  · exact v z m
variable (p)
lemma face_member {z : P} (h : z ∈ p.arc) : dist p.O z = p.R := by
  have d (t : ℝ) : dist p.O (p.face.atAngle t) = p.R := by
    change dist p.O (p.O + p.R • unitVec t) = _
    rw [dist_comm,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_unitVec,Real.norm_eq_abs,abs_of_pos p.rpos,mul_one]
  rcases h with h|⟨t,_,rfl⟩
  · exact h ▸ d p.tip
  exact d t
lemma mirror_clear (g : p.Bounds) (u : p.coreBand p.Core) (v : p.touch 0 p.Core)
    (w : p.poolBand p.arc) : ∀ z ∈ mirrorX '' p.Core, p.R < dist p.O z := by
  rintro _ ⟨x,m,rfl⟩
  have eq : dist p.O (mirrorX x)^2 = dist p.O x^2 + 4*p.O 0*x 0 := by
    rw [dist_eq_norm,dist_eq_norm,norm2,norm2]
    simp only [PiLp.sub_apply,mirrorX_apply_zero,mirrorX_apply_one]
    ring
  have a := u x m
  have c := v.base.1 _ m
  rcases c.eq_or_lt with e|e
  · have q := (w x (p.ends_subset (v.base.2 _ m e.symm))).2.2.1
    nlinarith [mul_pos g.op q,p.rpos,dist_nonneg (x:=p.O) (y:=mirrorX x)]
  nlinarith [mul_nonneg g.op.le a.2.1,p.rpos,dist_nonneg (x:=p.O) (y:=mirrorX x)]

def unitBase := ground p.second ∪ ground p.inner
lemma unit_split : p.T0 = p.arc ∪ p.unitBase := by rw [unit_ground,union_assoc];rfl

structure Layout : Prop where
  numbers : p.Bounds
  axial : atAxis p.outer
  headBand : p.coreBand p.Core
  unitBand : p.poolBand p.T0
  center : CircleEmptyWithBoundary 0 1 (insert zCorner (cArc p.X '' Icc 0 1)) p.Core
  c0 : p.touch 0 p.Core
  c1 : p.touch 1 p.Core
  b0 : p.touch 0 p.unitBase
  b1 : p.touch 1 p.T0
  b2 : p.touch 2 p.T0
  next : p.clear 0 (p.pt 1 '' p.T0)

lemma arcT0 : p.arc ⊆ p.T0 := p.unit_split.symm ▸ (subset_union_left (s:=p.arc) (t:=p.unitBase))
lemma zero_empty (v : p.touch 0 p.unitBase) : CircleEmptyWithBoundary p.O p.R p.arc p.T0 := by
  rw [p.unit_split]
  exact merge ⟨fun _ m => (p.face_member m).ge,fun _ m _ => m⟩ (enlarge v.base p.ends_subset)

def config (w : p.Layout) : RealConfigJointData where
  Core := p.Core
  T0 := p.T0
  E := p.E
  k := p.k
  m := p.m
  F_c := hub
  F₀ := p.face
  X := p.X
  l₀ := p.low
  r₀ := p.high
  apex₀ := p.tip
  hk_lo := p.width.1
  hk_hi := p.width.2
  hm_lo := w.numbers.ml
  hm_hi := w.numbers.mh
  hEx := w.numbers.east
  hEnorm := w.numbers.far
  hdiff := w.numbers.diff
  hsum := w.numbers.tot
  hmirrorE := w.numbers.mir
  hc_center := rfl
  hc_r := rfl
  hO0_pos := w.numbers.op
  hX_pos := p.pars.hX_pos
  hX_width := p.pars.hX_width
  hlr₀ := p.corners.1
  hrd₀ := p.corners.2.1
  hdl₀ := p.corners.2.2
  hT0_min := fun z m => (w.unitBand z m).1
  hT0_max := fun z m => (w.unitBand z m).2.1
  hCore_min := fun z m => (w.headBand z m).1
  hCore_x := fun z m => (w.headBand z m).2.1
  hT0_x := fun z m => (w.unitBand z m).2.2.1.le
  hcent_Core := w.center
  hcent_T0 := fun z m => (w.unitBand z m).2.2.2
  h0_Core := enlarge w.c0.base p.ends_subset
  h0_MCore := p.mirror_clear w.numbers w.headBand w.c0 (fun z m => w.unitBand z (p.arcT0 m))
  h0_T0 := p.zero_empty w.b0
  h0_T1 := by
    have k := w.next
    unfold clear at k
    rw [show p.pt 0 p.O = p.O from simIter_zero _ _ _,pow_zero,one_mul] at k
    exact fun _ m => k _ ⟨_,m,rfl⟩
  h1_Core := w.c1.full
  h1_T0 := w.b1.full
  h2_T0 := w.b2.full
end Plan
end
end DT.Layer20
