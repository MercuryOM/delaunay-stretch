import RoundCore19
import Lean13E_Calibration
import Lean18N
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
namespace DT.Path19
noncomputable section
open DT.Anchored19
open DT.Transfer19
open DT DT.Lean13E

def scale (s : StripData) (g b : ℝ) :=
  glueScale (switchRadius (s.r g) (s.x g) b) (switchA b) (s.r (hOf g b)) (s.x (hOf g b))
def point (s : StripData) (g b : ℝ) :=
  glueFixedPoint (s.rail 1 g) (s.rail (-1) (hOf g b)) (scale s g b)
def valStar (s : StripData) (X g b : ℝ) :=
  glueFixedLabel (labelTop X (s.arcLen 1 (-X)) g)
    (labelBot (s.arcLen (-1) (-X)) (hOf g b)) (scale s g b)

variable {U X G B : ℝ} {x : ℝ → ℝ}
lemma gate_drop (s : StripData) {g h : ℝ} (l : s.lo ≤ h) (r : g ≤ s.hi) (w : h ≤ g) :
    s.r g * s.x g ≤ s.r h * s.x h := by
  have m : Icc h g ⊆ Icc s.lo s.hi := fun z k => ⟨l.trans k.1,k.2.trans r⟩
  have df : ∀ z ∈ Icc h g, HasDerivAt (fun t => s.r t * s.x t) (-s.r z) z := by
    intro z k
    apply ((s.hd_r z (m k)).mul (s.hd_x z (m k))).congr_deriv
    have p := (s.x_pos (m k)).ne'
    field_simp
    <;> ring
  have anti : AntitoneOn (fun t => s.r t * s.x t) (Icc h g) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun z k => (df z k).continuousAt.continuousWithinAt
    · exact fun z k => (df z (interior_subset k)).differentiableAt.differentiableWithinAt
    · intro z k
      rw [(df z (interior_subset k)).deriv]
      exact neg_nonpos.mpr (s.hr_pos z (m (interior_subset k))).le
  exact anti ⟨le_rfl,w⟩ ⟨w,le_rfl⟩ w

lemma contract (s : StripData) (l : s.lo ≤ hOf G B) (r : G ≤ s.hi) (w : hOf G B ≤ G)
    (sa : 0 < sin (switchA B)) (sb : sin (switchA B) < sin B) :
    scale s G B ∈ Ioo (0:ℝ) 1 := by
  have a := gate_drop s l r w
  have h1 : G ∈ Icc s.lo s.hi := ⟨l.trans w,r⟩
  have h2 : hOf G B ∈ Icc s.lo s.hi := ⟨l,w.trans r⟩
  have c := mul_pos (s.hr_pos _ h1) (s.x_pos h1)
  have d := mul_pos (s.hr_pos _ h2) (s.x_pos h2)
  have p := sa.trans sb
  unfold scale glueScale switchRadius
  refine ⟨div_pos (mul_pos (div_pos c p) sa) d,(div_lt_one d).mpr ?_⟩
  rw [div_mul_eq_mul_div]
  exact (div_lt_iff₀ p).mpr ((mul_lt_mul_of_pos_left sb c).trans_le (mul_le_mul_of_nonneg_right a p.le))

lemma label_positive (s : StripData) (l : s.lo < -X) (r : G < s.hi)
    (w : -X ≤ hOf G B) (v : hOf G B ≤ G)
    (rr : s.r (-X) = X / s.x (-X)) (k : scale s G B ∈ Ioo (0:ℝ) 1) :
    0 < valStar s X G B := by
  have a := w.trans v
  have m : Icc (-X) G ⊆ Ioo s.lo s.hi := fun z u => ⟨l.trans_le u.1,u.2.trans_lt r⟩
  have s0 : -X ∈ Icc s.lo s.hi := ⟨l.le,a.trans r.le⟩
  have s1 : G ∈ Icc s.lo s.hi := ⟨l.le.trans a,r.le⟩
  have diff := (s.strip_gate_identity_from_speed l.le r.le a rr
    (s.arcLen_self 1 _) (s.arcLen_self (-1) _)
    (fun _ h => s.hasDerivAt_arcLen s0 (m h)) (fun _ h => s.hasDerivAt_arcLen s0 (m h))
    G ⟨a,le_rfl⟩).1
  have mono : MonotoneOn (s.arcLen (-1) (-X)) (Icc (-X) G) := by
    have df : ∀ z ∈ Icc (-X) G, HasDerivAt (s.arcLen (-1) (-X)) (s.speed (-1) z) z :=
      fun _ u => s.hasDerivAt_arcLen s0 (m u)
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · exact fun z u => (df z u).continuousAt.continuousWithinAt
    · exact fun z u => (df z (interior_subset u)).differentiableAt.differentiableWithinAt
    · intro z u
      rw [(df z (interior_subset u)).deriv]
      exact (s.speed_pos (by norm_num) (Ioo_subset_Icc_self (m (interior_subset u)))).le
  have lo := mono ⟨le_rfl,a⟩ ⟨w,v⟩ w
  rw [s.arcLen_self] at lo
  have hi := mono ⟨w,v⟩ ⟨a,le_rfl⟩ v
  unfold valStar glueFixedLabel labelBot
  apply div_pos _ (sub_pos.mpr k.2)
  unfold labelBot at diff
  linarith [mul_le_of_le_one_left lo k.2.le, mul_pos (s.hr_pos _ s1) (s.x_pos s1)]
#print axioms label_positive

end
end DT.Path19

