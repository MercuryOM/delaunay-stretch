import Walk25
import Lean23L
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

noncomputable section

def offset (p : Plan) (x : Site) : Site := (x.1-p.E,x.2-p.L)
lemma step_offset (p : Plan) {x y : Site} (k : Step x y) : Step (offset p x) (offset p y) := by
  simp only [Step,offset,dist_sub_right,sub_sub_sub_cancel_right]; exact k
lemma offset_gap (p : Plan) {x y : Site}
    (k : |(offset p y).2-(offset p x).2| ≤ dist (offset p x).1 (offset p y).1) :
    |y.2-x.2| ≤ dist x.1 y.1 := by
  simpa only [offset,dist_sub_right,sub_sub_sub_cancel_right] using k

def blend (l r t : ℝ) := l+(r-l)*t
lemma blend_mono {l r a b : ℝ} (m : l ≤ r) (h : a ≤ b) : blend l r a ≤ blend l r b :=
  add_le_add_right (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr m)) _
lemma blend_mem {l r t : ℝ} (m : l ≤ r) (h : t ∈ Icc (0:ℝ) 1) : blend l r t ∈ Icc l r :=
  ⟨by simpa [blend] using blend_mono m h.1,by simpa [blend] using blend_mono m h.2⟩
lemma blend_hit {l r x : ℝ} (v : x ∈ Icc l r) : ∃ t ∈ Icc (0:ℝ) 1, blend l r t = x := by
  rcases eq_or_lt_of_le (v.1.trans v.2) with m|m
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simp [blend];linarith [v.1,v.2]⟩
  have k := sub_pos.mpr m
  exact ⟨(x-l)/(r-l),⟨div_nonneg (sub_nonneg.mpr v.1) k.le,
    (div_le_one k).mpr (sub_le_sub_right v.2 l)⟩,by rw [blend,mul_div_cancel₀ _ k.ne'];ring⟩

inductive Road
 | cent | top | bot | arc | apex | shortT | shortB
 deriving DecidableEq, Repr

namespace Road
variable (p : Plan)
def lo : Road → ℝ
 | .cent | .apex => 0
 | .top | .bot => -p.X
 | .arc => p.low
 | .shortT | .shortB => p.H
def hi : Road → ℝ
 | .cent | .apex => 1
 | .arc => p.high
 | _ => p.G
def atRaw : Road → ℝ → Site
 | .cent => fun t => (centralArcPt p.X t,centralArcLabel p.X t)
 | .top => fun t => (p.s.rail 1 t,p.u t)
 | .bot => fun t => (p.s.rail (-1) t,p.v t)
 | .arc => fun t => (switchArcPt p.O p.R t,switchArcLabel (p.v p.G) p.R p.G p.B t)
 | .apex => fun _ => p.topSite
 | .shortT => fun t => p.rep 1 (p.s.rail 1 t,p.u t)
 | .shortB => fun t => p.rep 1 (p.s.rail (-1) t,p.v t)
def atN (r : Road) (u : ℝ) := atRaw p r (blend (lo p r) (hi p r) u)
def whole (r : Road) := atRaw p r '' Icc (lo p r) (hi p r)
lemma whole_eq (r : Road) : whole p r = atN p r '' Icc (0:ℝ) 1 := by
  ext x
  constructor
  · rintro ⟨t,h,rfl⟩
    obtain ⟨v,k,e⟩ := blend_hit h
    exact ⟨v,k,by rw [atN,e]⟩
  rintro ⟨t,h,rfl⟩
  have le : lo p r ≤ hi p r := by
    obtain ⟨_,_,_,g,b⟩ := Lean20A.ideal_root_tight p.ideal
    have a := (goodG p).1.1
    have hh : p.H ≤ p.G := by unfold Plan.H;linarith [b.2,g.1]
    cases r <;> simp only [lo,hi] <;> first | exact a | exact hh | exact zero_le_one | exact p.corners.1.le
  exact ⟨_,blend_mem le h,rfl⟩

lemma le (r : Road) : lo p r ≤ hi p r := by
  have n : (whole p r).Nonempty := by
    rw [whole_eq]; exact ⟨_,0,⟨le_rfl,zero_le_one⟩,rfl⟩
  obtain ⟨_,t,m,-⟩ := n
  exact m.1.trans m.2
lemma whole_shortT : whole p .shortT = p.rep 1 '' p.upper p.H := by
  rw [Plan.upper,graphPart,image_image];rfl
lemma whole_shortB : whole p .shortB = p.rep 1 '' p.lower p.H := by
  rw [Plan.lower,graphPart,image_image];rfl
lemma whole_apex : whole p .apex = {p.topSite} := by
  ext x
  simp only [whole,atRaw,lo,hi,mem_image,mem_singleton_iff]
  exact ⟨fun ⟨_,_,h⟩ => h.symm,fun h => ⟨0,⟨le_rfl,zero_le_one⟩,h.symm⟩⟩
lemma times_main : Icc (-p.X) p.G ⊆ times p.X :=
  Icc_subset_Icc le_rfl (goodG p).1.2
lemma times_short : Icc p.H p.G ⊆ times p.X :=
  Icc_subset_Icc (goodH p).1.1 (goodG p).1.2

lemma walks (r : Road) : Walk (atRaw p r) (Icc (lo p r) (hi p r)) := by
  intro a ha b hb m
  cases r with
  | cent => exact central_walk p a ha b hb m
  | arc => exact turn_walk p a ha b hb m
  | apex => exact Step.self _
  | top => exact top_walk p a (times_main p ha) b (times_main p hb) m
  | bot => exact bot_walk p a (times_main p ha) b (times_main p hb) m
  | shortT => exact step_rep p 1 (top_walk p a (times_short p ha) b (times_short p hb) m)
  | shortB => exact step_rep p 1 (bot_walk p a (times_short p ha) b (times_short p hb) m)
lemma ordered (r : Road) : Walk (atN p r) (Icc 0 1) :=
  fun _ ha _ hb m => walks p r _ (blend_mem (le p r) ha) _ (blend_mem (le p r) hb)
    (blend_mono (le p r) m)
#print axioms ordered
end Road
end

end DT.Tiles25

