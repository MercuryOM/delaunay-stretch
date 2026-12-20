import Block25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

def Step (x y : Site) := dist x.1 y.1 ≤ y.2-x.2
variable {a b x y c d : Site}
lemma Step.le (e : Step a x) : a.2 ≤ x.2 := sub_nonneg.mp (dist_nonneg.trans e)
lemma Step.trans (u : Step a x) (v : Step x b) : Step a b := by
  unfold Step at *
  linarith [dist_triangle a.1 x.1 b.1]
lemma Step.self (x : Site) : Step x x := by simp [Step]
lemma Step.coord (e : Step a x) (i : Fin 2) :
    |a.1 i-x.1 i| ≤ x.2-a.2 := by
  have h : |a.1 i-x.1 i| ≤ dist a.1 x.1 := by
    rw [dist_eq_norm]; exact PiLp.norm_apply_le (a.1 - x.1) i
  exact h.trans e
lemma Step.bound (u : Step a x) (v : Step y b) (h : b.2-a.2 ≤ dist a.1 b.1) :
    y.2-x.2 ≤ dist x.1 y.1 := by
  unfold Step at *
  linarith [dist_triangle a.1 x.1 b.1,dist_triangle x.1 y.1 b.1]

def bridge (u v : Iv) (r : ℤ) : Iv :=
  ((u.add v).add ⟨-r,r⟩).divPosNat 2
def midBox (a b : Lean23N.Box) : Lean23N.Box :=
  let r := b.2.2.hi - a.2.2.lo
  (bridge a.1 b.1 r,bridge a.2.1 b.2.1 r,⟨a.2.2.lo,b.2.2.hi⟩)

lemma coord_mem {r : ℤ} (z : b.2-a.2 ≤ (r:ℝ)/SR) (u : Step a x) (v : Step x b)
    {C D : Iv} {i : Fin 2} (h : C.mem (a.1 i)) (k : D.mem (b.1 i)) :
    (bridge C D r).mem (x.1 i) := by
  have l := abs_le.mp (u.coord i)
  have m := abs_le.mp (v.coord i)
  have h₀ : Iv.mem ⟨-r,r⟩ (2*x.1 i-(a.1 i+b.1 i)) := by
    simp only [Iv.mem,Int.cast_neg,neg_div]
    constructor <;> linarith only [z,l.1,l.2,m.1,m.2]
  have g := Iv.mem_divPosNat (by decide : 0 < 2) (Iv.mem_add (Iv.mem_add h k) h₀)
  convert g using 1
  · rfl
  · push_cast;ring

structure Span where
  left : Lean23N.Box
  right : Lean23N.Box
  body : Lean23N.Box
def Span.mem (s : Span) (x : Site) :=
  s.body.mem x ∧ ∃ a b : Site, s.left.mem a ∧ s.right.mem b ∧ Step a x ∧ Step x b
def pack (a b : Lean23N.Box) : Span := ⟨a,b,midBox a b⟩
def stow (a : Lean23N.Box) : Span := ⟨a,a,a⟩
lemma pack_ok {A B : Lean23N.Box} (h : A.mem a) (k : B.mem b) (u : Step a x) (v : Step x b) :
    (pack A B).mem x := by
  have r : b.2-a.2 ≤ ((B.2.2.hi-A.2.2.lo:ℤ):ℝ)/SR := by
    rw [Int.cast_sub,sub_div];exact sub_le_sub k.2.2.2 h.2.2.1
  exact ⟨⟨coord_mem r u v h.1 k.1,coord_mem r u v h.2.1 k.2.1,
    h.2.2.1.trans u.le,v.le.trans k.2.2.2⟩,a,b,h,k,u,v⟩
lemma stow_ok {A : Lean23N.Box} (h : A.mem x) : (stow A).mem x :=
  ⟨h,x,x,h,h,Step.self _,Step.self _⟩

def way (a b : Lean23N.Box) := decide (b.2.2.hi ≤ a.2.2.lo) || checkDistZ a b
def gap (A B : Span) := way A.left B.right && way B.left A.right
lemma way_ok {A B : Lean23N.Box} (r : way A B = true) (a : A.mem x) (b : B.mem y) :
    y.2-x.2 ≤ dist x.1 y.1 := by
  simp only [way,Bool.or_eq_true,decide_eq_true_eq] at r
  rcases r with h|h
  · have k : (B.2.2.hi:ℝ)/SR ≤ A.2.2.lo/SR :=
      div_le_div_of_nonneg_right (by exact_mod_cast h) SR_pos.le
    exact (sub_nonpos.mpr (b.2.2.2.trans (k.trans a.2.2.1))).trans dist_nonneg
  exact (abs_le.mp (checkDistZ_sound h a b)).2

lemma gap_ok {A B : Span} (r : gap A B = true) (h : A.mem x) (k : B.mem y) :
    |y.2-x.2| ≤ dist x.1 y.1 := by
  obtain ⟨_,a,b,ha,hb,l,t⟩ := h
  obtain ⟨_,c,d,hc,hd,m,n⟩ := k
  obtain ⟨i,j⟩ := Bool.and_eq_true_iff.mp r
  have f := Step.bound m t (way_ok j hc hb)
  rw [dist_comm] at f
  exact abs_le.mpr ⟨by linarith only [f],Step.bound l n (way_ok i ha hd)⟩
#print axioms pack_ok
#print axioms gap_ok

end DT.Tiles25

