import NoMixed
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

def backward (p : Sites) : Sites := fun i => xy (-(p i 0)) (p i 1)
lemma rev_rev (p : Sites) : backward (backward p) = p := by
  funext i; apply PiLp.ext; intro j; fin_cases j <;> simp [backward]

lemma toll_back (p : Sites) : toll (backward p) = toll p := by
  unfold toll
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_eq_norm,dist_eq_norm,DT.norm2,DT.norm2]
  simp only [backward,PiLp.sub_apply,xy0,xy1];ring

variable {p q z : Sites}
def reverseD (d : DiskData p q) : DiskData (backward q) (backward p) where
  x := -d.x
  r := d.r
  a := d.a
  hr := d.hr
  ha := d.ha
  bound := d.bound
  u i := -d.v i
  v i := -d.u i
  lo i := neg_le_neg (d.hi i)
  hi i := by linarith [d.lo i]
  order i := neg_le_neg (d.order i)
  start i := by simp [backward,d.stop,xyArc];ring
  stop i := by simp [backward,d.start,xyArc];ring

@[simp] lemma reverse_rail (d : DiskData p q) (i : Bool) :
    (reverseD d).cost.rail i = d.cost.rail i := by simp only [DiskData.cost,reverseD];ring

lemma back_change {a : DiskData p q} {b : DiskData q z} {x y k u v : ℝ}
    (h : Change (reverseD b) (reverseD a) x y k u v) :
    Change a b (-y) (-x) k v u := by
  obtain ⟨w,f,g,fx,gy,kw,ta,tb,fa,fb⟩ := h
  have gen : ∃ w' : Sites, ∃ f' : DiskData (backward (backward p)) w',
      ∃ g' : DiskData w' (backward (backward z)),
      f'.x = -y ∧ g'.x = -x ∧ toll w' = k ∧
      f'.cost.rail true = a.cost.rail true ∧ g'.cost.rail true = b.cost.rail true ∧
      f'.cost.rail false = a.cost.rail false-v ∧ g'.cost.rail false = b.cost.rail false-u := by
    refine ⟨_,reverseD g,reverseD f,congrArg Neg.neg gy,congrArg Neg.neg fx,
      (toll_back w).trans kw,?_,?_,?_,?_⟩ <;> simp_all only [reverse_rail]
  rw [rev_rev,rev_rev] at gen
  exact gen

theorem reverse_stable {a : DiskData p q} {b : DiskData q z} (s : Stable a b) :
    Stable (reverseD b) (reverseD a) := by
  intro x y k u v cx cy ck cu cv ex ey ek eu ev h
  have e := s (fun t => -y t) (fun t => -x t) k v u cy.neg cx.neg ck cv cu
    (by simp [ey,reverseD]) (by simp [ex,reverseD]) (ek.trans (toll_back q)) ev eu
    (h.mono fun _ t => back_change t)
  exact e.mono fun _ a => by rw [add_comm];exact a
#print axioms reverse_stable

end
end DT.Turn

