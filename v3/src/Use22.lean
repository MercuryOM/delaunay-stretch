import Tensor22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Half22
noncomputable section
variable {U X z w a b t P Q : ℝ} {x : ℝ → ℝ}

open DT.Int22 DT.Path22
lemma in_whole (v : Branch U X x) (h : z ∈ ZDom) :
    ∃ p ∈ whole, useful p z ∧ evalZ p.v z ≤ profile U x z - (1+U*sin z) := by
  have m := Outer21.gap v z h
  have k : evalZ gaplet z = 4/1000 := by norm_num [gaplet,evalZ,SR,S]
  by_cases l : z < -0.83
  · refine ⟨⟨-8790000,-8300000,gaplet⟩,?_,?_,by linarith⟩
    · simp only [whole,List.mem_cons,List.mem_append];tauto
    · norm_num [useful,cover,gridD]
      constructor <;> linarith [h.1]
  by_cases r : 0.51 < z
  · refine ⟨⟨5100000,5920000,gaplet⟩,?_,?_,by linarith⟩
    · simp only [whole,List.mem_cons,List.mem_append];tauto
    · norm_num [useful,cover,gridD]
      constructor <;> linarith [h.2]
  obtain ⟨p,u,a,b,c,_⟩ := tiles v (show z ∈ Icc (-0.83:ℝ) 0.51 from ⟨le_of_not_gt l,le_of_not_gt r⟩)
  refine ⟨⟨100000*p.l,100000*p.r,p.p⟩,?_,?_,c⟩
  · simp only [whole,List.mem_cons,List.mem_append]
    have q := List.mem_map_of_mem (f:=fun t : Tile => (⟨100000*t.l,100000*t.r,t.p⟩:Zone)) u
    tauto
  · norm_num [useful,cover,gridD]; constructor <;>linarith

lemma pen_eq (p : L) (z : ℝ) :
    evalZ (plus p penalty) z = evalZ p z + (38/10)*(-763/1000-z) := by
  rw [scale_eq,scale_eq,e_plus,add_div]
  congr 1
  norm_num [penalty,e,ev,ofZ,SR,S]; ring

lemma enter_in (v : Branch U X x) (h : z ∈ ZDom) :
    ∃ p ∈ inList, useful p z ∧ evalZ p.v z ≤ enter U x z := by
  obtain ⟨p,w,c,g⟩ := in_whole v h
  norm_num [useful,cover,gridD] at c
  by_cases side : p.l < -7630000 ∧ z ≤ -0.763
  · refine ⟨westZ p,List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨w,decide_eq_true side.1⟩)),?_,?_⟩
    · norm_num [westZ,useful,cover,gridD]
      exact ⟨c.1,⟨c.2,by linarith [side.2]⟩⟩
    · change evalZ (plus p.v penalty) z ≤ _
      rw [pen_eq,enter];linarith [le_max_right (0:ℝ) (-763/1000-z)]
  have er : -7630000 < p.r := by
    by_contra! e
    apply side
    have a := Int.cast_le (R:=ℝ) |>.mpr e
    push_cast at a
    have x1 : p.l < p.r := by
      have i : whole.all (fun a => decide (a.l < a.r)) = true := by rfl
      exact of_decide_eq_true (List.all_eq_true.mp i p w)
    exact ⟨lt_of_lt_of_le x1 e, by linarith [c.2]⟩
  have ez : -0.763 ≤ z := by
    by_contra! n
    apply side
    exact ⟨by exact_mod_cast (show (p.l:ℝ) < -7630000 by linarith [c.1]),n.le⟩
  refine ⟨eastZ p,List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr
    ⟨w,decide_eq_true er⟩)),?_,?_⟩
  · norm_num [eastZ,useful,cover,gridD];exact ⟨⟨c.1,by linarith⟩,c.2⟩
  · change evalZ p.v z ≤ _
    unfold enter;linarith [le_max_left (0:ℝ) (-763/1000-z)]

lemma land_out (v : Branch U X x) (h : w ∈ ZOutDom) :
    ∃ q ∈ outList, useful q w ∧ land U x w ≤ evalZ q.v w := by
  obtain ⟨p,u,c,d,_,m⟩ := tiles v (show w ∈ Icc (-0.83:ℝ) 0.51 from
    ⟨by linarith [h.1],by linarith [h.2]⟩)
  refine ⟨other p,List.mem_map_of_mem u,?_,?_⟩
  · norm_num [other,useful,cover,gridD]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [h.1,h.2]
  · change land U x w ≤ evalZ p.q w
    unfold land;linarith

def TableOK : Prop := ∀ p ∈ inList, ∀ q ∈ outList, pairOK p q
theorem of_table (v : Branch U X x) (h : TableOK) : Major U x := by
  intro z m w n d t a
  obtain ⟨p,fp,u,b⟩ := enter_in v m
  obtain ⟨q,fq,j,c⟩ := land_out v n
  have s := h p fp q fq z w u j ⟨d,t,a⟩
  have y := all_ok_true
  simp only [all_ok,Bool.and_eq_true] at y
  have hi : ((z+w)/2)^2 < 0.417 := by
    have g : |(z+w)/2| ≤ 0.645 := abs_le.mpr ⟨by linarith,by linarith⟩
    nlinarith [sq_abs ((z+w)/2), abs_nonneg ((z+w)/2)]
  have np := positivity_on y.1.1.1.2 (sq_nonneg _) hi
  have nq := positivity_on y.1.1.2 (sq_nonneg _) hi
  rw [e_minus,e_c] at nq
  rw [scale_eq] at b c
  have t1 := div_le_div_of_nonneg_right s SR_pos.le
  rw [mul_div_assoc,mul_div_assoc] at t1
  exact (mul_le_mul_of_nonneg_left c np).trans (t1.trans (mul_le_mul_of_nonneg_left b
    (by push_cast at nq; linarith only [nq])))
#print axioms of_table
end
end DT.Half22
