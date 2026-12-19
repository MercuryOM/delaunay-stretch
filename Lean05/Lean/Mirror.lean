import Spoke
namespace DT
noncomputable section
theorem Similar.inc_map (g : Similar) (p q a b : P) :
    inc (g.f p) (g.f q) (g.f a) (g.f b) = g.k^4*g.a*g.b*inc p q a b := by
  rw [translated_inc,translated_inc p]
  simp only [← dist_eq_norm,Similar.turn_map,Similar.scale]
  ring

theorem Similar.copy_four (g : Similar) {A B : Set P} {p q : P}
    (sub : ∀ z ∈ A, g.f z ∈ B) (h : Four A p q) : Four B (g.f p) (g.f q) := by
  obtain ⟨a,ha,b,hb,x,y,z⟩ := h
  have na : g.a ≠ 0 := by intro e;have := g.ax;rw [e] at this;norm_num at this
  have nb : g.b ≠ 0 := by intro e;have := g.byy;rw [e] at this;norm_num at this
  have hp := g.pos
  rcases lt_or_gt_of_ne (mul_ne_zero na nb) with neg|pos
  · refine ⟨_,sub b hb,_,sub a ha,?_,?_,?_⟩
    · rw [g.turn_map,mul_assoc (g.k^2)]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) neg) y
    · rw [g.turn_map,mul_assoc (g.k^2)]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) neg) x
    · have flip : inc p q b a = -inc p q a b := by unfold inc turn;ring
      rw [g.inc_map,flip,mul_assoc (g.k^4)]
      exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) neg) (neg_pos.mpr z)
  · refine ⟨_,sub a ha,_,sub b hb,?_,?_,?_⟩
    · rw [g.turn_map,mul_assoc (g.k^2)]
      exact mul_pos (mul_pos (by positivity) pos) x
    · rw [g.turn_map,mul_assoc (g.k^2)]
      exact mul_neg_of_pos_of_neg (mul_pos (by positivity) pos) y
    · rw [g.inc_map,mul_assoc (g.k^4)]
      exact mul_neg_of_pos_of_neg (mul_pos (by positivity) pos) z

theorem copy_certificate (g : Similar) {A B : Set P} {F G : P → P → Prop} {p q : P}
    (sub : ∀ z ∈ A, g.f z ∈ B) (copy : ∀ a b, F a b → G (g.f a) (g.f b))
    (h : Four A q p ∨ Blocked F p q) :
    Four B (g.f q) (g.f p) ∨ Blocked G (g.f p) (g.f q) := by
  rcases h with lt|⟨a,b,f,c⟩
  · exact .inl (g.copy_four sub lt)
  · exact .inr ⟨_,_,copy a b f,g.transverse c⟩
#print axioms copy_certificate
end
end DT
