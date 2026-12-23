import Adjacent
open Filter Topology
namespace DT
noncomputable section

def Crosses (p q a b : P) :=
  turn p q a * turn p q b < 0 ∧ turn a b p * turn a b q < 0

theorem Similar.turn_map (g : Similar) (p q z : P) :
    turn (g.f p) (g.f q) (g.f z) = g.k^2*g.a*g.b*turn p q z := by
  simp [turn,Similar.f,flip]
  ring

theorem Similar.transverse (g : Similar) {p q a b : P} (h : Crosses p q a b) :
    Crosses (g.f p) (g.f q) (g.f a) (g.f b) := by
  have na : g.a ≠ 0 := by intro e;have := g.ax;rw [e] at this;norm_num at this
  have nb : g.b ≠ 0 := by intro e;have := g.byy;rw [e] at this;norm_num at this
  have good := sq_pos_of_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 g.pos.ne') na) nb)
  have aux (x y : ℝ) (lt : x*y < 0) :
      g.k^2*g.a*g.b*x*(g.k^2*g.a*g.b*y) < 0 := by
    convert mul_neg_of_pos_of_neg good lt using 1
    ring
  simp only [Crosses,Similar.turn_map]
  exact ⟨aux _ _ h.1,aux _ _ h.2⟩

def Blocked (F : P → P → Prop) (p q : P) :=
  ∃ a b, F a b ∧ Crosses p q a b

variable {T : ℕ → Mesh} {F : P → P → Prop} {p q : P}
theorem repeat_block (g : Similar) (copy : ∀ a b, F a b → F (g.f a) (g.f b))
    (h : Blocked F p q) : Blocked F (g.f p) (g.f q) := by
  obtain ⟨a,b,f,c⟩ := h
  exact ⟨_,_,copy a b f,g.transverse c⟩

theorem block_barrier (mesh : ∀ a b, F a b → ∃ w : ℕ → P,
    Tendsto w atTop (𝓝 b) ∧ ∀ᶠ n in atTop, (T n).edge a (w n))
    (h : Blocked F p q) : Barrier T p q := by
  obtain ⟨a,b,f,x,y⟩ := h
  obtain ⟨w,lim,ed⟩ := mesh a b f
  rcases proper_cut x y with lt|gt
  · exact ⟨_,_,lt,fun _ => a,w,tendsto_const_nhds,lim,ed⟩
  · exact ⟨_,_,gt,w,fun _ => a,lim,tendsto_const_nhds,ed.mono fun n h => (T n).symm h⟩
#print axioms repeat_block
#print axioms block_barrier
end
end DT
