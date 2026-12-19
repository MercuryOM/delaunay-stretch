import Tape
open Real
namespace DT.Ladder
noncomputable section

def restore (a b : Tile) (mid : List Tile) :=
  extend ((a::(mid++[b])).map Tile.bill) a.cell.a b.cell.c

variable {xs : List Tile} {p q : Port} {i j : Bool} {U : ℝ}

theorem port_pad {p : Port} (j : Bool) (u : Pair)
    (h : ∀ k, dist (p.pt j) (p.pt k) ≤ u k) : Pad j p.g u := by
  constructor
  · exact dist_nonneg.trans (h j)
  · cases j
    · simpa [Port.g,dist_comm] using h true
    · exact h false

theorem lift_block (chain : Tape true xs p q) (two : 2 ≤ xs.length)
    (l : Mark p i) (r : Mark q j) (bad : Excess U p q i j) :
    ∃ (a b : Tile) (mid : List Tile), xs = a :: (mid ++ [b]) ∧
      U*(b.cell.R 0-a.cell.L 0) < price (restore a b mid) := by
  obtain ⟨a,b,w,eq,src,dst,L,R⟩ := ends_of_tape chain two l r
  subst p;subst q;subst xs
  have left := port_pad (p:=a.src) i a.cell.a (by
    intro k;rw [L]; exact a.cell.lead k)
  have right := port_pad (p:=b.dst) j b.cell.c (by
    intro k;rw [R];exact b.cell.trail k)
  have le := pad_transfer chain.forget.run a.src.gate b.dst.gate left right
  refine ⟨a,b,w,rfl,?_⟩
  unfold Excess at bad
  rw [L,R] at bad
  apply (bad.trans_le le).trans_le
  apply padded_bound
  · simp
  · intro s mem
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem
    exact dist_nonneg

-- If there is any internal axial contact we get a strictly shorter sublist.
theorem axial_descent (hu : π/2 ≤ U) (chain : Tape false xs p q)
    (l : Mark p i) (r : Mark q j) (bad : Excess U p q i j)
    (touch : ¬ Tape true xs p q) :
    ∃ (a b : Tile) (mid : List Tile),
      (a::(mid++[b])) <:+: xs ∧ (restore a b mid).length < xs.length ∧
      Tape true (a::(mid++[b])) a.src b.dst ∧
      U*(b.cell.R 0-a.cell.L 0) < price (restore a b mid) := by
  obtain ⟨f,g,m,k,eq,hf,hg,mark⟩ := (splitTape chain).resolve_left touch
  have A := List.length_pos_iff.mpr hf.ne
  have B := List.length_pos_iff.mpr hg.ne
  have member : ∃ (ys : List Tile) (u v : Port) (x y : Bool),
      ys <:+: xs ∧ ys.length < xs.length ∧ 2 ≤ ys.length ∧ Tape true ys u v ∧
      Mark u x ∧ Mark v y ∧ Excess U u v x y := by
    rw [eq]
    by_cases h : Excess U p m i k
    · obtain ⟨ys,u,v,x,y,sub,rest⟩ := isolate hu hf l mark h
      exact ⟨ys,u,v,x,y,sub.trans List.infix_append_left,
        by rw [List.length_append];have := sub.length_le;omega,rest⟩
    · obtain ⟨ys,u,v,x,y,sub,rest⟩ := isolate hu hg mark r (by unfold Excess at *;linarith)
      exact ⟨ys,u,v,x,y,sub.trans List.infix_append_right,
        by rw [List.length_append];have := sub.length_le;omega,rest⟩
  obtain ⟨ys,u,v,x,y,sub,len,two,strict,m1,m2,ex⟩ := member
  obtain ⟨a,b,w,e,fail⟩ := lift_block strict two m1 m2 ex
  subst ys
  have ends {a b : Tile} {mid : List Tile} {u v : Port}
      (t : Tape true (a::(mid++[b])) u v) : u=a.src ∧ v=b.dst := by
    have front {z : Tile} {rest : List Tile} {u v : Port} (h : Tape true (z::rest) u v) :
        u=z.src := by cases h <;> rfl
    refine ⟨front t,?_⟩
    have last {w : List Tile} {u v : Port} (h : Tape true w u v) :
        w.getLast?.map Tile.dst = some v := by
      induction h with
      | single => simp
      | cons d _ tail ih =>
        rw [List.getLast?_cons_of_ne_nil tail.ne]
        exact ih
    have h := last t
    rw [List.getLast?_cons_of_ne_nil (by simp),List.getLast?_concat] at h
    exact (Option.some.inj h).symm
  obtain ⟨rfl,rfl⟩ := ends strict
  exact ⟨a,b,w,sub,by simpa only [restore,extend_length,List.length_map] using len,strict,fail⟩
#print axioms axial_descent
end
end DT.Ladder
