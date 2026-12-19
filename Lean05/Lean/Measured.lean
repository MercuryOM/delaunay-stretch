import Thin
open Real
namespace DT.Ladder
noncomputable section
variable {p q : Sites}

theorem inside_circle (x r a : ℝ) (hr : 0 ≤ r) (ha : 0 ≤ a) (lim : a ≤ π)
    (gate : SplitGate p) (rad : ∀ i, dist (xy x (-r*cos a)) (p i) = r) :
    x-r*sin a < atX p ∧ atX p < x+r*sin a := by
  have strict : dist (xy x (-r*cos a)) (xy (atX p) 0)^2 < r^2 := by
    obtain ⟨t,lo,hi,line⟩ := param (inside_axis gate)
    have ne : p true ≠ p false := by
      intro h
      have := gate.1
      rw [h] at this
      linarith [gate.2]
    rw [line,variance,rad,rad]
    linarith [mul_pos (mul_pos lo (sub_pos.mpr hi)) (pow_pos (dist_pos.mpr ne) 2)]
  rw [dist_eq_norm,norm2] at strict
  simp only [PiLp.sub_apply,xy0,xy1] at strict
  have diff : (x-atX p)^2 < (r*sin a)^2 := by
    linarith [congrArg (fun z : ℝ => r^2*z) (sin_sq_add_cos_sq a)]
  have eq := (sq_lt_sq₀ (abs_nonneg (x-atX p))
    (mul_nonneg hr (sin_nonneg_of_nonneg_of_le_pi ha lim))).mp (by rwa [sq_abs])
  obtain ⟨u,v⟩ := abs_lt.mp eq
  constructor <;> linarith

theorem Tile.bounds (d : Tile) :
    (SplitGate d.src.pt → d.d.leftX < atX d.src.pt ∧ atX d.src.pt < d.d.rightX) ∧
    (SplitGate d.dst.pt → d.d.leftX < atX d.dst.pt ∧ atX d.dst.pt < d.d.rightX) := by
  exact ⟨fun h => inside_circle _ _ _ d.d.hr d.d.ha d.d.bound h d.d.center_start,
    fun h => inside_circle _ _ _ d.d.hr d.d.ha d.d.bound h d.d.center_stop⟩

theorem Tile.rise {t : Tile} (red : Reduced t) : Rising t.src.pt t.dst.pt := by
  intro a b
  have h := t.d.ordered_axis a b
  exact lt_of_le_of_ne h.1 (fun eq => red (h.2 eq))

-- The input still has the real list of projected center coordinates.
inductive Measured : List Step → List ℝ → Sites → Sites → Prop
| one {p q : Sites} (d : DiskData p q) : Measured [d.cost] [d.x] p q
| next {p q r : Sites} {xs : List Step} {cs : List ℝ} (d : DiskData p q) :
    Measured xs cs q r → Measured (d.cost::xs) (d.x::cs) p r

theorem DiskData.ok_step (d : DiskData p q) : ok (toll p) d.cost := by
  have le (i : Bool) : dist (p i) (q i) ≤ d.cost.rail i := by
    rw [d.start,d.stop]
    exact chord_bound _ _ _ _ _ _ d.hr (d.order i) (by linarith [d.lo i,d.hi i,d.width i])
  have h := chord_ok _ _ _ _ _ _ (le true) (le false)
  exact ⟨h.1,fun i => dist_nonneg.trans (le i),h.2.2⟩

theorem get_tape {xs : List Step} {cs : List ℝ} (g : Measured xs cs p q)
    (l : Pair) (gl : Gate l (toll p)) :
    ∃ (ys : List Tile) (z : Gate (finish xs l) (toll q)),
      Tape false ys (portOf p l gl) (portOf q (finish xs l) z) ∧
      ys.map Tile.bill = xs ∧ ys.map (fun t => t.d.x)=cs ∧ ∀ t ∈ ys, Back t := by
  induction g generalizing l with
  | one d =>
    have f := tight l d.cost d.ok_step.1
    let t : Tile := ⟨portOf _ _ gl,portOf _ _ f.1,d,f⟩
    refine ⟨[t],f.1,.single t,rfl,rfl,?_⟩
    intro u h;have eq := List.mem_singleton.mp h;subst u
    exact go_back gl d.ok_step
  | next d _ ih =>
    have f := tight l d.cost d.ok_step.1
    let t : Tile := ⟨portOf _ _ gl,portOf _ _ f.1,d,f⟩
    obtain ⟨ys,hz,h,eq,ranks,back⟩ := ih _ f.1
    refine ⟨t::ys,hz,.cons t (by simp) h,by rw [List.map_cons,eq];rfl,
      by rw [List.map_cons,ranks],?_⟩
    intro z hz'
    rcases List.mem_cons.mp hz' with rfl|mem
    · exact go_back gl d.ok_step
    · exact back z mem
#print axioms get_tape
#print axioms Tile.bounds
end
end DT.Ladder
