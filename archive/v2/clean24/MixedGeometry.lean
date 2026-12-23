import MixedCalc
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

def av (u : Pair) := (u true+u false)/2
def th (u : Pair) := (u false-u true)/2
def sideAng {q z : Sites} (e : DiskData q z) := π/2 - av e.u
def moveIn (u : Pair) (t : ℝ) : Pair := fun i => if i then u true else u false+2*t

lemma chord_id {q : Sites} {o : V} {r k : ℝ} {u : Pair}
    (g : ∀ i, ofP (q i) = point o r i (u i)) (e : r*cos (av u) = k) :
    q false 0-q true 0 = 2*k*sin (th u) ∧
    q false 1-q true 1 = -2*k*cos (th u) ∧
    (q true 0+q false 0)/2 = o.1+r*sin (av u)*cos (th u) := by
  have x i : q i 0 = o.1+r*sin (u i) := congrArg Prod.fst (g i)
  have y i : q i 1 = o.2 + (if i then 1 else -1)*r*cos (u i) := congrArg Prod.snd (g i)
  rw [← e,x,x,y,y]
  unfold av th
  have a := sin_sub_sin (u false) (u true)
  have b := cos_add_cos (u false) (u true)
  have c := sin_add_sin (u false) (u true)
  rw [add_comm (u false)] at a b c
  simp only [Bool.false_eq_true,ite_false,ite_true]
  refine ⟨?_,?_,?_⟩
  · linear_combination r*a
  · linear_combination -r*b
  · linear_combination r/2*c

variable {p q z : Sites} {d : DiskData p q} {e : DiskData q z}
structure Mixed {p q z : Sites} (d : DiskData p q) (e : DiskData q z) : Prop where
  a : Touch d
  b : Good e
  lt : d.x < e.x
  reg : Regular e.cost

namespace Mixed
variable (h : Mixed d e)
include h
lemma k_eq : e.r * cos (av e.u) = toll q / 2 := by
  have u := xyArc_chord_half (x:=e.x) h.b.1 (start_upper_abs_lt e h.b h.a.hq) (start_lower_abs_lt e h.b h.a.hq)
  unfold toll;rw [e.start true,e.start false];exact u.symm

lemma k_sin : e.r * sin (sideAng e) = toll q / 2 := by
  rw [sideAng,sin_pi_div_two_sub];exact h.k_eq

lemma k_left : d.r * cos (av d.v) = toll q / 2 := by
  have u := rGeom_mul_sin_a (half_toll_pos_of_splitGate h.a.hp) (half_toll_pos_of_splitGate h.a.hq)
    h.a.angles.1 h.a.angles.2
  unfold midAng at u
  rw [← upper_contact_r_eq_rGeom d h.a.hp h.a.hq h.a.g h.a.ht h.a.hb,
    upper_contact_aGeom_eq d h.a.hp h.a.hq h.a.g h.a.ht h.a.hb,sin_pi_div_two_sub] at u
  rw [av,upper_angle_eq_of_rail_zero d h.a.g h.a.ht];exact u

lemma aligned : sin (th d.v) = sin (th e.u) ∧ cos (th d.v) = cos (th e.u) := by
  obtain ⟨a,b,_⟩ := chord_id (good_raw d h.a.g).dst h.k_left
  obtain ⟨c,f,_⟩ := chord_id (good_raw e h.b).src h.k_eq
  have pos := half_toll_pos_of_splitGate h.a.hq
  exact ⟨mul_left_cancel₀ (by positivity : 2*(toll q/2) ≠ 0) (a.symm.trans c),
    mul_left_cancel₀ (by linarith : -2*(toll q/2) ≠ 0) (b.symm.trans f)⟩

lemma sep :
    0 < d.r*cos (aGeom (toll p/2) (toll q/2) (midAng d)) - e.r*cos (sideAng e) := by
  obtain ⟨_,b,f⟩ := chord_id (good_raw d h.a.g).dst h.k_left
  obtain ⟨_,_,g⟩ := chord_id (good_raw e h.b).src h.k_eq
  have c : 0 < cos (th d.v) := by
    by_contra! ne
    have n := mul_nonneg_of_nonpos_of_nonpos (by linarith [half_toll_pos_of_splitGate h.a.hq] : -2*(toll q/2) ≤ 0) ne
    linarith [h.a.hq.1,h.a.hq.2]
  rw [← h.aligned.2] at g
  change _ = d.x+_ at f
  change _ = e.x+_ at g
  have a : aGeom (toll p/2) (toll q/2) (midAng d) = π/2-av d.v := by
    rw [av,upper_angle_eq_of_rail_zero d h.a.g h.a.ht]
    exact upper_contact_aGeom_eq d h.a.hp h.a.hq h.a.g h.a.ht h.a.hb
  rw [a,cos_pi_div_two_sub,sideAng,cos_pi_div_two_sub]
  apply pos_of_mul_pos_left _ c.le
  linarith [h.lt]

end Mixed

def heightK (e : DiskData q z) (t : ℝ) := e.r*sin (sideAng e-t)
def gateM (e : DiskData q z) (t : ℝ) : Sites :=
  fun i => toP (point (center e) e.r i (moveIn e.u t i))

lemma moved_point (e : DiskData q z) (t : ℝ) :
    ∀ i, ofP (gateM e t i) = point (center e) e.r i (moveIn e.u t i) := fun _ => rfl
lemma moved_k (e : DiskData q z) (t : ℝ) :
    e.r*cos (av (moveIn e.u t)) = heightK e t := by
  have a : av (moveIn e.u t) = av e.u + t := by simp [moveIn,av];ring
  rw [a,heightK,sideAng,show π/2-av e.u-t = π/2-(av e.u+t) by ring,sin_pi_div_two_sub]


end
end DT.Turn

