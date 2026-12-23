import ShiftPoint
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

open DT.Lean18R

variable {p q z : Sites} {xs ys : List Step} {d : DiskData p q} {e : DiskData q z} {U : ℝ}

def Change {p q z : Sites} (a : DiskData p q) (b : DiskData q z) (x y k u v : ℝ) :=
  ∃ w : Sites, ∃ f : DiskData p w, ∃ g : DiskData w z,
    f.x = x ∧ g.x = y ∧ toll w = k ∧
    f.cost.rail true = a.cost.rail true ∧ g.cost.rail true = b.cost.rail true ∧
    f.cost.rail false = a.cost.rail false-u ∧ g.cost.rail false = b.cost.rail false-v

def Stable {p q z : Sites} (a : DiskData p q) (b : DiskData q z) : Prop :=
  ∀ x y k u v : ℝ → ℝ, ContinuousAt x 0 → ContinuousAt y 0 → ContinuousAt k 0 →
    ContinuousAt u 0 → ContinuousAt v 0 → x 0 = a.x → y 0 = b.x → k 0 = toll q →
    u 0 = 0 → v 0 = 0 →
    (∀ᶠ t in 𝓝 (0:ℝ), Change a b (x t) (y t) (k t) (u t) (v t)) →
    ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ u t + v t

lemma stable_step (s b a c : Step) (u v : ℝ) (p : Pair)
    (ht : ∀ i, advance s p i = p i + s.rail i)
    (room : |advance s p true - advance s p false + u| ≤ a.gate) (net : u+v ≤ 0)
    (ta : a.rail true = s.rail true) (tc : c.rail true = b.rail true)
    (fa : a.rail false = s.rail false-u) (fc : c.rail false = b.rail false-v)
    (eg : c.gate = b.gate) :
    ∀ i, advance b (advance s p) i ≤ advance c (advance a p) i := by
  obtain ⟨l,r⟩ := abs_le.mp room
  have x : advance a p true = advance s p true := by
    change min (p true+a.rail true) (p false+a.rail false+a.gate) = _
    rw [min_eq_left (by linarith [ht true,ht false]),ta,ht]
  have y : advance a p false = advance s p false-u := by
    change min (p false+a.rail false) (p true+a.rail true+a.gate) = _
    rw [min_eq_left (by linarith [ht true,ht false])]
    linarith [ht false]
  have rail (i : Bool) : advance s p i + b.rail i ≤ advance a p i + c.rail i := by
    cases i <;> linarith
  intro i;unfold advance at *
  rw [eg]
  exact min_le_min (rail i) (add_le_add_left (rail (!i)) _)

theorem stable (a : Adj xs ys d e) (w : Worst U (xs++d.cost::e.cost::ys)) (lo : Loose xs d.cost)
    (sp : Signed p) (sz : Signed z) : Stable d e := by
  intro x y k u v cx cy ck cu cv ex ey ek eu ev changes
  obtain ⟨run,mn,gt,bal,mx⟩ := w
  let A := finish xs (flat 0)
  let B := advance d.cost A true - advance d.cost A false
  have room := (show ContinuousAt (fun t => |B+u t|) 0 from
    (continuousAt_const.add cu).abs).eventually_lt ck
      (show |B + u 0| < k 0 by rw [eu,add_zero,ek];exact lo)
  filter_upwards [changes,room,cx.eventually_lt cy (by rw [ex,ey];exact a.lt),
    move_slice a.left still (fun _ => 0) x continuousAt_const cx rfl ex,
    move_slice a.right still y (fun _ => 1) cy continuousAt_const ey rfl] with t ch r lt pre post
  by_contra! net
  obtain ⟨z',f,g,fx,gy,kw,ta,tc,fa,fc⟩ := ch
  simp only [still_g] at pre post
  obtain ⟨cs,m,o⟩ := assemble_two f g (by rw [fx]; exact pre ⟨le_rfl,le_rfl⟩ sp)
    (by rw [fx,gy];exact lt) (by rw [gy];exact post sz ⟨le_rfl,le_rfl⟩)
  have ok := stable_step d.cost e.cost f.cost g.cost (u t) (v t) A (balanced_tight_at run bal)
    (r.le.trans_eq kw.symm) net.le ta tc fa fc rfl
  have more : price (xs++d.cost::e.cost::ys) ≤ price (xs++f.cost::g.cost::ys) := by
    unfold price
    rw [paste,paste]
    exact min_le_min (finish_mono ys ok true) (finish_mono ys ok false)
  have bad := gt.trans_le more
  have strict := minimal_bad_strict mn.1 m o (by simpa using bad)
    (fun L R ss c l => mn.2 L R ss c (by simpa using l))
  have len : (xs++f.cost::g.cost::ys).length = (xs++d.cost::e.cost::ys).length := by simp
  have eq := max_balanced strict (by rw [len];exact mn) bad
    (fun j h hj => (mx j h (hj.trans len)).trans more)
  have back := mx _ strict len
  have chg : total (xs++f.cost::g.cost::ys) = total (xs++d.cost::e.cost::ys) - (u t+v t)/2 := by
    simp [total,ta,tc,fa,fc];ring
  linarith
#print axioms stable

end
end DT.Turn

