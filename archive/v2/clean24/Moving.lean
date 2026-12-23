import Part
import Lean18C
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

def tilt (a : ℝ) (u : Pair) : Pair := fun i => u i + if i then -a else a

lemma point_turn (o t : V) (r a u : ℝ) (i : Bool) :
    rigidCS (cos a) (sin a) t (point o r i u) =
    point (rigidCS (cos a) (sin a) t o) r i (u + if i then -a else a) := by
  cases i <;> simp [point,rigidCS,sin_add,cos_add,sin_sub,cos_sub] <;> constructor <;> ring

theorem toll_act (p : Sites) (a : ℝ) (t : V) : toll (act a t p) = toll p := by
  unfold toll act
  rw [dist_toP,dist2_rigidCS (cos_sq_add_sin_sq a),← dist_toP,toP_ofP,toP_ofP]

theorem toll_spin (p : Sites) (o : V) (a : ℝ) : toll (spin o a p) = toll p := by
  unfold toll spin
  rw [dist_toP,dist2_rotAround,← dist_toP,toP_ofP,toP_ofP]

def Inner (w : Pair) := ∀ i, w i ∈ Set.Ioo (-π) π

theorem shift_inner {w : ℝ → Pair} (m : Motion) (h : Inner (w 0))
    (hw : ∀ i, ContinuousAt (fun t => w t i) 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), Inner (tilt (m.θ t) (w t)) := by
  unfold Inner
  rw [Filter.eventually_all]
  intro i
  have ct : ContinuousAt (fun t => tilt (m.θ t) (w t) i) 0 :=
    (hw i).add (by cases i; exact m.ac; exact m.ac.neg)
  exact ct.eventually (isOpen_Ioo.mem_nhds (by simpa [tilt,m.a0] using h i))

theorem lift_disk {p q : Sites} {o : V} {r : ℝ} {u v : Pair} {s : Step}
    (m : Motion) (t : ℝ)
    (hr : 0 < r) (ho : ∀ i, u i ≤ v i)
    (ps : ∀ i, ofP (p i) = point o r i (u i)) (qs : ∀ i, ofP (q i) = point o r i (v i))
    (hx : |(m.f t o).2| < r)
    (hl : Inner (tilt (m.θ t) u)) (hh : Inner (tilt (m.θ t) v))
    (hp : Signed (m.g t p)) (hq : Signed (m.g t q))
    (fee : charge s r u v) (gate : s.gate = toll q) :
    ∃ d : DiskData (m.g t p) (m.g t q), d.x = (m.f t o).1 ∧ d.cost = s := by
  have a : Raw (m.g t p) (m.g t q) (m.f t o) r (tilt (m.θ t) u) (tilt (m.θ t) v) :=
    ⟨hr,hx,hl,hh,fun i => add_le_add_left (ho i) _,
      fun i => by simp only [Motion.g,act,ofP_toP,ps,point_turn]; rfl,
      fun i => by simp only [Motion.g,act,ofP_toP,qs,point_turn]; rfl⟩
  obtain ⟨d,dx,dr,du,dv⟩ := raw_disk a hp hq
  refine ⟨d,dx,?_⟩
  have eq : d.cost.rail = s.rail := by
    funext i
    rw [fee i]
    simp [DiskData.cost,dr,du,dv,tilt]
  have eg : d.cost.gate = s.gate := (toll_act q _ _).trans gate.symm
  exact congrArg₂ Step.mk eq eg

theorem move_slice {l r : ℝ} {p q : Sites} {ss : List Step}
    (h : Slice l r p ss q) (m : Motion) (a b : ℝ → ℝ)
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0) (al : a 0 = l) (br : b 0 = r) :
    ∀ᶠ t in 𝓝 (0:ℝ), Signed (m.g t p) → Signed (m.g t q) →
      Part (a t) (b t) (m.g t p) ss (m.g t q) := by
  induction h generalizing a with
  | nil lt =>
    filter_upwards [ha.eventually_lt hb (by rwa [al,br])] with t ht using fun _ _ => .nil ht
  | @cons l r p q z ss d ok lt endq rest ih =>
    have u := good_raw d ok
    have X := (m.cont (center d)).fst
    have e : (m.f 0 (center d)).1 = d.x := by rw [Motion.base];rfl
    have aux : ∀ᶠ t in 𝓝 (0:ℝ), Signed (m.g t z) → Signed (m.g t q) := by
      by_cases hnil : ss = []
      · subst ss; cases rest; exact Eventually.of_forall fun _ k => k
      · exact (m.sign (endq hnil)).mono fun _ k _ => k
    filter_upwards [aux,ih (fun t => (m.f t (center d)).1) X e br,
      ha.eventually_lt X (show a 0 < (m.f 0 (center d)).1 by rw [al,e];exact lt),
      (m.cont (center d)).snd.abs.eventually (gt_mem_nhds (show |(m.f 0 (center d)).2| < d.r by rw [Motion.base];exact u.cut)),
      shift_inner (w:=fun _ => d.u) m u.left (fun _ => continuousAt_const),
      shift_inner (w:=fun _ => d.v) m u.right (fun _ => continuousAt_const)] with t sg tail low cut hl hh
    intro hp hz
    obtain ⟨d',dx,co⟩ := lift_disk (s:=d.cost) m t u.hr u.ord u.src u.dst cut hl hh hp (sg hz) (fun _ => rfl) rfl
    rw [← co]
    exact .cons d' (by rw [dx];exact low) (by rw [dx];exact tail (sg hz) hz)

end
end DT.Turn

