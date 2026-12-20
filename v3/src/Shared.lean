import AllMax
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

def still : Motion := ⟨fun _ => 0,fun _ => (0,0),rfl,rfl,continuousAt_const,continuousAt_const⟩

lemma still_g (p : Sites) (t : ℝ) : still.g t p = p := by
  funext i; simp [Motion.g,act,still,rigidCS]


def around (o : V) : Motion := orbit still o (-1)
lemma around_g (o : V) (p : Sites) (t : ℝ) :
    (around o).g t p = spin o (-t) p := by
  unfold around
  rw [← orbit_g,still_g,div_neg,div_one]

lemma cancel_spin (o : V) (p : Sites) (t : ℝ) :
    (around o).g t (spin o (-(-t)) p) = p := by
  rw [around_g,neg_neg]
  funext i
  have a : rotAround o (-t) (rotAround o t (ofP (p i))) = ofP (p i) := by
    simp only [rotAround,rot2,cos_neg,sin_neg]
    apply Prod.ext <;> dsimp
    · linear_combination ((ofP (p i)).1-o.1)*Real.sin_sq_add_cos_sq t
    · linear_combination ((ofP (p i)).2-o.2)*Real.sin_sq_add_cos_sq t
  simp only [spin,ofP_toP,a,toP_ofP]

variable {p q z : Sites} {xs ys : List Step} {d : DiskData p q} {e : DiskData q z}
lemma split_signed {p : Sites} (h : SplitGate p) : Signed p := ⟨h.1.le,h.2.le⟩

def swingX (e : DiskData q z) (t : ℝ) := ((around (ofP (q true))).f t (oAt e (-t))).1

lemma swing_cont (h : Touch e) :
    ContinuousAt (fun t => (around (ofP (q true))).f t (oAt e (-t))) 0 := by
  let m := around (ofP (q true))
  have a := m.ac
  have v := m.vc
  have c : ContinuousAt (fun t => oAt e (-t)) 0 :=
    (show ContinuousAt (oAt e) (-(0:ℝ)) by rw [neg_zero];exact h.oc).comp continuousAt_id.neg
  change ContinuousAt (fun t => m.f t (oAt e (-t))) 0
  unfold Motion.f rigidCS
  fun_prop

lemma back_disk (h : Touch e) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∃ b : DiskData (spin (ofP (q true)) (-t) q) z,
      b.x = swingX e t ∧ b.cost = trimArc e.cost false (dropAt e (-t)) := by
  let m := around (ofP (q true))
  have neg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) :=
    by simpa using (show ContinuousAt (fun t : ℝ => -t) 0 by fun_prop).tendsto
  have c : ContinuousAt (fun t => radiusAt e (-t)) 0 :=
    (show ContinuousAt (radiusAt e) (-(0:ℝ)) by rw [neg_zero];exact h.rcont).comp continuousAt_id.neg
  have u i : ContinuousAt (fun t => uAt e (-t) i) 0 :=
    (show ContinuousAt (fun t => uAt e t i) (-(0:ℝ)) by rw [neg_zero];exact h.uc i).comp continuousAt_id.neg
  have v i : ContinuousAt (fun t => vAt e (-t) i) 0 :=
    (show ContinuousAt (fun t => vAt e t i) (-(0:ℝ)) by rw [neg_zero];exact h.vc i).comp continuousAt_id.neg
  have raw := good_raw e h.g
  have cut := (swing_cont h).snd.abs.eventually_lt c
    (show |(m.f 0 (oAt e (-0))).2| < radiusAt e (-0) by
      rw [neg_zero,Motion.base,h.oo,h.rad0];exact raw.cut)
  filter_upwards [neg.eventually h.raw_ev,m.sign h.hp,cut,
    shift_inner (w:=fun t => uAt e (-t)) m (by simp only [neg_zero,h.uu];exact raw.left) u,
    shift_inner (w:=fun t => vAt e (-t)) m (by simp only [neg_zero,h.vv];exact raw.right) v] with t a sg ct l r
  have sk : Signed (m.g t (spin (ofP (q true)) (-(-t)) z)) := by
    unfold m;rw [cancel_spin];exact split_signed h.hq
  obtain ⟨b,bx,bc⟩ := lift_disk m t a.hr a.ord a.src a.dst ct l r sg sk (h.bill (-t)) (toll_spin _ _ _).symm
  have all : ∃ b : DiskData (m.g t q) (m.g t (spin (ofP (q true)) (-(-t)) z)),
      b.x = swingX e t ∧ b.cost = trimArc e.cost false (dropAt e (-t)) := ⟨b,bx,bc⟩
  unfold m at all
  rw [cancel_spin,around_g] at all
  exact all

lemma front_disk (h : Touch d) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∃ a : DiskData p (spin (ofP (q true)) (-t) q),
      a.x = (oAt d t).1 ∧ a.cost = trimArc d.cost false (dropAt d t) := by
  have eq := upper_site_eq_of_rail_zero d h.g h.ht
  filter_upwards [h.raw_ev,(around (ofP (q true))).sign h.hq] with t raw sg
  rw [around_g] at sg
  rw [← eq] at raw
  obtain ⟨a,ax,ar,au,av⟩ := raw_disk raw (split_signed h.hp) sg
  refine ⟨a,ax,congrArg₂ Step.mk ?_ ?_⟩
  · funext i
    change a.r*(a.v i-a.u i) = _
    rw [ar,av,au]; exact (h.bill t i).symm
  · exact toll_spin _ _ _

def bothTrim (xs : List Step) (a b : Step) (ys : List Step) (u v : ℝ) :=
  xs ++ trimArc a false u :: trimArc b false v :: ys

theorem same_measured (adj : Adj xs ys d e) (a : Touch d) (b : Touch e) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∃ cs, Measured (bothTrim xs d.cost e.cost ys (dropAt d t) (dropAt e (-t)))
      cs (pole 0) (pole 1) ∧ cs.Pairwise (· ≤ ·) := by
  have x0 : (oAt d 0).1 = d.x := by rw [a.oo];rfl
  have y0 : swingX e 0 = e.x := by unfold swingX;rw [neg_zero,Motion.base,b.oo];rfl
  have y : ContinuousAt (swingX e) 0 := (swing_cont b).fst
  filter_upwards [front_disk a,back_disk b,
    a.oc.fst.eventually_lt y (show (oAt d 0).1 < swingX e 0 by rw [x0,y0];exact adj.lt),
    move_slice adj.left still (fun _ => 0) (fun t => (oAt d t).1) continuousAt_const a.oc.fst rfl x0,
    move_slice adj.right still (swingX e) (fun _ => 1) y continuousAt_const y0 rfl] with t l r lt pre post
  obtain ⟨d',dx,dc⟩ := l
  obtain ⟨e',ex,ec⟩ := r
  simp only [still_g] at pre post
  unfold bothTrim
  rw [← dc,← ec]
  exact assemble_two d' e' (by rw [dx]; exact pre ⟨le_rfl,le_rfl⟩ (split_signed a.hp))
    (by rw [dx,ex];exact lt) (by rw [ex]; exact post (split_signed b.hq) ⟨le_rfl,le_rfl⟩)
#print axioms same_measured

end
end DT.Turn

