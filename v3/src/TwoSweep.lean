import DoubleFrame
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

open DT.Lean18R
lemma follow {x y : ℝ} {p q : Sites} {xs : List Step} (h : Slice x y p xs q)
    (m : Motion) (sp : xs ≠ [] → SplitGate p) :
    ∀ᶠ t in 𝓝 (0:ℝ), Signed (m.g t q) → Signed (m.g t p) := by
  by_cases ne : xs = []
  · subst xs;cases h; exact Eventually.of_forall fun _ a => a
  exact (m.sign (sp ne)).mono fun _ a _ => a

lemma precede {x y : ℝ} {p q : Sites} {xs : List Step} (h : Slice x y p xs q)
    (m : Motion) (sq : xs ≠ [] → SplitGate q) :
    ∀ᶠ t in 𝓝 (0:ℝ), Signed (m.g t p) → Signed (m.g t q) := by
  by_cases ne : xs = []
  · subst xs;cases h; exact Eventually.of_forall fun _ a => a
  exact (m.sign (sq ne)).mono fun _ a _ => a

lemma tilt0 (u : Pair) : tilt 0 u = u := by funext i; simp [tilt]
lemma tilt_cont (u : Pair) (r : ℝ) (i : Bool) :
    ContinuousAt (fun t => tilt (t/r) u i) 0 := by cases i <;> simp [tilt] <;> fun_prop

variable {p q z : Sites} {xs ys : List Step} {a : DiskData p q} {b : DiskData q z}
structure Adj (xs ys : List Step) {p q z : Sites} (a : DiskData p q) (b : DiskData q z) : Prop where
  ga : Good a
  gb : Good b
  left : Slice 0 a.x (pole 0) xs p
  right : Slice b.x 1 z ys (pole 1)
  lt : a.x < b.x
  sp : xs ≠ [] → SplitGate p
  sq : SplitGate q
  sz : ys ≠ [] → SplitGate z

theorem two_sweep (h : Adj xs ys a b) (pa : ∀ i, 0 < a.cost.rail i) (pb : ∀ i, 0 < b.cost.rail i) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∃ cs,
      Measured (editTwo xs a.cost b.cost ys t) cs (pole 0)
        (pole (twoDist (center a) (center b) 1 a.r b.r t)) ∧ cs.Pairwise (· ≤ ·) := by
  let f := frameTwo (center a) (center b) a.r b.r
  let m := f.motion
  let l := orbit m (center a) a.r
  let r := orbit m (center b) b.r
  let x := fun t => (m.f t (center a)).1
  let y := fun t => (m.f t (center b)).1
  have x0 : x 0 = a.x := by unfold x;rw [Motion.base];rfl
  have y0 : y 0 = b.x := by unfold y;rw [Motion.base];rfl
  have ax : ContinuousAt x 0 := (m.cont (center a)).fst
  have byc : ContinuousAt y 0 := (m.cont (center b)).fst
  have ca := good_raw a h.ga
  have cb := good_raw b h.gb
  have sa := shift_inner (w:= fun t => tilt (t/a.r) a.u) m (by simp only [zero_div,tilt0];exact ca.left) (tilt_cont a.u a.r)
  have sb := shift_inner (w:= fun t => tilt (t/b.r) b.v) m (by simp only [zero_div,tilt0];exact cb.right) (tilt_cont b.v b.r)
  have acut := (m.cont (center a)).snd.abs.eventually (gt_mem_nhds (show |(m.f 0 (center a)).2| < a.r by rw [Motion.base];exact ca.cut))
  have bcut := (m.cont (center b)).snd.abs.eventually (gt_mem_nhds (show |(m.f 0 (center b)).2| < b.r by rw [Motion.base];exact cb.cut))
  filter_upwards [orbit_ends (center a) (center b) a.r b.r,precede h.left l h.sp,follow h.right r h.sz,
    m.sign h.sq,sa,sb,acut,bcut,ax.eventually_lt byc (by rw [x0,y0];exact h.lt),
    shift_inner (w:=fun _ => a.v) m ca.right (fun _ => continuousAt_const),
    shift_inner (w:=fun _ => b.u) m cb.left (fun _ => continuousAt_const),
    move_slice h.left l (fun _ => 0) x continuousAt_const ax rfl x0,
    move_slice h.right r y f.D byc f.dc y0 f.zero,
    two_ordinary_raw_ev a b h.ga h.gb pa pb] with t ends pre post mid ua vb cr cs lt va ub left right law
  obtain ⟨ra,fa,rb,fb⟩ := law
  have el : l.g t (pole 0) = pole 0 := ends.1
  have er : r.g t (pole 1) = pole (f.D t) := ends.2
  rw [el] at pre left
  rw [er] at post right
  have lp := pre ⟨le_rfl,le_rfl⟩
  have rp := post ⟨le_rfl,le_rfl⟩
  have pl : Signed (m.g t (spin (center a) (t/a.r) p)) := by rw [orbit_g]; exact lp
  have pr : Signed (m.g t (spin (center b) (t/b.r) z)) := by rw [orbit_g]; exact rp
  obtain ⟨a',xa,ea⟩ := lift_disk m t ra.hr ra.ord ra.src ra.dst cr ua va pl mid fa rfl
  obtain ⟨b',yb,eb⟩ := lift_disk m t rb.hr rb.ord rb.src rb.dst cs ub vb mid pr fb (toll_spin _ _ _).symm
  unfold editTwo
  rw [← ea,← eb]
  exact assemble_two a' b' (by rw [xa,orbit_g]; exact left ⟨le_rfl,le_rfl⟩ lp)
    (by rw [xa,yb];exact lt) (by rw [yb,orbit_g];exact right rp ⟨le_rfl,le_rfl⟩)
#print axioms two_sweep

end
end DT.Turn

