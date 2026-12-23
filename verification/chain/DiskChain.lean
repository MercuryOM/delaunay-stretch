import Nonattainment

/-! Sharpness for Mo, Cheng and Ding, arXiv:2609.07979v6, Definitions 2.1 and 2.2.
Coordinates are those of the disk chart in Section 4 of the article.
No assumption that a disk list comes from a triangulation. -/

open Real Set DT.Ladder DT.Ladder.Lean15A
namespace DT.DiskChain
noncomputable section
set_option maxHeartbeats 400000

/-- On the initial disk start at the left axial intersection. -/
def Entry {p q : Sites} (t : ℝ) (d : DiskData p q) : Prop :=
  p = pole t → d.leftX = t ∧ ∀ i, d.u i = -radian d.a i

/-- A nonempty chain of circular arcs, with its incoming sites and axial
coordinate. DiskData records both arcs in left-to-right order, allowing
equality. A recursive join shares the very same two sites. -/
inductive Series : Sites → ℝ → ℝ → List Step → List ℝ → Prop
| last {p : Sites} {t R : ℝ} (d : DiskData p (pole R)) :
    0 < d.r → Entry t d → d.rightX = R → (∀ i, d.v i = radian d.a i) →
    t < R → Series p t R [d.cost] [d.x]
| next {p q : Sites} {t R : ℝ} {ss : List Step} {cs : List ℝ} (d : DiskData p q) :
    0 < d.r → Entry t d → SplitGate q → t < atX q →
    Series q (atX q) R ss cs → Series p t R (d.cost :: ss) (d.x :: cs)

/-- Disk chains in arc coordinates. C1 and C3 are the joins of Series,
C2 is strict order of centers, and C4 is DiskData.order. -/
def Chain (L R : ℝ) (ss : List Step) : Prop :=
  L < R ∧ ∃ cs, Series (pole L) L R ss cs ∧ cs.Pairwise (· < ·)

/-- Consecutive circles have exactly the two indicated points in common.
The axial crossing used in the definition is in the open gate. -/
theorem gate_geometry {p q r : Sites} (d : DiskData p q) (e : DiskData q r)
    (sg : SplitGate q) (lt : d.x < e.x) :
    q true ≠ q false ∧ Inside (q true) (xy (atX q) 0) (q false) ∧
    ∀ z : P, (dist d.ctr z = d.r ∧ dist e.ctr z = e.r) ↔ z = q true ∨ z = q false := by
  have ne : q true ≠ q false := by
    intro eq
    have h := sg.1
    rw [eq] at h
    exact h.not_ge sg.2.le
  refine ⟨ne,inside_axis sg,?_⟩
  intro z
  constructor
  · rintro ⟨h,k⟩
    have a := (d.center_stop true).trans (d.center_stop false).symm
    have b := (e.center_start true).trans (e.center_start false).symm
    have c := (d.center_stop true).trans h.symm
    have f := (e.center_start true).trans k.symm
    apply Lean13A.circle_line_at_most_two ne a c
    by_contra diff
    have eq := Lean13A.unique_circle_of_noncollinear diff a c b f
    exact lt.ne (congrArg (fun v : P => v 0) eq)
  · rintro (rfl|rfl) <;> exact ⟨d.center_stop _,e.center_start _⟩

theorem measured {L R : ℝ} {ss : List Step} (h : Chain L R ss) :
    ∃ cs, Measured ss cs (pole L) (pole R) ∧ cs.Pairwise (· ≤ ·) := by
  obtain ⟨lt,cs,seq,ord⟩ := h
  refine ⟨cs,?_,ord.imp (fun z => le_of_lt z)⟩
  clear ord lt
  generalize hp : pole L = p at seq ⊢
  clear hp
  induction seq with
  | last d => exact .one d
  | next d _ _ _ _ _ ih => exact .next d ih

private theorem internal {p q : Sites} (d : DiskData p q) (hp : SplitGate p) :
    Entry (atX p) d := by
  intro eq
  have pos := hp.1
  rw [eq] at pos
  exact (lt_irrefl (0:ℝ) pos).elim

private theorem tail {x R : ℝ} {p : Sites} {ss : List Step}
    (h : StrictTail x p ss R) (hp : SplitGate p) :
    atX p < R ∧ ∃ cs, Series p (atX p) R ss cs ∧ (x :: cs).Pairwise (· < ·) := by
  induction h with
  | last d hx ht =>
    exact ⟨ht,_,.last d.resetRight (split_start_bounds d hp).1
      (internal _ hp) rfl (fun _ => rfl) ht,by simp; exact hx⟩
  | next d hx hq ht _ ih =>
    obtain ⟨lt,cs,s,ord⟩ := ih hq
    refine ⟨ht.trans lt,_,.next d (split_stop_bounds d hq).1
      (internal _ hp) hq ht s,List.pairwise_cons.mpr ⟨?_,ord⟩⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl|mem
    · exact hx
    · exact hx.trans ((List.pairwise_cons.mp ord).1 _ mem)

/-- The reduction used in the Delaunay proof supplies actual disk chains,
with all three strict orders and unchanged costs. -/
theorem of_strict {L R : ℝ} {ss : List Step} (h : StrictRun L ss R) :
    Chain L R ss := by
  cases h with
  | first d hq ht hs =>
    obtain ⟨lt,cs,s,ord⟩ := tail hs hq
    exact ⟨ht.trans lt,_,.next d.resetLeft (split_stop_bounds d hq).1
      (fun _ => ⟨rfl,fun _ => rfl⟩) hq ht s,ord⟩

private def Fits (g : ℝ) (ss : List Step) : Prop :=
  ∀ pre s post, ss = pre ++ s :: post → ok (exitGate pre g) s

private theorem consFits {g : ℝ} {s : Step} {ss : List Step}
    (hs : ok g s) (tailOK : Fits s.gate ss) : Fits g (s::ss) := by
  intro pre x post eq
  cases pre with
  | nil =>
    have hx : s = x := (List.cons.inj eq).1
    subst x
    exact hs
  | cons y ys =>
    have he := (List.cons.inj eq).1
    subst y
    exact tailOK ys x post (List.cons.inj eq).2

private def Checks (g h : ℝ) (ss : List Step) : Prop :=
  exitGate ss g = h ∧ Fits g ss

private theorem join_checks {g h : ℝ} {s : Step} {ss : List Step}
    (hs : ok g s) (t : Checks s.gate h ss) : Checks g h (s::ss) :=
  ⟨t.1,consFits hs t.2⟩

private theorem checks_one {g : ℝ} {s : Step} (hs : ok g s) :
    Checks g s.gate [s] := by
  apply join_checks hs
  refine ⟨rfl,?_⟩
  intro pre t post eq
  simp at eq

private theorem costs {p q : Sites} {ss : List Step} {cs : List ℝ}
    (h : Measured ss cs p q) : Checks (toll p) (toll q) ss := by
  induction h with
  | one d => exact checks_one d.ok_step
  | next d _ ih => exact join_checks d.ok_step ih
theorem regular {L R : ℝ} {ss : List Step} (h : Chain L R ss) :
    Sane ss ∧ exitGate ss 0 = 0 := by
  obtain ⟨_,m,_⟩ := measured h
  have k := costs m
  rw [show toll (pole L) = 0 by simp [toll,pole],
      show toll (pole R) = 0 by simp [toll,pole]] at k
  exact ⟨k.2,k.1⟩

/-- Columns are numbered by the number of disks passed. Only the two
terminal columns identify their two vertices. Parallel rails are allowed. -/
abbrev Vertex := ℕ × Bool

def node (ss : List Step) (j : ℕ) (i : Bool) : Vertex :=
  (j, if j = 0 ∨ j = ss.length then true else i)

/-- Undirected weighted ladder. No rung at either terminal. -/
inductive Link (ss : List Step) : Vertex → Vertex → ℝ → Prop
| rail (a b : List Step) (s : Step) (i : Bool) : ss = a ++ s :: b →
    Link ss (node ss a.length i) (node ss (a.length+1) i) (s.rail i)
| back (a b : List Step) (s : Step) (i : Bool) : ss = a ++ s :: b →
    Link ss (node ss (a.length+1) i) (node ss a.length i) (s.rail i)
| rung (a b : List Step) (i : Bool) : ss = a ++ b → 0 < a.length → a.length < ss.length →
    Link ss (node ss a.length i) (node ss a.length (!i)) (exitGate a 0)

inductive Path (ss : List Step) : Vertex → Vertex → ℝ → Prop
| nil (v : Vertex) : Path ss v v 0
| push {x y z : Vertex} {w v : ℝ} : Path ss x y w → Link ss y z v → Path ss x z (w+v)

def lengths (ss : List Step) := {w : ℝ | Path ss (0,true) (ss.length,true) w}
def distance (ss : List Step) := sInf (lengths ss)

private def value (ss : List Step) (v : Vertex) :=
  finish (ss.take v.1) (flat 0) v.2

variable {ss : List Step}

private theorem value_node (sane : Sane ss) (last : exitGate ss 0 = 0)
    {a b : List Step} (eq : ss = a ++ b) (i : Bool) :
    value ss (node ss a.length i) = finish a (flat 0) i := by
  have tk : ss.take a.length = a := by rw [eq,List.take_left]
  simp only [value,node,tk]
  split
  next h =>
    rcases h with h|h
    · have emp := List.length_eq_zero_iff.mp h
      subst a
      rfl
    · have len := congrArg List.length eq
      rw [List.length_append] at len
      have emp : b = [] := List.length_eq_zero_iff.mp (by omega)
      rw [emp,List.append_nil] at eq
      subst a
      have gate := sane_prefix sane (show ss = ss ++ [] by simp)
      rw [last] at gate
      cases i with
      | true => rfl
      | false =>
        have l := gate true
        have r := gate false
        simp only [Bool.not_true,Bool.not_false,add_zero] at l r
        exact le_antisymm r l
  next => rfl

private theorem link_bound (sane : Sane ss) (last : exitGate ss 0 = 0)
    {x y : Vertex} {w : ℝ} (h : Link ss x y w) :
    value ss y ≤ value ss x + w := by
  cases h with
  | rail a b s i eq =>
    have e : ss = (a ++ [s]) ++ b := by simpa using eq
    have stop := value_node sane last e i
    rw [List.length_append,List.length_singleton,append_finish] at stop
    rw [stop,value_node sane last eq]
    exact min_le_left _ _
  | back a b s i eq =>
    have e : ss = (a ++ [s]) ++ b := by simpa using eq
    have stop := value_node sane last e i
    rw [List.length_append,List.length_singleton,append_finish] at stop
    rw [stop,value_node sane last eq]
    exact go_back (sane_prefix sane eq) (sane _ _ _ eq) i
  | rung a b i eq _ _ =>
    rw [value_node sane last eq,value_node sane last eq]
    exact sane_prefix sane eq i

theorem path_bound (sane : Sane ss) (last : exitGate ss 0 = 0)
    {x y : Vertex} {w : ℝ} (h : Path ss x y w) :
    value ss y ≤ value ss x + w := by
  induction h with
  | nil => simp
  | push _ e ih => exact (link_bound sane last e).trans (by rw [← add_assoc]; exact add_le_add_left ih _)

private def project (ss : List Step) (x : Node) := node ss x.1.length x.2

theorem collapse (last : exitGate ss 0 = 0) {x y : Node} {w : ℝ}
    (h : Walk ss x y w) : Path ss (project ss x) (project ss y) w := by
  induction h with
  | stop => exact .nil _
  | @last y z u v _ e ih =>
    cases e with
    | forward a b s i eq =>
      simp only [project,List.length_append,List.length_singleton] at ih ⊢
      exact .push ih (.rail a b s i eq)
    | reverse a b s i eq =>
      simp only [project,List.length_append,List.length_singleton] at ih ⊢
      exact .push ih (.back a b s i eq)
    | gate a b i eq =>
      by_cases lo : 0 < a.length
      · by_cases hi : a.length < ss.length
        · exact .push ih (.rung a b i eq lo hi)
        · have len := congrArg List.length eq
          rw [List.length_append] at len
          have emp : b = [] := List.length_eq_zero_iff.mp (by omega)
          rw [emp,List.append_nil] at eq
          subst a
          simpa [project,node,last] using ih
      · have emp : a = [] := List.length_eq_zero_iff.mp (by omega)
        subst a
        simpa [project,node,exitGate] using ih

/-- Exact equality with the shortest unrestricted ladder walk, including
the one-disk multigraph. The infimum in distance is attained. -/
theorem minimum {L R : ℝ} (c : Chain L R ss) :
    IsLeast (lengths ss) (price ss) := by
  obtain ⟨sane,last⟩ := regular c
  constructor
  · obtain ⟨i,j,h⟩ := (Ladder.shortest sane).1
    simpa [lengths,project,node] using collapse last h
  · intro w hw
    have h := path_bound sane last (show Path ss (0,true) (ss.length,true) w from hw)
    have fin : finish ss (flat 0) true ≤ w := by simpa [value,finish,flat] using h
    exact (min_le_left _ _).trans fin

theorem distance_eq {L R : ℝ} (c : Chain L R ss) :
    distance ss = price ss := (minimum c).csInf_eq


/-- The denominator is the Euclidean distance, in the chain's own chart. -/
theorem span_eq {L R : ℝ} (c : Chain L R ss) :
    dist (xy L 0) (xy R 0) = R-L := by
  apply (sq_eq_sq₀ dist_nonneg (sub_pos.mpr c.1).le).mp
  rw [dist_eq_norm,norm2]
  simp only [PiLp.sub_apply,xy0,xy1]
  ring

/-- No reference to a Delaunay mesh or a chosen analytic parameter. -/
def ratios : Set ℝ :=
  {r | ∃ (L R : ℝ) (xs : List Step), Chain L R xs ∧ r = distance xs / (R-L)}

theorem upper {U : ℝ} (e : Article.ZeroMinimum U) :
    U ∈ upperBounds ratios := by
  rintro _ ⟨L,R,xs,c,rfl⟩
  obtain ⟨cs,m,o⟩ := measured c
  rw [distance_eq c]
  exact (div_le_iff₀ (sub_pos.mpr c.1)).mpr (Nonattainment.measured_price_le e m o)

/-- No external reduction is assumed. Even if the requested threshold
is below pi/2, raise it to pi/2 before extracting a strict chain. -/
theorem above {U v : ℝ} (e : Article.ZeroMinimum U) (lt : v < U) :
    ∃ r ∈ ratios, v < r := by
  let t := max v (π/2)
  have ht : π/2 ≤ t := le_max_right _ _
  have hlt : t < U := max_lt lt (by linarith [e.1.1,Real.pi_lt_d20])
  have bad : ¬ Universal t := fun h => hlt.not_ge (((Article.characterization U).mp e).2 h)
  obtain ⟨_,_,_,_,_,_,_,_,m,o,k,_⟩ :=
    Lean18O.measured_chain_of_not_universal (by linarith [Real.two_le_pi] : 1 ≤ t) bad
  obtain ⟨L,R,xs,s,_,h⟩ := reduce_strict ht m o k
  have c := of_strict s
  refine ⟨_,⟨L,R,xs,c,rfl⟩,lt_of_le_of_lt (le_max_left v (π/2)) ?_⟩
  rw [distance_eq c]
  exact (lt_div_iff₀ (sub_pos.mpr c.1)).mpr h

theorem best {U : ℝ} (e : Article.ZeroMinimum U) : IsLUB ratios U := by
  refine ⟨upper e,?_⟩
  intro v hv
  by_contra! h
  obtain ⟨r,mem,lt⟩ := above e h
  exact lt.not_ge (hv mem)

/-- Corollary 11.2, with no hypotheses, comparing the actual sets of ratios. -/
theorem sharpness :
    ratios.Nonempty ∧ IsLUB ratios (sSup (Paper.ratios (fun _ => True))) ∧
    sSup ratios = sSup (Paper.ratios (fun _ => True)) ∧
    Article.ZeroMinimum (sSup ratios) ∧
    ∀ v : ℝ, (∀ L R xs, Chain L R xs → distance xs ≤ v * (R-L)) ↔
      v ∈ upperBounds (Paper.ratios (fun _ => True)) := by
  obtain ⟨U,e,_⟩ := Article.unique_scalar
  obtain ⟨_,_,lub,_,equiv,_⟩ := Paper.main.2.2.2.2.2 U e
  have eq : sSup (Paper.ratios (fun _ => True)) = U := lub.sSup_eq
  obtain ⟨z,hz,_⟩ := above e (show U-1 < U by linarith)
  have ne : ratios.Nonempty := ⟨z,hz⟩
  have a := best e
  rw [eq,a.sSup_eq]
  refine ⟨ne,a,rfl,e,?_⟩
  intro v
  rw [equiv]
  constructor
  · intro h
    apply a.2
    rintro _ ⟨L,R,xs,c,rfl⟩
    exact (div_le_iff₀ (sub_pos.mpr c.1)).mpr (h L R xs c)
  · intro h L R xs c
    exact (div_le_iff₀ (sub_pos.mpr c.1)).mp
      ((a.1 (show distance xs / (R-L) ∈ ratios from ⟨L,R,xs,c,rfl⟩)).trans h)

#print axioms span_eq
#print axioms gate_geometry
#print axioms of_strict
#print axioms minimum
#print axioms upper
#print axioms above
#print axioms best
#print axioms sharpness
#check sharpness
end
end DT.DiskChain
