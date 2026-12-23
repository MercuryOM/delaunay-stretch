import DelaunayGraph

/-!
Strict nonattainment of the Delaunay stretch supremum.
This file supplements the v4 manuscript. It does not alter the archive.
The proof of the price inequality below starts with a measured chain,
not with a mesh violating a non-strict bound.
-/

open scoped RealInnerProductSpace Classical
open Real Set DT.Ladder DT.Ladder.Lean15A DT.Lean15D DT.Lean16D
open DT.UpperRedTeam DelaunayLean.ExactUpper DT.Penalty DT.Turn
open DT.Lean17J DT.Path19 DT.Anchored19 DT.Transfer19
namespace DT.Nonattainment
noncomputable section
set_option maxHeartbeats 2000000

/- This is the gate argument of WideGate.piecewise_bound with the local
   tests retained, before specializing the conclusion to mesh distances. -/
private theorem gates_and_disks {U : ℝ} {K0 : ℝ → ℝ}
    (seam : ∀ g ∈ GDom, ∀ y ∈ YDom, ∀ q ∈ QDom, B_prof U (π/2) g y ≤ D_q U K0 q g y)
    (anti : ∀ g ∈ Ioo (-(π/2)) (π/2), ∀ u v, 0 ≤ u → u ≤ v → v ≤ π/2 →
      ∀ y ∈ Icc (-1 : ℝ) 1, B_prof U v g y ≤ B_prof U u g y)
    (disk : DiskTests U (K_pw U K0)) : Turn.LocalTests U (K_pw U K0) := by
  intro xs bs hs σ l r eq
  refine ⟨?_,disk hs σ l r eq⟩
  intro i hi
  have seam' := buildSatDisks_gate_seam σ hs i hi
  dsimp only at seam' ⊢
  rw [← seam'.2.2.1,← seam'.2.2.2.1]
  have h : i+1 < bs.length := by simpa using hi
  have adj := hs.geom_props.2.2.2.2.2.2.2.2.1 i h
  obtain ⟨_,_,_,_,_,_,_,_,_,a,b,_,y⟩ := split_stop_angle_bounds bs[i].d adj.2.1 (σ (i+1))
  have lft := (halfOut_mem_Icc bs[i].d).1
  have rgt := (halfIn_mem_Icc bs[i+1].d).2
  have ne : i+1 ≠ bs.length := h.ne
  refine anti_full ?_ seam'.2.2.2.2.2.le ?_ ?_ seam ?_
  · simp only [buildSatDisks_getElem,buildSatDiskAt];exact lft
  · simp only [buildSatDisks_getElem,buildSatDiskAt];exact rgt
  · simp only [buildSatDisks_getElem,buildSatDiskAt,ne,ite_false]
    exact ⟨(abs_lt.mp y).1.le,(abs_lt.mp y).2.le⟩
  · simp only [buildSatDisks_getElem,buildSatDiskAt];exact anti _ ⟨a,b⟩

/-- Reassemble the verified local inequalities, without invoking any
    implication from graph distances to arc prices. -/
theorem local_certificate {U : ℝ} (e : Article.ZeroMinimum U) :
    π/2 ≤ U ∧ ∃ K, Turn.LocalTests U K := by
  obtain ⟨X,G,B,x,s⟩ := (Article.select U).mp e
  obtain ⟨y,t,b⟩ := s.extend
  have h := Outer21.route b ⟨Half22.exterior b,Central22.central b,Mixed22.mix b⟩
  have wide := is_wide t.a.u
  have v := wide
  unfold UWideLo UWideHi at v
  have low : π/2 ≤ U := by linarith [v.1,Real.pi_lt_d20]
  have hi : U ≤ 16/10 := by linarith [v.2]
  have lo : 0 ≤ U := by linarith [pi_pos]
  have le : UOut ≤ U := le_trans (by norm_num [UOut,UWideLo]) wide.1
  have box := Fast19.box_of_test Lean20H.test_eq_true
  have cj := cj_mono le Safe23.cj
  have hx := t.a.hx
  have eq := t.a.eq
  have ct := b.tr.cts_shift
  have p2 := prop_two lo hi h.gap h.cap (t.far h.out)
  have p3 := prop_threeZ hx.1 hx.2 eq b.tr t.a.init h.central
  have base := base_mono le (Fast24.base hx eq)
  have win := window_verified wide.1 hx.1 hx.2 eq
  exact ⟨low,_,gates_and_disks h.seam (outer_anti box U) (disk_tests
    (same_mainZ lo hi box cj ct h.seam h.edges (b.tr.prop_one wide.1 lo hi h.gap))
    (contact_main lo hi hx.1 hx.2 eq ct h.seam p2 p3 h.mix base win))⟩

/-- Weak ordering (including repeated centers) suffices for the price bound. -/
theorem measured_price_le {U l r : ℝ} {ss : List Step} {cs : List ℝ}
    (e : Article.ZeroMinimum U) (m : Measured ss cs (pole l) (pole r))
    (order : cs.Pairwise (· ≤ ·)) : price ss ≤ U * (r-l) := by
  obtain ⟨hu,K,tests⟩ := local_certificate e
  by_contra! bad
  obtain ⟨L,R,ys,run,_,gt⟩ := reduce_strict hu m order bad
  obtain ⟨xs,w,_,_⟩ := strict_witness hu run gt
  obtain ⟨bs,hs⟩ := strictRunSync_of_strictRun w.1
  exact w.2.2.1.not_ge
    (Lean18P.balanced_saturated_upper_bound hs w.2.2.2.1 (all_gates w hs) (tests hs)).2

/-- Componentwise strict comparison persists through any suffix.
    There are no positivity assumptions on the costs here. -/
theorem finish_strict (ss : List Step) {p q : Pair} (h : ∀ i, p i < q i) :
    ∀ i, finish ss p i < finish ss q i := by
  induction ss generalizing p q with
  | nil => exact h
  | cons s ss ih =>
    apply ih
    intro i
    unfold advance
    exact lt_min
      ((min_le_left _ _).trans_lt (add_lt_add_left (h i) _))
      ((min_le_right _ _).trans_lt (add_lt_add_left (add_lt_add_left (h (!i)) _) _))

/-- Strict arc versus chord comparison for a positive radius and angle. -/
theorem short_chord {p q : Sites} (d : DiskData p q) (hr : 0 < d.r)
    (i : Bool) (ha : d.u i < d.v i) : dist (p i) (q i) < d.cost.rail i := by
  rw [d.start i,d.stop i]
  have pos : 0 < (d.v i-d.u i)/2 := by linarith
  have bd : (d.v i-d.u i)/2 ≤ π := by linarith [d.lo i,d.hi i,d.width i]
  have nn : 0 ≤ 2*d.r*sin ((d.v i-d.u i)/2) :=
    mul_nonneg (by positivity) (sin_nonneg_of_nonneg_of_le_pi pos.le bd)
  apply lt_of_le_of_lt ((sq_le_sq₀ dist_nonneg nn).mp (chord_sq _ _ _ _ _ _).le)
  change _ < d.r*(d.v i-d.u i)
  linarith [mul_lt_mul_of_pos_left (Real.sin_lt pos) hr]

open DT.Lean16K DT.Lean17K DT.Lean18O

/-- Both direct edges of the first triangle beat both formal alternatives
    for their destination. The second alternative pays a transverse toll. -/
theorem first_discount {T : Mesh} {x y a b : P} (hne : x ≠ y)
    (w : TriDisk T x y) (hp : w.p = pole 0) (hq : w.q = gateOf x y a b)
    (angles : ∀ i, w.d.u i < w.d.v i) :
    ∀ i, dist x (edgePt a b i) < advance w.d.cost (flat 0) i := by
  have direct (i : Bool) : dist x (edgePt a b i) < w.d.cost.rail i := by
    have eq : dist x (edgePt a b i) = dist (w.p i) (w.q i) := by
      rw [hp,hq]
      have start : pole 0 i = toAxis x y x := by rw [toAxis_x]; cases i <;> rfl
      rw [start]
      cases i <;> exact (toAxis_dist_eq hne _ _).symm
    rw [eq]
    exact short_chord w.d w.r_pos i (angles i)
  intro i
  have cost : w.d.cost.gate = dist (edgePt a b (!i)) (edgePt a b i) := by
    change toll w.q = _
    rw [hq,toll_gateOf hne]
    cases i
    · rfl
    · exact dist_comm _ _
  simp only [advance,flat,zero_add]
  refine lt_min (direct i) ?_
  rw [cost]
  exact (dist_triangle _ _ _).trans_lt (add_lt_add_left (direct (!i)) _)

/-- The route is strictly cheaper than the untrimmed measured chain.
    No bound on U, or even a choice of U, enters this lemma. -/
theorem crossed_discount {T : Mesh} {x y : P} (hx : x ∈ T.sites) (hy : y ∈ T.sites)
    (hne : x ≠ y) (hclear : Clear T.sites x y) (hno : ¬ T.edge x y)
    (hcross : Crossed T x y) :
    ∃ (ss : List Step) (cs : List ℝ) (len : ℝ),
      Measured ss cs (pole 0) (pole (dist x y)) ∧ cs.Pairwise (· ≤ ·) ∧
      Route T x y len ∧ len < price ss := by
  obtain ⟨a,b,s,ts,_,cuts,h0,h1,h2,ha,hb,chain,_,_,mono,proj,_⟩ :=
    full_ordered_tri_chain_of_crossed hx hy hclear hno hcross
  have hd := dist_pos.mpr hne
  have forward : 0 < ⟪s.c - x, y - x⟫ := (proj s (by simp [fullTriSeq])).1
  obtain ⟨w,tri,hp,hq,angles⟩ := startTriDisk hne cuts s h0 h1 h2 forward
  obtain ⟨ss,cs,_,tail,centers,_,_,_,_,realize⟩ :=
    measured_of_crossChain hx hy hne chain
  have measured : Measured (w.d.cost :: ss) (w.d.x :: cs)
      (pole 0) (pole (dist x y)) := by
    rw [← hp]
    apply Measured.next w.d
    rw [hq]
    exact tail
  have ordered : (w.d.x :: cs).Pairwise (· ≤ ·) := by
    have eq : w.d.x :: cs = (fullTriSeq s ts).map (fun t => (toAxis x y t.c) 0) := by
      simp [fullTriSeq,w.cx_eq,tri,centers,triOfCross]
    rw [eq,List.pairwise_map]
    apply List.Pairwise.imp _ mono
    intro t₁ t₂ hle
    rw [toAxis_coord0,toAxis_coord0,div_le_div_iff_of_pos_right hd]
    have eq' : t₂.c - x = (t₂.c - t₁.c) + (t₁.c - x) := by abel
    rw [eq',inner_add_left]
    linarith
  let p : Pair := fun i => dist x (edgePt a b i)
  let q := advance w.d.cost (flat 0)
  have reach (i : Bool) : ∃ len, Route T x (edgePt a b i) len ∧ len ≤ p i := by
    have adj : T.edge x (edgePt a b i) := by cases i; exact hb; exact ha
    exact ⟨_,.cons adj (.nil _),by change p i + 0 ≤ p i; rw [add_zero]⟩
  have better : ∀ i, finish ss p i < finish ss q i :=
    finish_strict ss (first_discount hne w hp hq angles)
  have final (i : Bool) : ∃ len, Route T x y len ∧ len < finish ss q i := by
    obtain ⟨len,r,le⟩ := realize p reach i
    exact ⟨len,r,le.trans_lt (better i)⟩
  obtain ⟨len,r,h⟩ : ∃ len, Route T x y len ∧ len < min (finish ss q true) (finish ss q false) := by
    rcases le_total (finish ss q true) (finish ss q false) with m | m
    · rw [min_eq_left m]
      exact final true
    · rw [min_eq_right m]
      exact final false
  exact ⟨_,_,len,measured,ordered,r,h⟩

/-- Every distinct pair has a route strictly below the sharp bound.
    Minimality of a failed pair is taken only in the given finite set. -/
theorem strict_route {U : ℝ} (e : Article.ZeroMinimum U) (T : Mesh) :
    ∀ a ∈ T.sites, ∀ b ∈ T.sites, a ≠ b →
      ∃ len, Route T a b len ∧ len < U * dist a b := by
  let good (a b : P) := ∃ len, Route T a b len ∧ len < U * dist a b
  change ∀ a ∈ T.sites, ∀ b ∈ T.sites, a ≠ b → good a b
  by_contra fail
  push Not at fail
  obtain ⟨a,ha,b,hb,ne,bad⟩ := fail
  let F := (T.sites ×ˢ T.sites).filter fun p => p.1 ≠ p.2 ∧ ¬ good p.1 p.2
  have hn : F.Nonempty := ⟨(a,b),Finset.mem_filter.mpr
    ⟨Finset.mem_product.mpr ⟨ha,hb⟩,ne,bad⟩⟩
  obtain ⟨⟨x,y⟩,hxy,hmin⟩ := Finset.exists_min_image F (fun p => dist p.1 p.2) hn
  obtain ⟨mem,hne,hbad⟩ := Finset.mem_filter.mp hxy
  obtain ⟨hx,hy⟩ := Finset.mem_product.mp mem
  change x ≠ y at hne
  change ¬ good x y at hbad
  have smaller (p q : P) (hp : p ∈ T.sites) (hq : q ∈ T.sites) (n : p ≠ q)
      (lt : dist p q < dist x y) : good p q := by
    by_contra contra
    exact lt.not_ge (hmin (p,q) (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hp,hq⟩,n,contra⟩))
  have clear : Clear T.sites x y := by
    rintro z hz ⟨zx,zy,eq⟩
    unfold Between at eq
    have px := dist_pos.mpr zx.symm
    have py := dist_pos.mpr zy
    obtain ⟨w,r,hw⟩ := smaller x z hx hz zx.symm (by linarith)
    obtain ⟨v,s,hv⟩ := smaller z y hz hy zy (by linarith)
    apply hbad
    refine ⟨_,r.append s,?_⟩
    rw [eq,mul_add]
    exact add_lt_add hw hv
  have no : ¬ T.edge x y := by
    intro he
    apply hbad
    have hu : 1 < U := by linarith [e.1.1]
    refine ⟨_,.cons he (.nil y),?_⟩
    simpa using mul_lt_mul_of_pos_right hu (dist_pos.mpr hne)
  have crossed : Crossed T x y := by
    by_contra none
    exact no (T.maximal hx hy hne clear (fun c d k z i j => none ⟨c,d,k,z,i,j⟩))
  obtain ⟨ss,cs,len,m,o,r,lt⟩ := crossed_discount hx hy hne clear no crossed
  have bd := measured_price_le e m o
  rw [sub_zero] at bd
  exact hbad ⟨len,r,lt.trans_le bd⟩

open DT.Paper

/-- The graph statement in the manuscript's own definitions.
    No general position assumption or restriction on resolving cocircular ties. -/
theorem strict_ratio {U : ℝ} (e : Article.ZeroMinimum U)
    {S : Finset Plane} {G : SimpleGraph Plane} (d : Delaunay S G)
    {x y : Plane} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    pathDist G x y / dist x y < U := by
  obtain ⟨w,r,hw⟩ := strict_route e (mesh d) x hx y hy hne
  obtain ⟨v,s⟩ := Exact25.shortest r
  have best : IsLeast (lengths G x y) v := Paper.is_least s
  rw [pathDist,best.csInf_eq]
  exact (div_lt_iff₀ (dist_pos.mpr hne)).mpr ((s.2 w r).trans_lt hw)

/-- No finite triangulation realizes the analytically characterized U. -/
theorem not_attained {U : ℝ} (e : Article.ZeroMinimum U) :
    U ∉ ratios (fun _ => True) := by
  rintro ⟨_,_,_,d,_,hx,_,hy,n,eq⟩
  exact (strict_ratio e d hx hy n).ne eq.symm

/-- Unconditional nonattainment for the actual supremum, without
    assuming an analytic solution as a hypothesis. -/
theorem supremum_not_attained :
    sSup (ratios (fun _ => True)) ∉ ratios (fun _ => True) := by
  apply not_attained
  rw [Paper.all_ratios]
  exact (Article.select _).mpr Exact25.exact_ratio.1

#print axioms local_certificate
#print axioms measured_price_le
#print axioms crossed_discount
#print axioms strict_route
#print axioms strict_ratio
#print axioms not_attained
#print axioms supremum_not_attained
#check strict_ratio
#check supremum_not_attained

end
end DT.Nonattainment
