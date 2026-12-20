import Article
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Combinatorics.SimpleGraph.Walk.Basic

/- An alternative statement using Mathlib graphs, Euclidean segments, spheres and walks. -/
open Set Filter Topology
open scoped Classical
namespace DT.Paper
noncomputable section


/- Public definitions. The vertices outside S in a graph on the plane are isolated. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

def Straight (S : Finset Plane) (G : SimpleGraph Plane) : Prop :=
  (∀ ⦃x y⦄, G.Adj x y → x ∈ S ∧ y ∈ S) ∧
  (∀ ⦃x y⦄, G.Adj x y → ∀ z ∈ S, ¬ Sbtw ℝ x z y) ∧
  ∀ ⦃x y a b⦄, G.Adj x y → G.Adj a b → ∀ z, Sbtw ℝ x z y → Sbtw ℝ a z b →
    (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def OnEmptyCircle (S : Finset Plane) (x y : Plane) : Prop :=
  ∃ c : Plane, ∃ r : ℝ, 0 < r ∧ x ∈ Metric.sphere c r ∧ y ∈ Metric.sphere c r ∧
    Disjoint (S : Set Plane) (Metric.ball c r)

def Delaunay (S : Finset Plane) (G : SimpleGraph Plane) : Prop :=
  Maximal (Straight S) G ∧ ∀ ⦃x y⦄, G.Adj x y → OnEmptyCircle S x y

def General (S : Finset Plane) : Prop :=
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z →
    ¬ Collinear ℝ ({x,y,z} : Set Plane)) ∧
  ∀ (c : Plane) (r : ℝ), (S.filter (fun x => x ∈ Metric.sphere c r)).card ≤ 3

def cost {G : SimpleGraph Plane} {x y : Plane} (p : G.Walk x y) : ℝ :=
  (p.darts.map (fun d => dist d.fst d.snd)).sum

def lengths (G : SimpleGraph Plane) (x y : Plane) : Set ℝ :=
  Set.range (cost : G.Walk x y → ℝ)

def pathDist (G : SimpleGraph Plane) (x y : Plane) : ℝ :=
  sInf (lengths G x y)

def ratios (condition : Finset Plane → Prop) : Set ℝ :=
  {r | ∃ (S : Finset Plane) (G : SimpleGraph Plane), condition S ∧ Delaunay S G ∧
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ r = pathDist G x y / dist x y}

/- From Euclidean geometry to the project predicates. -/
variable {S : Finset Plane} {x y z : Plane} {G : SimpleGraph Plane}

theorem inside_iff : Inside x z y ↔ Sbtw ℝ x z y := by
  rw [Inside, Between, Sbtw, ← dist_add_dist_eq_iff]
  exact ⟨fun a => ⟨a.2.2.symm,a.1,a.2.1⟩, fun a => ⟨a.2.1,a.2.2,a.1.symm⟩⟩

theorem circle_iff (h : x ≠ y) : EmptyDisk S x y ↔ OnEmptyCircle S x y := by
  constructor
  · rintro ⟨c,e,f⟩
    have a : c ≠ x := by
      rintro rfl
      rw [dist_self] at e
      exact h (dist_eq_zero.mp e.symm)
    refine ⟨c,dist c x,dist_pos.mpr a,Metric.mem_sphere.mpr (dist_comm _ _),
      Metric.mem_sphere.mpr ((dist_comm _ _).trans e.symm),Set.disjoint_left.mpr ?_⟩
    intro t ht b
    exact (f t ht).not_gt ((dist_comm c t).trans_lt (Metric.mem_ball.mp b))
  · rintro ⟨c,r,_,a,b,d⟩
    have e : dist c x = r := (dist_comm _ _).trans (Metric.mem_sphere.mp a)
    refine ⟨c,e.trans ((dist_comm c y).trans (Metric.mem_sphere.mp b)).symm,?_⟩
    intro t ht
    rw [e,dist_comm]
    exact le_of_not_gt fun k => Set.disjoint_left.mp d ht (Metric.mem_ball.mpr k)

theorem collinear_iff (h : x ≠ y) :
    Collinear ℝ ({x,y,z} : Set Plane) ↔ turn x y z = 0 := by
  rw [collinear_iff_of_mem (show x ∈ ({x,y,z} : Set Plane) from Set.mem_insert _ _)]
  constructor
  · rintro ⟨v,k⟩
    obtain ⟨u,eu⟩ := k y (by simp)
    obtain ⟨w,ew⟩ := k z (by simp)
    rw [eu,ew]
    simp only [turn,vadd_eq_add,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    ring
  · intro e
    have claim : ∃ t : ℝ, z = t • (y-x) +ᵥ x := by
      unfold turn at e
      by_cases h0 : y 0 - x 0 = 0
      · have h1 : y 1 - x 1 ≠ 0 := by
          intro k
          apply h
          apply PiLp.ext
          intro i
          rcases (show i = 0 ∨ i = 1 from by omega) with rfl|rfl
          · exact (sub_eq_zero.mp h0).symm
          · exact (sub_eq_zero.mp k).symm
        refine ⟨(z 1-x 1)/(y 1-x 1),?_⟩
        apply PiLp.ext
        intro i
        rw [vadd_eq_add,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
        rcases (show i = 0 ∨ i = 1 from by omega) with rfl|rfl
        · field_simp
          linarith
        · field_simp
          ring
      refine ⟨(z 0-x 0)/(y 0-x 0),?_⟩
      apply PiLp.ext
      intro i
      rw [vadd_eq_add,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
      rcases (show i = 0 ∨ i = 1 from by omega) with rfl|rfl
      · field_simp
        ring
      · field_simp
        linarith
    refine ⟨y-x,?_⟩
    intro p hp
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl|rfl
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp [vadd_eq_add]⟩
    · exact claim

theorem general_iff : General S ↔ GP26.General S := by
  constructor
  · rintro ⟨line,circle⟩
    constructor
    · intro a ha b hb c hc ab ac bc e
      exact line a ha b hb c hc ab ac bc ((collinear_iff ab).mpr e)
    · intro a ha b hb c hc d hd ab ac ad bc bd cd o e
      apply (circle o (dist o a)).not_gt
      refine Finset.three_lt_card.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,?_⟩,
        b,Finset.mem_filter.mpr ⟨hb,?_⟩,c,Finset.mem_filter.mpr ⟨hc,?_⟩,
        d,Finset.mem_filter.mpr ⟨hd,?_⟩,ab,ac,ad,bc,bd,cd⟩
      · exact Metric.mem_sphere.mpr (dist_comm _ _)
      · exact Metric.mem_sphere.mpr ((dist_comm _ _).trans e.1.symm)
      · exact Metric.mem_sphere.mpr ((dist_comm _ _).trans e.2.1.symm)
      · exact Metric.mem_sphere.mpr ((dist_comm _ _).trans e.2.2.symm)
  · rintro ⟨line,circle⟩
    constructor
    · intro a ha b hb c hc ab ac bc e
      exact line a ha b hb c hc ab ac bc ((collinear_iff ab).mp e)
    · intro o r
      by_contra! h
      obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,ac,ad,bc,bd,cd⟩ := Finset.three_lt_card.mp h
      simp only [Finset.mem_filter,Metric.mem_sphere] at ha hb hc hd
      apply circle a ha.1 b hb.1 c hc.1 d hd.1 ab ac ad bc bd cd o
      rw [dist_comm o a,dist_comm o b,dist_comm o c,dist_comm o d,ha.2,hb.2,hc.2,hd.2]
      exact ⟨rfl,rfl,rfl⟩


/- Graph inclusion gives the usual maximality condition, with no empty-circle
   hypothesis on a possible extra edge. -/
def graph (T : Mesh) : SimpleGraph Plane where
  Adj := T.edge
  symm := ⟨fun _ _ h => T.symm h⟩
  loopless := ⟨fun _ h => (T.ends h).2.2 rfl⟩

theorem drawn (T : Mesh) : Straight T.sites (graph T) := by
  refine ⟨fun x y h => ⟨(T.ends h).1,(T.ends h).2.1⟩,?_,?_⟩
  · exact fun _ _ h _ a b => T.clear h _ a (inside_iff.mpr b)
  · exact fun _ _ _ _ h e z a b => T.plane h e z (inside_iff.mpr a) (inside_iff.mpr b)

theorem delaunay_graph (T : Mesh) : Delaunay T.sites (graph T) := by
  refine ⟨⟨drawn T,?_⟩,fun x y e => (circle_iff e.ne).mp (T.empty e)⟩
  intro H k incl x y e
  by_cases prior : T.edge x y
  · exact prior
  have a := k.1 e
  refine T.maximal a.1 a.2 e.ne (fun z s h => k.2.1 e z s (inside_iff.mp h)) ?_
  intro r t b z i j
  rcases k.2.2 e (incl b) z (inside_iff.mp i) (inside_iff.mp j) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact prior b
  · exact prior (T.symm b)

def insertEdge (G : SimpleGraph Plane) (h : x ≠ y) : SimpleGraph Plane where
  Adj a b := G.Adj a b ∨ (a=x ∧ b=y) ∨ (a=y ∧ b=x)
  symm := ⟨by
    rintro a b (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact Or.inl e.symm
    · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
  loopless := ⟨by
    rintro a (e|⟨k,l⟩|⟨k,l⟩)
    · exact e.ne rfl
    · exact h (k.symm.trans l)
    · exact h (l.symm.trans k)⟩

theorem can_add (k : Straight S G) (a : x ∈ S) (b : y ∈ S)
    (h : x ≠ y) (c : Clear S x y) (u : Compatible G.Adj x y) :
    Straight S (insertEdge G h) := by
  have gap : ∀ r t, G.Adj r t → ∀ z, Sbtw ℝ x z y → Sbtw ℝ r z t → False :=
    fun r t e z i j => u r t e z (inside_iff.mpr i) (inside_iff.mpr j)
  refine ⟨?_,?_,?_⟩
  · rintro r t (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact k.1 e
    · exact ⟨a,b⟩
    · exact ⟨b,a⟩
  · rintro r t (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩) z m d
    · exact k.2.1 e z m d
    · exact c z m (inside_iff.mpr d)
    · exact c z m (inside_iff.mpr d.symm)
  · rintro r t p q (e|⟨rfl,rfl⟩|⟨rfl,rfl⟩) (f|⟨rfl,rfl⟩|⟨rfl,rfl⟩) z i j
    · exact k.2.2 e f z i j
    · exact (gap _ _ e z j i).elim
    · exact (gap _ _ e z j.symm i).elim
    · exact (gap _ _ f z i j).elim
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,rfl⟩
    · exact (gap _ _ f z i.symm j).elim
    · exact Or.inr ⟨rfl,rfl⟩
    · exact Or.inl ⟨rfl,rfl⟩

def mesh (a : Delaunay S G) : Mesh where
  sites := S
  edge := G.Adj
  ends := fun e => ⟨(a.1.1.1 e).1,(a.1.1.1 e).2,e.ne⟩
  symm := fun e => e.symm
  clear := fun e z m h => a.1.1.2.1 e z m (inside_iff.mp h)
  plane := fun e f z i j => a.1.1.2.2 e f z (inside_iff.mp i) (inside_iff.mp j)
  maximal := by
    intro x y mx my h c u
    have le : G ≤ insertEdge G h := fun _ _ e => Or.inl e
    exact a.1.2 (can_add a.1.1 mx my h c u) le (Or.inr (Or.inl ⟨rfl,rfl⟩))
  empty := fun e => (circle_iff e.ne).mpr (a.2 e)


theorem all_sites (S : Finset Plane) : ∃ G, Delaunay S G := by
  obtain ⟨T,h⟩ := mesh_exists_for_sites S
  exact ⟨graph T,h ▸ delaunay_graph T⟩

theorem criterion (g : General S) (k : Delaunay S G) (x y : Plane) :
    G.Adj x y ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ OnEmptyCircle S x y := by
  have e := Lean13A.noFourCocircular_mesh_edge_iff (T:=mesh k) (general_iff.mp g).2 x y
  constructor
  · intro m
    exact ⟨(k.1.1.1 m).1,(k.1.1.1 m).2,m.ne,k.2 m⟩
  · rintro ⟨a,b,n,c⟩
    exact e.mpr ⟨a,b,n,(circle_iff n).mpr c⟩

theorem unique_graph (g : General S) : ∃! G, Delaunay S G := by
  obtain ⟨G,h⟩ := all_sites S
  refine ⟨G,h,fun H k => SimpleGraph.ext ?_⟩
  funext x y
  exact propext ((criterion g k x y).trans (criterion g h x y).symm)

/- Walk lengths and minima. -/
theorem costs_iff {T : Mesh} {w : ℝ} :
    w ∈ lengths (graph T) x y ↔ Route T x y w := by
  constructor
  · rintro ⟨p,rfl⟩
    induction p with
    | nil => exact .nil _
    | cons h p ih => exact .cons h ih
  · intro h
    induction h with
    | nil => exact ⟨.nil,rfl⟩
    | cons h _ ih =>
      obtain ⟨p,rfl⟩ := ih
      exact ⟨.cons h p,rfl⟩

theorem is_least {T : Mesh} {w : ℝ} (a : Exact25.Shortest T x y w) :
    IsLeast (lengths (graph T) x y) w :=
  ⟨costs_iff.mpr a.1, fun b h => a.2 b (costs_iff.mp h)⟩

theorem shortest_exists {T : Mesh} (a : x ∈ T.sites) (b : y ∈ T.sites) (n : x ≠ y) :
    Exact25.Shortest T x y (pathDist (graph T) x y) := by
  obtain ⟨w,r,_⟩ := Exact25.upper T x a y b n
  obtain ⟨v,least⟩ := Exact25.shortest r
  rw [pathDist,(is_least least).csInf_eq]
  exact least

theorem path_min (k : Delaunay S G) (a : x ∈ S) (b : y ∈ S) (n : x ≠ y) :
    IsLeast (lengths G x y) (pathDist G x y) :=
  is_least (shortest_exists (T:=mesh k) a b n)

theorem all_ratios : ratios (fun _ => True) = Exact25.Ratios := by
  ext r
  constructor
  · rintro ⟨s,g,_,d,a,h,b,j,n,k⟩
    exact ⟨mesh d,a,h,b,j,n,_,shortest_exists (T:=mesh d) h j n,k⟩
  · rintro ⟨t,a,h,b,j,n,w,p,k⟩
    refine ⟨t.sites,graph t,trivial,delaunay_graph t,a,h,b,j,n,?_⟩
    rwa [pathDist,(is_least p).csInf_eq]

theorem general_ratios : ratios General = GP26.RatiosGP := by
  ext r
  constructor
  · rintro ⟨s,g,e,d,a,h,b,j,n,k⟩
    exact ⟨mesh d,general_iff.mp e,a,h,b,j,n,_,shortest_exists (T:=mesh d) h j n,k⟩
  · rintro ⟨t,e,a,h,b,j,n,w,p,k⟩
    refine ⟨t.sites,graph t,general_iff.mpr e,delaunay_graph t,a,h,b,j,n,?_⟩
    rwa [pathDist,(is_least p).csInf_eq]


/-- The main theorem in standard graph terminology. The statement uses no custom
    mesh, routing, shortest path, cocircularity or minimality predicates. -/
theorem main :
    (∀ S : Finset Plane, ∃ G, Delaunay S G) ∧
    (∀ S : Finset Plane, General S → ∃! G, Delaunay S G) ∧
    (∀ (S : Finset Plane) (G : SimpleGraph Plane), General S → Delaunay S G →
       ∀ x y, G.Adj x y ↔ x ∈ S ∧ y ∈ S ∧ x ≠ y ∧ OnEmptyCircle S x y) ∧
    (∀ (S : Finset Plane) (G : SimpleGraph Plane), Delaunay S G →
       ∀ x ∈ S, ∀ y ∈ S, x ≠ y → IsLeast (lengths G x y) (pathDist G x y)) ∧
    (∃! u : ℝ, Article.ZeroMinimum u) ∧
    ∀ u : ℝ, Article.ZeroMinimum u →
      1.59349860184618149760 < u ∧ u < 1.59349860184618149764 ∧
      IsLUB (ratios (fun _ => True)) u ∧ IsLUB (ratios General) u ∧
      (∀ v, v ∈ upperBounds (ratios (fun _ => True)) ↔ u ≤ v) ∧
      ∃ (a b : Plane) (S : ℕ → Finset Plane) (G : ℕ → SimpleGraph Plane),
        a ≠ b ∧ (∀ n, General (S n) ∧ Delaunay (S n) (G n) ∧ a ∈ S n ∧ b ∈ S n) ∧
        Tendsto (fun n => pathDist (G n) a b / dist a b) atTop (𝓝 u) := by
  obtain ⟨unique,results⟩ := Article.main
  refine ⟨all_sites,fun _ => unique_graph,fun _ _ => criterion,
    fun _ _ d _ h _ j => path_min d h j,unique,?_⟩
  intro u e
  obtain ⟨l,r,_,a,g,p,q,T,w,n,h,t⟩ := results u e
  rw [all_ratios,general_ratios]
  refine ⟨l,r,a,g,fun _ => ⟨fun v => a.2 v,fun v _ i => (a.1 i).trans v⟩,
    p,q,fun j => (T j).sites,fun j => graph (T j),n,?_,?_⟩
  · intro i
    obtain ⟨k,b,c,_⟩ := h i
    exact ⟨general_iff.mpr k,delaunay_graph _,b,c⟩
  · have eq : ∀ j, pathDist (graph (T j)) p q = w j :=
      fun j => (is_least (h j).2.2.2).csInf_eq
    simpa only [eq] using t

#print axioms main
#check main

end
end DT.Paper
