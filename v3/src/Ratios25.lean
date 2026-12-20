import Dual
open Set
namespace DT.Exact25

/-- Lengths that occur as the distance of an edge in the finite mesh. -/
def EdgeCosts (T : Mesh) : Set ℝ := {r | ∃ x y, T.edge x y ∧ r = dist x y}

lemma finite_edges (T : Mesh) : (EdgeCosts T).Finite := by
  have a := T.sites.finite_toSet
  apply (Set.Finite.image2 dist a a).subset
  rintro _ ⟨x,y,e,rfl⟩
  exact ⟨x,(T.ends e).1,y,(T.ends e).2.1,rfl⟩

lemma pick {s : Set ℝ} (e : s.Finite) (m : s.Nonempty) : ∃ r, IsLeast s r := by
  classical
  obtain ⟨x,hx⟩ := m
  obtain ⟨r,a,b⟩ := Finset.exists_min_image e.toFinset id ⟨x,e.mem_toFinset.mpr hx⟩
  exact ⟨r,e.mem_toFinset.mp a,fun _ k => b _ (e.mem_toFinset.mpr k)⟩

lemma edge_floor (T : Mesh) : ∃ d > (0:ℝ), ∀ x y, T.edge x y → d ≤ dist x y := by
  obtain ⟨r,a,b⟩ := pick ((finite_edges T).insert 1) ⟨1,Or.inl rfl⟩
  refine ⟨r,?_,fun x y h => b (Or.inr ⟨x,y,h,rfl⟩)⟩
  rcases a with e|⟨x,y,h,rfl⟩
  · rw [e];norm_num
  · exact dist_pos.mpr (T.ends h).2.2

def small (T : Mesh) (b : ℝ) := {r : ℝ | ∃ x y, Route T x y r ∧ r ≤ b}
lemma finite_small (T : Mesh) (b : ℝ) : (small T b).Finite := by
  obtain ⟨d,dp,low⟩ := edge_floor T
  have aux (n : ℕ) : (small T (n*d)).Finite := by
    induction n with
    | zero =>
      apply (Set.finite_singleton (0:ℝ)).subset
      rintro r ⟨x,y,h,w⟩
      exact le_antisymm (by simpa using w) (dist_nonneg.trans h.direct)
    | succ n ih =>
      apply ((Set.Finite.image2 (·+·) (finite_edges T) ih).insert 0).subset
      rintro r ⟨x,y,h,w⟩
      cases h with
      | nil => exact Or.inl rfl
      | @cons x y z c e v =>
        rw [Nat.cast_succ] at w
        have a : c ≤ n*d := by linarith only [w,low _ _ e]
        exact Or.inr ⟨_,⟨_,_,e,rfl⟩,_,⟨_,_,v,a⟩,rfl⟩
  obtain ⟨n,k⟩ := exists_nat_gt (b/d)
  have l := (div_lt_iff₀ dp).mp k
  apply (aux n).subset
  rintro _ ⟨x,y,a,r⟩
  exact ⟨x,y,a,r.trans l.le⟩

def Shortest (T : Mesh) (x y : P) (r : ℝ) :=
  Route T x y r ∧ ∀ w : ℝ, Route T x y w → r ≤ w

theorem shortest {T : Mesh} {x y : P} {w : ℝ} (h : Route T x y w) :
    ∃ r, Shortest T x y r := by
  let S := {r : ℝ | Route T x y r ∧ r ≤ w}
  have e : S.Finite := (finite_small T w).subset (fun _ k => ⟨x,y,k⟩)
  obtain ⟨r,a,b⟩ := pick e ⟨w,h,le_rfl⟩
  refine ⟨r,a.1,?_⟩
  intro t g
  rcases le_total t w with i|i
  · exact b ⟨g,i⟩
  exact a.2.trans i

/-- The actual attainable shortest-path to chord length ratios. -/
def Ratios : Set ℝ := {r | ∃ T : Mesh, ∃ x ∈ T.sites, ∃ y ∈ T.sites, x ≠ y ∧
  ∃ w : ℝ, Shortest T x y w ∧ r = w / dist x y}

theorem near {U : ℝ} (h : Sharp U) {v : ℝ} (m : v < U) : ∃ r ∈ Ratios, v < r := by
  have k : Witnesses U := (witnesses_iff _).mpr fun _ i => h.2 i
  obtain ⟨T,x,a,y,b,n,f,g,e⟩ := k v m
  obtain ⟨_,t,_⟩ := h.1 T x a y b n
  obtain ⟨r,w⟩ := shortest t
  exact ⟨_,⟨T,x,a,y,b,n,r,w,rfl⟩,(lt_div_iff₀ (dist_pos.mpr n)).mpr (e.trans_le (g.path w.1))⟩

theorem ratio_lub {U : ℝ} (h : Sharp U) : IsLUB Ratios U := by
  constructor
  · rintro _ ⟨T,x,a,y,b,n,w,m,rfl⟩
    obtain ⟨r,t,g⟩ := h.1 T x a y b n
    exact (div_le_iff₀ (dist_pos.mpr n)).mpr ((m.2 _ t).trans g)
  · intro r k
    by_contra! e
    obtain ⟨v,z,i⟩ := near h e
    exact i.not_ge (k z)
theorem ratio_sup {U : ℝ} (h : Sharp U) : sSup Ratios = U := by
  obtain ⟨r,k,_⟩ := near h (show U-1<U by linarith)
  exact (ratio_lub h).csSup_eq ⟨r,k⟩

#print axioms shortest
#print axioms ratio_sup
end DT.Exact25
