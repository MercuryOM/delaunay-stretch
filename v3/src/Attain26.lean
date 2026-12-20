import Travel26
open Real Set Filter Topology Metric DT
open scoped RealInnerProductSpace Classical
namespace DT.GP26
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1800000

open DT.Lean13K DT.Layer20
variable {D : RealConfigJointData} {i j : Idx} {x y : P}
variable {T : ℕ → Mesh} {p q : P} {j' : ℕ → ℕ} {u v : ℕ → P}

open DT.Exact25
variable {U : ℝ}
lemma Family.least (a : Family U p q T) {u : ℝ} (b : UniversalGP u) :
    U ≤ u :=
  a.limit id strictMono_id u (fun i =>
    b (T i) (a.gp i) _ (a.terminals i).1 _ (a.terminals i).2 a.ne)

lemma Family.no_short (a : Family U p q T) {u : ℝ} (l : u < U) :
    ∀ᶠ n in atTop, ¬Short (T n) u p q := by
  by_contra h
  have k : ∀ N : ℕ, ∃ n > N, Short (T n) u p q := by
    intro N
    by_contra! g
    exact h ((eventually_gt_atTop N).mono g)
  obtain ⟨j,e,c⟩ := Nat.exists_strictMono_subsequence k
  exact l.not_ge (a.limit j e u c)

lemma Family.converges (a : Family U p q T) (b : Universal U) :
    ∃ w : ℕ → ℝ, (∀ n, Shortest (T n) p q (w n)) ∧
      Tendsto (fun n => w n / dist p q) atTop (𝓝 U) := by
  have ex (n : ℕ) : ∃ r, Shortest (T n) p q r := by
    obtain ⟨w,m,_⟩ := b (T n) _ (a.terminals n).1 _ (a.terminals n).2 a.ne
    exact shortest m
  choose w s using ex
  refine ⟨w,s,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro u l
    filter_upwards [a.no_short l] with n e
    exact (lt_div_iff₀ (dist_pos.mpr a.ne)).mpr (lt_of_not_ge (fun k => e ⟨w n,(s n).1,k⟩))
  intro u h
  refine Eventually.of_forall fun n => lt_of_le_of_lt ?_ h
  obtain ⟨r,m,k⟩ := b (T n) _ (a.terminals n).1 _ (a.terminals n).2 a.ne
  exact (div_le_iff₀ (dist_pos.mpr a.ne)).mpr (((s n).2 _ m).trans k)

theorem Family.near (a : Family U p q T) (b : Universal U) {v : ℝ} (h : v < U) :
    ∃ r ∈ RatiosGP, v < r := by
  obtain ⟨w,s,l⟩ := a.converges b
  obtain ⟨n,i⟩ := (l.eventually (lt_mem_nhds h)).exists
  exact ⟨_,⟨T n,a.gp n,p,(a.terminals n).1,q,(a.terminals n).2,a.ne,w n,s n,rfl⟩,i⟩

lemma sub_ratios : RatiosGP ⊆ Ratios := by
  rintro r ⟨T,g,a,h,b,k,n,m,z⟩
  exact ⟨T,a,h,b,k,n,m,z⟩

lemma Family.best (a : Family U p q T) (b : Universal U) :
    IsLUB RatiosGP U := by
  constructor
  · rintro _ ⟨T,g,p,i,q,j,n,w,s,rfl⟩
    obtain ⟨r,m,k⟩ := b T p i q j n
    exact (div_le_iff₀ (dist_pos.mpr n)).mpr ((s.2 _ m).trans k)
  intro v h
  by_contra! e
  obtain ⟨r,c,l⟩ := a.near b e
  exact l.not_ge (h c)
#print axioms Family.least
#print axioms Family.converges
#print axioms Family.best

end
end DT.GP26

