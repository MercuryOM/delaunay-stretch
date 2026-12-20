import Motion26
open Real Set Filter Topology Metric DT
open scoped RealInnerProductSpace Classical
namespace DT.GP26
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1800000

variable {x y z o c : P} {t : ℝ}
def line (x y : P) (t : ℝ) := x + t • (y-x)
lemma line_zero (x y : P) : line x y 0 = x := by simp [line]
lemma line_one (x y : P) : line x y 1 = y := by simp [line]
lemma line_cts (x y : P) : Continuous (line x y) := by unfold line;fun_prop

lemma weighted_diff (x y o a : P) (t : ℝ) :
    dist (line x o t) y ^ 2 - dist (line x o t) a ^ 2 =
    (1-t)*(dist x y ^ 2 - dist x a ^ 2)+t*(dist o y ^ 2-dist o a ^ 2) := by
  simp only [line,dist_eq_norm,norm_sub_sq_real,inner_add_left,
    real_inner_smul_left,inner_sub_left]
  ring
lemma disk_homothety (h : dist o x < dist o y) :
    ∃ c, dist c x = dist c y ∧ ∀ z, z ≠ y → dist o y ≤ dist o z → dist c y < dist c z := by
  let f := fun t => dist (line y o t) x - dist (line y o t) y
  have u : Continuous f := ((line_cts y o).dist continuous_const).sub
    ((line_cts y o).dist continuous_const)
  have i : 0 < f 0 := by
    have n : y ≠ x := by intro e;rw [e] at h;exact h.false
    simpa [f,line_zero] using dist_pos.mpr n
  have j : f 1 < 0 := by simpa [f,line_one] using h
  obtain ⟨t,m,e⟩ := intermediate_value_Icc' zero_le_one u.continuousOn (show (0:ℝ) ∈ Icc (f 1) (f 0) from ⟨j.le,i.le⟩)
  have lt : t < 1 := m.2.lt_of_ne (by intro a;rw [a] at e;exact j.ne e)
  refine ⟨line y o t,sub_eq_zero.mp e,?_⟩
  intro z ne le
  have p := mul_pos (sub_pos.mpr lt) (sq_pos_of_pos (dist_pos.mpr ne.symm))
  have q := mul_nonneg m.1 (sub_nonneg.mpr (pow_le_pow_left₀ dist_nonneg le 2))
  have w := weighted_diff y z o y t
  rw [dist_self] at w
  apply lt_of_pow_lt_pow_left₀ 2 dist_nonneg
  linarith only [p,q,w]

def Strict (S : Finset P) (f : P → P) (x y : P) :=
  f x ≠ f y ∧ ∃ c : P, dist c (f x) = dist c (f y) ∧
    ∀ z ∈ S, z ≠ x → z ≠ y → dist c (f y) < dist c (f z)

def midpointFix (c x y : P) :=
  c+((dist c y^2-dist c x^2)/(2*‖y-x‖^2)) • (y-x)
lemma fixed_tie (c : P) (ne : x ≠ y) :
    dist (midpointFix c x y) x = dist (midpointFix c x y) y := by
  let k := (dist c y^2-dist c x^2)/(2*‖y-x‖^2)
  have g : 0 < 2*‖y-x‖^2 := mul_pos (by norm_num) (sq_pos_of_pos (sub_ne_zero.mpr ne.symm |> norm_pos_iff.mpr))
  have e : k * (2*‖y-x‖^2) = dist c y^2-dist c x^2 := div_mul_cancel₀ _ g.ne'
  have q : dist (c+k • (y-x)) x ^ 2 - dist (c+k • (y-x)) y ^ 2 =
      (dist c x^2-dist c y^2)+k*(2*‖y-x‖^2) := by
    simp only [dist_eq_norm,norm_sub_sq_real,inner_add_left,real_inner_smul_left,
      inner_sub_left,real_inner_self_eq_norm_sq]
    rw [real_inner_comm x y];ring
  rw [e] at q
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (show dist (c+k • (y-x)) x ^ 2 =
     dist (c+k • (y-x)) y ^ 2 by linarith only [q])
lemma fix_cont (c : P) (ne : x ≠ y) {u v : ℝ → P}
    (m : Tendsto u (𝓝[>] 0) (𝓝 x)) (n : Tendsto v (𝓝[>] 0) (𝓝 y)) :
    Tendsto (fun t => midpointFix c (u t) (v t)) (𝓝[>] 0) (𝓝 (midpointFix c x y)) := by
  have p : 0 < 2*‖y-x‖^2 := by
    have := norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm);positivity
  exact tendsto_const_nhds.add ((((tendsto_const_nhds.dist n).pow 2).sub
    ((tendsto_const_nhds.dist m).pow 2)).div
      (tendsto_const_nhds.mul (((n.sub m).norm).pow 2)) p.ne' |>.smul (n.sub m))

variable {S : Finset P} {f : P → P}
lemma Strict.near (g : P → P) (k : Strict S f x y) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Strict S (slide f g t) x y := by
  obtain ⟨n,c,e,w⟩ := k
  have m := fix_cont c n (slide_lim f g x) (slide_lim f g y)
  rw [show midpointFix c (f x) (f y) = c by simp [midpointFix,e]] at m
  have nv : ∀ᶠ t in 𝓝[>] (0:ℝ), slide f g t x ≠ slide f g t y :=
    ((slide_lim f g x).dist (slide_lim f g y)).eventually (lt_mem_nhds (dist_pos.mpr n)) |>.mono
      (fun _ h => dist_pos.mp h)
  have rest : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z ∈ S, z ≠ x → z ≠ y →
      dist (midpointFix c (slide f g t x) (slide f g t y)) (slide f g t y) <
        dist (midpointFix c (slide f g t x) (slide f g t y)) (slide f g t z) := by
    rw [Finset.eventually_all]
    intro z hz
    by_cases i : z ≠ x ∧ z ≠ y
    · have a := (m.dist (slide_lim f g y)).eventually_lt (m.dist (slide_lim f g z)) (w _ hz i.1 i.2)
      exact a.mono (fun t r _ _ => r)
    exact Eventually.of_forall (fun _ a b => (i ⟨a,b⟩).elim)
  filter_upwards [nv,rest] with t h r
  exact ⟨h,_,fixed_tie c h,r⟩

lemma Strict.edge {T : Mesh} (k : Strict S f x y) (sites : T.sites = S.image f)
    (gen : General T.sites) (a : x ∈ S) (b : y ∈ S) : T.edge (f x) (f y) := by
  obtain ⟨u,c,i,j⟩ := k
  apply (Lean13A.noFourCocircular_mesh_edge_iff gen.2 _ _).mpr
  rw [sites]
  refine ⟨Finset.mem_image_of_mem _ a,Finset.mem_image_of_mem _ b,u,c,i,?_⟩
  intro v h
  obtain ⟨z,k,rfl⟩ := Finset.mem_image.mp h
  rcases eq_or_ne z x with rfl|m
  · exact le_rfl
  rcases eq_or_ne z y with rfl|n
  · exact i.le
  exact i.le.trans (j _ k m n).le
#print axioms disk_homothety
#print axioms Strict.near
#print axioms Strict.edge

end
end DT.GP26

