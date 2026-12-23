import Window
open Filter Topology
namespace DT
noncomputable section

def shell (B : Set P) (e : P) (m k : ℝ) (i : ℕ) :=
  {p ∈ B | 0.45*(m*k^i) ≤ dist p e ∧ ∀ j : ℕ, j < i → dist p e < 0.45*(m*k^j)}

variable {K B : Set P} {e p : P} {m k : ℝ} {i : ℕ}
theorem shell_cover (t : Tail K e m k) (hp : p ∈ B) :
    p=e ∨ ∃ i, p ∈ shell B e m k i := by
  classical
  by_cases h : p=e
  · exact .inl h
  right
  have c := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=k) (by linarith [t.lo]) (by linarith [t.hi])
  have lim : Tendsto (fun n : ℕ => 0.45*(m*k^n)) atTop (𝓝 0) := by
    simpa using ((c.const_mul m).const_mul 0.45)
  obtain ⟨n,hn⟩ := (lim.eventually_lt_const (dist_pos.mpr h)).exists
  have ex : ∃ n : ℕ, 0.45*(m*k^n) ≤ dist p e := ⟨n,hn.le⟩
  exact ⟨Nat.find ex,hp,Nat.find_spec ex,fun j hj => lt_of_not_ge (Nat.find_min ex hj)⟩

theorem shell_band (t : Tail K e m k) (hp : p ∈ shell B e m k i) : Band e m k p i := by
  refine ⟨hp.2.1,?_⟩
  cases i with
  | zero => exact .inl rfl
  | succ i =>
    have pos := mul_pos t.mpos (pow_pos (show 0 < k by linarith [t.lo]) i)
    right
    rw [pow_succ]
    linarith [mul_lt_mul_of_pos_left t.lo pos,hp.2.2 i (by omega)]

-- The only input needed to unwind the shell indices is a preimage
-- at every site strictly within the first cutoff.
structure Repeat (B pool : Set P) (e : P) (m : ℝ) (g : Similar) : Prop where
  fixed : g.f e = e
  start : ∀ p ∈ B, p ∉ pool → 0.45*m ≤ dist p e
  preimage : ∀ p ∈ pool, dist p e < 0.45*m → ∃ q ∈ B, g.f q = p

variable {pool : Set P} {g : Similar}
theorem Repeat.inside (r : Repeat B pool e m g) (hi : 1 ≤ i) :
    shell B e m g.k i ⊆ pool := by
  intro p hp
  by_contra h
  have lt := hp.2.2 0 (by omega)
  simp only [pow_zero,mul_one] at lt
  exact lt.not_ge (r.start p hp.1 h)

theorem Repeat.previous (r : Repeat B pool e m g) (hi : 1 ≤ i)
    (hp : p ∈ shell B e m g.k (i+1)) :
    ∃ q ∈ shell B e m g.k i, g.f q=p := by
  have lt := hp.2.2 0 (by omega)
  simp only [pow_zero,mul_one] at lt
  obtain ⟨q,b,eq⟩ := r.preimage p (r.inside (by omega) hp) lt
  have scale : dist p e = g.k*dist q e := calc
    _ = dist (g.f q) (g.f e) := by rw [r.fixed,eq]
    _ = _ := g.scale q e
  refine ⟨q,⟨b,?_,?_⟩,eq⟩
  · have le := hp.2.1
    rw [scale,pow_succ] at le
    apply le_of_mul_le_mul_left _ g.pos
    linarith
  · intro j hj
    have u := hp.2.2 (j+1) (by omega)
    rw [scale,pow_succ] at u
    apply lt_of_mul_lt_mul_left _ g.pos.le
    linarith

-- Repack the construction before checking actual pairs.
def radial {T : ℕ → Mesh} {h : P → ℝ} (t : Tail K e m g.k)
    (rep : Repeat B pool e m g) (inc : pool ⊆ K) (copies : ∀ x ∈ pool, g.f x ∈ pool)
    (labels : ∀ x ∈ pool, ∀ y ∈ pool, |h (g.f y)-h (g.f x)|=g.k*|h y-h x|)
    (F : P → P → Prop) (keep : ∀ x ∈ pool, ∀ y ∈ pool, F x y → F (g.f x) (g.f y))
    (fan : ∀ x y, F x y → Barrier T x y) : Window K B e m g.k T h where
  tail := t
  level := shell B e m g.k
  cover := fun _ hp => shell_cover t hp
  band := fun _ _ hp => shell_band t hp
  S := g
  pool := pool
  sub := inc
  copies := copies
  inner := fun _ h => rep.inside h
  prev := fun _ h _ hx => rep.previous h hx
  labels := labels
  tag := F
  keep := keep
  fan := fan
  frontSet := K
  first := Set.Subset.rfl
  bodySet := pool
  later := Set.Subset.rfl

theorem sharp_six {T : ℕ → Mesh} {h : P → ℝ} {l r : P} {U : ℝ}
    (hu : 1 ≤ U) (up : Core U) (center : Center T K)
    (ends : ∀ n, l ∈ (T n).sites ∧ r ∈ (T n).sites) (ne : l ≠ r)
    {A : Set P} (compact : IsCompact K) (sub : ∀ n, ∀ z ∈ (T n).sites, z ∈ K)
    (dense : Sample T K) (exc : IsCompact A) (count : A.Countable) (incl : A ⊆ K)
    (cont : ContinuousOn h K) (cal : h r - h l = U * dist l r)
    (L : Window K (left K) l m k T h) (R : Window K (right K) r m k T h)
    (testsL : L.Six) (testsR : R.Six) (reg : Regular K A h) : Sharp U :=
  sharp_from_geometry hu up T l r ends ne K A compact sub exc count incl h cont cal
    (six_long center compact sub dense L R testsL testsR) reg
#print axioms radial
#print axioms sharp_six
end
end DT
