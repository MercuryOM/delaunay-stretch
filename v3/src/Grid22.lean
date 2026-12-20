import Phi22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Central22
noncomputable section

open DT.I22 DT.I22.B
variable {U X z a : ℝ} {x : ℝ → ℝ} {i j : B}

def bottom : ℤ := 83171119000000000000
def cell (step : ℤ) (k : ℕ) : B :=
  raw ⟨bottom + step*k, bottom + step*(k+1:ℤ)⟩
def run (step : ℤ) (k n : ℕ) : Bool := (List.range' k n).all (fun j => (phi (cell step j)).nonpos)

def pitch : ℤ := 7226564453125000
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
lemma group (k n m : ℕ) (a : run pitch k n = true) (b : run pitch (k+n) m = true) :
    run pitch k (n+m) = true := by
  unfold run at *
  rw [← List.range'_append_1, List.all_append, a, b]
  rfl

def grid (k : ℕ) : ℝ := ((bottom + pitch*(k:ℤ) : ℤ) : ℝ)/SR

lemma cover {n : ℕ} (l : grid 0 ≤ a) (u : a ≤ grid n) (hn : 0 < n) :
    ∃ k < n, (cell pitch k).Mem a := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases le_total (grid n) a with t|t
    · refine ⟨n,by omega,of_raw ⟨t,?_⟩⟩
      simpa only [grid,Nat.cast_succ] using u
    by_cases w : n = 0
    · subst n
      refine ⟨0,by omega,of_raw ⟨l,?_⟩⟩
      simpa only [grid,Nat.cast_succ] using u
    obtain ⟨k,h,m⟩ := ih t (by omega)
    exact ⟨k,by omega,m⟩

theorem endpoints (b : Branch U X x) (m : a ∈ Icc (prop3A X) (prop3A X+prop3Rad)) :
    grid 0 ≤ a ∧ a ≤ grid 512 := by
  have v := dottie_X_tight b.a.hx b.a.eq
  norm_num [Iv.mem,XIv,XLoZ,XHiZ,SR,S] at v
  unfold prop3A prop3Rad at m
  norm_num [grid,bottom,pitch,SR,S]
  constructor <;> linarith [m.1,m.2,v.1,v.2,pi_gt_d20,pi_lt_d20]
end
end DT.Central22
