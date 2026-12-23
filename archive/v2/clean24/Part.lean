import TurnBase
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

inductive Part : ℝ → ℝ → Sites → List Step → Sites → Prop
| nil {l r : ℝ} {p : Sites} (lt : l < r) : Part l r p [] p
| cons {l r : ℝ} {p q z : Sites} {ss : List Step} (d : DiskData p q)
    (lt : l < d.x) (rest : Part d.x r q ss z) : Part l r p (d.cost :: ss) z

theorem Part.prepend {l r : ℝ} {p q z : Sites} {xs ys : List Step} {cs : List ℝ}
    (a : Part l r p xs q) (b : Measured ys cs q z) (ord : cs.Pairwise (· ≤ ·))
    (bnd : ∀ c ∈ cs, r ≤ c) :
    ∃ ds, Measured (xs++ys) ds p z ∧ ds.Pairwise (· ≤ ·) ∧ ∀ c ∈ ds, l < c := by
  induction a with
  | nil lt => exact ⟨_,b,ord,fun c hc => lt.trans_le (bnd c hc)⟩
  | cons d lt _ ih =>
    obtain ⟨ds,h,o,u⟩ := ih b bnd
    refine ⟨_,.next d h,List.pairwise_cons.mpr ⟨fun c hc => (u c hc).le,o⟩,?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl|m
    · exact lt
    · exact lt.trans (u _ m)

theorem Part.post {r : ℝ} {p q z : Sites} {ys : List Step} (d : DiskData p q)
    (b : Part d.x r q ys z) :
    ∃ cs, Measured (d.cost::ys) cs p z ∧ cs.Pairwise (· ≤ ·) ∧ ∀ c ∈ cs, d.x ≤ c := by
  suffices aux : ∀ {x : ℝ} {v w : Sites} {ss : List Step}, Part x r v ss w →
      ∀ {u : Sites} (e : DiskData u v), e.x = x →
        ∃ cs, Measured (e.cost::ss) cs u w ∧ cs.Pairwise (· ≤ ·) ∧ ∀ c ∈ cs, e.x ≤ c from aux b d rfl
  clear b
  intro x v w ss h
  induction h with
  | nil => intro u e _;exact ⟨_,.one e,by simp,by simp⟩
  | cons a lt _ ih =>
    intro u e he
    obtain ⟨cs,hm,ho,hb⟩ := ih a rfl
    have bd : ∀ c ∈ cs, e.x ≤ c := fun c hc => (he.le.trans lt.le).trans (hb c hc)
    refine ⟨_,.next e hm,List.pairwise_cons.mpr ⟨bd,ho⟩,?_⟩
    simpa using bd

theorem glue {p q : Sites} {xs ys : List Step} {D : ℝ}
    (d : DiskData p q) (a : Part 0 d.x (pole 0) xs p) (b : Part d.x D q ys (pole D)) :
    ∃ cs, Measured (xs++d.cost::ys) cs (pole 0) (pole D) ∧ cs.Pairwise (· ≤ ·) := by
  obtain ⟨_,m,o,u⟩ := Part.post d b
  obtain ⟨ds,v,w,_⟩ := a.prepend m o u
  exact ⟨ds,v,w⟩

structure Motion where
  θ : ℝ → ℝ
  v : ℝ → V
  a0 : θ 0 = 0
  v0 : v 0 = (0,0)
  ac : ContinuousAt θ 0
  vc : ContinuousAt v 0

namespace Motion
variable (m : Motion)
def f (t : ℝ) := rigidCS (cos (m.θ t)) (sin (m.θ t)) (m.v t)
def g (t : ℝ) := act (m.θ t) (m.v t)
@[simp] theorem base (z : V) : m.f 0 z = z := by simp [f,m.a0,m.v0,rigidCS]
theorem cont (z : V) : ContinuousAt (fun t => m.f t z) 0 := by
  have ha := m.ac
  have hv := m.vc
  unfold f rigidCS
  fun_prop

theorem sign {p : Sites} (sp : SplitGate p) : ∀ᶠ t in 𝓝 (0:ℝ), Signed (m.g t p) := by
  have a := (m.cont (ofP (p true))).snd.eventually (lt_mem_nhds (show 0 < (m.f 0 (ofP (p true))).2 by rw [base];exact sp.1))
  have b := (m.cont (ofP (p false))).snd.eventually (gt_mem_nhds (show (m.f 0 (ofP (p false))).2 < 0 by rw [base];exact sp.2))
  filter_upwards [a,b] with t h k using ⟨h.le,k.le⟩
end Motion

end
end DT.Turn

