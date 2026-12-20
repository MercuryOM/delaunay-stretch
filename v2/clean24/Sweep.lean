import Frame
import Lean18A
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

structure Cut (xs ys : List Step) {p q : Sites} (d : DiskData p q) : Prop where
  good : Good d
  sp : xs ≠ [] → SplitGate p
  sq : ys ≠ [] → SplitGate q
  left : Slice 0 d.x (pole 0) xs p
  right : Slice d.x 1 q ys (pole 1)

structure Patch {p q : Sites} (d : DiskData p q) (j : Hinge) (s : ℝ → Step) where
  o : ℝ → V
  r : ℝ → ℝ
  u : ℝ → Pair
  v : ℝ → Pair
  c0 : o 0 = center d
  r0 : r 0 = d.r
  u0 : u 0 = d.u
  v0 : v 0 = d.v
  co : ContinuousAt o 0
  cr : ContinuousAt r 0
  cu : ∀ i, ContinuousAt (fun t => u t i) 0
  cv : ∀ i, ContinuousAt (fun t => v t i) 0
  law : ∀ᶠ t in 𝓝 (0:ℝ), Raw p (spin j.b (j.a t) q) (o t) (r t) (u t) (v t) ∧
     charge (s t) (r t) (u t) (v t) ∧ (s t).gate = toll q

variable {p q : Sites} {d : DiskData p q} {j : Hinge} {s : ℝ → Step} {xs ys : List Step}

theorem sweep (h : Cut xs ys d) (k : Patch d j s) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∃ cs,
      Measured (xs ++ s t::ys) cs (pole 0) (pole (j.D t)) ∧ cs.Pairwise (· ≤ ·) := by
  have raw := good_raw d h.good
  have mc : ContinuousAt (fun t => j.pre.f t (k.o t)) 0 := by
    have a := j.pre.ac
    have v := j.pre.vc
    have b := k.co
    unfold Motion.f rigidCS
    fun_prop
  have c0 : j.pre.f 0 (k.o 0) = center d := by rw [Motion.base,k.c0]
  let x := fun t => (j.pre.f t (k.o t)).1
  have x0 : x 0 = d.x := by unfold x; rw [c0];rfl
  have cross := mc.snd.abs.eventually_lt k.cr
    (show |(j.pre.f 0 (k.o 0)).2| < k.r 0 by rw [c0,k.r0];exact raw.cut)
  filter_upwards [k.law,cross,shift_inner j.pre (by rw [k.u0];exact raw.left) k.cu,
    shift_inner j.pre (by rw [k.v0];exact raw.right) k.cv,
    j.pre_signed h.left h.sp,j.post_signed h.right h.sq,j.right,
    move_slice h.left j.pre (fun _ => 0) x continuousAt_const mc.fst rfl x0,
    move_slice h.right j.post x j.D mc.fst j.Dc x0 j.D0] with t law cr lo hi hp hq last pre post
  obtain ⟨u,fee,gate⟩ := law
  have sg : Signed (j.pre.g t (spin j.b (j.a t) q)) := by rw [j.join]; exact hq
  obtain ⟨a,ax,ac⟩ := lift_disk j.pre t u.hr u.ord u.src u.dst cr lo hi hp sg fee
    (gate.trans (toll_spin _ _ _).symm)
  rw [j.left] at pre
  rw [last,← j.join] at post
  rw [← ac]
  exact glue a (by rw [ax]; exact pre ⟨le_rfl,le_rfl⟩ hp)
    (by rw [ax]; exact post sg ⟨le_rfl,le_rfl⟩)

def Minimal (N : ℕ) (U : ℝ) : Prop :=
  π/2 ≤ U ∧ ∀ L R zs, StrictRun L zs R → zs.length < N → price zs ≤ U * (R - L)

theorem sweep_fit {U : ℝ} (h : Cut xs ys d) (k : Patch d j s)
    (mn : Minimal (xs ++ d.cost::ys).length U)
    (bad : U < price (xs ++ d.cost::ys))
    (f : ℝ → ℝ) (fc : ContinuousAt f 0) (f0 : f 0 = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), price (xs ++ d.cost::ys) + f t ≤ price (xs ++ s t::ys) →
      Fits (xs ++ s t::ys) (j.D t) := by
  have u : ContinuousAt (fun t => U * (j.D t - 0)) 0 :=
    continuousAt_const.mul (j.Dc.sub continuousAt_const)
  have b : ContinuousAt (fun t => price (xs ++ d.cost::ys) + f t) 0 := continuousAt_const.add fc
  filter_upwards [sweep h k,j.positive,u.eventually_lt b (by simpa [f0] using bad)] with t hm hd gt
  intro le
  obtain ⟨cs,m,o⟩ := hm
  exact DT.Lean18A.fit_of_strict (minimal_bad_strict mn.1 m o (gt.trans_le le)
    (fun L R zs a len => mn.2 L R zs a (by simpa using len))) hd
#print axioms sweep_fit

end
end DT.Turn

