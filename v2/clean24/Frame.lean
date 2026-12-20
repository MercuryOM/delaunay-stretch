import Moving
open DelaunayLean.Section6 DT.UpperRedTeam DT.Lean15K DT.Lean16E Real Filter Topology DT.Ladder DT.Lean17E DT.Penalty
namespace DT.Turn
noncomputable section

structure Hinge where
  b : V
  a : ℝ → ℝ
  a0 : a 0 = 0
  ac : ContinuousAt a 0
namespace Hinge
variable (j : Hinge)
def D (t : ℝ) := span j.b (j.a t)
def z (t : ℝ) := endPt j.b (j.a t)
@[simp] theorem z0 : j.z 0 = (1,0) := by simp [z,endPt,j.a0,rotAround,rot2]
@[simp] theorem D0 : j.D 0 = 1 := by
  change dist2 (0,0) (j.z 0) = 1
  simp [dist2]
theorem zc : ContinuousAt j.z 0 := continuousAt_rotAround continuousAt_const j.ac continuousAt_const
theorem Dc : ContinuousAt j.D 0 := continuousAt_dist2 continuousAt_const j.zc
theorem positive : ∀ᶠ t in 𝓝 (0:ℝ), 0 < j.D t :=
  j.Dc.eventually (lt_mem_nhds (by rw [D0];norm_num))

def pre : Motion where
  θ t := -normAngle (0,0) (j.z t)
  v t := (0,0)
  a0 := by simp [normAngle_base]
  v0 := rfl
  ac := (continuousAt_normAngle (by change 0 < j.D 0; simp) continuousAt_const j.zc).neg
  vc := continuousAt_const

def off (t : ℝ) : V := (j.b.1 - cos (j.a t)*j.b.1 + sin (j.a t)*j.b.2,
    j.b.2 - sin (j.a t)*j.b.1 - cos (j.a t)*j.b.2)

def post : Motion where
  θ t := j.pre.θ t + j.a t
  v t := j.pre.f t (j.off t)
  a0 := by rw [j.a0,j.pre.a0,add_zero]
  v0 := by rw [Motion.base];simp [off,j.a0]
  ac := j.pre.ac.add j.ac
  vc := by
    have a := j.pre.ac
    have b := j.pre.vc
    have c := j.ac
    unfold Motion.f off rigidCS
    fun_prop

theorem join (t : ℝ) (p : Sites) :
    j.pre.g t (spin j.b (j.a t) p) = j.post.g t p := by
  funext i
  simp only [Motion.g,act,spin,ofP_toP,rotAround_eq_rigidCS,rigidCS_comp_angle]
  rfl

theorem left (t : ℝ) : j.pre.g t (pole 0) = pole 0 := by
  funext i
  change toP (rigidCS _ _ (0,0) (0,0)) = xy 0 0
  simp [rigidCS,toP]

theorem right : ∀ᶠ t in 𝓝 (0:ℝ), j.post.g t (pole 1) = pole (j.D t) := by
  filter_upwards [j.positive,j.zc.fst.eventually (lt_mem_nhds
    (show 0 < (j.z 0).1 by rw [z0];norm_num))] with t hd hx
  rw [← join]
  funext i
  change toP (rigidCS (cos (-normAngle (0,0) (j.z t))) (sin (-normAngle (0,0) (j.z t))) (0,0)
    (j.z t)) = toP (j.D t,0)
  have u := normMap_eq_rigidCS_angle (u:=(0,0)) (v:=j.z t) hd
    (by simpa using hx.le) (j.z t)
  rw [normTrans_base_general] at u
  rw [← u,normMap_right (u:=(0,0)) (v:=j.z t) hd]
  rfl
where
  normTrans_base_general (v : V) : normTrans (0,0) v = (0,0) := by simp [normTrans]

theorem pre_signed {xs : List Step} {p : Sites} {x : ℝ}
    (h : Slice 0 x (pole 0) xs p) (hp : xs ≠ [] → SplitGate p) :
    ∀ᶠ t in 𝓝 (0:ℝ), Signed (j.pre.g t p) := by
  by_cases ne : xs = []
  · subst xs;cases h
    exact Eventually.of_forall fun t => by rw [left];exact ⟨le_rfl,le_rfl⟩
  exact j.pre.sign (hp ne)

theorem post_signed {ys : List Step} {q : Sites} {x : ℝ}
    (h : Slice x 1 q ys (pole 1)) (hq : ys ≠ [] → SplitGate q) :
    ∀ᶠ t in 𝓝 (0:ℝ), Signed (j.post.g t q) := by
  by_cases ne : ys = []
  · subst ys;cases h
    filter_upwards [j.right] with t k
    rw [k];exact ⟨le_rfl,le_rfl⟩
  exact j.post.sign (hq ne)

end Hinge

end
end DT.Turn

