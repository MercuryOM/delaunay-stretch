import Zoom25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

open DT.Radial21
set_option maxHeartbeats 1400000
set_option linter.constructorNameAsVariable false

def changeZ (u v : Iv) : List ℤ → Iv
 | [] => Zero
 | _::cs => (evalZIv cs v).add (u.mul (changeZ u v cs))

noncomputable def factor (u v : ℝ) : List ℤ → ℝ
 | [] => 0
 | _::cs => evalZ cs v + u*factor u v cs

lemma factor_ok (u v : ℝ) (a : List ℤ) : evalZ a u-evalZ a v = (u-v)*factor u v a := by
  induction a with
  | nil => simp [evalZ,factor]
  | cons b cs ih =>
    rw [evalZ,evalZ,factor]
    linear_combination u*ih

variable {u v : ℝ} {U V D : Iv}
lemma changeZ_ok (a : List ℤ) (h : U.mem u) (k : V.mem v) :
    (changeZ U V a).mem (factor u v a) := by
  induction a with
  | nil => exact mem_zero
  | cons b cs ih => exact Iv.mem_add (mem_evalZIv cs V k) (Iv.mem_mul h ih)

def toll : Iv := ⟨-120000000000,120000000000⟩
def vary (d x y : Iv) (a : List ℤ) := d.mul ((changeZ x y a).add toll)
lemma toll_ok (x : ℝ) (h : |x| ≤ 0.0000000012) : toll.mem x := by
  rw [abs_le] at h
  norm_num [toll,Iv.mem,SR,S]
  constructor <;> linarith only [h.1,h.2]

lemma variation {f g : ℝ → ℝ} {a : List ℤ} {m : ℝ}
    (h : U.mem (u-m)) (k : V.mem (v-m)) (d : D.mem (u-v)) (z : u ≤ v)
    (r : ∀ t ∈ Icc u v, HasDerivAt f (g t) t)
    (b : ∀ t ∈ Icc u v, |g t - evalZ (derivZ a) (t-m)| ≤ 0.0000000012) :
    (vary D U V a).mem (f u-f v) := by
  have expr := changeZ_ok a h k
  rcases eq_or_lt_of_le z with e|e
  · subst v
    have l := Iv.mem_mul d (Iv.mem_add expr (toll_ok 0 (by norm_num)))
    simpa only [sub_self,zero_mul] using! l
  let F := fun t => f t-evalZ a (t-m)
  let G := fun t => g t-evalZ (derivZ a) (t-m)
  have j (t) (w : t ∈ Icc u v) : HasDerivAt F (G t) t :=
    (r _ w).sub (Radial21.shift a t m)
  obtain ⟨x,l,i⟩ := exists_hasDerivAt_eq_slope F G e
    (fun _ w => (j _ w).continuousAt.continuousWithinAt)
    (fun _ w => j _ (Ioo_subset_Icc_self w))
  have it := (eq_div_iff (sub_pos.mpr e).ne').mp i
  have m1 := Iv.mem_mul d (Iv.mem_add expr (toll_ok (G x) (b _ (Ioo_subset_Icc_self l))))
  have q := factor_ok (u-m) (v-m) a
  unfold F at it
  convert m1 using 1
  · rfl
  linarith only [it,q]

def deltaFrame (d x y : Iv) : Frame :=
  let m := Iv.ofIntScaled (readSeg 15).m
  let f := vary d (x.sub m) (y.sub m)
  let c := card 15
  ⟨f c.ρ,f c.l,f c.a,f c.b⟩
structure Moving (F : Frame) (p : Plan) (z : ℝ) : Prop where
  r : F.r.mem (rho p z-rho p p.G)
  l : F.l.mem (Ht p z-Ht p p.G)
  a : F.a.mem (Mx p z-Mx p p.G)
  b : F.b.mem (My p z-My p p.G)

lemma deltaFrame_ok {p : Plan} (z : u ∈ times p.X) (w : Radial21.Window 15 u) (n : u ≤ p.G)
    (d : D.mem (u-p.G)) (x : U.mem u) :
    Moving (deltaFrame D U intervalG) p u := by
  have sub : Icc u p.G ⊆ times p.X := Icc_subset_Icc z.1 (goodG p).1.2
  have s := abs_le.mp w
  have t := abs_le.mp (goodG p).2.1
  have f : ∀ r ∈ Icc u p.G, Radial21.Window 15 r :=
    fun _ k => abs_le.mpr ⟨by linarith only [s.1,k.1],by linarith only [t.2,k.2]⟩
  have e := fun r (h : r ∈ Icc u p.G) => estimates (by decide : 15<16) (sub h) (f r h)
  have v := fun r (h : r ∈ Icc u p.G) => (approximation (by decide : 15<16) (sub h) (f r h)).r
  have g := fun r (h : r ∈ Icc u p.G) => rates (sub h) (e r h) (v r h)
  have h := Iv.mem_sub x (Iv.mem_ofIntScaled (readSeg 15).m)
  have k := Iv.mem_sub (goodG p).2.2 (Iv.mem_ofIntScaled (readSeg 15).m)
  refine ⟨variation h k d n (fun _ a => rho_d (sub a)) ?_,
    variation h k d n (fun _ a => ht_d (sub a)) (fun _ a => (g _ a).1),
    variation h k d n (fun _ a => mx_d (sub a)) (fun _ a => (g _ a).2.1),
    variation h k d n (fun _ a => my_d (sub a)) (fun _ a => (g _ a).2.2)⟩
  intro r a
  have t1 := abs_le.mp (e r a).eq
  have t2 := abs_le.mp (v r a)
  have lo := p.s.hx_lo r (Ioo_subset_Icc_self (valid (sub a)))
  have l : 0 < p.s.x r := by linarith
  rw [abs_le,sub_le_iff_le_add,le_sub_iff_add_le]
  constructor
  · rw [le_div_iff₀ l]
    change _ * _ ≤ _
    unfold der at t1
    unfold ctr mid at t1 t2
    linarith only [lo,t1.1,t1.2,t2.1,t2.2]
  · rw [div_le_iff₀ l]
    unfold der at t1
    unfold ctr mid at t1 t2
    linarith only [lo,t1.1,t1.2,t2.1,t2.2]
#print axioms deltaFrame_ok

end DT.Tiles25

