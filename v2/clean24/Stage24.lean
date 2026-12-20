import Dual24
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

open DT.Lanes24
def Seg.step (c : Seg) := Lean24G.R / (c.d:ℤ)
def Seg.works (c : Seg) := decide (0 < c.d) && ((c.d:ℤ)*c.step == Lean24G.R)
def link (A B : Seg) :=
  A.works && B.works && Lean24G.check (A.l*A.step) (A.h*A.step) (B.l*B.step) (B.h*B.step)
lemma Seg.rescale {c : Seg} (h : c.works = true) (x : ℤ) :
    (x:ℝ)/c.d = ((x*c.step:ℤ):ℝ)/Lean24G.R := by
  simp only [works,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have d : (0:ℝ) < c.d := by exact_mod_cast h.1
  have b : ((c.d:ℝ)*c.step) = (Lean24G.R:ℝ) := by exact_mod_cast h.2
  have m : (0:ℝ) < (Lean24G.R:ℝ) := by norm_num [Lean24G.R]
  rw [div_eq_div_iff d.ne' m.ne',Int.cast_mul,← b]
  ring
variable {b α g h y v X : ℝ}
lemma coupled {A B : Seg} (m : link A B = true) (t : Touching b α g h y v)
    (u : A.holds (b/L0)) : B.holds (α/L0) := by
  simp only [link,Bool.and_eq_true] at m
  unfold Seg.holds at u ⊢
  rw [Seg.rescale m.1.1,Seg.rescale m.1.1] at u
  rw [Seg.rescale m.1.2,Seg.rescale m.1.2]
  exact Lean24G.alpha_mem_of_check t m.2 u.1 u.2

structure Certificate (I J : Window) (q : Formula) : Prop where
  ld : link I.ang J.ang = true
  ok : q.ok = true
  y : Global I (expr 1 q)
  v : Global J (expr (-1) q)
  d : Global I (fun u x _ => exprD q u x)

structure Scene (X b α g h y v : ℝ) : Prop where
  left : 0 < X
  right : X < 1
  dot : cos X = X
  touch : Touching b α g h y v
  hi : b ≤ L0+X

lemma Scene.small (k : Scene X b α g h y v) : b/L0 ≤ 3/2 := by
  have b0 := Lean24D.b_le_upper k.left k.right k.dot k.hi
  apply (div_le_iff₀ L0_pos).mpr
  unfold L0
  linarith [Real.pi_pos]
lemma Certificate.verifies {I J : Window} {q : Formula} (u : Certificate I J q)
    (k : Scene X b α g h y v) (a : I.ang.holds (b/L0))
    (g₀ : I.dir.holds (g/L0)) (h₀ : J.dir.holds (h/L0))
    (y₀ : I.ht.holds y) (v₀ : J.ht.holds v) : verdict b α g h y v := by
  have m : I.mem (b/L0) (g/L0) y := ⟨a,g₀,y₀⟩
  have n : J.mem (α/L0) (h/L0) v := ⟨coupled u.ld k.touch a,h₀,v₀⟩
  exact both_sides u.ok k.touch k.left k.right k.dot k.hi k.small
    (u.y _ _ _ m) (u.v _ _ _ n) (u.d _ _ _ m)

def allDir : Seg := ⟨-1,1,1⟩
lemma allDir_mem {x : ℝ} (k : |x| ≤ 1) : allDir.holds x := by
  simpa [allDir,Seg.holds] using (abs_le.mp k)
def Regular (l r : ℝ) := ∀ {X b α g h y v : ℝ}, Scene X b α g h y v →
  b/L0 ∈ Icc l r → verdict b α g h y v
lemma Regular.join {l c r : ℝ} (p : Regular l c) (q : Regular c r) : Regular l r := by
  intro X b α g h y v k m
  rcases le_total (b/L0) c with d|d
  · exact p k ⟨m.1,d⟩
  · exact q k ⟨d,m.2⟩

lemma full {A B : Seg} {q : Formula} {l r : ℝ}
    (a : Certificate ⟨A,allDir,allDir⟩ ⟨B,allDir,allDir⟩ q)
    (e : A.l/(A.d:ℝ) = l ∧ A.h/(A.d:ℝ) = r) : Regular l r := by
  intro X b α g h y v k m
  obtain ⟨w,i⟩ := norm_dir k.touch.left
  obtain ⟨z,j⟩ := norm_dir k.touch.right
  exact a.verifies k (show A.holds _ by unfold Seg.holds;rw [e.1,e.2];exact m)
    (allDir_mem w) (allDir_mem z) (allDir_mem i) (allDir_mem j)
#print axioms full

end DT.Fast24

