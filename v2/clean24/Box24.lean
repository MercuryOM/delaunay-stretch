import Identity24
import Tiny24
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

open DT.Lanes24
def Seg.holds (s : Seg) (x : ℝ) := s.l/(s.d:ℝ) ≤ x ∧ x ≤ s.h/(s.d:ℝ)
def Window.mem (v : Window) (u x y : ℝ) := v.ang.holds u ∧ v.dir.holds x ∧ v.ht.holds y
def Window.good (v : Window) : Bool := (0 < v.ang.d) && (0 < v.dir.d) && decide (0 < v.ht.d)
def Global (v : Window) (f : ℝ → ℝ → ℝ → ℝ) :=
  ∀ u x y, v.mem u x y → 0 ≤ f u x y

lemma interp {s : Seg} (v : 0 < s.d) {x : ℝ} (m : s.holds x) :
    ∃ t ∈ Icc (0:ℝ) 1, s.atR t = x := by
  let l := (s.l:ℝ)/s.d
  let h := (s.h:ℝ)/s.d
  change l ≤ x ∧ x ≤ h at m
  have e (t : ℝ) : s.atR t = l+t*(h-l) := by
    unfold Seg.atR l h; ring
  rcases eq_or_lt_of_le (m.1.trans m.2) with r|r
  · exact ⟨0,⟨le_rfl,by norm_num⟩,by rw [e,zero_mul,add_zero];linarith [m.1,m.2]⟩
  have b := sub_pos.mpr r
  exact ⟨(x-l)/(h-l),⟨div_nonneg (sub_nonneg.mpr m.1) b.le,
    (div_le_one b).mpr (by linarith [m.2])⟩,by rw [e,div_mul_cancel₀ _ b.ne'];ring⟩

variable {w z : ℕ} {v : Window} {q : Formula} {s : ℤ}
lemma onWindow {f : Code → Code → Code → Code} {g : ℝ → ℝ → ℝ → ℝ}
    (k : v.good = true)
    (a : confirm w z (loc (radix w) v f) = true) (b : Green (decode z))
    (m : ∀ {t : ℝ × ℝ × ℝ} {u x y : ℝ} {l r h : Code},
      Represents (radix w) t l u → Represents (radix w) t r x →
      Represents (radix w) t h y → Represents (radix w) t (f l r h) (g u x y)) :
    Global v g := by
  simp only [Window.good,Bool.and_eq_true,decide_eq_true_eq] at k
  intro u x y hx
  obtain ⟨i,hi,rfl⟩ := interp k.1.1 hx.1
  obtain ⟨j,hj,rfl⟩ := interp k.1.2 hx.2.1
  obtain ⟨l,hl,rfl⟩ := interp k.2 hx.2.2
  exact safe (t:=(i,j,l)) a b ⟨hi,hj,hl⟩ (m (seg_x k.1.1) (seg_y k.1.2) (seg_z k.2))

lemma bySide (k : v.good = true) (a : confirm w z (yRun w v q s) = true)
    (b : Green (decode z)) : Global v (expr s q) :=
  onWindow (f:=sideP (radix w) q s) k a b (sideP_eq q s)
lemma byD (k : v.good = true) (a : confirm w z (dRun w v q) = true)
    (b : Green (decode z)) : Global v (fun u x _ => exprD q u x) :=
  onWindow (f:=fun l r _ => posP (radix w) q l r) k a b (fun f g _ => posP_eq q f g)
lemma byYsmall (a : confirm w z (loc (radix w) tinyBox (tinyY (radix w))) = true)
    (b : Green (decode z)) : Global tinyBox exprY :=
  onWindow (by rfl) a b tinyY_eq
lemma byDsmall (a : confirm w z (loc (radix w) tinyBox (tinyD (radix w))) = true)
    (b : Green (decode z)) :
    Global tinyBox (fun u x y => P_prof (L0*u) (L0*x) y + 1/10) :=
  onWindow (by rfl) a b tinyD_eq
lemma byVsmall (a : confirm w z (loc (radix w) tinyBox (fun u x _ => tinyV (radix w) u x)) = true)
    (b : Green (decode z)) :
    Global tinyBox (fun u x _ => 115/100 - P_prof (L0*u) (L0*x) 1) :=
  onWindow (by rfl) a b (fun f g _ => tinyV_eq f g)
#print axioms bySide
#print axioms byD

end DT.Fast24

