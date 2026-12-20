import Middle24
import First24
import Last24
import Joined23
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

open DT.Layer20

set_option maxHeartbeats 2000000
lemma end_piece {X b α g h y v : ℝ} (k : Scene X b α g h y v) (m : 1447/1000 ≤ b/L0)
    (z : b ≤ π/2 ∨ ¬ inCentralWindow X b α g h y) : verdict b α g h y v := by
  have n := (le_div_iff₀ L0_pos).mp m
  obtain ⟨bhi,d⟩ := Lean24D.last_strip k.touch k.left k.right k.dot k.hi n z
  have l : b/L0 ≤ 147052/100000 := (div_le_iff₀ L0_pos).mpr bhi
  have a : win19y.ang.holds (b/L0) := by
    norm_num [win19y,Seg.holds]
    constructor <;>linarith only [m,l]
  have Y := (norm_dir k.touch.left).2
  have V := (norm_dir k.touch.right).2
  rcases d with ⟨i,j⟩|⟨i,j⟩|⟨i,j,y0,v0⟩
  · refine sample19.verifies k a ?_ ?_ (allDir_mem Y) (allDir_mem V)
    · norm_num [win19y,Seg.holds,L0];constructor <;>linarith only [i.1,i.2]
    · norm_num [win19v,Seg.holds,L0];constructor <;>linarith only [j.1,j.2]
  · refine sample20.verifies k a ?_ ?_ (allDir_mem Y) (allDir_mem V)
    · norm_num [win20y,Seg.holds,L0];constructor <;>linarith only [i.1,i.2]
    · norm_num [win20v,Seg.holds,L0];constructor <;>linarith only [j.1,j.2]
  · refine sample21.verifies k a ?_ ?_ ?_ ?_
    · norm_num [win21y,Seg.holds,L0];constructor <;>linarith only [i.1,i.2]
    · norm_num [win21v,Seg.holds,L0];constructor <;>linarith only [j.1,j.2]
    · norm_num [win21y,Seg.holds];constructor <;>linarith only [y0,(abs_le.mp Y).2]
    · norm_num [win21v,Seg.holds];constructor <;>linarith only [v0,(abs_le.mp V).1]

theorem base {X : ℝ} (hx : X ∈ Ioo (0:ℝ) 1) (e : cos X = X) :
    BaseSwitch UOut X := by
  intro b α g h y v t m z
  have k : Scene X b α g h y v := ⟨hx.1,hx.2,e,t,m⟩
  rcases le_total (b/L0) (1/400) with a|a
  · exact first_piece t a
  rcases le_total (b/L0) (1447/1000) with r|r
  · exact middle k ⟨a,r⟩
  · exact end_piece k r z

theorem base_fixed : BaseSwitch UOut fixed.X :=
  base fixed.ideal.sel.a.hx fixed.ideal.sel.a.eq

theorem upper : Universal fixed.U := Safe23.upper base_fixed

theorem upper_bound :
    ∃ U : ℝ, 1.59349860184618149760 < U ∧ U < 1.59349860184618149764 ∧ Universal U :=
  ⟨fixed.U,fixed_bound.1,fixed_bound.2,upper⟩

theorem explicit_upper : Universal 1.59349860184618149764 := by
  intro T x hx y hy hne
  obtain ⟨w,r,t⟩ := upper T x hx y hy hne
  exact ⟨w,r,t.trans (mul_le_mul_of_nonneg_right fixed_bound.2.le dist_nonneg)⟩

theorem target {lag : ℕ} (k : 0 < lag) (m : fixed.Compare lag) : DT.Target :=
  Safe23.target k m base_fixed

#print axioms base
#print axioms upper
#print axioms upper_bound
#print axioms explicit_upper
#print axioms target
#check upper
#check upper_bound
#check explicit_upper
#check target

end DT.Fast24

