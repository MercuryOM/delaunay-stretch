import Weights24
import Lean24E
import Lean24G
import Lean24D
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

noncomputable section
def D (q : Formula) := affQ q.d₀ q.d₁
def F (q : Formula) := affQ q.f₀ q.f₁
def N (q : Formula) := affQ q.n₀ q.n₁
variable {q : Formula} {s : ℤ} {u x y : ℝ}

lemma w_range (l : 0 ≤ u) (h : u ≤ 3/2) (m : |x| ≤ 1) {a : ℝ} (k : |a| ≤ 1) :
    |u+a*x| ≤ 5/2 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg l,abs_mul]
  exact (add_le_add h (mul_le_mul k m (abs_nonneg _) (by norm_num))).trans (by norm_num)
lemma t_equal (s u : ℝ) : u-s*(1/L0*sin (L0*u)) =
    (L0*u-s*sin (L0*u))/L0 := by
  have h := L0_pos
  field_simp
lemma w_equal (s u x : ℝ) : u+s*x = (L0*u+s*(L0*x))/L0 := by
  have h := L0_pos
  field_simp
lemma remove_square (u s i a n₀ n₁ : ℝ) :
    (n₀+u*n₁)*a-s*n₁*(i*a^2) = (n₀+(u-s*(i*a))*n₁)*a := by ring

lemma true_side (s : ℤ) (q : Formula) (u x y : ℝ) :
    fused s u y (P_prof (L0*u) (L0*x) y) (phi q.d₀ (u+s*x)) (phi q.d₁ (u+s*x))
      (phi q.f₀ (u+s*x)) (phi q.f₁ (u+s*x)) (phi q.n₀ (u+s*x)) (phi q.n₁ (u+s*x))
      (1/L0) (sin (L0*u)) ((sin (L0*u))^2) (sin (L0*x)) (cos (L0*x)) ((cos (L0*x))^2) =
      Lean24F.side UOut s (L0*u) (L0*x) y (D q) (F q) (N q) := by
  simp only [fused,remove_square u (s:ℝ),t_equal (s:ℝ) u,w_equal (s:ℝ) u x,Lean24F.side,D,F,N,affQ]
  unfold Lean24F.L L0
  ring
lemma actual_side (k : q.ok = true) (l : 0 ≤ u) (h : u ≤ 3/2) (m : |x| ≤ 1)
    (hy : |y| ≤ 1) (hs : |(s:ℝ)| ≤ 1) (r : 0 ≤ expr s q u x y) :
    0 ≤ Lean24F.side UOut s (L0*u) (L0*x) y (D q) (F q) (N q) := by
  obtain ⟨a,b,c,d,e,f⟩ := weight_bounds k (w_range l h m hs)
  have err := (abs_le.mp (fused_safe l h m hs hy (profile_bound l h m hy) a b c d e f)).2
  rw [true_side] at err
  unfold expr at r
  dsimp only at r
  linarith only [r,err]

lemma actual_d (k : q.ok = true) (l : 0 ≤ u) (h : u ≤ 3/2) (m : |x| ≤ 1)
    (e : 0 < (1+x+(3/20)*u)*(1-x-(3/5)*u)) (z : 0 ≤ exprD q u x) :
    0 < D q ((L0*u-sin (L0*u))/L0) ((L0*u+L0*x)/L0) := by
  have wb : |u+x| ≤ 5/2 := by
    simpa using w_range l h m (show |(1:ℝ)| ≤ 1 by norm_num)
  obtain ⟨a,b,-⟩ := weight_bounds k wb
  have err := (abs_le.mp (d_safe l h a b)).2
  have v : 0 < phi q.d₀ (u+x)+(u-(1/L0)*sin (L0*u))*phi q.d₁ (u+x) := by
    unfold exprD affQ at z
    linarith only [z,err,e]
  have tw := t_equal 1 u
  have ww := w_equal 1 u x
  simp only [one_mul] at tw ww
  rw [← tw,← ww]
  exact v
lemma norm_dir {a z y : ℝ} (m : Admissible a z y) :
    |z/L0| ≤ 1 ∧ |y| ≤ 1 := by
  refine ⟨?_,m.2.2.2.2.le⟩
  rw [abs_div,abs_of_pos L0_pos,div_le_iff₀ L0_pos,one_mul,abs_le]
  exact ⟨m.2.2.1.le,m.2.2.2.1.le⟩
lemma L0_cancel (x : ℝ) : L0 * (x/L0) = x := mul_div_cancel₀ _ L0_pos.ne'
lemma accepted_side {a z y : ℝ} (k : q.ok = true) (m : Admissible a z y)
    (h : a/L0 ≤ 3/2) (hs : |(s:ℝ)| ≤ 1) (r : 0 ≤ expr s q (a/L0) (z/L0) y) :
    0 ≤ Lean24F.side UOut s a z y (D q) (F q) (N q) := by
  obtain ⟨g,i⟩ := norm_dir m
  simpa only [L0_cancel] using actual_side k (div_nonneg m.1.le L0_pos.le) h g i hs r

variable {X b α g h v : ℝ}
def verdict (b α g h y v : ℝ) : Prop :=
  F_K UOut (B_prof UOut) α h v ≤ F_K UOut (B_prof UOut) b g y

theorem both_sides (k : q.ok = true) (ht : Touching b α g h y v)
    (hl : 0 < X) (hu : X < 1) (hd : cos X = X) (bmax : b ≤ L0+X) (scale : b/L0 ≤ 3/2)
    (left : 0 ≤ expr 1 q (b/L0) (g/L0) y) (right : 0 ≤ expr (-1) q (α/L0) (h/L0) v)
    (sign : 0 ≤ exprD q (b/L0) (g/L0)) : verdict b α g h y v := by
  have c := Lean24E.effective_sector_pos ht hl hu hd bmax
  have d := actual_d k (div_nonneg ht.left.1.le L0_pos.le) scale (norm_dir ht.left).1 c sign
  simp only [L0_cancel] at d
  exact Lean24F.F_B_le_UOut_of_side_nonneg ht d
    (accepted_side k ht.left scale (by norm_num) left)
    (accepted_side k ht.right ((div_le_div_of_nonneg_right ht.lt.le L0_pos.le).trans scale) (by norm_num) right)
#print axioms both_sides
end

end DT.Fast24

