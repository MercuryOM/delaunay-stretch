import Reach26
import Consistent20
open Real Set Filter Topology Metric DT
open scoped RealInnerProductSpace Classical
namespace DT.GP26
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1800000

open DT.Lean13K DT.Layer20
variable {D : RealConfigJointData} {i j : Idx} {x y : P}
variable {T : ℕ → Mesh} {p q : P} {j' : ℕ → ℕ} {u v : ℕ → P}

open DT.Lean16H DT.CoverageLedger
variable {h H : P → ℝ} {lag : ℕ} {U : ℝ}

lemma no_shortcut (b : BoundaryData D) (fr : ∀ n, Frame D n (T n))
    (f : Blocks D h lag) (k : selfScale D h) (m : MirrorLabels D h) (g : EqOn H h D.K) :
    Long T H := by
  intro j hj x y p q edge xp yq ne
  have pk := site_limit b fr hj (fun n => ((T (j n)).ends (edge n)).1) xp
  have qk := site_limit b fr hj (fun n => ((T (j n)).ends (edge n)).2.1) yq
  obtain ⟨s,v,supp⟩ := limit_support (sampled fr) hj edge xp yq
  rw [g pk,g qk]
  by_contra! gap
  apply barrier_excludes hj edge xp yq
  have e := gap.trans_le (le_abs_self _)
  rcases lt_or_ge (p 0 * q 0) 0 with r|r
  · rcases mul_neg_iff.mp r with ⟨a,l⟩|⟨a,l⟩
    · exact barrier_reverse (opp b fr qk pk l a (support_swap supp))
    exact opp b fr pk qk a l supp
  rcases mul_nonneg_iff.mp r with ⟨a,l⟩|⟨a,l⟩
  · exact tag_right fr (f.right_check k p ⟨pk,a⟩ q ⟨qk,l⟩ s v supp e)
  · exact tag_left fr (f.left_check k m p ⟨pk,a⟩ q ⟨qk,l⟩ s v supp e)

def LowerLimit (T : ℕ → Mesh) (a b : P) (U : ℝ) :=
  ∀ (j : ℕ → ℕ), StrictMono j → ∀ u, (∀ n, Short (T (j n)) u a b) → U ≤ u

structure Family (U : ℝ) (a b : P) (T : ℕ → Mesh) : Prop where
  ne : a ≠ b
  gp : ∀ n, General (T n).sites
  terminals : ∀ n, a ∈ (T n).sites ∧ b ∈ (T n).sites
  limit : LowerLimit T a b U

theorem families (b : BoundaryData D) (f : Blocks D h lag) (k : selfScale D h)
    (m : MirrorLabels D h) (core : Charted D.Core h) (tpl : Charted D.T0 h)
    (cont : ContinuousOn h D.K) (cal : h D.E - h (mirrorX D.E) = U * dist (mirrorX D.E) D.E) :
    ∃ T, Family U (mirrorX D.E) D.E T := by
  choose T fr using frame b
  obtain ⟨H,cts,g⟩ := extend b cont
  have w := no_shortcut b fr f k m g
  have v := ambient_charted T (full_charted k m core tpl) g
  refine ⟨T,mirrorX_E_ne_E D,fun n => (fr n).gen,fun n => (fr n).ends,?_⟩
  intro j hj u routes
  have l : Long (T ∘ j) H := fun i hi => w (j ∘ i) (hj.comp hi)
  have e := route_limit (T ∘ j) (mirrorX D.E) D.E (ambient D T) H
    (ambient_compact b fr) (fun n => inside D T (j n)) cts.continuousOn l v
    (L:=u * dist (mirrorX D.E) D.E) routes
  rw [g (right_terminal D),g (left_terminal D),cal] at e
  exact le_of_mul_le_mul_right e (dist_pos.mpr (mirrorX_E_ne_E D))

theorem of_tests {A B : Part} {z : ℝ} (t : DT.Layer20.Tests D z A B lag) (ca : IsCompact A) (cb : IsCompact B)
    (ua : atAxis A) (ub : atAxis B) (a : Piecewise A) (b : Piecewise B)
    (bd : BoundaryData D) (cal : z-(-z)=U*dist (mirrorX D.E) D.E) :
    ∃ T, Family U (mirrorX D.E) D.E T := by
  obtain ⟨h,cont,x,y,k,m,r,s⟩ := t.labels ca cb ua ub
  have core := a h x
  have tpl := b h (by simpa using y 0)
  rw [t.a] at core
  rw [t.b] at tpl
  exact families bd (t.blocks x y) k m core tpl cont (by rw [r,s,cal])
#print axioms no_shortcut
#print axioms families
#print axioms of_tests

end
end DT.GP26

