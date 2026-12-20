import Exterior22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Mixed22
noncomputable section
variable {U X z w a b t P Q : ℝ} {x : ℝ → ℝ}

open DT.Half22 DT.Int22 DT.Path22

def middle : Zone := ⟨-8820000,-4180000,[230764800000000000000,471040000000000000000,243000000000000000000]⟩
def right : Zone := ⟨-5020000,5020000,[154400000000000000000,210000000000000000000]⟩

def allowed (z w : ℝ) := 0 < -(z+w) ∧ -(z+w) ≤ 1.29
def clean (l r u v : ℤ) : Bool := (0 ≤ l+u) || (r+v < -12900000)
def verify (c : Mx) (l r u v : ℤ) : Tree → Bool
  | .Y => mTest c l r u v gridD
  | .R => clean l r u v
  | .X a b => verify c l ((l+r)/2) u v a && verify c ((l+r)/2) r u v b
  | .Z a b => verify c l r u ((u+v)/2) a && verify c l r ((u+v)/2) v b

lemma verify_ok {c : Mx} {l r u v : ℤ} {a : Tree} (s : verify c l r u v a = true)
    (h : cover l r gridD z) (j : cover u v gridD w) (m : allowed z w) :
    0 ≤ mEval z w c := by
  induction a generalizing l r u v with
  | Y => exact mTest_sound (by decide : 0 < gridD) s h j
  | R =>
    simp only [verify,clean,Bool.or_eq_true,decide_eq_true_eq] at s
    norm_num [cover,gridD] at h j
    rcases s with k|k
    · have g := Int.cast_le (R:=ℝ) |>.mpr k
      push_cast at g;linarith [h.1,j.1,m.1]
    · have g := Int.cast_lt (R:=ℝ) |>.mpr k
      push_cast at g;linarith [h.2,j.2,m.2]
  | X p q ih ig =>
    simp only [verify,Bool.and_eq_true] at s
    rcases le_total (z*gridD) (((l+r)/2:ℤ):ℝ) with t|t
    · exact ih s.1 ⟨h.1,t⟩ j
    · exact ig s.2 ⟨t,h.2⟩ j
  | Z p q ih ig =>
    simp only [verify,Bool.and_eq_true] at s
    rcases le_total (w*gridD) (((u+v)/2:ℤ):ℝ) with t|t
    · exact ih s.1 h ⟨j.1,t⟩
    · exact ig s.2 h ⟨t,j.2⟩

def condition (p q : Zone) := ∀ z w, useful p z → useful q w → allowed z w →
    e (((z+w)/2)^2) num * e w q.v ≤ e (((z+w)/2)^2) denom * e z p.v
def slot (i : ℕ) (q : Zone) (t : Tree) :=
  let p := findZ inList i
  verify (matrix p.v q.v) p.l p.r q.l q.r t
lemma rule {i : ℕ} {q : Zone} {t : Tree} (h : slot i q t = true) : condition (findZ inList i) q := by
  intro z w a b m
  have k := verify_ok (c:=matrix (findZ inList i).v q.v) (a:=t) h a b m
  rw [mat_eval] at k
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right k (by norm_num))

def mid (w : ℝ) := 2.307648 + 4.7104*w + 2.43*w^2
def lin (w : ℝ) := 1.544 + 2.1*w
lemma mid_eq (w : ℝ) : evalZ middle.v w = mid w := by
  norm_num [evalZ,middle,mid,SR,S];ring
lemma lin_eq (w : ℝ) : evalZ right.v w = lin w := by
  norm_num [evalZ,right,lin,SR,S];ring
end
end DT.Mixed22
