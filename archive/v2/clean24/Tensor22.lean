import Matrix22
import Tiles22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Half22
noncomputable section
variable {U X z w a b t P Q : ℝ} {x : ℝ → ℝ}

open DT.Int22 DT.Path22
def gridD : ℤ := 10000000
def penalty : L := [-289940000000000000000,-380000000000000000000]
def gaplet : L := [400000000000000000]
structure Zone where
  l : ℤ
  r : ℤ
  v : L

def whole : List Zone :=
  ⟨-8790000,-8300000,gaplet⟩ :: book.map (fun t => (⟨100000*t.l,100000*t.r,t.p⟩ : Zone)) ++
    [⟨5100000,5920000,gaplet⟩]
def westZ (u : Zone) : Zone := ⟨u.l,min u.r (-7630000),plus u.v penalty⟩
def eastZ (u : Zone) : Zone := ⟨max u.l (-7630000),u.r,u.v⟩
def inList : List Zone :=
  ((whole.filter (fun u => decide (u.l < -7630000))).map westZ) ++
  ((whole.filter (fun u => decide (-7630000 < u.r))).map eastZ)
def other (u : Tile) : Zone := ⟨max (-7620000) (100000*u.l),min (100000*u.r) 5020000,u.q⟩
def outList := book.map other

inductive Tree
  | Y
  | R
  | X : Tree → Tree → Tree
  | Z : Tree → Tree → Tree
def skip (l r u v : ℤ) : Bool :=
  (0 ≤ l+u) || (r+v < -12900000) ||
    ((-2839186 ≤ l) && (r ≤ -2838966) && (-3989923 ≤ u) && (v ≤ -3989823))
def check (c : Mx) (l r u v : ℤ) : Tree → Bool
  | .Y => mTest c l r u v gridD
  | .R => skip l r u v
  | .X a b => check c l ((l+r)/2) u v a && check c ((l+r)/2) r u v b
  | .Z a b => check c l r u ((u+v)/2) a && check c l r ((u+v)/2) v b

def relevant (z w : ℝ) := 0 < -(z+w) ∧ -(z+w) ≤ 1.29 ∧ ¬pocket z w
def useful (u : Zone) (z : ℝ) := cover u.l u.r gridD z

lemma skip_sound {l r u v : ℤ} (s : skip l r u v = true)
    (h : cover l r gridD z) (j : cover u v gridD w) (m : relevant z w) : False := by
  simp only [skip,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at s
  norm_num [cover,gridD] at h j
  rcases s with (a|a)|⟨⟨⟨a,b⟩,c⟩,d⟩
  · have k := Int.cast_le (R:=ℝ) |>.mpr a
    push_cast at k;linarith [m.1,h.1,j.1]
  · have k := Int.cast_lt (R:=ℝ) |>.mpr a
    push_cast at k;linarith [m.2.1,h.2,j.2]
  apply m.2.2
  have l₁ := Int.cast_le (R:=ℝ) |>.mpr a
  have l₂ := Int.cast_le (R:=ℝ) |>.mpr b
  have l₃ := Int.cast_le (R:=ℝ) |>.mpr c
  have l₄ := Int.cast_le (R:=ℝ) |>.mpr d
  push_cast at l₁ l₂ l₃ l₄
  exact ⟨⟨by linarith [h.1],by linarith [h.2]⟩,⟨by linarith [j.1],by linarith [j.2]⟩⟩

lemma check_sound {c : Mx} {l r u v : ℤ} {a : Tree} (s : check c l r u v a = true)
    (h : cover l r gridD z) (j : cover u v gridD w) (m : relevant z w) :
    0 ≤ mEval z w c := by
  induction a generalizing l r u v with
  | Y => exact mTest_sound (by decide : 0 < gridD) s h j
  | R => exact False.elim (skip_sound s h j m)
  | X p q ih ig =>
    simp only [check,Bool.and_eq_true] at s
    rcases le_total (z*gridD) (((l+r)/2:ℤ):ℝ) with t|t
    · exact ih s.1 ⟨h.1,t⟩ j
    · exact ig s.2 ⟨t,h.2⟩ j
  | Z p q ih ig =>
    simp only [check,Bool.and_eq_true] at s
    rcases le_total (w*gridD) (((u+v)/2:ℤ):ℝ) with t|t
    · exact ih s.1 h ⟨j.1,t⟩
    · exact ig s.2 h ⟨t,j.2⟩

def charge (p q : Zone) (t : Tree) := check (matrix p.v q.v) p.l p.r q.l q.r t
def pairOK (p q : Zone) : Prop := ∀ z w, useful p z → useful q w → relevant z w →
    e (((z+w)/2)^2) num * e w q.v ≤ e (((z+w)/2)^2) denom * e z p.v
lemma from_charge {p q : Zone} {t : Tree} (s : charge p q t = true) : pairOK p q := by
  intro z w h j m
  have v := check_sound (c:=matrix p.v q.v) (a:=t) s h j m
  rw [mat_eval] at v
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right v (by norm_num))

def findZ (l : List Zone) (j : ℕ) := l.getD j ⟨0,0,[]⟩
def item (i j : ℕ) (t : Tree) := charge (findZ inList i) (findZ outList j) t
#print axioms from_charge
end
end DT.Half22
