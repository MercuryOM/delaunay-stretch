import Sweep25
import Germ25
import Triple25
open Real Set DT DT.Layer20 DT.Lean13K DT.Lean16H DT.CoverageLedger
open DT.Lean13E DT.Path19 DT.Anchored19 DT.Lean20M DT.Radial21
open DT.Lean23N
open scoped RealInnerProductSpace
namespace DT.Tiles25

set_option maxHeartbeats 2300000
set_option linter.constructorNameAsVariable false
def sigmaHull (b : Beam) (l h : ℕ) := (casesB b.vector l (h-l)).2.2
def chooseIv (first : Bool) (r : Iv) := if first then r else r.neg
def brace (x y : Cell) (first : Bool) (r : Road) (b : Beam) (ρ : ℕ) :=
  let A := roadDir first x r
  let D := b.vectorB y.s.shift
  let q := ivAt ρ
  decide (0 < y.l) && lockConeZ A D q &&
    gapConeZ A D (chooseIv first (sigmaHull b y.l y.h)) q

variable {b : Beam} {p : Plan}
lemma sig_range {i l h : ℕ} (a : l ≤ min i 46) (g : min i 46 ≤ h) :
    (sigmaHull b l h).mem (b.sig i) := by
  have v : (b.vector (min i 46)).mem (unitVec b.angle,b.sig i) :=
    ⟨by rw [unitVec_zero];exact b.cos_mem,by rw [unitVec_one];exact b.sin_mem,b.sig_ok i⟩
  exact (cases_ok (f:=b.vector) a g v).2.2

lemma mark (p : Plan) (b : Beam) (j i : ℕ) :
    (p.rep j (Beam.pts p b i)).2-(p.rep j (Beam.origin p b)).2 =
      Beam.rangeR p b j i*b.sig i := by
  rw [rep_diff]
  simp only [Beam.pts,DT.Layer20.guard,Beam.rangeR]
  ring

lemma caught {x y : Cell} {a c : Skip} {u : Bool} {r : Road}
    (first : Bool) (ρ : ℕ)
    (e : x.s.key = .path r) (d : y.s.key = .line b)
    (k : x.s.allowed u = true) (l : y.s.allowed u = true)
    (s : x.ok = true) (v : roadTest first a x.l x.h r = true)
    (t : c.first = true) (q : brace x y first r b ρ = true)
    (same : x.s.pole p first = y.s.pole p true) :
    Partial p u x y a c := by
  simp only [brace,Bool.and_eq_true,decide_eq_true_eq] at q
  have m := q.1.1
  have anchor : (p.rep y.s.shift (Beam.origin p b)).1 ∈ available p u := by
    apply source_in l
    rw [d];exact Or.inl rfl
  have target (n : ℕ) : (p.rep y.s.shift (Beam.pts p b n)).1 ∈ available p u := by
    apply source_in l
    rw [d];exact Or.inr ⟨n,rfl⟩
  intro z hz w hw
  have n := sweep_real k e s hz first v
  rw [same,Source.pole,d,baseSite] at n
  obtain ⟨du,hu,g,vel,gq,gvel,ng,xz,eq,wind,wind'⟩ := n
  obtain ⟨j,inn⟩ := hw
  rw [Cell.set,d] at j
  obtain ⟨w,ww,rfl⟩ := j
  rcases ww with ⟨rfl,_,_⟩|⟨i,H,E,rfl⟩
  · exact False.elim (inn.1 t (by rw [Source.pole,d];rfl))
  have y₁ : 0 < i := m.trans_le (H.trans (min_le_left i 46))
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero y₁.ne'
  have ts := sig_range (b:=b) H E
  have tb : (chooseIv first (sigmaHull b y.l y.h)).mem
      (if first then b.sig (j+1) else -b.sig (j+1)) := by
    cases first
    · exact Iv.mem_neg ts
    exact ts
  have f := Beam.diff p b y.s.shift (j+1)
  have x₁ := sub_eq_iff_eq_add'.mp f
  refine cone_agrees gq gvel (b.vector_ok y.s.shift) tb (tau_mem ρ) q.1.2 q.2
    xz x₁ ?_ hu (Beam.r_pos p b _ _) ng (b.norm_dir _) wind wind' anchor ?_
  · have z₁ := mark p b y.s.shift (j+1)
    cases first
    · simp only [Bool.false_eq_true,ite_false] at eq ⊢
      congr 1
      linarith only [eq,z₁]
    · simp only [ite_true] at eq ⊢
      rw [abs_sub_comm]
      congr 1
      linarith only [eq,z₁]
  · rw [mul_comm (1.18:ℝ),Beam.r_next,← sub_eq_iff_eq_add'.mp (Beam.diff p b y.s.shift j)]
    exact target j
#print axioms caught

end DT.Tiles25

