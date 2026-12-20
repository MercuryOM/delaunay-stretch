import Block25
import Ratios25
import MeshBridge
import Mathlib.Algebra.Polynomial.Roots
open Real Set Filter Topology Metric DT
open scoped RealInnerProductSpace Classical
namespace DT.GP26
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 1800000

def NoThree (S : Finset P) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
    x ≠ y → x ≠ z → y ≠ z → turn x y z ≠ 0

def General (S : Finset P) : Prop := NoThree S ∧ Lean13A.NoFourCocircular S

def UniversalGP (U : ℝ) : Prop :=
  ∀ T : Mesh, General T.sites →
    ∀ x ∈ T.sites, ∀ y ∈ T.sites, x ≠ y → Short T U x y

def RatiosGP : Set ℝ :=
  {t | ∃ T : Mesh, General T.sites ∧ ∃ x ∈ T.sites, ∃ y ∈ T.sites, x ≠ y ∧
    ∃ w : ℝ, Exact25.Shortest T x y w ∧ t = w / dist x y}

lemma inc_eq_zero {x y z w c : P} (a : dist c x = dist c y)
    (b : dist c x = dist c z) (d : dist c x = dist c w) :
    inc x y z w = 0 := by
  have m := four_identity x y z w ((1:ℝ) • c) 1
  rw [score,score,score,score,← a,← b,← d] at m
  simpa using m.symm

def Safe (S : Finset P) (f : P → P) :=
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → x ≠ z → y ≠ z → turn (f x) (f y) (f z) ≠ 0) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
    x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
      inc (f x) (f y) (f z) (f w) ≠ 0)

lemma Safe.general {S : Finset P} {f : P → P} (h : Safe S f) : General (S.image f) := by
  constructor
  · intro x hx y hy z hz
    obtain ⟨u,e,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v,k,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w,m,rfl⟩ := Finset.mem_image.mp hz
    intro i j l
    exact h.1 u e v k w m (mt (congrArg f) i) (mt (congrArg f) j) (mt (congrArg f) l)
  intro x hx y hy z hz a ha
  obtain ⟨u,e,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,k,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨w,m,rfl⟩ := Finset.mem_image.mp hz
  obtain ⟨t,n,rfl⟩ := Finset.mem_image.mp ha
  rintro i j l q r g c ⟨i',j',l'⟩
  exact h.2 u e v k w m t n (mt (congrArg f) i) (mt (congrArg f) j) (mt (congrArg f) l)
    (mt (congrArg f) q) (mt (congrArg f) r) (mt (congrArg f) g) (inc_eq_zero i' j' l')

def para (a : P) (t : ℝ) := vec2 (a 0*t) (a 1+t^2-1)
lemma para_turn (a : P) (x y z : ℝ) :
    turn (para a x) (para a y) (para a z) = a 0*(y-x)*(z-x)*(z-y) := by
  simp only [turn,para,vec2,↓reduceIte,show (1:Fin 2) ≠ 0 by decide];ring
lemma para_inc (a : P) (x y z w : ℝ) :
    inc (para a x) (para a y) (para a z) (para a w) =
      a 0*(y-x)*(z-x)*(w-x)*(z-y)*(w-y)*(w-z)*(x+y+z+w) := by
  rw [Tiles25.inc_by_dot,para_turn,para_turn]
  simp only [Tiles25.cp,para,vec2,↓reduceIte,
    show (1:Fin 2) ≠ 0 by decide];ring
lemma para_one (a : P) : para a 1 = a := by
  ext i;fin_cases i <;>simp [para,vec2]
lemma para_neg_one (a : P) : para a (-1) = mirrorX a := by
  ext i;fin_cases i <;>simp [para,vec2,mirrorX_apply_zero,mirrorX_apply_one]

def code (S : Finset P) (a x : P) : ℝ :=
  if x=a then 1 else if x=mirrorX a then -1 else
    if c : x ∈ S then ((S.equivFin ⟨x,c⟩).val:ℝ)+4 else 4
lemma code_bound (S : Finset P) (a x : P) : -1 ≤ code S a x ∧
    (x = a ∨ x = mirrorX a ∨ 4 ≤ code S a x) := by
  unfold code
  split_ifs <;> simp_all <;> linarith
lemma code_ne {S : Finset P} (a : P) {x y : P} (i : x ∈ S) (j : y ∈ S) (n : x ≠ y) :
    code S a y - code S a x ≠ 0 := by
  by_cases e : x=a
  · subst x
    have h : y ≠ a := n.symm
    by_cases k : y = mirrorX a
    · simp only [code,if_neg h,if_pos k,ite_true];norm_num
    have l := ((code_bound S a y).2.resolve_left h).resolve_left k
    rw [show code S a a=1 by simp [code]]
    linarith
  by_cases h : y=a
  · subst y
    by_cases k : x = mirrorX a
    · simp only [code,if_neg e,if_pos k,ite_true];norm_num
    have l := ((code_bound S a x).2.resolve_left e).resolve_left k
    rw [show code S a a=1 by simp [code]]
    linarith
  by_cases u : x=mirrorX a
  · have v : y ≠ mirrorX a := fun g => n (u.trans g.symm)
    have l := ((code_bound S a y).2.resolve_left h).resolve_left v
    rw [show code S a x = -1 by rw [code,if_neg e,if_pos u]]
    linarith
  by_cases v : y=mirrorX a
  · have l := ((code_bound S a x).2.resolve_left e).resolve_left u
    rw [show code S a y = -1 by rw [code,if_neg h,if_pos v]]
    linarith
  simp only [code,if_neg e,if_neg h,if_neg u,if_neg v,dif_pos i,dif_pos j,sub_ne_zero,
    ne_eq,add_left_inj,Nat.cast_inj,Fin.val_inj,Equiv.apply_eq_iff_eq,Subtype.mk.injEq]
  exact n.symm

lemma sum_ne {S : Finset P} (a : P) {x y z w : P} (i : x ≠ y) (j : x ≠ z) (l : y ≠ z) :
    code S a x+code S a y+code S a z+code S a w ≠ 0 := by
  have p := code_bound S a x
  have q := code_bound S a y
  have t := code_bound S a z
  have v := (code_bound S a w).1
  rcases p with ⟨p,e|e|e⟩ <;> rcases q with ⟨q,f|f|f⟩ <;> rcases t with ⟨t,g|g|g⟩ <;>
    first |exact fun _ => i (e.trans f.symm)| exact fun _ => j (e.trans g.symm) |
      exact fun _ => l (f.trans g.symm) | linarith

lemma parabola (S : Finset P) {a : P} (p : 0 < a 0) :
    ∃ f : P → P, f a=a ∧ f (mirrorX a)=mirrorX a ∧ Safe S f := by
  have h : mirrorX a ≠ a := by
    intro h
    have m := congrArg (fun x : P => x 0) h
    simp only [mirrorX_apply_zero] at m
    linarith
  refine ⟨fun x => para a (code S a x),by simp [code,para_one],
    by simp [code,h,para_neg_one],?_,?_⟩
  · intro x hx y hy z hz e f g
    rw [para_turn]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero p.ne' (code_ne a hx hy e)) (code_ne a hx hz f))
      (code_ne a hy hz g)
  intro x hx y hy z hz w hw i j k l m n
  rw [para_inc]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero p.ne' (code_ne a hx hy i)) (code_ne a hx hz j)) (code_ne a hx hw k))
    (code_ne a hy hz l)) (code_ne a hy hw m)) (code_ne a hz hw n)) (sum_ne a i j l)
#print axioms parabola
end
end DT.GP26
