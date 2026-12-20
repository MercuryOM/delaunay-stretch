import Half22
open Real Set
namespace DT.Int22
noncomputable section


class Lin (V : Type) where
  z : V
  add : V → V → V
  sc : ℤ → V → V

open Lin
structure Reads {V : Type} [Lin V] (f : V → ℝ) : Prop where
  zero : f z = 0
  plus : ∀ a b, f (add a b) = f a + f b
  scale : ∀ c a, f (sc c a) = (c:ℝ) * f a

instance : Lin ℤ where
  z := 0
  add := (·+·)
  sc := (·*·)
def ofZ (a : ℤ) : ℝ := (a:ℝ)
lemma casts : Reads ofZ := ⟨Int.cast_zero,Int.cast_add,Int.cast_mul⟩

variable {V : Type} [Lin V] {f : V → ℝ}
def ev (f : V → ℝ) (x : ℝ) : List V → ℝ
  | [] => 0
  | c::cs => f c + x * ev f x cs
abbrev L := List ℤ
def e (x : ℝ) := ev ofZ x

def plus : List V → List V → List V
  | [],r => r
  | p,[] => p
  | a::p,b::r => add a b :: plus p r
def scale (n : ℤ) (p : List V) : List V := p.map (sc n)

lemma ev_plus (m : Reads f) (x : ℝ) (p q : List V) :
    ev f x (plus p q) = ev f x p + ev f x q := by
  induction p generalizing q with
  | nil => simp [plus,ev]
  | cons a p ih =>
    cases q
    · simp [plus,ev]
    · simp only [plus,ev,m.plus,ih];ring

lemma ev_scale (m : Reads f) (x : ℝ) (n : ℤ) (p : List V) :
    ev f x (scale n p) = (n:ℝ) * ev f x p := by
  induction p with
  | nil => simp [scale,ev]
  | cons a p ih =>
    change f (sc n a) + x * ev f x (scale n p) = (n:ℝ)*(f a+x*ev f x p)
    rw [m.scale,ih];ring

instance lists : Lin (List V) where
  z := []
  add := plus
  sc := scale
lemma Reads.rows (m : Reads f) (x : ℝ) : Reads (ev f x) :=
  ⟨rfl,ev_plus m x,ev_scale m x⟩
lemma e_reads (x : ℝ) : Reads (e x) := casts.rows x

def times : L → List V → List V
  | [],_ => []
  | a::p,q => plus (scale a q) (z :: times p q)
lemma ev_times (m : Reads f) (x : ℝ) (p : L) (q : List V) :
    ev f x (times p q) = e x p * ev f x q := by
  induction p with
  | nil => simp [times,e,ev]
  | cons a p ih =>
    rw [times,ev_plus m,ev_scale m,ev,m.zero,ih]
    change _ = ((a:ℝ) + x * e x p) * ev f x q
    ring

def aff (l r : ℤ) (p : List V) := plus (scale l p) (z :: scale r p)
lemma ev_aff (m : Reads f) (x : ℝ) (l r : ℤ) (p : List V) :
    ev f x (aff l r p) = ((l:ℝ) + x*r) * ev f x p := by
  rw [aff,ev_plus m,ev_scale m,ev,m.zero,ev_scale m]; ring

def pow (p : L) : ℕ → L
  | 0 => [1]
  | n+1 => times p (pow p n)
lemma ev_pow (x : ℝ) (p : L) (n : ℕ) : e x (pow p n) = e x p ^ n := by
  induction n with
  | zero => simp [pow,e,ev,ofZ]
  | succ n ih =>
    rw [pow, show e x (times p (pow p n)) = _ from ev_times casts x p (pow p n)]
    change e x p * e x (pow p n) = _
    rw [ih,pow_succ']

def den (s : ℤ) : ℕ → L
  | 0 => [1]
  | n+1 => aff s s (den s n)
lemma den_eq (x : ℝ) (s : ℤ) (n : ℕ) : e x (den s n) = ((s:ℝ)+x*s)^n := by
  induction n with
  | zero => simp [den,e,ev,ofZ]
  | succ n ih =>
    rw [den]
    change ev ofZ x (aff _ _ _) = _
    rw [ev_aff casts,pow_succ',← ih];rfl

def attach (p : L) (a : V) := p.map fun k => sc k a
lemma ev_attach (m : Reads f) (x : ℝ) (p : L) (a : V) :
    ev f x (attach p a) = e x p * f a := by
  induction p with
  | nil => simp [attach,e,ev]
  | cons b p ih =>
    change f (sc b a) + x * ev f x (attach p a) = ((b:ℝ)+x*e x p)*f a
    rw [m.scale,ih];ring

def pull (l r s : ℤ) : List V → List V
  | [] => []
  | a::p => plus (attach (den s p.length) a) (aff l r (pull l r s p))

lemma ev_pull (m : Reads f) (x t : ℝ) (l r s : ℤ) (k : (l:ℝ)+x*r=t*(s+x*s)) (p : List V) :
    ev f x (pull l r s p) * ((s:ℝ)+x*s) = ((s:ℝ)+x*s)^p.length * ev f t p := by
  induction p with
  | nil => simp [pull,ev]
  | cons a p ih =>
    rw [pull,ev_plus m,ev_attach m,ev_aff m,den_eq,List.length_cons,pow_succ,ev,k]
    linear_combination t*((s:ℝ)+x*s)*ih

lemma positive_of_pull (m : Reads f) {l r s : ℤ} (hs : 0 < s) (p : List V) {t : ℝ}
    (h : (l:ℝ) ≤ t*s) (j : t*s < (r:ℝ))
    (test : ∀ x : ℝ, 0 ≤ x → 0 ≤ ev f x (pull l r s p)) :
    0 ≤ ev f t p := by
  let u := (t*s-l)/(r-t*s)
  have hn : 0 ≤ u := div_nonneg (sub_nonneg.mpr h) (sub_pos.mpr j).le
  have k : (l:ℝ)+u*r=t*(s+u*s) := by
    have v : u*(r-t*s) = t*s-l := div_mul_cancel₀ _ (sub_pos.mpr j).ne'
    linarith only [v]
  have v := ev_pull m _ _ _ _ _ k p
  have a : (0:ℝ) < s := by exact_mod_cast hs
  have b : 0 < (s:ℝ)+u*s := by positivity
  have w := mul_nonneg (test u hn) b.le
  rw [v] at w
  exact nonneg_of_mul_nonneg_right w (pow_pos b _)

def ok (p : L) := p.all (fun k => decide (0 ≤ k))
lemma ok_nn (p : L) (c : ok p = true) {x : ℝ} (h : 0 ≤ x) : 0 ≤ e x p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    simp only [ok,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at c
    change 0 ≤ (a:ℝ) + x*e x p
    exact add_nonneg (by exact_mod_cast c.1) (mul_nonneg h (ih c.2))

end
end DT.Int22
