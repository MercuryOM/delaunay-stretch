import Checks23
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper
open DT.Int22
namespace DT.Safe23
noncomputable section


abbrev Cube := List Mx
def eval (a b c : ℝ) := ev (mEval b c) a
lemma readsM (s t : ℝ) : Reads (mEval s t) := (e_reads t).rows s
lemma readsC (r s t : ℝ) : Reads (eval r s t) := (readsM s t).rows r
lemma equiv (p : Cube) (a b c : ℝ) : eval a b c p = evalPow3 p a b c := by
  rw [eval,ev_sum _ [],evalPow3];simp only [mpow]

variable {V : Type} [Lin V] {f : V → ℝ}
def adjust (l r : ℤ) : List V → List V
  | [] => []
  | t::p => plus [t] (aff l r (adjust l r p))
lemma adjust_eq (m : Reads f) (l r : ℤ) (t : ℝ) (p : List V) :
    ev f t (adjust l r p) = ev f ((l:ℝ)+t*r) p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [adjust,ev_plus m,ev,ev,ev_aff m,ih,ev]; ring

def dAux (n : ℕ) : List V → List V
  | [] => []
  | a::p => Lin.sc (n:ℤ) a :: dAux (n+1) p
def dr (p : List V) := dAux 1 p.tail
lemma dAux_eq (m : Reads f) (n : ℕ) (t : ℝ) (p : List V) :
    ev f t (dAux n p) = n * ev f t p + t * ev f t (dr p) := by
  induction p generalizing n with
  | nil => simp [dr,dAux,ev]
  | cons a p ih =>
    rw [dAux,ev,m.scale,ih,ev]
    change _ = _ + t * ev f t (dAux 1 p)
    rw [ih 1];push_cast;ring
lemma d_ev (m : Reads f) (t : ℝ) (p : List V) :
    HasDerivAt (fun x => ev f x p) (ev f t (dr p)) t := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons a p ih =>
    have y := (((hasDerivAt_id' t).mul ih).const_add (f a))
    change HasDerivAt (fun x => f a+x*ev f x p) (ev f t (dAux 1 p)) t
    rw [dAux_eq m]
    simpa using! y

def align (σ : ℤ) (p : Cube) :=
  adjust 1 (-1) (p.map (fun q => adjust σ (-σ) (q.map (adjust 1 (-2)))))
def P (σ : ℤ) : Cube := align σ profPow3
def du (p : Cube) := dr p
def dz (p : Cube) := p.map dr
def dt (p : Cube) := p.map (List.map dr)

omit [Lin V] in
lemma ev_map {H : Type} [Lin H] (g : H → ℝ) (F : V → H) (s : ℝ) (p : List V) :
    ev g s (p.map F) = ev (g ∘ F) s p := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [List.map_cons,ev,ih]; rfl

lemma align_eq (σ : ℤ) (a b c : ℝ) (p : Cube) :
    eval a b c (align σ p) = eval (1-a) (σ*(1-b)) (1-2*c) p := by
  rw [eval,align,adjust_eq (readsM b c),ev_map]
  have q : mEval b c ∘ (fun t : Mx => adjust σ (-σ) (t.map (adjust 1 (-2)))) =
      mEval (σ*(1-b)) (1-2*c) := by
    ext t
    simp only [Function.comp_apply,mEval,adjust_eq (e_reads c),ev_map]
    have r : e c ∘ adjust 1 (-2) = e (1-2*c) := by
      ext u
      simp only [Function.comp_apply,e,adjust_eq casts]
      congr 1;push_cast;ring
    rw [r];congr 1;push_cast;ring
  rw [q];unfold eval;congr 1;push_cast;ring
lemma normalized (σ : ℤ) (a b c : ℝ) :
    eval a b c (P σ) = evalPow3 profPow3 (1-a) (σ*(1-b)) (1-2*c) := by
  rw [P,align_eq,equiv]

lemma liftDeriv {H J : Type} [Lin H] [Lin J] (F : ℝ → H → ℝ) (T : H → J)
    (G : J → ℝ) (s t : ℝ)
    (m : ∀ p, HasDerivAt (fun x => F x p) (G (T p)) t) (p : List H) :
    HasDerivAt (fun x => ev (F x) s p) (ev G s (p.map T)) t := by
  induction p with
  | nil => exact hasDerivAt_const _ _
  | cons a p ih => exact (m a).add (ih.const_mul s)

lemma d_u (p : Cube) (a b c : ℝ) :
    HasDerivAt (fun x => eval x b c p) (eval a b c (du p)) a :=
  d_ev (readsM b c) a p
lemma d_z (p : Cube) (a b c : ℝ) :
    HasDerivAt (fun x => eval a x c p) (eval a b c (dz p)) b :=
  liftDeriv (fun x => mEval x c) dr (mEval b c) a b (fun t => d_ev (e_reads c) b t) p
lemma d_t (p : Cube) (a b c : ℝ) :
    HasDerivAt (fun x => eval a b x p) (eval a b c (dt p)) c :=
  liftDeriv (fun x => mEval b x) (List.map dr) (mEval b c) a c
    (fun s => liftDeriv e dr (e c) b c (fun u => d_ev casts c u) s) p

#print axioms d_t
end
end DT.Safe23
