import Bern23
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper
open DT.Int22
namespace DT.Safe23
noncomputable section

open DT.Lanes23
private lemma packFold_prop (w : ℕ) (hw : 0 < w) {α : Type} (enc : α → ℕ) (l : List α)
    (hfit : ∀ x ∈ l, enc x < 2 ^ w) :
    l.foldr (fun x acc => enc x + (acc <<< w)) 0 < 2 ^ (l.length * w) ∧
    ∀ p, (l.foldr (fun x acc => enc x + (acc <<< w)) 0 / 2 ^ (p * w)) % 2 ^ w =
      if h : p < l.length then enc l[p] else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : enc a < 2 ^ w := hfit a (by simp)
    have ⟨htl, hget⟩ := ih (fun x hx => hfit x (by simp [hx]))
    set tail := l.foldr (fun x acc => enc x + (acc <<< w)) 0
    have hsh : tail <<< w = tail * 2 ^ w := Nat.shiftLeft_eq _ _
    constructor
    · simp only [List.foldr_cons, List.length_cons, hsh]
      rw [show (l.length + 1) * w = l.length * w + w by ring, Nat.pow_add]; nlinarith
    · intro p
      change ((enc a + tail <<< w) / 2 ^ (p * w)) % 2 ^ w =
        if h : p < (a :: l).length then enc (a :: l)[p] else 0
      rw [hsh]
      cases p with
      | zero =>
        simp only [Nat.zero_mul, pow_zero, Nat.div_one, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte,
          List.getElem_cons_zero]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
      | succ p' =>
        have hpow : 2 ^ ((p' + 1) * w) = 2 ^ w * 2 ^ (p' * w) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
        rw [hpow, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (by positivity : 0 < 2 ^ w),
          Nat.div_eq_of_lt ha, Nat.zero_add, hget p']
        by_cases hp' : p' < l.length
        · simp [hp', List.getElem_cons_succ]
        · simp [hp', show ¬ p' + 1 < l.length + 1 by omega]

private lemma extract3_div_mod (x w i j k : ℕ) (hj : j < 21) (hk : k < 12) :
    (x / 2 ^ ((i * 252 + j * 12 + k) * w)) % 2 ^ w =
      (((x / 2 ^ (i * (252 * w))) % 2 ^ (252 * w) / 2 ^ (j * (12 * w))) % 2 ^ (12 * w) /
        2 ^ (k * w)) % 2 ^ w := by
  have hd_mod : ∀ (a p q r : ℕ), p + q + r = a →
      ((x / 2 ^ p) % 2 ^ (p + q + r)) = (x / 2 ^ p) % 2 ^ (p + q + r) := fun _ _ _ _ _ => rfl
  have hstep : ∀ (z u d m : ℕ), d + m ≤ u →
      ((z / 2 ^ d) % 2 ^ m) = ((z % 2 ^ u) / 2 ^ d) % 2 ^ m := by
    intro z u d m hle
    have hu : 2 ^ u = 2 ^ d * (2 ^ m * 2 ^ (u - d - m)) := by
      rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
    have hdm := Nat.div_add_mod z (2 ^ u)
    have hrew : z = z % 2 ^ u + (2 ^ m * 2 ^ (u - d - m) * (z / 2 ^ u)) * 2 ^ d := by
      calc z = 2 ^ u * (z / 2 ^ u) + z % 2 ^ u := hdm.symm
        _ = 2 ^ d * (2 ^ m * 2 ^ (u - d - m)) * (z / 2 ^ u) + z % 2 ^ u := by rw [hu]
        _ = z % 2 ^ u + (2 ^ m * 2 ^ (u - d - m) * (z / 2 ^ u)) * 2 ^ d := by ring
    conv_lhs => rw [hrew]
    rw [Nat.add_mul_div_right _ _ (by positivity),
      show 2 ^ m * 2 ^ (u - d - m) * (z / 2 ^ u) =
        2 ^ m * (2 ^ (u - d - m) * (z / 2 ^ u)) by ring,
      Nat.add_mul_mod_self_left]
  have hexp : (i * 252 + j * 12 + k) * w = i * (252 * w) + j * (12 * w) + k * w := by ring
  rw [hexp, Nat.pow_add, Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  rw [hstep ((x / 2 ^ (i * (252 * w))) / 2 ^ (j * (12 * w))) (12 * w) (k * w) w (by nlinarith)]
  rw [hstep (x / 2 ^ (i * (252 * w))) (252 * w) (j * (12 * w)) (12 * w) (by nlinarith)]

private lemma getAt {T : Type} {q : T} {l : List T} {i : ℕ} (h : i < l.length) :
    l.getD i q = l[i] := by rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h];rfl

def net (p : Cube) : Co :=
  fun i j k => ((p.getD i.val []).getD j.val []).getD k.val 0

lemma packed_eq {p : Cube} (h : ready p = true) :
    decode (pCube p) = net p := by
  simp only [ready,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have small (q : Mx) (hq : q ∈ p) (y : L) (hy : y ∈ q) (z : ℤ) (hz : z ∈ y) :
      (z+BInt).toNat < 2^W := by
    obtain ⟨l,r⟩ := (h.2 q hq).2 y hy |>.2 z hz
    unfold BInt B bBits at l r ⊢
    norm_num [W] at *;omega
  have qfit (q : Mx) (hq : q ∈ p) (y : L) (hy : y ∈ q) : pRow y < 2^(12*W) := by
    have v := (packFold_prop W (by decide) (fun z : ℤ => (z+BInt).toNat) y (small q hq y hy)).1
    rw [((h.2 q hq).2 y hy).1] at v; exact v
  have pfit (q : Mx) (hq : q ∈ p) : pPlane q < 2^(252*W) := by
    have v := (packFold_prop (12*W) (by decide) pRow q (qfit q hq)).1
    rw [(h.2 q hq).1] at v;exact v
  funext i j k
  have hi : i.val < p.length := by rw [h.1]; exact i.2
  let q := p[i.val]
  have hq : q ∈ p := List.getElem_mem hi
  have hj : j.val < q.length := by rw [(h.2 q hq).1]; exact j.2
  let y := q[j.val]
  have hy : y ∈ q := List.getElem_mem hj
  have hk : k.val < y.length := by rw [((h.2 q hq).2 y hy).1]; exact k.2
  have h1 : pCube p/2^(i.val*(252*W))%2^(252*W) = pPlane q := by
    have u := (packFold_prop (252*W) (by decide) pPlane p pfit).2 i.val
    rw [dite_eq_left hi] at u;exact u
  have h2 : pPlane q/2^(j.val*(12*W))%2^(12*W) = pRow y := by
    have u := (packFold_prop (12*W) (by decide) pRow q (qfit q hq)).2 j.val
    rw [dite_eq_left hj] at u;exact u
  have h3 : pRow y/2^(k.val*W)%2^W = (y[k.val]+BInt).toNat := by
    have u := (packFold_prop W (by decide) (fun z : ℤ => (z+BInt).toNat) y (small q hq y hy)).2 k.val
    rw [dite_eq_left hk] at u;exact u
  have w : -BInt ≤ y[k.val] := (((h.2 q hq).2 y hy).2 _ (List.getElem_mem hk)).1
  rw [decode,net,getAt hi,getAt hj,getAt hk,getLane,twoPowW,idx,
    extract3_div_mod _ _ _ _ _ j.2 k.2,h1,h2,h3]
  change (((y[k.val]+BInt).toNat:ℤ)-BInt) = y[k.val]
  omega

#print axioms packed_eq
end
end DT.Safe23