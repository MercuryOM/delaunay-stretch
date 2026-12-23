import Bound23
open DT.Lean19J
namespace DT.Lanes23
variable {a : Fin 3} {r p : ℕ}
abbrev Tri := Fin 25 × Fin 21 × Fin 12
def addr (t : Tri) := idx t.1 t.2.1 t.2.2
def row (a : Fin 3) (t : Tri) : ℕ :=
  if a = 0 then t.1.val else if a = 1 then t.2.1.val else t.2.2.val
def first (a : Fin 3) (t : Tri) := addr t - row a t * gap a
lemma row_lt (a : Fin 3) (t : Tri) : row a t < dim a := by
  fin_cases a <;> norm_num [row,dim,shape]
lemma addr_bound (t : Tri) : addr t < totalLanes := by
  unfold totalLanes addr idx;omega
lemma addr_ge (t : Tri) : row a t * gap a ≤ addr t := by
  fin_cases a <;> norm_num [row,gap,shape,addr,idx] <;>omega
lemma locate (t : Tri) : first a t + row a t * gap a = addr t :=
  Nat.sub_add_cancel (addr_ge t)
lemma mask_lane (a : Fin 3) (p : ℕ) :
    getLane (mask a) p = if p / (dim a * gap a) < copies a ∧
       p % (dim a * gap a) / gap a < 1 then low else 0 := by
  unfold mask
  rw [getLane_and,getLane_blockMask _ _ _ _ (gap_pos a) (dim_pos a) p,
    lowMask,getLane_const_mul_oneMask small]
  split_ifs with q r
  · rw [Nat.and_comm,laneMask,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (show low < 2^W from small)]
  · exfalso
    fin_cases a <;> norm_num [dim,copies,shape,gap,totalLanes] at q r <;>omega
  all_goals simp

set_option maxHeartbeats 800000 in
lemma only_mask (hr : r < dim a) (t : Tri) :
    getLane (mask a <<< (r*stride a)) (addr t) = if row a t = r then low else 0 := by
  rw [stride,← mul_assoc,getLane_shl_mul,mask_lane]
  fin_cases a <;>
    norm_num [dim,copies,shape,gap,addr,row,idx] at hr ⊢ <;>
    split_ifs <;> first | rfl | omega

lemma index_piece (x : ℕ) (b : Bool) (hr : r < dim a) (t : Tri) :
    getLane (piece a x b r) (addr t) =
    if row a t = (if b then deg a-r else r) then
      (getLane (accumulate a x r >>> r) (if b then addr t else first a t) &&& low)
    else 0 := by
  have g : deg a-r < dim a := by unfold deg;omega
  cases b
  · have y := only_mask hr t
    rw [stride,← mul_assoc,getLane_shl_mul] at y
    simp only [piece,Bool.false_eq_true,ite_false,stride,← mul_assoc,getLane_shl_mul,getLane_and]
    by_cases q : row a t = r
    · subst r
      rw [ite_eq_left (addr_ge t),ite_eq_left rfl] at y
      rw [ite_eq_left (addr_ge t),ite_eq_left rfl,y]
      rfl
    rw [ite_eq_right q] at y ⊢
    split_ifs at y ⊢ <;>simp_all
  · simp only [piece,ite_true,getLane_and,only_mask g t]
    split <;>simp
lemma collected (x : ℕ) (b : Bool) (t : Tri) {m : ℕ} (h : m ≤ dim a) :
    let r := if b then deg a-row a t else row a t
    getLane (collect a x b m) (addr t) =
      if r < m then getLane (accumulate a x r >>> r) (if b then addr t else first a t) &&& low
      else 0 := by
  have v := row_lt a t
  have d : deg a + 1 = dim a := by unfold deg;omega
  induction m with
  | zero => simp [collect,getLane]
  | succ n ih =>
    have k : n < dim a := h
    rw [collect,getLane_or,ih k.le,index_piece x b k]
    dsimp only
    have cond : row a t = (if b then deg a - n else n) ↔ (if b then deg a-row a t else row a t) = n := by
      cases b <;>simp <;>omega
    simp only [cond]
    generalize (if b then deg a-row a t else row a t) = i
    rcases lt_trichotomy i n with l|l|l
    · simp [l,l.ne,lt_trans l (Nat.lt_succ_self n)]
    · subst i; simp
    · simp [not_lt.mpr l.le,l.ne',not_le.mpr l]
lemma half_val {x : ℕ} (hx : fits x) (a : Fin 3) (b : Bool) (t : Tri) :
    let r := if b then deg a-row a t else row a t
    getLane (half a x b) (addr t) =
      getLane (accumulate a x r) (if b then addr t else first a t) / 2^r := by
  have l := row_lt a t
  have h : (if b then deg a-row a t else row a t) < dim a := by unfold deg;split <;>omega
  rw [half,collected x b t le_rfl]
  dsimp only
  rw [ite_eq_left h,round_lane h _ (bounded hx h _)]
#print axioms half_val
end DT.Lanes23
