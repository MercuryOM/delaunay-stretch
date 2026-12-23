import Extract23
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper
open DT.Int22
namespace DT.Safe23
noncomputable section

open DT.Lanes23
variable {u v w : ℝ}
def ft (n : ℕ) := (n.factorial : ℝ)
lemma row_eval (r : Mx) (w v : ℝ)
    (l : r.length ≤ 21) (h : ∀ p ∈ r, p.length ≤ 12) :
    bn (bn ofZ 11 v) 20 w (transform 20 (r.map (transform 11))) =
      ft 20 * ft 11 * mEval w v r := by
  rw [trans_eval (bn_reads casts _ _) _ _ _ (by simpa using l)]
  have s : ev (bn ofZ 11 v) w (r.map (transform 11)) = ft 11 * mEval w v r := by
    clear l
    induction r with
    | nil => simp [ev,m_nil]
    | cons a r ih =>
      rw [List.map_cons,ev,trans_eval casts _ _ _ (h _ (by simp)),
        ih (fun p hp => h p (by simp [hp])),m_cons]
      unfold ft e;ring
  rw [s,mul_assoc];rfl

lemma bnet_eq (p : Cube) (h : within p = true) (u w v : ℝ) :
    bn (bn (bn ofZ 11 v) 20 w) 24 u (bnet p) =
    ft 24 * ft 20 * ft 11 * eval u w v p := by
  simp only [within,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [bnet,trans_eval (bn_reads (bn_reads casts _ _) _ _) _ _ _ (by simpa using h.1)]
  have s := h.2;clear h
  induction p with
  | nil => simp [ev,eval]
  | cons a p ih =>
    have g := ih (fun b t => s b (by simp [t]))
    have c := s a (by simp)
    rw [List.map_cons,ev,row_eval a w v c.1 c.2,eval,ev]
    unfold ft eval at *
    linear_combination u*g

lemma net_value (p : Cube) (u w v : ℝ) :
    evalB3 (net p) u w v = bn (bn (bn ofZ 11 v) 20 w) 24 u p := by
  unfold evalB3 net bn ofZ
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (_:ℝ) = (((p.getD i.val []).getD j.val []).getD k.val 0:ℝ) *
    bernB 11 k.val v * bernB 20 j.val w * bernB 24 i.val u
  ring

lemma map_get {V H : Type} (f : V → H) (p : List V) (x : V) (i : ℕ) :
    (p.map f).getD i (f x) = f (p.getD i x) := by
  simp only [List.getD,List.getElem?_map]
  cases p[i]? <;>rfl

lemma floor_eq (p : Cube) (i : Fin 25) (j : Fin 21) (k : Fin 12) :
    net (grid p) i j k = floorCell (net (bnet p) i j k) := by
  change (((bnet p).map (List.map (List.map floorCell))).getD i.val
    ([].map (List.map floorCell)) |>.getD j.val ([].map floorCell) |>.getD k.val (floorCell 0)) = _
  rw [map_get,map_get,map_get]
  rfl

theorem nominal_nonneg {σ : ℤ} {x : ℕ} (h : packed σ x = true) (gr : Green (decode x))
    (a : u ∈ Icc (0:ℝ) 1) (b : w ∈ Icc (0:ℝ) 1) (c : v ∈ Icc (0:ℝ) 1) :
    0 ≤ eval u w v (output σ) := by
  simp only [packed,Bool.and_eq_true,beq_iff_eq] at h
  rw [←h.2,packed_eq h.1.2] at gr
  have hp : (0:ℝ)<precision := by norm_num [precision]
  have hd : (0:ℝ)<scaleDen := by norm_num [scaleDen,denom,E,R,Nat.factorial]
  have k (i j k) : (net (grid (output σ)) i j k : ℝ) * ((scaleDen:ℝ)/precision) ≤
      net (bnet (output σ)) i j k := by
    rw [floor_eq,← mul_div_assoc,div_le_iff₀ hp]
    unfold floorCell
    exact_mod_cast Int.ediv_mul_le _
      (show (0:ℤ) < scaleDen by exact_mod_cast hd).ne'
  have t := (mul_nonneg (gr _ a _ b _ c) (div_pos hd hp).le).trans
    (green_le (div_pos hd hp).le k u w v a b c)
  rw [net_value,bnet_eq _ h.1.1] at t
  exact nonneg_of_mul_nonneg_right t (by unfold ft;positivity)
#print axioms nominal_nonneg
end
end DT.Safe23
