import Run220
import Run221
import Join22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Path22
noncomputable section
variable {U X z w a b t P Q : ℝ} {x : ℝ → ℝ}

open DT.Int22


lemma append {d : Bool} (k i j : ℕ) (a : group d k i = true) (b : group d (k+i) j = true) :
    group d k (i+j) = true := by
  unfold group at *
  rw [← List.range'_append_1,List.all_append,a,b];rfl
theorem right_roll : group true 0 63 = true :=
  append 0 8 55 roll0 (append 8 8 47 roll8 (append 16 8 39 roll16
    (append 24 8 31 roll24 (append 32 8 23 roll32 (append 40 8 15 roll40
    (append 48 8 7 roll48 roll56))))))

lemma full {n : ℕ} {d : Bool} (w : group d 0 (n+1) = true) : ∀ j ≤ n, run d j = true := by
  intro j hj
  exact List.all_eq_true.mp w j (List.mem_range'_1.mpr ⟨by omega,by omega⟩)

theorem tiles (b : Branch U X x) (m : z ∈ Icc (-0.83:ℝ) 0.51) :
    Witness U x z := by
  rcases le_total z (-X) with c|c
  · have v := (follow b (full (n:=4) left_roll)).2
    apply v
    norm_num [arc,dest,stride,W_eq]
    exact ⟨by linarith [m.1],c⟩
  · have v := (follow b (full (n:=62) right_roll)).2
    apply v
    norm_num [arc,dest,stride,W_eq]
    exact ⟨c,by linarith [m.2]⟩
#print axioms tiles
end
end DT.Path22
