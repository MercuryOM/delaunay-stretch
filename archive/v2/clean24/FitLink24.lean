import Fit24
open Real Set DT.Lean17J DT.Lean17J.Data DT.Lean18J DT.Lean19J
open DT.Turn DT.Path19 DelaunayLean.ExactUpper DT.Int22
namespace DT.Fast24

open DT.Lean20J.Iv
noncomputable section

lemma band_bound {l h δ : ℤ} {p : L} {m : ℕ} (c : band l h p m δ = true)
    (q : 0 < m) (a : l < h) {x : ℝ} (lo : (l:ℝ) ≤ 2*x) (hi : 2*x ≤ (h:ℝ)) :
    |e x p| ≤ (δ:ℝ) := by
  have d : 0 < (h:ℝ)-l := sub_pos.mpr (by exact_mod_cast a)
  obtain ⟨i,v,b,z⟩ := Safe23.divides q
    (show 0 ≤ (m:ℝ)*(2*x-l)/(h-l) from
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr lo)) d.le)
    (by rw [div_le_iff₀ d];gcongr)
  rw [le_div_iff₀ d] at b
  rw [div_le_iff₀ d] at z
  have y := List.all_eq_true.mp c i (List.mem_range.mpr v)
  simp only [Bool.and_eq_true] at y
  have r : (0:ℤ)<200*(m:ℤ) := by omega
  have ll : (((l*(m:ℤ)+(h-l)*(i:ℤ))*100:ℤ):ℝ) ≤ x*((200*(m:ℤ):ℤ):ℝ) := by
    push_cast;linarith
  have hh : x*((200*(m:ℤ):ℤ):ℝ) < (((l*(m:ℤ)+(h-l)*(i:ℤ))*100+(h-l)*100+1:ℤ):ℝ) := by
    push_cast;linarith
  have v₁ := nn r y.1 ll hh
  have v₂ := nn r y.2 ll hh
  rw [e_plus,e_c] at v₁
  rw [e_minus,e_c] at v₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
lemma t37_eq (x : ℝ) : e x t37 = H * sinPS 18 (ah*x) := by
  norm_num [e,ev,ofZ,t37,H,sinPS,ah,PI,R,Nat.factorial]
  ring
lemma t36_eq (x : ℝ) : e x t36 = H * cosPS 18 (ah*x) := by
  norm_num [e,ev,ofZ,t36,H,cosPS,ah,PI,R,Nat.factorial]
  ring

end

end DT.Fast24
