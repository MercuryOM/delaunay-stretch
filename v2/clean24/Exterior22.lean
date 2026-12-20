import Tight22
import Easy22
import Use22
open Real Set Filter Topology DT.Lean17J DT.Turn DelaunayLean.ExactUpper
open DT.Path19 DT.Anchored19
namespace DT.Half22
noncomputable section
variable {U X z w a b t P Q : ℝ} {x : ℝ → ℝ}

open DT.Int22 DT.Layer20
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
def pair (i j : ℕ) := pairOK (findZ inList i) (findZ outList j)
lemma by_item {i j : ℕ} {t : Tree} (m : item i j t = true) : pair i j := from_charge m
def row (i : ℕ) := ∀ j : ℕ, j < 9 → pair i j
lemma case0 : row 0 := by
  intro j h
  interval_cases j
  · exact by_item r0_0
  · exact by_item r0_1
  · exact by_item r0_2
  · exact by_item r0_3
  · exact by_item r0_4
  · exact by_item r0_5
  · exact by_item r0_6
  · exact by_item r0_7
  · exact by_item r0_8
lemma case1 : row 1 := by
  intro j h
  interval_cases j
  · exact by_item r1_0
  · exact by_item r1_1
  · exact by_item r1_2
  · exact by_item r1_3
  · exact by_item r1_4
  · exact by_item r1_5
  · exact by_item r1_6
  · exact by_item r1_7
  · exact by_item r1_8
lemma case2 : row 2 := by
  intro j h
  interval_cases j
  · exact by_item r2_0
  · exact by_item r2_1
  · exact by_item r2_2
  · exact by_item r2_3
  · exact by_item r2_4
  · exact by_item r2_5
  · exact by_item r2_6
  · exact by_item r2_7
  · exact by_item r2_8
lemma case3 : row 3 := by
  intro j h
  interval_cases j
  · exact by_item r3_0
  · exact by_item r3_1
  · exact by_item r3_2
  · exact by_item r3_3
  · exact by_item r3_4
  · exact by_item r3_5
  · exact by_item r3_6
  · exact by_item r3_7
  · exact by_item r3_8
lemma case4 : row 4 := by
  intro j h
  interval_cases j
  · exact by_item r4_0
  · exact by_item r4_1
  · exact by_item r4_2
  · exact by_item r4_3
  · exact by_item r4_4
  · exact by_item r4_5
  · exact by_item r4_6
  · exact by_item r4_7
  · exact by_item r4_8
lemma case5 : row 5 := by
  intro j h
  interval_cases j
  · exact by_item r5_0
  · exact by_item r5_1
  · exact by_item r5_2
  · exact by_item r5_3
  · exact by_item r5_4
  · exact by_item r5_5
  · exact by_item r5_6
  · exact by_item r5_7
  · exact by_item r5_8
lemma case6 : row 6 := by
  intro j h
  interval_cases j
  · exact by_item r6_0
  · exact by_item r6_1
  · exact by_item r6_2
  · exact by_item r6_3
  · exact by_item r6_4
  · exact by_item r6_5
  · exact by_item r6_6
  · exact by_item r6_7
  · exact by_item r6_8
lemma case7 : row 7 := by
  intro j h
  interval_cases j
  · exact by_item r7_0
  · exact by_item r7_1
  · exact by_item r7_2
  · exact by_item r7_3
  · exact by_item r7_4
  · exact by_item r7_5
  · exact by_item r7_6
  · exact by_item r7_7
  · exact by_item r7_8
lemma case8 : row 8 := by
  intro j h
  interval_cases j
  · exact by_item r8_0
  · exact by_item r8_1
  · exact by_item r8_2
  · exact by_item r8_3
  · exact by_item r8_4
  · exact by_item r8_5
  · exact by_item r8_6
  · exact by_item r8_7
  · exact by_item r8_8
lemma case9 : row 9 := by
  intro j h
  interval_cases j
  · exact by_item r9_0
  · exact by_item r9_1
  · exact by_item r9_2
  · exact by_item r9_3
  · exact by_item r9_4
  · exact by_item r9_5
  · exact by_item r9_6
  · exact by_item r9_7
  · exact by_item r9_8
lemma case10 : row 10 := by
  intro j h
  interval_cases j
  · exact by_item r10_0
  · exact by_item r10_1
  · exact by_item r10_2
  · exact by_item r10_3
  · exact by_item r10_4
  · exact by_item r10_5
  · exact by_item r10_6
  · exact by_item r10_7
  · exact by_item r10_8
lemma case11 : row 11 := by
  intro j h
  interval_cases j
  · exact by_item r11_0
  · exact by_item r11_1
  · exact by_item r11_2
  · exact by_item r11_3
  · exact by_item r11_4
  · exact by_item r11_5
  · exact by_item r11_6
  · exact by_item r11_7
  · exact by_item r11_8
lemma row_cases : ∀ i : ℕ, i < 12 → row i := by
  intro i h
  interval_cases i
  · exact case0
  · exact case1
  · exact case2
  · exact case3
  · exact case4
  · exact case5
  · exact case6
  · exact case7
  · exact case8
  · exact case9
  · exact case10
  · exact case11

lemma idx {p : Zone} {l : List Zone} (m : p ∈ l) : ∃ i < l.length, findZ l i = p := by
  obtain ⟨i,e⟩ := List.mem_iff_get.mp m
  exact ⟨i,i.2,by rw [findZ,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem i.2,Option.getD_some];exact e⟩

theorem table : TableOK := by
  intro p h q m
  obtain ⟨i,hi,rfl⟩ := idx h
  obtain ⟨j,hj,rfl⟩ := idx m
  exact row_cases i hi j hj

theorem major (v : Branch U X x) : Major U x := of_table v table
theorem exterior (v : Branch U X x) : Exterior U (profile U x) := exterior_of v (major v)

theorem target {lag : ℕ} (m : 0 < lag) (lo : fixed.Compare lag) (c : CJ UOut)
    (s : BaseSwitch UOut fixed.X)
    (mix : ∀ y, Branch fixed.U fixed.X y → MixCheck fixed.U (profile fixed.U y)) :
    DT.Target := DT.Central22.target m lo c s (fun _ v => exterior v) mix
#print axioms table
#print axioms major
#print axioms exterior
#print axioms target
#check target
end
end DT.Half22
