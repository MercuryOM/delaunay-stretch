import Hook22
open DT.Half22
namespace DT.Mixed22
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 40000000
theorem a0_0 : slot 0 middle (.Z .R (.Z .R .Y)) = true := by rfl
theorem a0_1 : slot 1 middle (.Z .R .Y) = true := by rfl
theorem a0_2 : slot 2 middle (.Z .R .Y) = true := by rfl
theorem a0_3 : slot 3 middle (.Z (.Z .R (.X .R .Y)) .Y) = true := by rfl
theorem a0_4 : slot 4 middle .Y = true := by rfl
theorem a0_5 : slot 5 middle .Y = true := by rfl
theorem a0_6 : slot 6 middle (.Z .Y (.Z .Y .Y)) = true := by rfl
theorem a0_7 : slot 7 middle (.Z .Y (.Z .Y (.X (.Z .Y (.X (.Z .Y (.X .Y (.Z .Y .Y))) (.Z .Y (.X (.Z .Y .Y) (.Z .Y .Y))))) (.Z .Y (.X (.Z .Y .Y) (.Z .Y .Y)))))) = true := by rfl
theorem a0_8 : slot 8 middle (.Z .Y (.Z .Y (.X (.Z .Y .Y) .Y))) = true := by rfl
theorem a0_9 : slot 9 middle (.Z .Y .Y) = true := by rfl
theorem a0_10 : slot 10 middle .Y = true := by rfl
theorem a0_11 : slot 11 middle .Y = true := by rfl
theorem every_0 : ∀ p ∈ inList, condition p middle := by
  intro p h
  obtain ⟨i,hi,rfl⟩ := idx h
  change i < 12 at hi
  interval_cases i
  · exact rule a0_0
  · exact rule a0_1
  · exact rule a0_2
  · exact rule a0_3
  · exact rule a0_4
  · exact rule a0_5
  · exact rule a0_6
  · exact rule a0_7
  · exact rule a0_8
  · exact rule a0_9
  · exact rule a0_10
  · exact rule a0_11
#print axioms every_0
theorem a1_0 : slot 0 right .Y = true := by rfl
theorem a1_1 : slot 1 right .Y = true := by rfl
theorem a1_2 : slot 2 right .Y = true := by rfl
theorem a1_3 : slot 3 right .Y = true := by rfl
theorem a1_4 : slot 4 right .Y = true := by rfl
theorem a1_5 : slot 5 right .Y = true := by rfl
theorem a1_6 : slot 6 right .Y = true := by rfl
theorem a1_7 : slot 7 right (.Z .Y (.Z .Y .R)) = true := by rfl
theorem a1_8 : slot 8 right (.Z .Y (.Z (.Z (.X .Y .R) .R) .R)) = true := by rfl
theorem a1_9 : slot 9 right (.Z (.Z .Y (.Z .Y (.X .Y .R))) .R) = true := by rfl
theorem a1_10 : slot 10 right (.Z (.Z .Y .R) .R) = true := by rfl
theorem a1_11 : slot 11 right .R = true := by rfl
theorem every_1 : ∀ p ∈ inList, condition p right := by
  intro p h
  obtain ⟨i,hi,rfl⟩ := idx h
  change i < 12 at hi
  interval_cases i
  · exact rule a1_0
  · exact rule a1_1
  · exact rule a1_2
  · exact rule a1_3
  · exact rule a1_4
  · exact rule a1_5
  · exact rule a1_6
  · exact rule a1_7
  · exact rule a1_8
  · exact rule a1_9
  · exact rule a1_10
  · exact rule a1_11
#print axioms every_1
end
end DT.Mixed22