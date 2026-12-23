import MeshExistencePartA
import Lean13B
import FiniteRayApprox

namespace DT
theorem mesh_exists_for_sites (S : Finset P) : ∃ T : Mesh, T.sites = S := by
  apply Lean13A.exists_mesh_of_faceBoundary_crossing
  intro x hx y hy ne clear bad
  obtain ⟨a, ha, b, hb, ab, ⟨c, eq, emp, side⟩, _, cross⟩ :=
    Lean13B.non_emptyDisk_clear_crossed_by_faceBoundary hx hy ne clear bad
  exact ⟨a, b, ⟨c, ha, hb, ab, eq, emp, side.symm⟩, cross⟩

theorem realize_samples {K : Set P} (A : SiteApprox K) :
    Nonempty (DelaunayRealization K A) := by
  choose mesh sites using fun n => mesh_exists_for_sites (A.sites n)
  exact ⟨⟨mesh, sites⟩⟩
#print axioms mesh_exists_for_sites
#print axioms realize_samples
end DT
