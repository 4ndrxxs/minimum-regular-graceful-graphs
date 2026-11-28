import Calibrations

namespace Graceful15

/-- The remaining graph-specific lower bounds after the two unconditional ruler proofs. -/
theorem minimum_of_two_graph_exclusions (h150 : 150 ∉ Sizes) (h165 : 165 ∉ Sizes) :
    IsLeast Sizes 180 := by
  refine ⟨size_180, ?_⟩
  intro m hs
  obtain ⟨v, hv, he, ruler⟩ := ruler_of_size hs
  by_contra! h
  have cases' : (v = 16 ∧ m = 120) ∨ (v = 18 ∧ m = 135) ∨ m = 150 ∨ m = 165 := by
    omega
  rcases cases' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl | rfl
  · exact Calibrations.noRuler120 ruler
  · exact Calibrations.noRuler135 ruler
  · exact h150 hs
  · exact h165 hs

#print axioms minimum_of_two_graph_exclusions

end Graceful15
