import Graph150
import Bounds
import GraphLabeling

namespace Graceful15

/-- The 22-vertex case is the only graph exclusion still needed after the
kernel-checked search for the 20-vertex case. -/
theorem minimum_of_165_exclusion (h165 : 165 ∉ Sizes) : IsLeast Sizes 180 :=
  minimum_of_two_graph_exclusions FormalSearch.size_150_excluded h165

/-- An unconditional lower bound on the size of every nonempty 15-regular graceful graph. -/
theorem at_least_165 {m : ℕ} (hm : m∈Sizes) : 165≤m := by
  obtain ⟨v,hv,he,ruler⟩ := ruler_of_size hm
  by_contra! smaller
  have orders : (v=16 ∧ m=120) ∨ (v=18 ∧ m=135) ∨ m=150 := by omega
  rcases orders with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | rfl
  · exact Calibrations.noRuler120 ruler
  · exact Calibrations.noRuler135 ruler
  · exact FormalSearch.size_150_excluded hm

/-- The only two possible values of the minimum without the published sparse-ruler bound. -/
theorem minimum_dichotomy : IsLeast Sizes 165 ∨ IsLeast Sizes 180 := by
  by_cases small : 165∈Sizes
  · exact Or.inl ⟨small,fun _ hm => at_least_165 hm⟩
  · exact Or.inr (minimum_of_165_exclusion small)

/-- The published lower bound of 23 marks for length 165 implies the exact graph minimum. -/
theorem minimum_of_published_mark_bound (bound : ∀ v, CompleteRuler v 165 → 23≤v) :
    IsLeast Sizes 180 := by
  apply minimum_of_165_exclusion
  intro hs
  obtain ⟨v,_,he,ruler⟩ := ruler_of_size hs
  have enough := bound v ruler
  omega

/-- The lower bound stated on the unordered edges of an arbitrary finite graph. -/
theorem finite_graph_lower_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → Fin (G.edgeFinset.card+1)) (reg : G.IsRegularOfDegree 15) (grace : GracefulOn G f) :
    165≤G.edgeFinset.card :=
  at_least_165 (size_of_gracefulOn G f reg grace)

#print axioms minimum_of_165_exclusion
#print axioms at_least_165
#print axioms minimum_dichotomy
#print axioms minimum_of_published_mark_bound
#print axioms finite_graph_lower_bound

end Graceful15
