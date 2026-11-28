import Minimum
import Model

namespace Graceful15.FormalSearch

/-- The original set of graph sizes supplies the regular selected-edge model. -/
theorem realization_of_size {m : ℕ} (h : m ∈ Graceful15.Sizes) :
    ∃ n, 15 < n ∧ n * 15 = 2 * m ∧ Nonempty (Realization n m 15) := by
  obtain ⟨n, hn, G, instanceG, f, hf, he, hr, hg⟩ := h
  have hn' := G.degree_lt_card_verts (⟨0,hn⟩ : Fin n)
  have sum' := G.sum_degrees_eq_twice_card_edges
  refine ⟨n, ?_, ?_, realization_of_graph G f hf hr hg⟩
  · simpa only [hr.degree_eq, Fintype.card_fin] using hn'
  · simpa only [hr.degree_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, he] using sum'

end Graceful15.FormalSearch
