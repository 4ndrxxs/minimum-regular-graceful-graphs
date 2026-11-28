import Result

/-! The reduction from the minimum-edge question to four sparse-ruler bounds.
The four exclusions are explicit mathematical hypotheses of the theorem below. -/

namespace Graceful15

/-- A set of `v` distinct integer marks in `[0,m]` measuring every positive distance through `m`. -/
def CompleteRuler (v m : ℕ) : Prop :=
  ∃ f : Fin v → Fin (m + 1), Function.Injective f ∧
    ∀ d : ℕ, 0 < d → d ≤ m → ∃ i j, Nat.dist (f i).val (f j).val = d

/-- Edge counts of nonempty finite simple 15-regular graphs with a graceful labeling. -/
def Sizes : Set ℕ := {m | ∃ v : ℕ, 0 < v ∧
  ∃ (G : SimpleGraph (Fin v)) (_inst : DecidableRel G.Adj) (f : Fin v → Fin (m + 1)),
    Function.Injective f ∧ G.edgeFinset.card = m ∧ G.IsRegularOfDegree 15 ∧
      ∀ d : ℕ, 0 < d → d ≤ m → ∃! p : Fin v × Fin v,
        p.1 < p.2 ∧ G.Adj p.1 p.2 ∧ Nat.dist (f p.1).val (f p.2).val = d}

theorem size_180 : 180 ∈ Sizes := by
  exact ⟨24, by decide, exists_graceful_regular_graph⟩

/-- Every realized edge count gives a complete ruler with the appropriate order. -/
theorem ruler_of_size {m : ℕ} (hsize : m ∈ Sizes) :
    ∃ v, 15 < v ∧ v * 15 = 2 * m ∧ CompleteRuler v m := by
  obtain ⟨v, hv, G, inst, f, hinj, hm, hreg, hlength⟩ := hsize
  have hvgt : 15 < v := by
    have h := G.degree_lt_card_verts (⟨0, hv⟩ : Fin v)
    simpa only [hreg.degree_eq, Fintype.card_fin] using h
  have hsum : v * 15 = 2 * m := by
    have h := G.sum_degrees_eq_twice_card_edges
    simpa only [hreg.degree_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, hm] using h
  refine ⟨v, hvgt, hsum, f, hinj, ?_⟩
  intro d hp hb
  obtain ⟨⟨i, j⟩, ⟨_, _, h⟩, _⟩ := hlength d hp hb
  exact ⟨i, j, h⟩

/-- The positive construction and the four stated ruler exclusions imply the exact minimum. -/
theorem minimum_of_ruler_exclusions
    (h120 : ¬ CompleteRuler 16 120) (h135 : ¬ CompleteRuler 18 135)
    (h150 : ¬ CompleteRuler 20 150) (h165 : ¬ CompleteRuler 22 165) :
    IsLeast Sizes 180 := by
  refine ⟨size_180, ?_⟩
  intro m hs
  obtain ⟨v, hvgt, hsum, ruler⟩ := ruler_of_size hs
  by_contra! h
  have cases' : (v = 16 ∧ m = 120) ∨ (v = 18 ∧ m = 135) ∨
      (v = 20 ∧ m = 150) ∨ (v = 22 ∧ m = 165) := by omega
  rcases cases' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h120 ruler
  · exact h135 ruler
  · exact h150 ruler
  · exact h165 ruler

#print axioms size_180
#print axioms minimum_of_ruler_exclusions

end Graceful15
