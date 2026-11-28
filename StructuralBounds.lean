import SymmetricPairsParity

/-! A reflected-pair obstruction stated directly for a mathlib simple graph
with its given vertex labeling. The pairs counted below may include nonedges. -/
namespace Graceful15

open FormalSearch

/-- Count unordered pairs of different vertex labels with a prescribed sum.
The smaller label is recorded first. -/
def equalSumPairs {n m : ℕ} (f : Fin n → Mark m) (z : ℤ) :
    Finset (Mark m × Mark m) :=
  let A := Finset.univ.image f
  (A.product A).filter fun p => p.1 < p.2 ∧ (p.1.val : ℤ) + p.2.val = z

/-- In a regular graceful graph each common sum has at most c+1 pairs,
where c is the number of omitted neighbors at any vertex. At equality the
number of unordered pairs of those pairs is even. -/
theorem equal_sum_bound {n m k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Mark m) (hf : Function.Injective f) (hr : G.IsRegularOfDegree k)
    (hg : ∀ d : ℕ, 0 < d → d ≤ m →
      ∃! p : Fin n × Fin n, p.1 < p.2 ∧ G.Adj p.1 p.2 ∧
        Nat.dist (f p.1).val (f p.2).val = d) (z : ℤ) :
    let t := (equalSumPairs f z).card
    t ≤ n-1-k+1 ∧ (t = n-1-k+1 → Even (t.choose 2)) := by
  obtain ⟨R,hR⟩ := realization_on_labels G f hf hr hg
  have eq : R.symmetricPairs z = equalSumPairs f z := by
    simp only [Realization.symmetricPairs, equalSumPairs, hR]
  change _ ∧ _
  rw [← eq]
  exact ⟨R.symmetricPairs_card_le z, R.symmetricPairs_choose_two_even z⟩

/-- Seven distinct pairs with the same sum cannot occur on 22 labels in a
15-regular graceful graph, since seven choose two is odd. -/
theorem at_most_six_equal_sum_pairs {m : ℕ} (G : SimpleGraph (Fin 22)) [DecidableRel G.Adj]
    (f : Fin 22 → Mark m) (hf : Function.Injective f) (hr : G.IsRegularOfDegree 15)
    (hg : ∀ d : ℕ, 0 < d → d ≤ m →
      ∃! p : Fin 22 × Fin 22, p.1 < p.2 ∧ G.Adj p.1 p.2 ∧
        Nat.dist (f p.1).val (f p.2).val = d) (z : ℤ) :
    (equalSumPairs f z).card ≤ 6 := by
  obtain ⟨R,hR⟩ := realization_on_labels G f hf hr hg
  simpa only [Realization.symmetricPairs, equalSumPairs, hR] using
    R.symmetricPairs_card_le_six z

#print axioms equal_sum_bound
#print axioms at_most_six_equal_sum_pairs

end Graceful15
