import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

/-!
# A 15-regular graceful graph with 180 edges

The vertex labels and one representative of each positive difference are given below.
Each row of the pair table continues the preceding row in increasing order of difference.
All finite checks use kernel reduction.
-/

namespace Graceful15

abbrev V := Fin 24

private def marks : Array (Fin 181) := #[
  0, 1, 2, 3, 4, 57, 60, 63, 66, 69, 126, 129,
  134, 139, 144, 149, 154, 159, 164, 169, 174, 176, 178, 180]

/-- The injective label assigned to each of the 24 vertices. -/
def label (i : V) : Fin 181 := marks.getD i.val 0

private def pairs : Array (V × V) := #[
  (0, 1), (1, 3), (8, 9), (20, 22), (11, 12), (7, 9), (19, 21), (10, 12),
  (5, 8), (18, 20), (19, 23), (18, 21), (10, 13), (18, 22), (17, 20), (18, 23),
  (17, 21), (10, 14), (17, 22), (15, 19), (17, 23), (16, 21), (10, 15), (16, 22),
  (11, 16), (16, 23), (15, 21), (10, 16), (15, 22), (14, 20), (15, 23), (14, 21),
  (10, 17), (14, 22), (13, 20), (14, 23), (13, 21), (10, 18), (13, 22), (11, 19),
  (13, 23), (12, 21), (10, 19), (12, 22), (11, 20), (12, 23), (11, 21), (10, 20),
  (11, 22), (10, 21), (11, 23), (10, 22), (4, 5), (3, 5), (2, 5), (4, 6),
  (9, 10), (2, 6), (1, 6), (9, 11), (2, 7), (1, 7), (8, 11), (2, 8),
  (9, 12), (0, 8), (2, 9), (8, 12), (0, 9), (9, 13), (7, 12), (5, 11),
  (8, 13), (6, 12), (9, 14), (7, 13), (5, 12), (8, 14), (6, 13), (9, 15),
  (7, 14), (5, 13), (8, 15), (6, 14), (9, 16), (7, 15), (5, 14), (8, 16),
  (6, 15), (9, 17), (7, 16), (5, 15), (8, 17), (6, 16), (9, 18), (7, 17),
  (5, 16), (8, 18), (6, 17), (9, 19), (7, 18), (5, 17), (8, 19), (6, 18),
  (9, 20), (7, 19), (5, 18), (8, 20), (6, 19), (8, 21), (7, 20), (5, 19),
  (7, 21), (6, 20), (7, 22), (6, 21), (7, 23), (6, 22), (5, 21), (6, 23),
  (5, 22), (4, 10), (3, 10), (2, 10), (4, 11), (3, 11), (2, 11), (1, 11),
  (0, 11), (4, 12), (3, 12), (2, 12), (1, 12), (0, 12), (4, 13), (3, 13),
  (2, 13), (1, 13), (0, 13), (4, 14), (3, 14), (2, 14), (1, 14), (0, 14),
  (4, 15), (3, 15), (2, 15), (1, 15), (0, 15), (4, 16), (3, 16), (2, 16),
  (1, 16), (0, 16), (4, 17), (3, 17), (2, 17), (1, 17), (0, 17), (4, 18),
  (3, 18), (2, 18), (1, 18), (0, 18), (4, 19), (3, 19), (2, 19), (1, 19),
  (0, 19), (4, 20), (3, 20), (4, 21), (1, 20), (0, 20), (3, 22), (4, 23),
  (3, 23), (0, 22), (1, 23), (0, 23)]

/-- The table entry at positive difference `d`. -/
private def pairAt (d : ℕ) : V × V := pairs.getD (d - 1) (0, 0)

private def length (i j : V) : ℕ := Nat.dist (label i).val (label j).val

/-- Two distinct vertices are adjacent when their increasing ordering is the
representative selected for the absolute difference of their labels. -/
def graph : SimpleGraph V where
  Adj i j := i ≠ j ∧ pairAt (length i j) = (min i j, max i j)
  symm := ⟨fun i j h => by
    refine ⟨Ne.symm h.1, ?_⟩
    change pairAt (Nat.dist (label j).val (label i).val) = (min j i, max j i)
    rw [Nat.dist_comm (label j).val (label i).val, min_comm j i, max_comm j i]
    exact h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel graph.Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ pairAt (length i j) = (min i j, max i j)))

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem label_injective : Function.Injective label := by
  have h : ∀ i j : V, label i = label j → i = j := by decide
  exact fun {i j} => h i j

private theorem valid_entries : ∀ t : Fin 180,
    (pairAt (t.val + 1)).1 < (pairAt (t.val + 1)).2 ∧
    length (pairAt (t.val + 1)).1 (pairAt (t.val + 1)).2 = t.val + 1 := by
  decide

/-- Every vertex has exactly 15 neighbors in the mathlib simple graph. -/
theorem regular : graph.IsRegularOfDegree 15 := by
  have check : ∀ v : V, (Finset.univ.filter (graph.Adj v)).card = 15 := by decide
  intro v
  simpa only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] using check v

/-- The edge count follows from regularity and the handshaking lemma. -/
theorem edge_count : graph.edgeFinset.card = 180 := by
  have h := graph.sum_degrees_eq_twice_card_edges
  simp only [regular.degree_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  omega

/-- Every prescribed positive difference occurs on exactly one unordered edge,
represented by its endpoints in increasing vertex order. -/
theorem unique_edge_of_length (d : ℕ) (hpos : 0 < d) (hbound : d ≤ 180) :
    ∃! p : V × V, p.1 < p.2 ∧ graph.Adj p.1 p.2 ∧
      Nat.dist (label p.1).val (label p.2).val = d := by
  let t : Fin 180 := ⟨d - 1, by omega⟩
  have ht : t.val + 1 = d := by dsimp [t]; omega
  have hp := valid_entries t
  rw [ht] at hp
  refine ⟨pairAt d, ⟨hp.1, ?_, hp.2⟩, ?_⟩
  · refine ⟨ne_of_lt hp.1, ?_⟩
    rw [hp.2, min_eq_left hp.1.le, max_eq_right hp.1.le]
  · rintro ⟨i, j⟩ ⟨hlt, hadj, hlen⟩
    have h := hadj.2
    change length i j = d at hlen
    change pairAt (length i j) = (min i j, max i j) at h
    rw [hlen, min_eq_left hlt.le, max_eq_right hlt.le] at h
    exact h.symm

/-- Existence of a simple 15-regular gracefully labelled graph with 180 edges. -/
theorem exists_graceful_regular_graph :
    ∃ (G : SimpleGraph (Fin 24)) (_inst : DecidableRel G.Adj) (f : Fin 24 → Fin 181),
      Function.Injective f ∧ G.edgeFinset.card = 180 ∧ G.IsRegularOfDegree 15 ∧
        ∀ d : ℕ, 0 < d → d ≤ 180 →
          ∃! p : Fin 24 × Fin 24, p.1 < p.2 ∧ G.Adj p.1 p.2 ∧
            Nat.dist (f p.1).val (f p.2).val = d := by
  exact ⟨graph, inferInstance, label, label_injective, edge_count, regular, unique_edge_of_length⟩

end Graceful15

