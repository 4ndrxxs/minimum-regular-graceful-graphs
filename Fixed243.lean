import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

/-! An obstruction for one specific complete ruler in the 243-edge problem. -/
namespace Graceful18.Fixed243

abbrev Vertex := Fin 27

def marks : Array ℕ := #[
  0, 1, 2, 3, 7, 14, 21, 28, 43, 58, 73, 88, 103, 118,
  133, 148, 163, 178, 193, 208, 216, 224, 232, 240, 241, 242, 243]

def label (v : Vertex) : ℕ := marks.getD v.val 0
def gap (u v : Vertex) : ℕ := Nat.dist (label u) (label v)

/-- Vertex 4 carries the label 7. Exactly these 22 other vertices supply a
distance to 7 which no other unordered pair of marks can supply. -/
def forcedNeighbors : Finset Vertex :=
  Finset.univ.filter (fun v => (1 ≤ v.val ∧ v.val ≤ 3) ∨ 8 ≤ v.val)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

private theorem unique_pair : ∀ v ∈ forcedNeighbors,
    0 < gap 4 v ∧ gap 4 v ≤ 243 ∧
    ∀ i j : Vertex, gap i j = gap 4 v →
      (i = 4 ∧ j = v) ∨ (i = v ∧ j = 4) := by decide +kernel

/-- Every graph on these 27 marks realizing every positive distance through
243 has at least 22 neighbors at the mark 7. -/
theorem degree_at_seven (G : SimpleGraph Vertex) [DecidableRel G.Adj]
    (cover : ∀ d : ℕ, 0 < d → d ≤ 243 → ∃ i j, G.Adj i j ∧ gap i j = d) :
    22 ≤ G.degree 4 := by
  have forced : forcedNeighbors ⊆ G.neighborFinset 4 := by
    intro v hv
    obtain ⟨positive, bound, unique⟩ := unique_pair v hv
    obtain ⟨i, j, edge, eq⟩ := cover _ positive bound
    rw [SimpleGraph.mem_neighborFinset]
    rcases unique i j eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact edge
    · exact edge.symm
  have h := Finset.card_le_card forced
  have size : forcedNeighbors.card = 22 := by decide +kernel
  simpa only [size, SimpleGraph.card_neighborFinset_eq_degree] using h

/-- This particular label set cannot realize an 18-regular graceful graph. -/
theorem impossible (G : SimpleGraph Vertex) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree 18)
    (cover : ∀ d : ℕ, 0 < d → d ≤ 243 → ∃ i j, G.Adj i j ∧ gap i j = d) :
    False := by
  have h := degree_at_seven G cover
  rw [reg.degree_eq] at h
  omega

#print axioms degree_at_seven
#print axioms impossible

end Graceful18.Fixed243
