import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic

/-! Tang and Ren, Table 1, Journal of Shenzhen University 43 (2026), p. 122.
The published 24-mark ruler at length 180 cannot itself support a 15-regular
graceful graph. This lemma concerns that particular row. -/
namespace Graceful15.Shenzhen

abbrev V := Fin 24

def marks : Array ℕ := #[0,1,2,3,4,5,6,7,78,84,88,93,99,107,115,123,131,139,147,155,163,167,173,180]
def label (i : V) := marks.getD i.val 0
def gap (i j : V) := Nat.dist (label i) (label j)

def central : Finset V := {14,15,17,18}
def required : Finset V := Finset.univ.filter (fun i => i.val < 12 ∨ 21 ≤ i.val)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem forced (u v : V) (hu : u ∈ central) (hv : v ∈ required) :
    0 < gap u v ∧ gap u v ≤ 180 ∧
    ∀ i j : V, i < j → gap i j = gap u v → (i=u ∧ j=v) ∨ (i=v ∧ j=u) := by
  revert u v
  decide +kernel

private theorem contact : ∀ i j : V, i < j → gap i j = 40 →
    (i ∈ central ∧ j ∉ required) ∨ (j ∈ central ∧ i ∉ required) := by decide +kernel

/-- No graph on these particular labels can cover all 180 distances with degree 15. -/
theorem impossible (G : SimpleGraph V) [DecidableRel G.Adj] (reg : G.IsRegularOfDegree 15)
    (cover : ∀ d : ℕ, 0 < d → d ≤ 180 → ∃ i j : V, i < j ∧ G.Adj i j ∧ gap i j = d) :
    False := by
  have allNeighbors (u : V) (hu : u ∈ central) : required = G.neighborFinset u := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      have ⟨hp,hbound,hf⟩ := forced u v hu hv
      obtain ⟨i,j,ord,edge,len⟩ := cover _ hp hbound
      rw [SimpleGraph.mem_neighborFinset]
      rcases hf i j ord len with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact edge
      · exact edge.symm
    · have hcard : required.card = 15 := by decide +kernel
      simp only [SimpleGraph.card_neighborFinset_eq_degree, reg.degree_eq, hcard, le_refl]
  obtain ⟨i,j,ord,edge,len⟩ := cover 40 (by decide) (by decide)
  rcases contact i j ord len with ⟨h,lost⟩ | ⟨h,lost⟩
  · apply lost
    rw [allNeighbors i h, SimpleGraph.mem_neighborFinset]
    exact edge
  · apply lost
    rw [allNeighbors j h, SimpleGraph.mem_neighborFinset]
    exact edge.symm

#print axioms impossible
end Graceful15.Shenzhen
