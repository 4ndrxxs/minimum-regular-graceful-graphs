import GraphLabeling

/-! A 26-vertex, 221-edge witness for Pegg's degree-17 prediction. The table
indexes unordered edges by positive differences in increasing order. -/
namespace Graceful17

abbrev V := Fin 26

private def marks : Array (Fin 222) := #[
  0, 1, 2, 3, 7, 8, 9, 15, 23, 31, 48, 65, 82,
  99, 116, 133, 150, 167, 184, 193, 202, 205, 211, 216, 220, 221]

def label (v : V) : Fin 222 := marks.getD v.val 0

private def pairs : Array (V × V) := #[
  (5, 6), (4, 6), (0, 3), (3, 4), (22, 23), (3, 6), (5, 7), (0, 5),
  (0, 6), (22, 25), (21, 23), (3, 7), (2, 7), (1, 7), (21, 24), (4, 8),
  (9, 10), (18, 20), (20, 25), (3, 8), (2, 8), (1, 8), (19, 23), (4, 9),
  (8, 10), (17, 19), (18, 22), (19, 25), (2, 9), (1, 9), (0, 9), (18, 23),
  (7, 10), (9, 11), (17, 20), (18, 24), (18, 25), (17, 21), (6, 10), (5, 10),
  (4, 10), (8, 11), (16, 19), (17, 22), (3, 10), (2, 10), (1, 10), (0, 10),
  (17, 23), (7, 11), (9, 12), (16, 20), (17, 24), (17, 25), (16, 21), (6, 11),
  (5, 11), (4, 11), (8, 12), (15, 19), (16, 22), (3, 11), (2, 11), (1, 11),
  (0, 11), (16, 23), (7, 12), (14, 18), (15, 20), (16, 24), (16, 25), (15, 21),
  (6, 12), (5, 12), (4, 12), (8, 13), (14, 19), (15, 22), (3, 12), (2, 12),
  (1, 12), (0, 12), (15, 23), (7, 13), (13, 18), (14, 20), (15, 24), (15, 25),
  (14, 21), (6, 13), (5, 13), (4, 13), (8, 14), (13, 19), (14, 22), (3, 13),
  (2, 13), (1, 13), (0, 13), (14, 23), (7, 14), (9, 15), (13, 20), (14, 24),
  (14, 25), (13, 21), (6, 14), (5, 14), (4, 14), (8, 15), (12, 19), (13, 22),
  (3, 14), (2, 14), (1, 14), (0, 14), (13, 23), (7, 15), (9, 16), (12, 20),
  (13, 24), (13, 25), (12, 21), (6, 15), (5, 15), (4, 15), (8, 16), (11, 19),
  (12, 22), (3, 15), (2, 15), (1, 15), (0, 15), (12, 23), (7, 16), (9, 17),
  (11, 20), (12, 24), (12, 25), (11, 21), (6, 16), (5, 16), (4, 16), (8, 17),
  (10, 19), (11, 22), (3, 16), (2, 16), (1, 16), (0, 16), (11, 23), (7, 17),
  (9, 18), (10, 20), (11, 24), (11, 25), (10, 21), (6, 17), (5, 17), (4, 17),
  (8, 18), (9, 19), (10, 22), (3, 17), (2, 17), (1, 17), (0, 17), (10, 23),
  (7, 18), (8, 19), (9, 20), (10, 24), (10, 25), (9, 21), (6, 18), (5, 18),
  (4, 18), (7, 19), (8, 20), (9, 22), (3, 18), (2, 18), (1, 18), (0, 18),
  (5, 19), (4, 19), (7, 20), (8, 22), (9, 24), (9, 25), (2, 19), (1, 19),
  (8, 23), (5, 20), (4, 20), (6, 21), (5, 21), (4, 21), (3, 20), (2, 20),
  (7, 23), (6, 22), (2, 21), (1, 21), (0, 21), (7, 25), (6, 23), (3, 22),
  (2, 22), (1, 22), (6, 24), (5, 24), (5, 25), (4, 25), (1, 23), (0, 23),
  (3, 24), (2, 24), (1, 24), (0, 24), (0, 25)]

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

private theorem valid_entries : ∀ t : Fin 221,
    (pairAt (t.val + 1)).1 < (pairAt (t.val + 1)).2 ∧
    length (pairAt (t.val + 1)).1 (pairAt (t.val + 1)).2 = t.val + 1 := by
  decide

/-- Every vertex has exactly 17 neighbors in the mathlib simple graph. -/
theorem regular : graph.IsRegularOfDegree 17 := by
  have check : ∀ v : V, (Finset.univ.filter (graph.Adj v)).card = 17 := by decide
  intro v
  simpa only [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter] using check v

/-- The edge count follows from regularity and the handshaking lemma. -/
theorem edge_count : graph.edgeFinset.card = 221 := by
  have h := graph.sum_degrees_eq_twice_card_edges
  simp only [regular.degree_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  omega

/-- Every prescribed positive difference occurs on exactly one unordered edge,
represented by its endpoints in increasing vertex order. -/
theorem unique_edge_of_length (d : ℕ) (hpos : 0 < d) (hbound : d ≤ 221) :
    ∃! p : V × V, p.1 < p.2 ∧ graph.Adj p.1 p.2 ∧
      Nat.dist (label p.1).val (label p.2).val = d := by
  let t : Fin 221 := ⟨d - 1, by omega⟩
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

/-- An explicit graph and labeling, stated on actual unordered edges. -/
theorem witness :
    ∃ (G : SimpleGraph (Fin 26)) (_ : DecidableRel G.Adj) (f : Fin 26 → Fin 222),
      G.edgeFinset.card = 221 ∧ G.IsRegularOfDegree 17 ∧ Graceful15.GracefulOn G f :=
  ⟨graph, inferInstance, label, edge_count, regular,
    (Graceful15.gracefulOn_iff_ordered graph label).2 ⟨label_injective, unique_edge_of_length⟩⟩

/-- All sizes allowed by a nonempty finite simple 17-regular graceful graph. -/
def Sizes : Set ℕ := {m | ∃ n : ℕ, 0<n ∧
  ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj) (f : Fin n → Fin (m+1)),
    G.edgeFinset.card=m ∧ G.IsRegularOfDegree 17 ∧ Graceful15.GracefulOn G f}

theorem size_221 : 221∈Sizes := ⟨26,by decide,witness⟩

theorem ruler_of_size {m : ℕ} (h : m∈Sizes) :
    ∃ n, 17<n ∧ n*17=2*m ∧ Graceful15.CompleteRuler n m := by
  obtain ⟨n,hn,G,inst,f,count,reg,grace⟩ := h
  have order : 17<n := by
    simpa only [reg.degree_eq,Fintype.card_fin] using G.degree_lt_card_verts (⟨0,hn⟩ : Fin n)
  have handshake : n*17=2*m := by
    simpa only [reg.degree_eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,count] using G.sum_degrees_eq_twice_card_edges
  obtain ⟨injective,lengths⟩ := (Graceful15.gracefulOn_iff_ordered G f).1 grace
  refine ⟨n,order,handshake,f,injective,?_⟩
  intro d pos bound
  obtain ⟨⟨i,j⟩,⟨_,_,gap⟩,_⟩ := lengths d pos bound
  exact ⟨i,j,gap⟩

theorem minimum_of_ruler_exclusions
    (h153 : ¬ Graceful15.CompleteRuler 18 153) (h170 : ¬ Graceful15.CompleteRuler 20 170)
    (h187 : ¬ Graceful15.CompleteRuler 22 187) (h204 : ¬ Graceful15.CompleteRuler 24 204) :
    IsLeast Sizes 221 := by
  refine ⟨size_221,?_⟩
  intro m hm
  obtain ⟨n,order,handshake,ruler⟩ := ruler_of_size hm
  by_contra! small
  have cases : (n=18 ∧ m=153) ∨ (n=20 ∧ m=170) ∨ (n=22 ∧ m=187) ∨ (n=24 ∧ m=204) := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h153 ruler
  · exact h170 ruler
  · exact h187 ruler
  · exact h204 ruler

#print axioms witness
#print axioms size_221
#print axioms minimum_of_ruler_exclusions

end Graceful17
