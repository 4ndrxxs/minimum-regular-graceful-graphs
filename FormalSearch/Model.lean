import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Choose

/-! A finite mark-and-edge representation of a graceful regular graph, and
sound degree-based rejection rules for a search on partial mark sets. -/

namespace Graceful15.FormalSearch

abbrev Mark (m : ℕ) := Fin (m + 1)

/-- Edge positions touching a given endpoint in a table indexed by positive lengths. -/
def incident {α : Type*} [DecidableEq α] {m : ℕ} (q : Fin m → α × α) (v : α) :
    Finset (Fin m) :=
  Finset.univ.filter fun d => (q d).1 = v ∨ (q d).2 = v

@[simp] theorem mem_incident {α : Type*} [DecidableEq α] {m : ℕ}
    {q : Fin m → α × α} {v : α} {d : Fin m} :
    d ∈ incident q v ↔ (q d).1 = v ∨ (q d).2 = v := by
  simp [incident]

/-- With endpoints ordered by integer label, index d has actual weight d.val+1. -/
structure Realization (n m k : ℕ) where
  marks : Finset (Mark m)
  card_marks : marks.card = n
  edge : Fin m → Mark m × Mark m
  endpoints : ∀ d, (edge d).1 ∈ marks ∧ (edge d).2 ∈ marks
  ordered : ∀ d, (edge d).1 < (edge d).2
  weight : ∀ d, Nat.dist (edge d).1.val (edge d).2.val = d.val + 1
  degree : ∀ x ∈ marks, (incident edge x).card = k

/-- Distinct differences select distinct unordered edges because the endpoints
are already ordered by their integer marks. -/
theorem Realization.edge_injective {n m k : ℕ} (s : Realization n m k) :
    Function.Injective s.edge := by
  intro a b h
  have hgap := congrArg (fun p : Mark m × Mark m => Nat.dist p.1.val p.2.val) h
  change Nat.dist (s.edge a).1.val (s.edge a).2.val =
    Nat.dist (s.edge b).1.val (s.edge b).2.val at hgap
  rw [s.weight a, s.weight b] at hgap
  exact Fin.ext (by omega)

private def opposite {α : Type*} [DecidableEq α] (p : α × α) (v : α) : α :=
  if p.1 = v then p.2 else p.1

private theorem opposite_spec {n m : ℕ} (G : SimpleGraph (Fin n))
    (f : Fin n → Mark m) {v : Fin n} {p : Fin n × Fin n}
    (hadj : G.Adj p.1 p.2) (ht : p.1 = v ∨ p.2 = v) :
    G.Adj v (opposite p v) ∧
      Nat.dist (f v).val (f (opposite p v)).val = Nat.dist (f p.1).val (f p.2).val := by
  rcases ht with h | h
  · subst v
    simp only [opposite]
    exact ⟨hadj, rfl⟩
  · subst v
    simp only [opposite, ite_eq_right hadj.ne]
    exact ⟨hadj.symm, Nat.dist_comm _ _⟩

private def orderedLabels {n m : ℕ} (f : Fin n → Mark m) (p : Fin n × Fin n) :
    Mark m × Mark m :=
  (min (f p.1) (f p.2), max (f p.1) (f p.2))

/-- A gracefully labelled, k-regular simple graph supplies one selected pair
per difference, and every mark belongs to exactly k selected pairs. -/
theorem realization_on_labels {n m k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Mark m) (hf : Function.Injective f) (hreg : G.IsRegularOfDegree k)
    (hgrace : ∀ d : ℕ, 0 < d → d ≤ m →
      ∃! p : Fin n × Fin n, p.1 < p.2 ∧ G.Adj p.1 p.2 ∧
        Nat.dist (f p.1).val (f p.2).val = d) :
    ∃ R : Realization n m k, R.marks = Finset.univ.image f := by
  classical
  have exists_pair (d : Fin m) := (hgrace (d.val + 1) (by omega) (by omega)).exists
  choose q hq using exists_pair
  have covers {i j : Fin n} (hlt : i < j) (hadj : G.Adj i j) :
      ∃ t : Fin m, q t = (i,j) := by
    let d := Nat.dist (f i).val (f j).val
    have hpos : 0 < d := Nat.dist_pos_of_ne (fun h => hlt.ne (hf (Fin.ext h)))
    have hle : d ≤ m := by
      have hi := (f i).isLt
      have hj := (f j).isLt
      dsimp [d, Nat.dist]
      omega
    let t : Fin m := ⟨d-1, by omega⟩
    have ht : t.val + 1 = d := by dsimp [t]; omega
    exact ⟨t, (hgrace (t.val+1) (by omega) (by omega)).unique (hq t) ⟨hlt, hadj, ht.symm⟩⟩
  have counts (v : Fin n) : (incident q v).card = k := by
    rw [← hreg.degree_eq v]
    change (incident q v).card = (G.neighborFinset v).card
    apply Finset.card_bij (fun d _ => opposite (q d) v)
    · intro d hd
      exact (G.mem_neighborFinset v _).2 ((opposite_spec G f (hq d).2.1 (mem_incident.mp hd)).1)
    · intro a ha b hb he
      have wa := (opposite_spec G f (hq a).2.1 (mem_incident.mp ha)).2.trans (hq a).2.2
      have wb := (opposite_spec G f (hq b).2.1 (mem_incident.mp hb)).2.trans (hq b).2.2
      rw [he] at wa
      exact Fin.ext (by omega)
    · intro j hj
      have hadj := (G.mem_neighborFinset v j).1 hj
      rcases lt_or_gt_of_ne hadj.ne with hlt | hgt
      · obtain ⟨d, hd⟩ := covers hlt hadj
        exact ⟨d, mem_incident.mpr (Or.inl (by simp [hd])), by simp [opposite,hd]⟩
      · obtain ⟨d, hd⟩ := covers hgt hadj.symm
        exact ⟨d, mem_incident.mpr (Or.inr (by simp [hd])), by simp [opposite,hd,hgt.ne]⟩
  let marks := Finset.univ.image f
  let edge := fun d => orderedLabels f (q d)
  have present (v : Fin n) : f v ∈ marks := Finset.mem_image_of_mem f (Finset.mem_univ _)
  refine ⟨⟨marks, ?_, edge, ?_, ?_, ?_, ?_⟩, rfl⟩
  · simpa [marks] using Finset.card_image_of_injective (Finset.univ : Finset (Fin n)) hf
  · intro d
    rcases le_total (f (q d).1) (f (q d).2) with h | h
    · simpa [edge, orderedLabels, min_eq_left h, max_eq_right h] using
        And.intro (present (q d).1) (present (q d).2)
    · simpa [edge, orderedLabels, min_eq_right h, max_eq_left h] using
        And.intro (present (q d).2) (present (q d).1)
  · intro d
    have hne := hf.ne (hq d).1.ne
    rcases lt_or_gt_of_ne hne with h | h
    · simpa [edge, orderedLabels, min_eq_left h.le, max_eq_right h.le] using h
    · simpa [edge, orderedLabels, min_eq_right h.le, max_eq_left h.le] using h
  · intro d
    rcases le_total (f (q d).1) (f (q d).2) with h | h
    · simpa [edge, orderedLabels, min_eq_left h, max_eq_right h] using (hq d).2.2
    · simpa [edge, orderedLabels, min_eq_right h, max_eq_left h] using
        (Nat.dist_comm (f (q d).2).val (f (q d).1).val).trans (hq d).2.2
  · intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    have same : incident edge (f v) = incident q v := by
      ext d
      simp only [mem_incident]
      rcases le_total (f (q d).1) (f (q d).2) with h | h
      · simp [edge, orderedLabels, min_eq_left h, max_eq_right h, hf.eq_iff]
      · simp [edge, orderedLabels, min_eq_right h, max_eq_left h, hf.eq_iff, or_comm]
    rw [same, counts]

/-- A graph with these degrees and graceful edge labels gives a realization. -/
theorem realization_of_graph {n m k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Mark m) (hf : Function.Injective f) (hreg : G.IsRegularOfDegree k)
    (hgrace : ∀ d : ℕ, 0 < d → d ≤ m →
      ∃! p : Fin n × Fin n, p.1 < p.2 ∧ G.Adj p.1 p.2 ∧
        Nat.dist (f p.1).val (f p.2).val = d) :
    Nonempty (Realization n m k) := by
  obtain ⟨R,_⟩ := realization_on_labels G f hf hreg hgrace
  exact ⟨R⟩

/-- Index d is missing exactly when the current marks do not realize d.val+1. -/
def missing {m : ℕ} (a : Finset (Mark m)) : Finset (Fin m) :=
  Finset.univ.filter fun d =>
    ¬ ∃ i ∈ a, ∃ j ∈ a, Nat.dist i.val j.val = d.val+1

/-- Missing differences consume distinct future incidences. This proves the
search's rejection test M > k r for any partial set of marks. -/
theorem missing_le_future_capacity {n m k : ℕ} (s : Realization n m k)
    (a : Finset (Mark m)) (ha : a ⊆ s.marks) :
    (missing a).card ≤ (n - a.card) * k := by
  classical
  let future := s.marks \ a
  have all_missing : missing a ⊆ future.biUnion (incident s.edge) := by
    intro d hd
    have hmiss := (Finset.mem_filter.mp hd).2
    obtain ⟨hleft, hright⟩ := s.endpoints d
    by_cases h : (s.edge d).1 ∈ a
    · have hj : (s.edge d).2 ∉ a := fun hj => hmiss ⟨_, h, _, hj, s.weight d⟩
      exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_sdiff.mpr ⟨hright,hj⟩,
        mem_incident.mpr (Or.inr rfl)⟩
    · exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_sdiff.mpr ⟨hleft,h⟩,
        mem_incident.mpr (Or.inl rfl)⟩
  calc
    _ ≤ (future.biUnion (incident s.edge)).card := Finset.card_le_card all_missing
    _ ≤ ∑ x ∈ future, (incident s.edge x).card := Finset.card_biUnion_le
    _ = future.card * k := Finset.sum_const_nat fun x hx => s.degree x (Finset.mem_sdiff.mp hx).1
    _ = _ := by
      dsimp only [future]
      rw [Finset.card_sdiff_of_subset ha, s.card_marks]

/-- Every positive-span realization contains both extreme labels. -/
theorem endpoints_of_positive_span {n m k : ℕ} (s : Realization n m k) (hm : 0 < m) :
    (0 : Mark m) ∈ s.marks ∧ Fin.last m ∈ s.marks := by
  let d : Fin m := ⟨m-1, by omega⟩
  have hw := s.weight d
  rw [Nat.dist_eq_sub_of_le (s.ordered d).le] at hw
  have htop := (s.edge d).2.isLt
  have hd : d.val + 1 = m := by dsimp [d]; omega
  have h0 : (s.edge d).1 = 0 := Fin.ext (by change (s.edge d).1.val = 0; omega)
  have hlast : (s.edge d).2 = Fin.last m := Fin.ext (by change (s.edge d).2.val = m; omega)
  simpa only [h0, hlast] using s.endpoints d

end Graceful15.FormalSearch
