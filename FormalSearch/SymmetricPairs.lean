import Model

/-! Every collection of equal-sum unordered mark pairs is a matching. Duplicate
edge lengths bound its size in a regular graceful graph. -/

namespace Graceful15.FormalSearch

namespace Realization

variable {n m k : ℕ}

/-- Each unordered pair with the given sum is represented in increasing order. -/
def symmetricPairs (R : Realization n m k) (s : ℤ) : Finset (Mark m × Mark m) :=
  (R.marks.product R.marks).filter fun p =>
    p.1 < p.2 ∧ (p.1.val : ℤ) + p.2.val = s

theorem pair_spec {R : Realization n m k} {s : ℤ} {p : Mark m × Mark m}
    (hp : p ∈ R.symmetricPairs s) :
    p.1 ∈ R.marks ∧ p.2 ∈ R.marks ∧ p.1 < p.2 ∧ (p.1.val : ℤ) + p.2.val = s := by
  obtain ⟨hm, ho⟩ := Finset.mem_filter.mp hp
  exact ⟨(Finset.mem_product.mp hm).1, (Finset.mem_product.mp hm).2, ho⟩

private def other (R : Realization n m k) (u : Mark m) (d : Fin m) : Mark m :=
  if (R.edge d).1 = u then (R.edge d).2 else (R.edge d).1

private theorem edge_other (R : Realization n m k) {u : Mark m} {d : Fin m}
    (hd : d ∈ incident R.edge u) :
    R.edge d = (u, other R u d) ∨ R.edge d = (other R u d, u) := by
  by_cases h : (R.edge d).1 = u
  · left
    exact Prod.ext h (by simp [other, h])
  · right
    exact Prod.ext (by simp [other, h]) ((mem_incident.mp hd).resolve_left h)

private theorem edge_weight (R : Realization n m k) {u x : Mark m} {d : Fin m}
    (h : R.edge d = (u,x) ∨ R.edge d = (x,u)) : Nat.dist u.val x.val = d.val + 1 := by
  rcases h with h | h
  · simpa only [h] using R.weight d
  · simpa only [h, Nat.dist_comm x.val u.val] using R.weight d

private def neighbors (R : Realization n m k) (u : Mark m) : Finset (Mark m) :=
  (incident R.edge u).image (other R u)

private theorem chosen_of_neighbor (R : Realization n m k) {u x : Mark m}
    (hx : x ∈ neighbors R u) :
    ∃ d, R.edge d = (u,x) ∨ R.edge d = (x,u) := by
  obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
  exact ⟨d,edge_other R hd⟩

private theorem neighbors_card (R : Realization n m k) {u : Mark m} (hu : u ∈ R.marks) :
    (neighbors R u).card = k := by
  rw [neighbors, Finset.card_image_of_injOn, R.degree u hu]
  intro d hd e he h
  have hdw := edge_weight R (edge_other R hd)
  have hew := edge_weight R (edge_other R he)
  rw [h] at hdw
  exact Fin.ext (by omega)

/-- Marks distinct from the specified mark whose shared edge is absent. -/
def omitted (R : Realization n m k) (u : Mark m) : Finset (Mark m) :=
  R.marks.erase u \ neighbors R u

theorem omitted_card (R : Realization n m k) {u : Mark m} (hu : u ∈ R.marks) :
    (omitted R u).card = n - 1 - k := by
  have sub : neighbors R u ⊆ R.marks.erase u := by
    intro x hx
    obtain ⟨d, h | h⟩ := chosen_of_neighbor R hx
    · have ho := R.ordered d
      have hm := (R.endpoints d).2
      rw [h] at ho hm
      exact Finset.mem_erase.mpr ⟨ho.ne', hm⟩
    · have ho := R.ordered d
      have hm := (R.endpoints d).1
      rw [h] at ho hm
      exact Finset.mem_erase.mpr ⟨ho.ne, hm⟩
  rw [omitted, Finset.card_sdiff_of_subset sub, Finset.card_erase_of_mem hu,
    R.card_marks, neighbors_card R hu]

private theorem neighbor_reciprocal (R : Realization n m k) {x y : Mark m}
    (h : y ∈ neighbors R x) : x ∈ neighbors R y := by
  obtain ⟨d, hd | hd⟩ := chosen_of_neighbor R h
  · have hne : x ≠ y := by simpa only [hd] using (R.ordered d).ne
    exact Finset.mem_image.mpr ⟨d, mem_incident.mpr (Or.inr (by simp [hd])),
      by simp [other, hd, hne]⟩
  · exact Finset.mem_image.mpr ⟨d, mem_incident.mpr (Or.inl (by simp [hd])),
      by simp [other, hd]⟩

theorem omitted_comm (R : Realization n m k) {x y : Mark m}
    (hx : x ∈ R.marks) (hy : y ∈ R.marks) :
    y ∈ R.omitted x ↔ x ∈ R.omitted y := by
  by_cases h : x = y
  · subst y
    rfl
  · have h' : y ≠ x := Ne.symm h
    simpa [omitted, hx, hy, h, h'] using
      (not_congr ⟨@neighbor_reciprocal _ _ _ R x y, @neighbor_reciprocal _ _ _ R y x⟩)

/-- A distinct marked label outside the list of omissions supplies an edge-table entry. -/
theorem selected_of_not_omitted (R : Realization n m k) {x y : Mark m}
    (hy : y ∈ R.marks) (hne : y ≠ x) (h : y ∉ R.omitted x) :
    ∃ d, R.edge d = (x,y) ∨ R.edge d = (y,x) := by
  apply chosen_of_neighbor R
  by_contra nh
  exact h (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hne, hy⟩, nh⟩)

/-- Equal lengths identify selected edges up to interchanging endpoints. -/
private theorem same_edge (R : Realization n m k) {u v x y : Mark m}
    (hx : x ∈ neighbors R u) (hy : y ∈ neighbors R v)
    (hs : (u.val : ℤ) + v.val = (x.val : ℤ) + y.val) :
    (u = v ∧ x = y) ∨ (u = y ∧ x = v) := by
  obtain ⟨d,hd⟩ := chosen_of_neighbor R hx
  obtain ⟨e,he⟩ := chosen_of_neighbor R hy
  have hw : Nat.dist u.val x.val = Nat.dist v.val y.val := by
    simp only [Nat.dist]
    omega
  have dw := edge_weight R hd
  have ew := edge_weight R he
  obtain rfl : d = e := Fin.ext (by omega)
  rcases hd with hd | hd <;> rcases he with he | he
  · exact Or.inl (Prod.mk.inj (hd.symm.trans he))
  · exact Or.inr (Prod.mk.inj (hd.symm.trans he))
  · exact Or.inr (Prod.mk.inj (hd.symm.trans he)).symm
  · exact Or.inl (Prod.mk.inj (hd.symm.trans he)).symm

/-- The lower (false) or upper (true) endpoint of an ordered pair. -/
def endpoint {m : ℕ} (p : Mark m × Mark m) : Bool → Mark m
  | false => p.1
  | true => p.2

theorem endpoint_identifies {R : Realization n m k} {s : ℤ}
    {p q : Mark m × Mark m} {i j : Bool}
    (hp : p ∈ R.symmetricPairs s) (hq : q ∈ R.symmetricPairs s)
    (h : endpoint p i = endpoint q j) : p = q ∧ i = j := by
  obtain ⟨_,_,op,sp⟩ := pair_spec hp
  obtain ⟨_,_,oq,sq⟩ := pair_spec hq
  change p.1.val < p.2.val at op
  change q.1.val < q.2.val at oq
  have hval := congrArg Fin.val h
  cases i <;> cases j <;> simp [endpoint] at hval ⊢ <;>
    first | exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)) | omega

theorem endpoint_mem {R : Realization n m k} {s : ℤ} {p : Mark m × Mark m}
    (hp : p ∈ R.symmetricPairs s) (i : Bool) : endpoint p i ∈ R.marks := by
  obtain ⟨h₁,h₂,_⟩ := pair_spec hp
  cases i <;> assumption

theorem endpoint_sum {R : Realization n m k} {s : ℤ} {p : Mark m × Mark m}
    (hp : p ∈ R.symmetricPairs s) (i : Bool) :
    ((endpoint p i).val : ℤ) + (endpoint p (!i)).val = s := by
  have h := (pair_spec hp).2.2.2
  cases i <;> simp [endpoint, add_comm] at * <;> assumption

theorem omitted_or (R : Realization n m k) {u v x y : Mark m}
    (hx : x ∈ R.marks) (hy : y ∈ R.marks) (hxu : x ≠ u) (hyv : y ≠ v)
    (hs : (u.val : ℤ) + v.val = (x.val : ℤ) + y.val)
    (h₁ : ¬ (u = v ∧ x = y)) (h₂ : ¬ (u = y ∧ x = v)) :
    x ∈ omitted R u ∨ y ∈ omitted R v := by
  by_cases h : x ∈ neighbors R u
  · right
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hyv, hy⟩,
      fun h' => (same_edge R h h' hs).elim h₁ h₂⟩
  · exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxu, hx⟩, h⟩)

private theorem card_two_targets {α β γ : Type*} (T : Finset α) (A : Finset β) (B : Finset γ)
    (f : α → β) (g : α → γ) (hf : Set.InjOn f T) (hg : Set.InjOn g T)
    (h : ∀ x ∈ T, f x ∈ A ∨ g x ∈ B) : T.card ≤ A.card + B.card := by
  classical
  let p x := f x ∈ A
  have left : (T.filter p).card ≤ A.card := Finset.card_le_card_of_injOn f
    (fun _ hx => (Finset.mem_filter.mp hx).2)
    (hf.mono (Finset.filter_subset p T))
  have right : (T.filter fun x => ¬p x).card ≤ B.card := Finset.card_le_card_of_injOn g
    (fun x hx => (h x (Finset.mem_filter.mp hx).1).resolve_left (Finset.mem_filter.mp hx).2)
    (hg.mono (Finset.filter_subset _ T))
  exact (Finset.card_filter_add_card_filter_not (s := T) p).symm ▸ Nat.add_le_add left right

/-- If each mark has c = n−1−k omitted neighbors, at most c+1 distinct
unordered pairs of marks have any given integer sum. -/
theorem symmetricPairs_card_le (R : Realization n m k) (s : ℤ) :
    (R.symmetricPairs s).card ≤ n - 1 - k + 1 := by
  classical
  rcases (R.symmetricPairs s).eq_empty_or_nonempty with he | ⟨b, hb⟩
  · simp [he]
  -- Each other pair contributes two endpoints. For an endpoint x and its reflection y,
  -- at least one among the edges from b.1 to x and from b.2 to y is absent.
  let slots := ((R.symmetricPairs s).erase b).product (Finset.univ : Finset Bool)
  let f (z : (Mark m × Mark m) × Bool) := endpoint z.1 z.2
  let g (z : (Mark m × Mark m) × Bool) := endpoint z.1 (!z.2)
  have spec {z} (hz : z ∈ slots) : z.1 ≠ b ∧ z.1 ∈ R.symmetricPairs s :=
    Finset.mem_erase.mp (Finset.mem_product.mp hz).1
  have hf : Set.InjOn f slots := by
    intro a ha e he h
    obtain ⟨hp, hi⟩ := endpoint_identifies (spec ha).2 (spec he).2 h
    exact Prod.ext hp hi
  have hg : Set.InjOn g slots := by
    intro a ha e he h
    obtain ⟨hp, hi⟩ := endpoint_identifies (spec ha).2 (spec he).2 h
    exact Prod.ext hp (by simpa using hi)
  have covers (z) (hz : z ∈ slots) : f z ∈ omitted R b.1 ∨ g z ∈ omitted R b.2 := by
    obtain ⟨hne, hp⟩ := spec hz
    have apart (i j : Bool) : endpoint z.1 i ≠ endpoint b j :=
      fun he => hne (endpoint_identifies hp hb he).1
    apply omitted_or R (endpoint_mem hp z.2) (endpoint_mem hp (!z.2))
    · exact apart z.2 false
    · exact apart (!z.2) true
    · exact (pair_spec hb).2.2.2.trans (endpoint_sum hp z.2).symm
    · exact fun he => (pair_spec hb).2.2.1.ne he.1
    · exact fun he => apart z.2 true he.2
  have bound := card_two_targets slots (omitted R b.1) (omitted R b.2) f g hf hg covers
  have count : slots.card = ((R.symmetricPairs s).card - 1) * 2 := by
    simp [slots, Finset.card_erase_of_mem hb]
  rw [count, omitted_card R (pair_spec hb).1, omitted_card R (pair_spec hb).2.1] at bound
  omega

/-- At a marked midpoint the two possible edges to a reflected pair have the
same length. At least one endpoint of each such pair is an omitted neighbor. -/
theorem symmetricPairs_card_le_of_midpoint (R : Realization n m k) (s : ℤ)
    (w : Mark m) (hw : w ∈ R.marks) (hs : 2 * (w.val : ℤ) = s) :
    (R.symmetricPairs s).card ≤ n - 1 - k := by
  classical
  let side (p : Mark m × Mark m) : Bool := if p.1 ∈ omitted R w then false else true
  rw [← omitted_card R hw]
  apply Finset.card_le_card_of_injOn (fun p => endpoint p (side p))
  · intro p hp
    obtain ⟨hl,hr,lo,sp⟩ := pair_spec hp
    have op : p.1.val < p.2.val := lo
    have left : p.1 < w := by change p.1.val < w.val; omega
    have right : w < p.2 := by change w.val < p.2.val; omega
    have forced := omitted_or R hl hr left.ne right.ne' (by omega : (w.val : ℤ) + w.val = _)
      (fun he => lo.ne he.2) (fun he => left.ne he.2)
    by_cases h : p.1 ∈ omitted R w
    · simp [side, h, endpoint]
    · simpa [side, h, endpoint] using forced.resolve_left h
  · intro p hp q hq h
    exact (endpoint_identifies hp hq h).1

#print axioms symmetricPairs_card_le
#print axioms symmetricPairs_card_le_of_midpoint

end Realization

end Graceful15.FormalSearch
