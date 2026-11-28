import GroupCapacity
import GraphLabeling

/-! A bound on progressions in the labels of regular graceful graphs. -/
namespace Graceful15.FormalSearch.ProgressionBound

open Finset GroupCapacity

private def idx {m : ℕ} [NeZero m] (x : ℕ) : Fin m := Fin.ofNat m (x - 1)

private theorem idx_succ {m : ℕ} [NeZero m] (d : Fin m) : idx (d.val+1) = d := by
  apply Fin.ext
  change ((d.val + 1 - 1) % m) = d.val
  simp [Nat.mod_eq_of_lt d.isLt]

private theorem external_card {m : ℕ} [NeZero m] (T : Finset (Mark m)) (p : Mark m) :
    (fresh T T p).card ≤ T.card := by
  let f (x : Mark m) : Fin m := idx (Nat.dist x.val p.val)
  have sub : fresh T T p ⊆ T.image f := by
    intro d hd
    obtain ⟨x,hx,y,hy,eq⟩ := (mem_filter.mp (mem_sdiff.mp hd).1).2
    have yp : y = p := mem_singleton.mp hy
    subst y
    exact mem_image.mpr ⟨x,hx,by simp only [f,eq,idx_succ]⟩
  exact (card_le_card sub).trans card_image_le

/-- Degree incidences in a subset are bounded by twice its number of internal
lengths and one possible external edge per inside-outside pair. -/
theorem subset_capacity {n m k : ℕ} [NeZero m] (s : Realization n m k)
    (T : Finset (Mark m)) (subset : T ⊆ s.marks) :
    T.card*k ≤ 2*(lengths T T).card + (n-T.card)*T.card := by
  have h := group_degree_bound s T T (fun _ hx => hx) subset
  have e := Finset.sum_le_sum (s := s.marks \ T)
    (f := fun p => (fresh T T p).card) (g := fun _ => T.card)
    (fun p _ => external_card T p)
  rw [Finset.sum_const, nsmul_eq_mul, card_sdiff_of_subset subset, s.card_marks] at e
  calc T.card*k ≤ (lengths T T).card + (lengths T T).card +
        ∑ p ∈ s.marks \ T, (fresh T T p).card := h
       _ ≤ _ := by rw [two_mul]; exact Nat.add_le_add_left e _

/-- An arithmetic progression with `w` slots offers at most `w-1` internal
edge lengths, even when the chosen labels leave holes. -/
theorem progression_window {n m k w : ℕ} [NeZero m] (s : Realization n m k)
    (T : Finset (Mark m)) (sub : T ⊆ s.marks) (base step : ℕ)
    (slots : ∀ x ∈ T, ∃ i : Fin w, x.val = base + step*i.val) :
    T.card*k ≤ 2*(w-1) + (n-T.card)*T.card := by
  classical
  let f (j : ℕ) : Fin m := idx (m := m) (step * (j+1))
  have theLengths : lengths T T ⊆ (range (w-1)).image f := by
    intro d hd
    obtain ⟨x,hx,y,hy,eq⟩ := (mem_filter.mp hd).2
    obtain ⟨i,xi⟩ := slots x hx
    obtain ⟨j,yj⟩ := slots y hy
    rw [xi, yj, Nat.dist_add_add_left, Nat.dist_mul_left] at eq
    have hi := i.isLt
    have hj := j.isLt
    have small : Nat.dist i.val j.val < w := by unfold Nat.dist; omega
    have nonzero : 0 < Nat.dist i.val j.val := by
      by_contra! z
      have : Nat.dist i.val j.val = 0 := by omega
      simp [this] at eq
    refine mem_image.mpr ⟨Nat.dist i.val j.val-1,mem_range.mpr (by omega),?_⟩
    have cancel : Nat.dist i.val j.val - 1 + 1 = Nat.dist i.val j.val := by omega
    simp only [f,cancel,eq,idx_succ]
  have bound := (card_le_card theLengths).trans card_image_le
  rw [card_range] at bound
  have cap := subset_capacity s T sub
  omega

/-- If the arithmetic progression has a positive step, it contains at most
`n-k+1` labels in an `n`-vertex, `k`-regular graceful realization. -/
theorem progression_card {n m k t : ℕ} [NeZero m] (s : Realization n m k)
    (u : Fin t → Mark m) (base step : ℕ) (positive : 0 < step)
    (formula : ∀ i, (u i).val = base + step*i.val) (inside : ∀ i, u i ∈ s.marks) :
    t ≤ n-k+1 := by
  classical
  let T := univ.image u
  have inj : Function.Injective u := by
    intro i j eq
    have v := congrArg Fin.val eq
    rw [formula,formula] at v
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left positive (Nat.add_left_cancel v))
  have card : T.card=t := by simp [T,card_image_of_injective _ inj]
  have sub : T ⊆ s.marks := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact inside i
  have cap := progression_window s T sub base step (w := t) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨i, formula i⟩)
  have size := card_le_card sub
  rw [card,s.card_marks] at size
  rw [card] at cap
  by_contra! tooLarge
  have tpos : 0<t := by omega
  have outside : n-t+2 ≤ k := by omega
  have product := Nat.mul_le_mul_left t outside
  have positiveProduct : 2*(t-1) < 2*t := by omega
  rw [Nat.mul_add, Nat.mul_comm t (n-t), Nat.mul_comm t 2] at product
  omega

/-- The arithmetic progression bound on the unordered edges of a finite simple graph. -/
theorem graph_progression_bound {n m k t : ℕ} [NeZero m]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Mark m) (regular : G.IsRegularOfDegree k) (grace : Graceful15.GracefulOn G f)
    (vertices : Fin t → Fin n) (base step : ℕ) (positive : 0 < step)
    (formula : ∀ i, (f (vertices i)).val = base + step*i.val) : t ≤ n-k+1 := by
  obtain ⟨inj,allEdges⟩ := (Graceful15.gracefulOn_iff_ordered G f).mp grace
  obtain ⟨s,labels⟩ := realization_on_labels G f inj regular allEdges
  have ins (i : Fin t) : f (vertices i) ∈ s.marks := by
    rw [labels]
    exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
  exact progression_card s (fun i => f (vertices i)) base step positive formula ins

/-- Distinct vertices whose labels occupy positions in a common progression
satisfy the window bound for the original graph. -/
theorem graph_progression_window {n m k t w : ℕ} [NeZero m]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (f : Fin n → Mark m) (regular : G.IsRegularOfDegree k) (grace : Graceful15.GracefulOn G f)
    (vertices : Fin t ↪ Fin n) (slots : Fin t → Fin w) (base step : ℕ)
    (formula : ∀ i, (f (vertices i)).val = base + step*(slots i).val) :
    t*k ≤ 2*(w-1) + (n-t)*t := by
  classical
  obtain ⟨inj,allEdges⟩ := (Graceful15.gracefulOn_iff_ordered G f).mp grace
  obtain ⟨s,labels⟩ := realization_on_labels G f inj regular allEdges
  let u := fun i => f (vertices i)
  let T := univ.image u
  have distinct : Function.Injective u := inj.comp vertices.injective
  have card : T.card = t := by simp [T,card_image_of_injective _ distinct]
  have sub : T ⊆ s.marks := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [labels]
    exact mem_image.mpr ⟨vertices i,mem_univ _,rfl⟩
  have cap := progression_window s T sub base step (w := w) (by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨slots i, formula i⟩)
  simpa only [card] using cap

/-- In the 243-edge case even twelve marks out of eighteen equally spaced
positions are impossible. The occupied positions may have gaps. -/
theorem no_twelve_in_eighteen_at_243 (G : SimpleGraph (Fin 27)) [DecidableRel G.Adj]
    (f : Fin 27 → Mark 243) (regular : G.IsRegularOfDegree 18) (grace : Graceful15.GracefulOn G f)
    (vertices : Fin 12 ↪ Fin 27) (slots : Fin 12 → Fin 18) (base step : ℕ)
    (formula : ∀ i, (f (vertices i)).val = base + step*(slots i).val) : False := by
  have cap := graph_progression_window G f regular grace vertices slots base step formula
  norm_num at cap

/-- Any labeling of a graph in the 243-edge question avoids eleven labels
in arithmetic progression, regardless of their starting point or step. -/
theorem no_eleven_at_243 (G : SimpleGraph (Fin 27)) [DecidableRel G.Adj]
    (f : Fin 27 → Mark 243) (regular : G.IsRegularOfDegree 18) (grace : Graceful15.GracefulOn G f)
    (vertices : Fin 11 → Fin 27) (base step : ℕ) (positive : 0 < step)
    (formula : ∀ i, (f (vertices i)).val = base + step*i.val) : False := by
  have h := graph_progression_bound G f regular grace vertices base step positive formula
  omega

#print axioms graph_progression_window
#print axioms no_twelve_in_eighteen_at_243
#print axioms progression_card
#print axioms graph_progression_bound
#print axioms no_eleven_at_243

end Graceful15.FormalSearch.ProgressionBound
