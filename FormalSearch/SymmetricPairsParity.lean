import SymmetricPairs

/-! At saturation, the omitted-degree sum of the lower endpoints forces the
number of unordered pairs of reflected pairs to be even. -/

namespace Graceful15.FormalSearch

/-- A symmetric square array with zero diagonal has even total. -/
private theorem even_symmetric_sum {α : Type*} (P : Finset α) (a : α → α → ℕ)
    (diag : ∀ p ∈ P, a p p = 0) (symm : ∀ p ∈ P, ∀ q ∈ P, a p q = a q p) :
    Even (∑ p ∈ P, ∑ q ∈ P, a p q) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    have old (q) (hq : q ∈ T) : q ∈ insert p T := Finset.mem_insert_of_mem hq
    have newp : p ∈ insert p T := Finset.mem_insert_self p T
    obtain ⟨v, hv⟩ := ih (fun q hq => diag q (old q hq))
      (fun q hq r hr => symm q (old q hq) r (old r hr))
    have equal : (∑ q ∈ T, a q p) = ∑ q ∈ T, a p q :=
      Finset.sum_congr rfl fun q hq => symm q (old q hq) p newp
    refine ⟨(∑ q ∈ T, a p q) + v, ?_⟩
    simp only [Finset.sum_insert hp, Finset.sum_add_distrib, diag p newp, zero_add, equal, hv]
    omega

/-- In each off-diagonal pair of entries of b there is exactly one unit. If
the rows of a+b have size |P|−1 and a is symmetric with zero diagonal, the
number of unordered pairs of indices is even. -/
theorem even_choose_two_of_balanced_cut {α : Type*} (P : Finset α) (a b : α → α → ℕ)
    (a0 : ∀ p ∈ P, a p p = 0) (b0 : ∀ p ∈ P, b p p = 0)
    (hsymm : ∀ p ∈ P, ∀ q ∈ P, a p q = a q p)
    (hcross : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → b p q + b q p = 1)
    (hrows : ∀ p ∈ P, (∑ q ∈ P, (a p q + b p q)) = P.card - 1) :
    Even (P.card.choose 2) := by
  classical
  let A := ∑ p ∈ P, ∑ q ∈ P, a p q
  let B := ∑ p ∈ P, ∑ q ∈ P, b p q
  have total : A + B = P.card * (P.card - 1) := by
    calc
      _ = ∑ p ∈ P, ∑ q ∈ P, (a p q + b p q) := by simp [A, B, Finset.sum_add_distrib]
      _ = ∑ _p ∈ P, (P.card - 1) := Finset.sum_congr rfl hrows
      _ = _ := by simp
  have crossrow (p) (hp : p ∈ P) : (∑ q ∈ P, (b p q + b q p)) = P.card - 1 := by
    rw [← Finset.sum_erase_add P _ hp, b0 p hp, add_zero, add_zero]
    calc
      _ = ∑ _q ∈ P.erase p, 1 := Finset.sum_congr rfl fun q hq =>
        hcross p hp q (Finset.mem_erase.mp hq).2 (Ne.symm (Finset.mem_erase.mp hq).1)
      _ = _ := by simp [Finset.card_erase_of_mem hp]
  have swapped : (∑ p ∈ P, ∑ q ∈ P, b q p) = B := Finset.sum_comm
  have twice : B + B = P.card * (P.card - 1) := by
    calc
      _ = ∑ p ∈ P, ∑ q ∈ P, (b p q + b q p) := by
        simp only [Finset.sum_add_distrib, swapped, B]
      _ = ∑ _p ∈ P, (P.card - 1) := Finset.sum_congr rfl crossrow
      _ = _ := by simp
  have eq : P.card.choose 2 = A := by rw [Nat.choose_two_right]; omega
  rw [eq]
  exact even_symmetric_sum P a a0 hsymm

namespace Realization

variable {n m k : ℕ}

/-- Indicator of an omitted edge in the graph on marked labels. -/
private def gapBit (R : Realization n m k) (x y : Mark m) : ℕ :=
  if y ∈ R.omitted x then 1 else 0

private theorem gapBit_comm (R : Realization n m k) {x y : Mark m}
    (hx : x ∈ R.marks) (hy : y ∈ R.marks) : gapBit R x y = gapBit R y x := by
  simp only [gapBit, R.omitted_comm hx hy]

private theorem row_capacity_on (R : Realization n m k) (s : ℤ) (p : Mark m × Mark m)
    (u : Mark m) (B : Finset (Mark m))
    (hB : ∀ q ∈ (R.symmetricPairs s).erase p, ∀ i, endpoint q i ∈ R.omitted u → endpoint q i ∈ B) :
    (∑ q ∈ (R.symmetricPairs s).erase p, (gapBit R u q.1 + gapBit R u q.2)) ≤
      B.card := by
  classical
  let T := (R.symmetricPairs s).erase p ×ˢ (Finset.univ : Finset Bool)
  let f (z : (Mark m × Mark m) × Bool) := endpoint z.1 z.2
  let used := T.filter fun z => f z ∈ R.omitted u
  have valid {z} (hz : z ∈ used) : z.1 ∈ R.symmetricPairs s :=
    (Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1).2
  have bound : used.card ≤ B.card :=
    Finset.card_le_card_of_injOn f
      (fun z hz => hB z.1 (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1 z.2
        (Finset.mem_filter.mp hz).2) (by
      intro z hz w hw e
      obtain ⟨h,i⟩ := endpoint_identifies (valid hz) (valid hw) e
      exact Prod.ext h i)
  calc
    _ = ∑ z ∈ T, (if f z ∈ R.omitted u then 1 else 0) := by
      dsimp only [T]
      rw [Finset.sum_product ((R.symmetricPairs s).erase p) (Finset.univ : Finset Bool)
        (fun z => if f z ∈ R.omitted u then (1 : ℕ) else 0)]
      apply Finset.sum_congr rfl
      intro q _
      rw [Fintype.sum_bool]
      exact Nat.add_comm _ _
    _ = used.card := (Finset.card_filter _ T).symm
    _ ≤ _ := bound

private theorem row_capacity (R : Realization n m k) (s : ℤ) (p : Mark m × Mark m)
    {u : Mark m} (hu : u ∈ R.marks) :
    (∑ q ∈ (R.symmetricPairs s).erase p, (gapBit R u q.1 + gapBit R u q.2)) ≤
      n - 1 - k := by
  rw [← R.omitted_card hu]
  exact row_capacity_on R s p u (R.omitted u) (fun _ _ _ h => h)

private theorem block_lower (R : Realization n m k) {s : ℤ} {p q : Mark m × Mark m}
    (hp : p ∈ R.symmetricPairs s) (hq : q ∈ R.symmetricPairs s) (hne : q ≠ p) (i : Bool) :
    1 ≤ gapBit R p.1 (endpoint q i) + gapBit R p.2 (endpoint q (!i)) := by
  have apart (i j : Bool) : endpoint q i ≠ endpoint p j :=
    fun he => hne (endpoint_identifies hq hp he).1
  have om := omitted_or R (endpoint_mem hq i) (endpoint_mem hq (!i))
    (apart i false) (apart (!i) true) ((pair_spec hp).2.2.2.trans (endpoint_sum hq i).symm)
    (fun he => (pair_spec hp).2.2.1.ne he.1) (fun he => apart i true he.2)
  change endpoint q i ∈ R.omitted p.1 ∨ endpoint q (!i) ∈ R.omitted p.2 at om
  rcases om with om | om <;> simp [gapBit, om]

/-- In the equality case, each lower endpoint spends its entire omission budget
on other reflected pairs. In every two-pair block exactly one of the two
oppositely placed lower-to-upper edges is omitted. -/
private theorem saturated_rows (R : Realization n m k) {s : ℤ}
    (heq : (R.symmetricPairs s).card = n - 1 - k + 1)
    {p : Mark m × Mark m} (hp : p ∈ R.symmetricPairs s) :
    (∀ i, (∑ q ∈ (R.symmetricPairs s).erase p,
        (gapBit R (endpoint p i) q.1 + gapBit R (endpoint p i) q.2)) = n - 1 - k) ∧
    ∀ q ∈ R.symmetricPairs s, p ≠ q →
      gapBit R p.1 q.1 + gapBit R p.2 q.2 = 1 ∧
      gapBit R p.1 q.2 + gapBit R p.2 q.1 = 1 := by
  classical
  let T := (R.symmetricPairs s).erase p
  let lo (q : Mark m × Mark m) := gapBit R p.1 q.1 + gapBit R p.1 q.2
  let hi (q : Mark m × Mark m) := gapBit R p.2 q.1 + gapBit R p.2 q.2
  have tcard : T.card = n - 1 - k := by simp [T, Finset.card_erase_of_mem hp, heq]
  have same (q) (hq : q ∈ T) : 1 ≤ gapBit R p.1 q.1 + gapBit R p.2 q.2 :=
    block_lower R hp (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1 false
  have cross (q) (hq : q ∈ T) : 1 ≤ gapBit R p.1 q.2 + gapBit R p.2 q.1 :=
    block_lower R hp (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1 true
  have block (q) (hq : q ∈ T) : 2 ≤ lo q + hi q := by
    have := same q hq
    have := cross q hq
    dsimp [lo, hi]
    omega
  have lcap : (∑ q ∈ T, lo q) ≤ n - 1 - k := row_capacity R s p (pair_spec hp).1
  have hcap : (∑ q ∈ T, hi q) ≤ n - 1 - k := row_capacity R s p (pair_spec hp).2.1
  have forced := Finset.sum_le_sum block
  have const : (∑ _q ∈ T, (2 : ℕ)) = (n - 1 - k) * 2 := by simp [tcard]
  have minsum := forced
  rw [const, Finset.sum_add_distrib] at minsum
  have tight : (∑ _q ∈ T, (2 : ℕ)) = ∑ q ∈ T, (lo q + hi q) := by
    rw [const, Finset.sum_add_distrib]
    omega
  have all_eq := (Finset.sum_eq_sum_iff_of_le block).mp tight
  constructor
  · intro i
    cases i
    · change (∑ q ∈ T, lo q) = n - 1 - k
      omega
    · change (∑ q ∈ T, hi q) = n - 1 - k
      omega
  · intro q hq hne
    have mem : q ∈ T := Finset.mem_erase.mpr ⟨Ne.symm hne, hq⟩
    have whole := all_eq q mem
    have hA := same q mem
    have hB := cross q mem
    dsimp [lo, hi] at whole
    constructor <;> omega

/-- At saturation an omitted edge from a reflected endpoint must go to an
endpoint of a different reflected pair. Thus every eligible partner or outside
label in the statement is joined by a selected edge. -/
theorem symmetricPairs_saturated_forced_edge (R : Realization n m k) {s : ℤ}
    (heq : (R.symmetricPairs s).card = n - 1 - k + 1)
    {p : Mark m × Mark m} (hp : p ∈ R.symmetricPairs s) (i : Bool) {x : Mark m}
    (hx : x ∈ R.marks) (hne : x ≠ endpoint p i)
    (hother : ∀ q ∈ R.symmetricPairs s, q ≠ p → ∀ j, endpoint q j ≠ x) :
    ∃ d, R.edge d = (endpoint p i, x) ∨ R.edge d = (x, endpoint p i) := by
  apply R.selected_of_not_omitted hx hne
  intro hg
  have less := row_capacity_on R s p (endpoint p i) ((R.omitted (endpoint p i)).erase x)
    (fun q hq j h => Finset.mem_erase.mpr
      ⟨hother q (Finset.mem_erase.mp hq).2 (Finset.mem_erase.mp hq).1 j, h⟩)
  have positive := Finset.card_pos.mpr ⟨x, hg⟩
  rw [(saturated_rows R heq hp).1 i, Finset.card_erase_of_mem hg,
    R.omitted_card (endpoint_mem hp i)] at less
  rw [R.omitted_card (endpoint_mem hp i)] at positive
  omega

/-- Each reflected pair is itself a selected edge when the cap is attained. -/
theorem symmetricPairs_saturated_partner (R : Realization n m k) {s : ℤ}
    (heq : (R.symmetricPairs s).card = n - 1 - k + 1)
    {p : Mark m × Mark m} (hp : p ∈ R.symmetricPairs s) :
    ∃ d, R.edge d = p ∨ R.edge d = (p.2, p.1) := by
  have spec := pair_spec hp
  apply R.symmetricPairs_saturated_forced_edge heq hp false spec.2.1 spec.2.2.1.ne'
  intro q hq hne j h
  exact hne (endpoint_identifies hq hp (show endpoint q j = endpoint p true from h)).1

private theorem one_omission (R : Realization n m k) {x y u v : Mark m}
    (h : gapBit R x y + gapBit R u v = 1) : y ∈ R.omitted x ↔ v ∉ R.omitted u := by
  by_cases a : y ∈ R.omitted x <;> by_cases b : v ∈ R.omitted u <;> simp_all [gapBit]

/-- The two selected edges in every block between distinct reflected pairs
share an endpoint. The first alternative centers the star in p, the second in q.
Each displayed omission is the opposite edge in that column or row. -/
theorem symmetricPairs_saturated_block_star (R : Realization n m k) {s : ℤ}
    (heq : (R.symmetricPairs s).card = n - 1 - k + 1)
    {p q : Mark m × Mark m} (hp : p ∈ R.symmetricPairs s) (hq : q ∈ R.symmetricPairs s)
    (hne : p ≠ q) :
    (∃ i, ∀ j, endpoint q j ∉ R.omitted (endpoint p i) ∧
      endpoint q j ∈ R.omitted (endpoint p (!i))) ∨
    (∃ j, ∀ i, endpoint q j ∉ R.omitted (endpoint p i) ∧
      endpoint q (!j) ∈ R.omitted (endpoint p i)) := by
  obtain ⟨ds, cr⟩ := (saturated_rows R heq hp).2 q hq hne
  have diag := one_omission R ds
  have cross := one_omission R cr
  by_cases ll : q.1 ∈ R.omitted p.1 <;> by_cases lh : q.2 ∈ R.omitted p.1
  · left
    refine ⟨true, fun j => ?_⟩
    cases j <;> simp_all [endpoint]
  · right
    refine ⟨true, fun i => ?_⟩
    cases i <;> simp_all [endpoint]
  · right
    refine ⟨false, fun i => ?_⟩
    cases i <;> simp_all [endpoint]
  · left
    refine ⟨false, fun j => ?_⟩
    cases j <;> simp_all [endpoint]

/-- The other reflected pairs whose selected edges to p both meet the given
endpoint of p. -/
def centeredBlocks (R : Realization n m k) (s : ℤ) (p : Mark m × Mark m) (i : Bool) :
    Finset (Mark m × Mark m) := ((R.symmetricPairs s).erase p).filter fun q =>
      q.1 ∉ R.omitted (endpoint p i) ∧ q.2 ∉ R.omitted (endpoint p i)

/-- Exactly one side of a two-pair block contains its star center. -/
theorem symmetricPairs_saturated_orientation (R : Realization n m k) {s : ℤ}
    (heq : (R.symmetricPairs s).card = n - 1 - k + 1)
    {p q : Mark m × Mark m} (hp : p ∈ R.symmetricPairs s) (hq : q ∈ R.symmetricPairs s)
    (hne : p ≠ q) :
    (∃ i, q ∈ R.centeredBlocks s p i) ↔ ¬ ∃ j, p ∈ R.centeredBlocks s q j := by
  have present {a b : Mark m × Mark m} {i : Bool} (h : b ∈ R.centeredBlocks s a i) (j : Bool) :
      endpoint b j ∉ R.omitted (endpoint a i) := by
    have hs := (Finset.mem_filter.mp h).2
    cases j
    · exact hs.1
    · exact hs.2
  constructor
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    have x := present hi (!j)
    have y := (not_congr (R.omitted_comm (endpoint_mem hp (!i)) (endpoint_mem hq j))).mpr
      (present hj (!i))
    obtain ⟨ds,cr⟩ := (saturated_rows R heq hp).2 q hq hne
    have diag := one_omission R ds
    have cross := one_omission R cr
    cases i <;> cases j <;> simp_all [endpoint]
  · intro h
    rcases R.symmetricPairs_saturated_block_star heq hp hq hne with ⟨i,center⟩ | ⟨j,center⟩
    · exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Ne.symm hne, hq⟩,
        (center false).1, (center true).1⟩⟩
    · exfalso
      have inv (i : Bool) : endpoint p i ∉ R.omitted (endpoint q j) :=
        (not_congr (R.omitted_comm (endpoint_mem hp i) (endpoint_mem hq j))).mp (center i).1
      exact h ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, hp⟩, inv false, inv true⟩⟩

/-- Stars centered in a given pair split equally between its two endpoints. -/
theorem symmetricPairs_saturated_center_balance (R : Realization n m k) {s : ℤ}
    (heq : (R.symmetricPairs s).card = n - 1 - k + 1)
    {p : Mark m × Mark m} (hp : p ∈ R.symmetricPairs s) :
    (R.centeredBlocks s p false).card = (R.centeredBlocks s p true).card := by
  classical
  let T := (R.symmetricPairs s).erase p
  let lo (q : Mark m × Mark m) := gapBit R p.1 q.1 + gapBit R p.1 q.2
  let atEnd (i : Bool) (q : Mark m × Mark m) : ℕ :=
    if q.1 ∉ R.omitted (endpoint p i) ∧ q.2 ∉ R.omitted (endpoint p i) then 1 else 0
  have coefficient (q) (hq : q ∈ T) : lo q + atEnd false q = 1 + atEnd true q := by
    have qm := Finset.mem_erase.mp hq
    obtain ⟨ds, cr⟩ := (saturated_rows R heq hp).2 q qm.2 (Ne.symm qm.1)
    have diag := one_omission R ds
    have cross := one_omission R cr
    by_cases ll : q.1 ∈ R.omitted p.1 <;> by_cases lh : q.2 ∈ R.omitted p.1 <;>
      simp_all [gapBit, lo, atEnd, endpoint]
  have total : (∑ q ∈ T, lo q) + (∑ q ∈ T, atEnd false q) =
      (∑ _q ∈ T, (1 : ℕ)) + ∑ q ∈ T, atEnd true q := by
    calc
      _ = ∑ q ∈ T, (lo q + atEnd false q) := Finset.sum_add_distrib.symm
      _ = ∑ q ∈ T, (1 + atEnd true q) := Finset.sum_congr rfl coefficient
      _ = _ := Finset.sum_add_distrib
  have loSum : (∑ q ∈ T, lo q) = n - 1 - k := (saturated_rows R heq hp).1 false
  have tcard : T.card = n - 1 - k := by simp [T, Finset.card_erase_of_mem hp, heq]
  have ones : (∑ _q ∈ T, (1 : ℕ)) = n - 1 - k := by simp [tcard]
  have recover (i : Bool) : (∑ q ∈ T, atEnd i q) = (R.centeredBlocks s p i).card :=
    (Finset.card_filter _ T).symm
  rw [loSum, ones, recover false, recover true] at total
  omega

/-- In the orientation toward the star centers, each reflected pair has even indegree. -/
theorem symmetricPairs_saturated_even_indegree (R : Realization n m k) {s : ℤ}
    (heq : (R.symmetricPairs s).card = n - 1 - k + 1)
    {p : Mark m × Mark m} (hp : p ∈ R.symmetricPairs s) :
    Even ((R.centeredBlocks s p false ∪ R.centeredBlocks s p true).card) := by
  have disjoint : Disjoint (R.centeredBlocks s p false) (R.centeredBlocks s p true) := by
    apply Finset.disjoint_left.mpr
    intro q hl hr
    obtain ⟨hq, ll, _⟩ := Finset.mem_filter.mp hl
    have hh : q.2 ∉ R.omitted p.2 := (Finset.mem_filter.mp hr).2.2
    have qm := Finset.mem_erase.mp hq
    have diag := ((saturated_rows R heq hp).2 q qm.2 (Ne.symm qm.1)).1
    exact ll ((one_omission R diag).mpr hh)
  rw [Finset.card_union_of_disjoint disjoint, R.symmetricPairs_saturated_center_balance heq hp]
  exact ⟨_, rfl⟩

/-- When the bound c+1 is attained, the number of unordered pairs of
reflected pairs is even. -/
theorem symmetricPairs_choose_two_even (R : Realization n m k) (s : ℤ)
    (heq : (R.symmetricPairs s).card = n - 1 - k + 1) :
    Even ((R.symmetricPairs s).card.choose 2) := by
  classical
  let P := R.symmetricPairs s
  let a (p q : Mark m × Mark m) := if p = q then 0 else gapBit R p.1 q.1
  let b (p q : Mark m × Mark m) := if p = q then 0 else gapBit R p.1 q.2
  apply even_choose_two_of_balanced_cut P a b
  · intro p _
    simp [a]
  · intro p _
    simp [b]
  · intro p hp q hq
    by_cases e : p = q
    · subst q
      rfl
    · simp only [a, ite_eq_right e, ite_eq_right (Ne.symm e)]
      exact gapBit_comm R (pair_spec hp).1 (pair_spec hq).1
  · intro p hp q hq hne
    simp only [b, ite_eq_right hne, ite_eq_right (Ne.symm hne)]
    rw [gapBit_comm R (pair_spec hq).1 (pair_spec hp).2.1]
    exact ((saturated_rows R heq hp).2 q hq hne).2
  · intro p hp
    rw [← Finset.sum_erase_add P _ hp]
    have zero : a p p + b p p = 0 := by simp [a, b]
    rw [zero, add_zero]
    calc
      _ = ∑ q ∈ P.erase p, (gapBit R p.1 q.1 + gapBit R p.1 q.2) :=
        Finset.sum_congr rfl fun q hq => by
          have hn := Ne.symm (Finset.mem_erase.mp hq).1
          simp [a, b, hn]
      _ = n - 1 - k := (saturated_rows R heq hp).1 false
      _ = P.card - 1 := by simp [P, heq]

/-- In any 15-regular gracefully labelled graph on 22 vertices, at most six
unordered pairs of distinct marks can have the same sum, for every span. -/
theorem symmetricPairs_card_le_six {m : ℕ} (R : Realization 22 m 15) (s : ℤ) :
    (R.symmetricPairs s).card ≤ 6 := by
  have cap := R.symmetricPairs_card_le s
  by_contra h
  have seven : (R.symmetricPairs s).card = 7 := by omega
  have parity := R.symmetricPairs_choose_two_even s (by simpa using seven)
  rw [seven] at parity
  exact (by decide : ¬ Even ((7 : ℕ).choose 2)) parity

#print axioms even_choose_two_of_balanced_cut
#print axioms symmetricPairs_saturated_forced_edge
#print axioms symmetricPairs_saturated_partner
#print axioms symmetricPairs_saturated_block_star
#print axioms symmetricPairs_saturated_orientation
#print axioms symmetricPairs_saturated_center_balance
#print axioms symmetricPairs_saturated_even_indegree
#print axioms symmetricPairs_choose_two_even
#print axioms symmetricPairs_card_le_six

end Realization

end Graceful15.FormalSearch
