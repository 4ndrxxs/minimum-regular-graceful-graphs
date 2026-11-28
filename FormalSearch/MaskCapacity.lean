import DistanceSplit

/-! A scalar capacity test for the partial mark sets used by the certificate checker.
All executable scores use integer shifts and population counts. -/
namespace Graceful15.FormalSearch.BitTree.MaskCapacity

open Finset

def absent (m : Nat) (q : State) : Nat :=
  let full := 2^m-1
  full ^^^ (full &&& (q.gaps >>> 1))

def candidates (q : State) : Nat := q.allowed ^^^ (q.allowed &&& q.yes)

def cross (m : Nat) (q : State) (p : Nat) : Nat :=
  ((q.yes >>> p) ||| (q.rev >>> (m-p))) >>> 1

def countWord (m x : Nat) : Nat :=
  if m = 150 then SWAR.fast152 x else
  if m = 165 then SWAR.fast168 x else popBytes ((m+7)/8) x

private theorem countWord_eq (m x : Nat) :
    countWord m x = bitSum (8*((m+7)/8)) x := by
  by_cases hm : m=150
  · subst m
    simp only [countWord, ↓reduceIte, SWAR.fast152_eq, popBytes_eq]
  · by_cases hn : m=165
    · subst m
      simp only [countWord, hm, ↓reduceIte, SWAR.fast168_eq, popBytes_eq]
    · simp [countWord,hm,hn,popBytes_eq]

def sumRange : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sumRange n f + f n

private theorem sumRange_eq (n : Nat) (f : Nat → Nat) :
    sumRange n f = ∑ p ∈ range n, f p := by
  induction n with
  | zero => simp [sumRange]
  | succ n ih => rw [sumRange, ih, sum_range_succ]

def excess (m : Nat) (q : State) (t : Nat) : Nat :=
  let D := absent m q
  let U := candidates q
  sumRange (m+1) (fun p =>
    if U.testBit p then countWord m (D &&& cross m q p) - t else 0)

private def unseen {m : Nat} (q : State) : Finset (Fin m) :=
  univ.filter (fun i => q.gaps.testBit (i.val+1) = false)

private theorem absent_test {m : Nat} (q : State) (i : Fin m) :
    (absent m q).testBit i.val = true ↔ i ∈ unseen q := by
  simp only [absent, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
    i.isLt, decide_true, Bool.true_and, Nat.testBit_shiftRight, Nat.add_comm 1 i.val,
    unseen, mem_filter, mem_univ, true_and]
  cases q.gaps.testBit (i.val+1) <;> decide

private theorem future_candidate {n m k} {s : Realization n m k} {q a}
    (h : Agrees s q a) {p : Mark m} (hp : p ∈ s.marks \ a) :
    (candidates q).testBit p.val = true := by
  obtain ⟨mark, notYet⟩ := mem_sdiff.mp hp
  have no : q.yes.testBit p.val = false := Bool.eq_false_iff.mpr (mt (h.yes p).mp notYet)
  simp [candidates, h.allowed _ mark, no]

private theorem cross_hit {n m k} {s : Realization n m k} {q a}
    (h : Agrees s q a) {p x : Mark m} (hx : x ∈ a) {i : Fin m}
    (he : Nat.dist p.val x.val = i.val+1) : (cross m q p.val).testBit i.val = true := by
  simp only [cross, Nat.testBit_shiftRight, Nat.add_comm 1 i.val, ← he, Nat.testBit_or,
    Bool.or_eq_true]
  rcases le_total p.val x.val with le | le
  · rw [Nat.dist_eq_sub_of_le le]
    exact Or.inl (by simpa [Nat.add_sub_of_le le] using (h.yes x).2 hx)
  · rw [Nat.dist_eq_sub_of_le_right le]
    have hidx : m-p.val+(p.val-x.val)=m-x.val := by have := p.isLt; omega
    exact Or.inr (hidx ▸ h.rev x hx)

private theorem deficit_bound (m : Nat) (q : State) : quickDeficit m q ≤ (unseen (m:=m) q).card := by
  let U := (univ : Finset (Fin m)) \ unseen q
  have ub : U.card ≤ bitSum (8*((m+7)/8)) (q.gaps >>> 1) := by
    rw [bitSum_card]
    apply card_le_card_of_injOn Fin.val
    · intro i hi
      have no := (mem_sdiff.mp hi).2
      have bit : q.gaps.testBit (i.val+1) = true := by
        cases hv : q.gaps.testBit (i.val+1) with
        | false => exact False.elim (no (mem_filter.mpr ⟨mem_univ _, hv⟩))
        | true => rfl
      exact mem_filter.mpr ⟨mem_range.mpr (by have := i.isLt; omega),
        by simpa only [Nat.testBit_shiftRight,Nat.add_comm 1 i.val] using bit⟩
    · exact Fin.val_injective.injOn
  have partition := card_sdiff_add_card_eq_card (subset_univ (unseen (m:=m) q))
  change U.card + _ = _ at partition
  simp only [card_univ, Fintype.card_fin] at partition
  rw [quickDeficit_eq, deficit, popBytes_eq]
  omega

private def inner {n m k} (s : Realization n m k) (X : Finset (Mark m))
    (D : Finset (Fin m)) : Finset (Fin m) :=
  D.filter (fun i => (s.edge i).1 ∈ X ∧ (s.edge i).2 ∈ X)

/-- An edge with both endpoints outside the fixed marks uses two of the outside
incidences. Different lengths also use different unordered pairs. -/
private theorem budgets {n m k} (s : Realization n m k) (X : Finset (Mark m))
    (D : Finset (Fin m)) (marks : X ⊆ s.marks)
    (outside : ∀ i ∈ D, (s.edge i).1 ∈ X ∨ (s.edge i).2 ∈ X) :
    D.card + (inner s X D).card ≤ X.card*k ∧ (inner s X D).card ≤ X.card.choose 2 := by
  classical
  let Inc := (x : ↥X) × ↥(incident s.edge x.val)
  let endpoint (d : ↥D) : ↥X :=
    if h : (s.edge d.val).1 ∈ X then ⟨_,h⟩
    else ⟨_,(outside d.val d.property).resolve_left h⟩
  have touches (d : ↥D) : d.val ∈ incident s.edge (endpoint d).val := by
    apply mem_incident.mpr
    by_cases hf : (s.edge d.val).1 ∈ X
    · exact Or.inl (by simp only [endpoint,dite_eq_left hf])
    · exact Or.inr (by simp only [endpoint,dite_eq_right hf])
  let first (d : ↥D) : Inc := ⟨endpoint d,⟨d.val,touches d⟩⟩
  let extra (e : ↥(inner s X D)) : Inc :=
    ⟨⟨_,(mem_filter.mp e.property).2.2⟩,⟨e.val,mem_incident.mpr (Or.inr rfl)⟩⟩
  have fstIdx (d : ↥D) : (first d).2.val = d.val := rfl
  have inj1 : Function.Injective first := fun d e h => Subtype.ext <|
    (fstIdx d).symm.trans ((congrArg (fun z : Inc => z.2.val) h).trans (fstIdx e))
  have inj2 : Function.Injective extra := fun _ _ h =>
    Subtype.ext (congrArg (fun z : Inc => z.2.val) h)
  have disjoint (d : ↥D) (e : ↥(inner s X D)) : first d ≠ extra e := by
    intro eq
    have idx : d.val = e.val := (fstIdx d).symm.trans (congrArg (fun z : Inc => z.2.val) eq)
    have hin : (s.edge d.val).1 ∈ X := idx ▸ (mem_filter.mp e.property).2.1
    have noteq := (s.ordered e.val).ne
    apply noteq
    simpa only [first, endpoint, dite_eq_left hin, extra, idx] using
      congrArg (fun z : Inc => z.1.val) eq
  constructor
  · have bound := Fintype.card_le_of_injective (Sum.elim first extra) (inj1.sumElim inj2 disjoint)
    have deg (x : ↥X) : (incident s.edge x.val).card = k := s.degree _ (marks x.property)
    simpa only [Inc, Fintype.card_sum, Fintype.card_sigma, Fintype.card_coe, deg,
      sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] using bound
  · let complete : SimpleGraph ↥X := ⊤
    let edge (e : ↥(inner s X D)) : ↥complete.edgeFinset := by
      let u : ↥X := ⟨(s.edge e.val).1, (mem_filter.mp e.property).2.1⟩
      let v : ↥X := ⟨(s.edge e.val).2, (mem_filter.mp e.property).2.2⟩
      refine ⟨s(u,v), SimpleGraph.mem_edgeFinset.mpr ?_⟩
      exact fun eq => (s.ordered e.val).ne (congrArg Subtype.val eq)
    let length (e : ↥complete.edgeFinset) : Nat := Sym2.lift
      ⟨fun (a b : ↥X) => Nat.dist a.val.val b.val.val, fun _ _ => Nat.dist_comm _ _⟩ e.val
    have measure (e : ↥(inner s X D)) : length (edge e) = e.val.val+1 := s.weight e.val
    have injective : Function.Injective edge := by
      intro a b ab
      apply Subtype.ext
      apply Fin.ext
      have len := (measure a).symm.trans ((congrArg length ab).trans (measure b))
      omega
    have bound := Fintype.card_le_of_injective edge injective
    simpa only [Fintype.card_coe, complete, SimpleGraph.card_edgeFinset_top_eq_card_choose_two] using bound

theorem scalar_bound {n m k} {s : Realization n m k} {q a}
    (h : Agrees s q a) (t : Nat) :
    let r := n-q.count
    let M := quickDeficit m q
    M ≤ min (r.choose 2) (r*k-M) + r*t + excess m q t := by
  classical
  let X := s.marks \ a
  let D := unseen (m:=m) q
  let E := inner s X D
  let hit (p : Mark m) := D.filter (fun i => (cross m q p.val).testBit i.val = true)
  let score (p : Mark m) := countWord m (absent m q &&& cross m q p.val)
  let fee (p : Nat) := if (candidates q).testBit p then
      countWord m (absent m q &&& cross m q p) - t else 0
  have xsize : X.card = n-q.count := by
    rw [h.card, ← s.card_marks]
    exact card_sdiff_of_subset h.sub
  have outside (i : Fin m) (hi : i ∈ D) : (s.edge i).1 ∈ X ∨ (s.edge i).2 ∈ X := by
    by_cases hl : (s.edge i).1 ∈ a
    · right
      refine mem_sdiff.mpr ⟨(s.endpoints i).2, ?_⟩
      intro hr
      have seen := h.gaps _ hl _ hr
      rw [s.weight i, (mem_filter.mp hi).2] at seen
      contradiction
    · exact Or.inl (mem_sdiff.mpr ⟨(s.endpoints i).1,hl⟩)
  have bud := budgets s X D sdiff_subset outside
  change D.card + E.card ≤ X.card*k ∧ E.card ≤ X.card.choose 2 at bud
  have covered : D \ E ⊆ X.biUnion hit := by
    intro i hi
    obtain ⟨hd,he⟩ := mem_sdiff.mp hi
    rcases outside i hd with hl | hr
    · have hr : (s.edge i).2 ∈ a := by
        by_contra hb
        exact he (mem_filter.mpr ⟨hd,hl,mem_sdiff.mpr ⟨(s.endpoints i).2,hb⟩⟩)
      exact mem_biUnion.mpr ⟨_,hl,mem_filter.mpr ⟨hd,cross_hit h hr (s.weight i)⟩⟩
    · have hl : (s.edge i).1 ∈ a := by
        by_contra hb
        exact he (mem_filter.mpr ⟨hd,mem_sdiff.mpr ⟨(s.endpoints i).1,hb⟩,hr⟩)
      exact mem_biUnion.mpr ⟨_,hr, mem_filter.mpr
        ⟨hd,cross_hit h hl ((Nat.dist_comm _ _).trans (s.weight i))⟩⟩
  have scoreBound (p : Mark m) : (hit p).card ≤ score p := by
    dsimp only [score]
    rw [countWord_eq, bitSum_card]
    apply card_le_card_of_injOn Fin.val
    · intro i hi
      obtain ⟨hd,hitBit⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr (by have := i.isLt; omega),
        by rw [Nat.testBit_and, (absent_test q i).mpr hd, hitBit]; rfl⟩
    · exact Fin.val_injective.injOn
  have selected : (D \ E).card ≤ ∑ p ∈ X, score p := calc
    _ ≤ (X.biUnion hit).card := card_le_card covered
    _ ≤ ∑ p ∈ X, (hit p).card := card_biUnion_le
    _ ≤ _ := sum_le_sum fun p _ => scoreBound p
  have fees : (∑ p ∈ X, (score p-t)) ≤ excess m q t := calc
    _ = ∑ p ∈ X, fee p.val := sum_congr rfl (fun p hp => by
      simp only [fee, future_candidate h hp, ↓reduceIte, score])
    _ = ∑ i ∈ X.image Fin.val, fee i := (sum_image Fin.val_injective.injOn).symm
    _ ≤ ∑ i ∈ range (m+1), fee i := by
      apply sum_le_sum_of_subset
      intro p hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact mem_range.mpr i.isLt
    _ = _ := (sumRange_eq _ _).symm
  have threshold : (∑ p ∈ X, score p) ≤ X.card*t + excess m q t := calc
    _ ≤ ∑ p ∈ X, (t+(score p-t)) := sum_le_sum (fun p _ => by omega)
    _ = X.card*t + ∑ p ∈ X, (score p-t) := by simp [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_left fees _
  have partition : (D \ E).card + E.card = D.card := card_sdiff_add_card_eq_card (filter_subset _ _)
  have Mbound : quickDeficit m q ≤ D.card := deficit_bound _ _
  have eb : E.card ≤ min (X.card.choose 2) (X.card*k-quickDeficit m q) :=
    le_min bud.2 (by omega)
  rw [← xsize]
  omega

/-- An integer threshold supplied by a certificate yields one sound pruning instruction. -/
def rejects (m n k t : Nat) (q : State) : Bool :=
  let r := n-q.count
  let M := quickDeficit m q
  decide (min (r.choose 2) (r*k-M) + r*t + excess m q t < M)

theorem rejects_sound {m n k} {s : Realization n m k} {q a} (h : Agrees s q a) (t : Nat) :
    rejects m n k t q = false := decide_eq_false (Nat.not_lt_of_le (scalar_bound h t))

#print axioms scalar_bound
#print axioms rejects_sound

end Graceful15.FormalSearch.BitTree.MaskCapacity
