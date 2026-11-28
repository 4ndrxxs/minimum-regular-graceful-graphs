import Model
import Mathlib.Tactic

/-! A local degree bound for an arbitrary subset of the marks already placed. -/

namespace Graceful15.FormalSearch.GroupCapacity

open Finset

/-- Distance indices occurring between two specified sets of coordinates. -/
def lengths {m : ℕ} (T A : Finset (Mark m)) : Finset (Fin m) :=
  univ.filter fun d => ∃ x ∈ T, ∃ y ∈ A, Nat.dist x.val y.val = d.val+1

/-- Additional lengths from a prospective mark to `T` which are absent from `T` against `A`. -/
def fresh {m : ℕ} (T A : Finset (Mark m)) (p : Mark m) : Finset (Fin m) :=
  lengths T {p} \ lengths T A

/-- Every marked vertex has degree `k`. An internal selected edge contributes two incidences,
and every other selected edge incident to `T` contributes one. Its length can be used only once. -/
theorem group_degree_bound {n m k : ℕ} (s : Realization n m k) (T A : Finset (Mark m))
    (ta : T ⊆ A) (am : A ⊆ s.marks) :
    T.card*k ≤ (lengths T T).card + (lengths T A).card +
      ∑ p ∈ s.marks \ A, (fresh T A p).card := by
  classical
  let L := univ.filter fun d => (s.edge d).1 ∈ T
  let R := univ.filter fun d => (s.edge d).2 ∈ T
  have term (x : Mark m) : (incident s.edge x).card = ∑ d : Fin m,
      ((if (s.edge d).1=x then 1 else 0) + (if (s.edge d).2=x then 1 else 0)) := by
    have counted : (incident s.edge x).card = ∑ d : Fin m,
        if (s.edge d).1=x ∨ (s.edge d).2=x then (1:ℕ) else 0 := by simp [incident,Finset.sum_boole]
    rw [counted]
    apply sum_congr rfl
    intro d _
    by_cases hl : (s.edge d).1=x <;> by_cases hr : (s.edge d).2=x
    · exact False.elim ((s.ordered d).ne (hl.trans hr.symm))
    · simp [hl,hr]
    · simp [hl,hr]
    · simp [hl,hr]
  have point (p : Mark m) : (∑ x ∈ T, if p=x then 1 else 0) = if p ∈ T then (1:ℕ) else 0 := by
    simp
  have count : T.card*k=L.card+R.card := calc
    _ = ∑ x ∈ T, (incident s.edge x).card := (sum_const_nat (fun x hx => s.degree x (am (ta hx)))).symm
    _ = ∑ x ∈ T, ∑ d : Fin m, ((if (s.edge d).1=x then 1 else 0) +
         (if (s.edge d).2=x then 1 else 0)) := sum_congr rfl (fun x _ => term x)
    _ = ∑ d : Fin m, ∑ x ∈ T, ((if (s.edge d).1=x then 1 else 0) +
         (if (s.edge d).2=x then 1 else 0)) := sum_comm
    _ = _ := by simp only [sum_add_distrib,point,Finset.sum_boole,Nat.cast_id,L,R]
  have both : L ∩ R ⊆ lengths T T := by
    intro d hd
    obtain ⟨hl,hr⟩ := mem_inter.mp hd
    exact mem_filter.mpr ⟨mem_univ _,_,(mem_filter.mp hl).2,_,(mem_filter.mp hr).2,s.weight d⟩
  have touch : L ∪ R ⊆ lengths T A ∪ (s.marks \ A).biUnion (fresh T A) := by
    intro d hd
    by_cases ho : d ∈ lengths T A
    · exact mem_union_left _ ho
    apply mem_union_right
    rcases mem_union.mp hd with hl | hr
    · have ht := (mem_filter.mp hl).2
      have h' : (s.edge d).2 ∉ A := fun hh =>
        ho (mem_filter.mpr ⟨mem_univ _,_,ht,_,hh,s.weight d⟩)
      exact mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨(s.endpoints d).2,h'⟩,
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,_,ht,_,mem_singleton_self _,s.weight d⟩,ho⟩⟩
    · have ht := (mem_filter.mp hr).2
      have wd := (Nat.dist_comm _ _).trans (s.weight d)
      have h' : (s.edge d).1 ∉ A := fun hh => ho (mem_filter.mpr ⟨mem_univ _,_,ht,_,hh,wd⟩)
      exact mem_biUnion.mpr ⟨_,mem_sdiff.mpr ⟨(s.endpoints d).1,h'⟩,
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,_,ht,_,mem_singleton_self _,wd⟩,ho⟩⟩
  have a := card_le_card both
  have b := card_le_card touch
  have c := card_union_le (lengths T A) ((s.marks \ A).biUnion (fresh T A))
  have d : ((s.marks \ A).biUnion (fresh T A)).card ≤
      ∑ p ∈ s.marks \ A, (fresh T A p).card := card_biUnion_le
  have e := card_union_add_card_inter L R
  omega

/-- A concrete threshold certificate computed from the old marks and allowed future positions. -/
theorem group_threshold {n m k : ℕ} (s : Realization n m k) (T A U : Finset (Mark m))
    (ta : T ⊆ A) (am : A ⊆ s.marks) (admissible : s.marks \ A ⊆ U) (t : ℕ) :
    T.card*k ≤ (lengths T T).card + (lengths T A).card + (n-A.card)*t +
      ∑ p ∈ U, ((fresh T A p).card-t) := by
  have b := group_degree_bound s T A ta am
  let X := s.marks \ A
  have count : X.card=n-A.card := by simp [X,card_sdiff_of_subset am,s.card_marks]
  have upper : (∑ p ∈ X, (fresh T A p).card) ≤ (n-A.card)*t + ∑ p ∈ U, ((fresh T A p).card-t) := calc
    _ ≤ ∑ p ∈ X, (t+((fresh T A p).card-t)) := sum_le_sum (fun p _ => by omega)
    _ = (n-A.card)*t + ∑ p ∈ X, ((fresh T A p).card-t) := by simp [sum_add_distrib,count]
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum_of_subset admissible) _
  change _ ≤ _ + _ + ∑ p ∈ X, _ at b
  omega

#print axioms group_threshold

end Graceful15.FormalSearch.GroupCapacity
