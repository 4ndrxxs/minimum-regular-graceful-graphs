import LabelUniverse

namespace Graceful15.LabelSets
open Finset Family FixedRuler
open FormalSearch.Catalogue (Label)

noncomputable def rejected : Finset (Finset Label) := by
  classical exact rulers \ supporting

theorem partition_card : supporting.card+rejected.card=rulers.card := by
  classical
  have sub : supporting ⊆ rulers := filter_subset _ _
  have same : rejected = rulers \ supporting := by
    ext a
    simp only [rejected, mem_sdiff]
  rw [same, Nat.add_comm]
  apply card_sdiff_add_card_eq_card sub

private theorem rejected_mem (e : Outcome false) : e.marks∈rejected := by
  classical
  apply mem_sdiff.mpr
  refine ⟨mem_filter.mpr ⟨mem_univ _,e.complete⟩,?_⟩
  intro h
  exact e.answer (mem_filter.mp h).2

private theorem lower {n yes side} (e : Fin n → Ranked yes side)
    (inj : Function.Injective (fun i => (e i).key)) (s : Finset (Finset Label))
    (inside : ∀ i, (e i).entry.marks∈s) : n≤s.card := by
  classical
  have unique : Function.Injective (fun i => (e i).entry.marks) := fun {i j} h =>
    inj ((e i).entry.correct.symm.trans ((congrArg markCode h).trans (e j).entry.correct))
  have sub : univ.image (fun i => (e i).entry.marks) ⊆ s := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact inside i
  simpa only [card_image_of_injective _ unique,card_univ,Fintype.card_fin] using card_le_card sub

theorem certified_lower_counts {p n} (ys : Fin p → Ranked true true) (yl : Fin p → Ranked true false)
    (ns : Fin n → Ranked false true) (nl : Fin n → Ranked false false)
    (hy : Function.Injective (fun i => (ys i).key)) (hy' : Function.Injective (fun i => (yl i).key))
    (hn : Function.Injective (fun i => (ns i).key)) (hn' : Function.Injective (fun i => (nl i).key)) :
    p≤canonicalSupporting.card ∧ 2*p≤supporting.card ∧ 2*n≤rejected.card ∧ 2*p+2*n≤rulers.card := by
  classical
  have ya := lower ys hy (supporting.filter canonical) (fun i => by
    simp only [supporting,rulers,mem_filter,mem_univ,true_and]
    exact ⟨⟨(ys i).entry.complete,(ys i).entry.answer⟩,(ys i).side⟩)
  have yb := lower yl hy' (supporting.filter (fun a => ¬canonical a)) (fun i => by
    simp only [supporting,rulers,mem_filter,mem_univ,true_and]
    exact ⟨⟨(yl i).entry.complete,(yl i).entry.answer⟩,(yl i).side⟩)
  have na := lower ns hn (rejected.filter canonical) (fun i => by
    exact mem_filter.mpr ⟨rejected_mem (ns i).entry,(ns i).side⟩)
  have nb := lower nl hn' (rejected.filter (fun a => ¬canonical a)) (fun i => by
    exact mem_filter.mpr ⟨rejected_mem (nl i).entry,(nl i).side⟩)
  have ysides := card_filter_add_card_filter_not (s:=supporting) canonical
  have nsides := card_filter_add_card_filter_not (s:=rejected) canonical
  have together := partition_card
  exact ⟨ya,by omega,by omega,by omega⟩

#print axioms certified_lower_counts
end Graceful15.LabelSets
