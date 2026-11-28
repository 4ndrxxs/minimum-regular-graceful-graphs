import LabelUniverse
import Mathlib.Combinatorics.Colex

namespace Graceful15.LabelSets
open Finset FixedRuler
open FormalSearch.Catalogue (Label)

theorem markCode_injective : Function.Injective markCode := by
  intro a b hab
  apply image_injective (f := fun x : Label => x.val) Fin.val_injective
  apply geomSum_injective (n := 2) (by decide)
  simpa only [markCode, sum_image (fun _ _ _ _ h => Fin.val_injective h)] using hab

private def lowHalf (a : Finset Label) := a.filter (fun x => x.val ≤ 90)

private theorem mirror_mem {a : Finset Label} (sym : reflected a=a) {x} (hx : x∈a) :
    rev x∈a := by
  rw [← sym]
  exact mem_image_of_mem _ hx

private theorem low_half_card {a : Finset Label} (sym : reflected a=a) (size : a.card=24) :
    (lowHalf a).card≤12 := by
  classical
  let l := lowHalf a
  have union_sub : l∪reflected l ⊆ a := by
    intro x hx
    rcases mem_union.mp hx with hl|hr
    · exact (mem_filter.mp hl).1
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
      exact mirror_mem sym (mem_filter.mp hb).1
  let middle : Label := ⟨90,by decide⟩
  have almost : l∩reflected l ⊆ {middle} := by
    intro x hx
    obtain ⟨hl,hr⟩ := mem_inter.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
    have h₁ : b.val≤90 := (mem_filter.mp hb).2
    have h₂ : 180-b.val≤90 := (mem_filter.mp hl).2
    apply mem_singleton.mpr
    apply Fin.ext
    change 180-b.val=90
    omega
  have hu := card_le_card union_sub
  have hi := card_le_card almost
  rw [card_singleton] at hi
  have he := card_union_add_card_inter l (reflected l)
  have hr : (reflected l).card=l.card := card_image_of_injective _ rev_inj
  change l.card≤12
  omega

private def fromLow (p : Label×Label) : Nat :=
  if p.1.val<p.2.val then p.2.val-p.1.val else 180-p.1.val-p.2.val

private theorem gap_in_image {a : Finset Label} (sym : reflected a=a) {x y : Label}
    (hx : x∈a) (hy : y∈a) (lt : x.val<y.val) :
    y.val-x.val∈((lowHalf a) ×ˢ (lowHalf a)).image fromLow := by
  classical
  have low (v : Label) (hv : v∈a) (h : v.val≤90) : v∈lowHalf a := mem_filter.mpr ⟨hv,h⟩
  have high (v : Label) (hv : v∈a) (h : 90<v.val) : rev v∈lowHalf a := by
    apply low _ (mirror_mem sym hv)
    change 180-v.val≤90
    omega
  by_cases rightLow : y.val≤90
  · exact mem_image.mpr ⟨(x,y), mem_product.mpr ⟨low x hx (lt.le.trans rightLow),low y hy rightLow⟩,
        by simp [fromLow,lt]⟩
  by_cases leftLow : x.val≤90
  · have left := low _ hx leftLow
    have right := high _ hy (by omega)
    by_cases order : x.val < (rev y).val
    · refine mem_image.mpr ⟨(rev y,x),mem_product.mpr ⟨right,left⟩,?_⟩
      have neg : ¬(rev y).val<x.val := by omega
      simp only [fromLow, neg, ↓reduceIte]
      change 180-(180-y.val)-x.val=y.val-x.val
      have := y.isLt
      omega
    · refine mem_image.mpr ⟨(x,rev y),mem_product.mpr ⟨left,right⟩,?_⟩
      simp only [fromLow, order, ↓reduceIte]
      change 180-x.val-(180-y.val)=y.val-x.val
      have := x.isLt
      have := y.isLt
      omega
  · refine mem_image.mpr ⟨(rev y,rev x),mem_product.mpr ⟨high _ hy (by omega),high _ hx (by omega)⟩,?_⟩
    have order : (rev y).val<(rev x).val := by
      change 180-y.val<180-x.val
      have := y.isLt
      omega
    simp only [fromLow, order, ↓reduceIte]
    change 180-x.val-(180-y.val)=y.val-x.val
    have := y.isLt
    omega

def positiveDistances (a : Finset Label) : Finset Nat :=
  ((a ×ˢ a).image (fun p => Nat.dist p.1.val p.2.val)).erase 0

/-- A symmetric set of 24 marks in 0,…,180 realizes at most 144 positive distances. -/
theorem symmetric_distance_bound {a : Finset Label} (sym : reflected a=a) (size : a.card=24) :
    (positiveDistances a).card≤144 := by
  classical
  let l := lowHalf a
  have sub : positiveDistances a ⊆ (l ×ˢ l).image fromLow := by
    intro d hd
    obtain ⟨nonzero,im⟩ := mem_erase.mp hd
    obtain ⟨⟨x,y⟩,hm,rfl⟩ := mem_image.mp im
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    change Nat.dist x.val y.val≠0 at nonzero
    change Nat.dist x.val y.val∈(l ×ˢ l).image fromLow
    by_cases xy : x.val<y.val
    · rw [Nat.dist_eq_sub_of_le xy.le]
      exact gap_in_image sym hx hy xy
    · have yx : y.val<x.val := by unfold Nat.dist at nonzero; omega
      rw [Nat.dist_eq_sub_of_le_right yx.le]
      exact gap_in_image sym hy hx yx
  have cnt := (card_le_card sub).trans card_image_le
  rw [card_product] at cnt
  have cap : l.card≤12 := low_half_card sym size
  exact cnt.trans (Nat.mul_le_mul cap cap)

theorem complete_asymmetric {a : Finset Label} (h : Complete a) : reflected a≠a := by
  classical
  intro sym
  let f (i : Fin 180) := i.val+1
  have sub : univ.image f ⊆ positiveDistances a := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := mem_image.mp hd
    obtain ⟨x,hx,y,hy,g⟩ := h.2 i
    exact mem_erase.mpr ⟨by dsimp [f]; omega,mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,g⟩⟩
  have inj : Function.Injective f := fun {i j} he => Fin.ext (by dsimp [f] at he; omega)
  have cnt := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at cnt
  have bound := symmetric_distance_bound sym h.1
  omega

#print axioms complete_asymmetric
end Graceful15.LabelSets
