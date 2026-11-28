import ReflectionGeometry

namespace Graceful15.LabelSets
open Finset FixedRuler
open FormalSearch.Catalogue (Label)

theorem reflected_injective : Function.Injective reflected :=
  Function.LeftInverse.injective reflected_twice

private theorem support_reflect {a : Finset Label} (h : a∈supporting) : reflected a∈supporting := by
  classical
  simp only [supporting,rulers,mem_filter,mem_univ,true_and] at h ⊢
  exact ⟨h.1.reflects,h.2.reflects⟩

private theorem canonical_disjoint :
    Disjoint canonicalSupporting (canonicalSupporting.image reflected) := by
  classical
  apply disjoint_left.mpr
  rintro a ha im
  obtain ⟨b,hb,rfl⟩ := mem_image.mp im
  have low : markCode b<markCode (reflected b) := (mem_filter.mp hb).2
  have high : markCode (reflected b)<markCode (reflected (reflected b)) := (mem_filter.mp ha).2
  rw [reflected_twice] at high
  omega

private theorem orientation_partition :
    canonicalSupporting∪canonicalSupporting.image reflected=supporting := by
  classical
  apply Subset.antisymm
  ·
    intro x hx
    rcases mem_union.mp hx with hc|hr
    · exact (mem_filter.mp hc).1
    · obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
      exact support_reflect (mem_filter.mp hb).1
  · intro a ha
    have gra : HasGraph a := (mem_filter.mp ha).2
    have unequal : markCode a≠markCode (reflected a) :=
      fun h => complete_asymmetric gra.complete (markCode_injective h).symm
    rcases lt_or_gt_of_ne unequal with low|high
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨ha,low⟩))
    · have low : canonical (reflected a) := by simpa only [canonical,reflected_twice] using high
      exact mem_union.mpr (Or.inr (mem_image.mpr
        ⟨reflected a,mem_filter.mpr ⟨support_reflect ha,low⟩,reflected_twice _⟩))

theorem supporting_twice : supporting.card=2*canonicalSupporting.card := by
  classical
  calc
    _ = (canonicalSupporting ∪ canonicalSupporting.image reflected).card :=
      congrArg card orientation_partition.symm
    _ = _ := by
      rw [card_union_of_disjoint canonical_disjoint,card_image_of_injective _ reflected_injective,two_mul]

/-- Each supporting label set has exactly one canonical representative up to reflection. -/
theorem unique_representative (a : Finset Label) (ha : a∈supporting) :
    ∃! b : Finset Label, b∈canonicalSupporting ∧ (b=a ∨ reflected b=a) := by
  classical
  rw [← orientation_partition] at ha
  rcases mem_union.mp ha with hc|hr
  · refine ⟨a,⟨hc,Or.inl rfl⟩,?_⟩
    rintro b ⟨hb,eq|eq⟩
    · exact eq
    · exact False.elim ((disjoint_left.mp canonical_disjoint hc) (mem_image.mpr ⟨b,hb,eq⟩))
  · obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
    refine ⟨b,⟨hb,Or.inr rfl⟩,?_⟩
    rintro d ⟨hd,eq|eq⟩
    · subst d
      exact False.elim ((disjoint_left.mp canonical_disjoint hd) (mem_image_of_mem reflected hb))
    · exact reflected_injective eq

#print axioms unique_representative
#print axioms supporting_twice
end Graceful15.LabelSets
