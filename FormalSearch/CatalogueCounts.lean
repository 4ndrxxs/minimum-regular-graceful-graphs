import LabelClassification
import FiniteCensusBounds
import ReflectionClasses

namespace Graceful15.LabelSets.Enumeration

/-- These lower bounds follow from the explicit rulers and their proof objects. -/
theorem verified_lower_bounds :
    1682 ≤ canonicalSupporting.card ∧ 3364 ≤ supporting.card ∧
      21154 ≤ rejected.card ∧ 24518 ≤ rulers.card :=
  certified_lower_counts familyYS.get familyYL.get familyNS.get familyNL.get
    familyYS.uniqueCode familyYL.uniqueCode familyNS.uniqueCode familyNL.uniqueCode

/-- The only external hypothesis is the published upper bound on the number of
oriented 24-mark complete rulers of length 180. The reverse inequality is proved. -/
theorem classification_from_published_upper (upper : rulers.card≤24518) :
    rulers.card=24518 ∧ supporting.card=3364 ∧ canonicalSupporting.card=1682 ∧ rejected.card=21154 := by
  classical
  have all := le_antisymm upper verified_lower_bounds.2.2.2
  obtain ⟨positive,canonical⟩ := exact_label_set_classification all
  have partition := partition_card
  exact ⟨all,positive,canonical,by omega⟩

#print axioms verified_lower_bounds
#print axioms classification_from_published_upper

theorem one_per_reflection_class (a : Finset FormalSearch.Catalogue.Label) (ha : a∈supporting) :
    ∃! b : Finset FormalSearch.Catalogue.Label, b∈canonicalSupporting ∧ (b=a ∨ reflected b=a) :=
  unique_representative a ha

#print axioms one_per_reflection_class
end Graceful15.LabelSets.Enumeration
