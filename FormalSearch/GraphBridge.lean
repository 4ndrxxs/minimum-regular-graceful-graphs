import Semantics
import Exhaustive

namespace Graceful15.FormalSearch

/-- Replacing a graphical order by the handshaking equation needs no
information about the particular graceful labeling. -/
theorem excludes_size_of_empty_realization {n m : Nat} (he : n*15=2*m)
    (empty : ¬ Nonempty (Realization n m 15)) : m ∉ Graceful15.Sizes := by
  intro hs
  obtain ⟨v,_,hv,s⟩ := realization_of_size hs
  have eq : v=n := by omega
  exact empty (eq ▸ s)

#print axioms excludes_size_of_empty_realization

/-- The concrete 24-vertex witness must leave at least one endpoint class open
for every sound cover, regardless of how that cover was proposed. -/
theorem witness180_prevents_full_cover (fixed : Nat)
    (c : BitTree.PrefixCover 24 180 15 fixed) : c.mask ≠ 2^(4^fixed)-1 := by
  intro full
  have absent := BitTree.no_realization_of_full_cover (by decide : 0 < 180) c full
  exact excludes_size_of_empty_realization (by decide : 24*15 = 2*180) absent Graceful15.size_180

#print axioms witness180_prevents_full_cover

end Graceful15.FormalSearch
