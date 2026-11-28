import PrefixBatch

namespace Graceful15.FormalSearch.BitTree

def checkedSlice (n m k fixed extra first width mask : Nat) : Bool :=
  (List.range width).all fun i => !mask.testBit i || checkPrefix n m k fixed extra (first+i)

theorem slice_excludes {n m k fixed extra first width mask i : Nat}
    (h : checkedSlice n m k fixed extra first width mask = true)
    (hi : i < width) (hmask : mask.testBit i = true) (s : Realization n m k) :
    ¬ Fits s (prefixPins m fixed (first+i)) := by
  have hh := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  exact checkPrefix_excludes (by simpa [hmask] using hh) s

end Graceful15.FormalSearch.BitTree
