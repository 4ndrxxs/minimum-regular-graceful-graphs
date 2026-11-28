import GraphBridge
import Closed150

namespace Graceful15.FormalSearch

theorem size_150_excluded : 150 ∉ Graceful15.Sizes :=
  excludes_size_of_empty_realization (by decide : 20*15 = 2*150) BitTree.no_realization_20_150

#print axioms size_150_excluded

end Graceful15.FormalSearch
