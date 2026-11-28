import BatchMasks

namespace Graceful15.FormalSearch.BitTree.Batch
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

#time theorem segment16 : segment 16 = true := by decide +kernel
#time theorem segment17 : segment 17 = true := by decide +kernel
#time theorem segment18 : segment 18 = true := by decide +kernel
#time theorem segment19 : segment 19 = true := by decide +kernel
#time theorem segment20 : segment 20 = true := by decide +kernel
#time theorem segment21 : segment 21 = true := by decide +kernel
#time theorem segment22 : segment 22 = true := by decide +kernel
#time theorem segment23 : segment 23 = true := by decide +kernel

end Graceful15.FormalSearch.BitTree.Batch
