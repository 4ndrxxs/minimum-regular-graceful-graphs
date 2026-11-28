import BatchMasks

namespace Graceful15.FormalSearch.BitTree.Batch
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

#time theorem segment0 : segment 0 = true := by decide +kernel
#time theorem segment1 : segment 1 = true := by decide +kernel
#time theorem segment2 : segment 2 = true := by decide +kernel
#time theorem segment3 : segment 3 = true := by decide +kernel
#time theorem segment4 : segment 4 = true := by decide +kernel
#time theorem segment5 : segment 5 = true := by decide +kernel
#time theorem segment6 : segment 6 = true := by decide +kernel
#time theorem segment7 : segment 7 = true := by decide +kernel

end Graceful15.FormalSearch.BitTree.Batch
