import BatchMasks

namespace Graceful15.FormalSearch.BitTree.Batch
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 20000000

#time theorem segment8 : segment 8 = true := by decide +kernel
#time theorem segment9 : segment 9 = true := by decide +kernel
#time theorem segment10 : segment 10 = true := by decide +kernel
#time theorem segment11 : segment 11 = true := by decide +kernel
#time theorem segment12 : segment 12 = true := by decide +kernel
#time theorem segment13 : segment 13 = true := by decide +kernel
#time theorem segment14 : segment 14 = true := by decide +kernel
#time theorem segment15 : segment 15 = true := by decide +kernel

end Graceful15.FormalSearch.BitTree.Batch
