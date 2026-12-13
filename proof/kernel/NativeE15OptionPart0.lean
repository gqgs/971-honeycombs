import NativeE15OptionData

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open SquareHex.ReaderMasks
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem block0 : GoodBlock 0 := by decide +kernel
theorem block1 : GoodBlock 1 := by decide +kernel
theorem block2 : GoodBlock 2 := by decide +kernel
theorem block3 : GoodBlock 3 := by decide +kernel
theorem back0 : ((List.finRange 264).drop 0 |>.take 44).all (fun a=>(ids (block a)).all (reverseOK a))=true := by decide +kernel

end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
