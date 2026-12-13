import NativeE15OptionData

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open SquareHex.ReaderMasks
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem block8 : GoodBlock 8 := by decide +kernel
theorem block9 : GoodBlock 9 := by decide +kernel
theorem block10 : GoodBlock 10 := by decide +kernel
theorem block11 : GoodBlock 11 := by decide +kernel
theorem back2 : ((List.finRange 264).drop 88 |>.take 44).all (fun a=>(ids (block a)).all (reverseOK a))=true := by decide +kernel

end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
