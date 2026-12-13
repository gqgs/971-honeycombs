import NativeE15OptionData

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open SquareHex.ReaderMasks
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem block4 : GoodBlock 4 := by decide +kernel
theorem block5 : GoodBlock 5 := by decide +kernel
theorem block6 : GoodBlock 6 := by decide +kernel
theorem block7 : GoodBlock 7 := by decide +kernel
theorem back1 : ((List.finRange 264).drop 44 |>.take 44).all (fun a=>(ids (block a)).all (reverseOK a))=true := by decide +kernel

end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
