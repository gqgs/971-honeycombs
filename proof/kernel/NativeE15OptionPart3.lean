import NativeE15OptionData

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open SquareHex.ReaderMasks
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem block12 : GoodBlock 12 := by decide +kernel
theorem block13 : GoodBlock 13 := by decide +kernel
theorem block14 : GoodBlock 14 := by decide +kernel
theorem block15 : GoodBlock 15 := by decide +kernel
theorem back3 : ((List.finRange 264).drop 132 |>.take 44).all (fun a=>(ids (block a)).all (reverseOK a))=true := by decide +kernel

end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
