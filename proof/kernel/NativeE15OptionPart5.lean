import NativeE15OptionData

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open SquareHex.ReaderMasks
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem block20 : GoodBlock 20 := by decide +kernel
theorem block21 : GoodBlock 21 := by decide +kernel
theorem block22 : GoodBlock 22 := by decide +kernel
theorem block23 : GoodBlock 23 := by decide +kernel
private theorem back5_0 : ((List.finRange 264).drop 220 |>.take 11).all (fun a=>(ids (block a)).all (reverseOK a))=true := by decide +kernel
private theorem back5_1 : ((List.finRange 264).drop 231 |>.take 11).all (fun a=>(ids (block a)).all (reverseOK a))=true := by decide +kernel
private theorem back5_2 : ((List.finRange 264).drop 242 |>.take 11).all (fun a=>(ids (block a)).all (reverseOK a))=true := by decide +kernel
private theorem back5_3 : ((List.finRange 264).drop 253 |>.take 11).all (fun a=>(ids (block a)).all (reverseOK a))=true := by decide +kernel
theorem back5 : ((List.finRange 264).drop 220 |>.take 44).all (fun a=>(ids (block a)).all (reverseOK a))=true := by
  rw [show ((List.finRange 264).drop 220 |>.take 44)=((List.finRange 264).drop 220 |>.take 11) ++ ((List.finRange 264).drop 231 |>.take 11) ++ ((List.finRange 264).drop 242 |>.take 11) ++ ((List.finRange 264).drop 253 |>.take 11) from by decide +kernel]
  simp only [List.all_append,back5_0,back5_1,back5_2,back5_3,Bool.and_self]
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
