import NativeE15OptionData

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open SquareHex.ReaderMasks
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem block16 : GoodBlock 16 := by decide +kernel
theorem block17 : GoodBlock 17 := by decide +kernel
theorem block18 : GoodBlock 18 := by decide +kernel
theorem block19 : GoodBlock 19 := by decide +kernel
private theorem back4_0 : ((List.finRange 264).drop 176 |>.take 11).all (fun a=>(ids (block a)).all (reverseOK a))=true := by decide +kernel
private theorem back4_1 : ((List.finRange 264).drop 187 |>.take 11).all (fun a=>(ids (block a)).all (reverseOK a))=true := by decide +kernel
private theorem back4_2 : ((List.finRange 264).drop 198 |>.take 11).all (fun a=>(ids (block a)).all (reverseOK a))=true := by decide +kernel
private theorem back4_3 : ((List.finRange 264).drop 209 |>.take 11).all (fun a=>(ids (block a)).all (reverseOK a))=true := by decide +kernel
theorem back4 : ((List.finRange 264).drop 176 |>.take 44).all (fun a=>(ids (block a)).all (reverseOK a))=true := by
  rw [show ((List.finRange 264).drop 176 |>.take 44)=((List.finRange 264).drop 176 |>.take 11) ++ ((List.finRange 264).drop 187 |>.take 11) ++ ((List.finRange 264).drop 198 |>.take 11) ++ ((List.finRange 264).drop 209 |>.take 11) from by decide +kernel]
  simp only [List.all_append,back4_0,back4_1,back4_2,back4_3,Bool.and_self]
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
