import NativeE15Bank
import NativeOptionMasks

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open SquareHex.ReaderMasks
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def GoodBlock (b : Fin 24) := union bits (ids b)=2^53373-1 ∧ separate bits (ids b)=true
instance (b : Fin 24) : Decidable (GoodBlock b) := by unfold GoodBlock;infer_instance
def reverseOK (a : S) (o : O) := (ids (block (dst o a))).contains o && decide (dst o (dst o a)=a)


end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
