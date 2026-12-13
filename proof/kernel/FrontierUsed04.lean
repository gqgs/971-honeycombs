import FrontierCoding04
import FrontierUsedKeys
import NativeRankZeroEdgeMirror
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.U04
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem used : ∀ i,expand (compress (D04.key i))=D04.key i := by decide +kernel
theorem mirror (w : Nat) (Y : Set (Set Point)) (g : Census.FullMaps (family 4 w) Y) : ProperMaps (family 4 w) Y :=
  no_split_at_fixed_edge 0 (valid 4) (literalMask 4 w) 0 (D04.coding.connected 0 0)
    (by decide +kernel) (by decide +kernel) Y g
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.U04
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.U04.used
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.U04.mirror
