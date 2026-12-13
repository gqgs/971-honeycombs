import FrontierCoding03
import FrontierUsedKeys
import NativeRankZeroEdgeMirror
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.U03
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem used : ∀ i,expand (compress (D03.key i))=D03.key i := by decide +kernel
theorem mirror (w : Nat) (Y : Set (Set Point)) (g : Census.FullMaps (family 3 w) Y) : ProperMaps (family 3 w) Y :=
  no_split_at_fixed_edge 0 (valid 3) (literalMask 3 w) 0 (D03.coding.connected 0 0)
    (by decide +kernel) (by decide +kernel) Y g
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.U03
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.U03.used
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.U03.mirror
