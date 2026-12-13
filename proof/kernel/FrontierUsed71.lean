import FrontierCoding71
import FrontierUsedKeys
import NativeRankZeroEdgeMirror
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.U71
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem used : ∀ i,expand (compress (D71.key i))=D71.key i := by decide +kernel
theorem mirror (w : Nat) (Y : Set (Set Point)) (g : Census.FullMaps (family 71 w) Y) : ProperMaps (family 71 w) Y :=
  no_split_at_fixed_edge 0 (valid 71) (literalMask 71 w) 10 (D71.coding.connected 0 10)
    (by decide +kernel) (by decide +kernel) Y g
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.U71
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.U71.used
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.U71.mirror
