import TwinMaterialData
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Additional
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open Canonical.ConvexRegions.ReturnCodes
theorem mv70 : ∀ e,(h : D.target 70 e<K) → checked true e (D.vec 70) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Additional
