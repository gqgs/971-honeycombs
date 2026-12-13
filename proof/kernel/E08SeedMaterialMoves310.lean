import E08SeedMaterialData
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Seed
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open Canonical.ConvexRegions.ReturnCodes
theorem mv310 : ∀ e,(h : D.target 310 e<K) → checked true e (D.vec 310) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Seed
