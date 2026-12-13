import TwentyMaterialData
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Twenty.Material
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open Canonical.ConvexRegions.ReturnCodes
theorem mv160 : ∀ e,(h : D.target 160 e<K) → checked true e (D.vec 160) (D.vec ⟨_,h⟩) := by decide +kernel
theorem mv161 : ∀ e,(h : D.target 161 e<K) → checked true e (D.vec 161) (D.vec ⟨_,h⟩) := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Twenty.Material
