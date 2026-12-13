import SmallMaterialPoints
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Material
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem good32 : Good 32 := by decide +kernel
theorem good33 : Good 33 := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Material
