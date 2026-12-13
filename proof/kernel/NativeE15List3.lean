import NativeE15HeaderData
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def rows3 : List J := (#[132,133,134,142,5988,5991,5992,6000,21514,21515,21516,21554,21555,21556,22455,22456,22457,22495,22496,22497,30538,30539,30540,30541,30561,30562,31691,31692,31693,31694,31714,31715,44464,44465,44466,44474,45808,45809,45810,45818] : Array J).toList
theorem increasing3 : (rows3).IsChain (· < ·) := by decide +kernel
theorem length3 : (rows3).length=40 := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
