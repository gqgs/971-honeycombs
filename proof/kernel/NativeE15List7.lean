import NativeE15HeaderData
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def rows7 : List J := (#[2388,2407,2416,2418,2778,2795,2799,2802,3957,3975,4114,4129,4149,4151,6737,6756,6783,6798,6803,6806,44876,44878,44879,44884,44929,44930,44932,44938,45206,45208,45241,45243,45245,45248,46085,46088,46117,46118,46120,46126] : Array J).toList
theorem increasing7 : (rows7).IsChain (· < ·) := by decide +kernel
theorem length7 : (rows7).length=40 := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
