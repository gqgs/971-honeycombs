import NativeE15HeaderData
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def slice (i : Nat) := (List.finRange 264).drop (44*i) |>.take 44
theorem slices : slice 0 ++ slice 1 ++ slice 2 ++ slice 3 ++ slice 4 ++ slice 5=List.finRange 264 := by decide +kernel
theorem from_slices {p : S→Bool} (h0 : (slice 0).all p=true) (h1 : (slice 1).all p=true) (h2 : (slice 2).all p=true) (h3 : (slice 3).all p=true) (h4 : (slice 4).all p=true) (h5 : (slice 5).all p=true) : (List.finRange 264).all p=true := by
  rw [←slices]
  simp only [List.all_append,h0,h1,h2,h3,h4,h5,Bool.and_self]
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.E15
