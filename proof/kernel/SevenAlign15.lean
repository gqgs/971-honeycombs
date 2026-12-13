import SevenEntry15
import SmallPhysicalCensus
import SevenEntry10
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A15
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def f : Fin 88→Fin 88 := (fun i=>(#[87,86,85,84,83,82,81,80,79,78,77,76,75,74,73,72,71,70,69,68,67,66,65,64,63,62,61,60,59,58,57,56,55,54,53,52,51,50,49,48,47,46,45,44,43,42,41,40,39,38,37,36,35,34,33,32,31,30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0])[i.val]!)
def reading : Reader H7R2.T H7R2.T X15.mask X10.mask := ⟨f,by decide +kernel,by decide +kernel⟩
theorem align : ProperMaps X15.model.family X10.model.family := by
  exact aligned_even reading 0 0 H7R2.packetValid H7R2.packetValid [3,2,1,3,2,1,3,2,3,2,1,2,3,2,3,1,2,3,1,2,3,1] (by decide +kernel) (by decide +kernel)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A15
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A15.align
