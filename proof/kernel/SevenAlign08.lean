import SevenEntry08
import SmallPhysicalCensus
import SevenEntry03
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A08
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def f : Fin 88→Fin 88 := (fun i=>(#[85,84,87,86,81,80,83,82,78,79,75,74,77,76,71,70,73,72,67,66,69,68,64,65,61,60,63,62,57,56,59,58,54,55,43,42,41,40,39,38,37,36,35,34,53,52,51,50,49,48,47,46,45,44,32,33,29,28,31,30,25,24,27,26,22,23,19,18,21,20,15,14,17,16,11,10,13,12,8,9,5,4,7,6,1,0,3,2])[i.val]!)
def reading : Reader H7R1.T H7R1.T X08.mask X03.mask := ⟨f,by decide +kernel,by decide +kernel⟩
theorem align : ProperMaps X08.model.family X03.model.family := by
  exact aligned_even reading 0 0 H7R1.packetValid H7R1.packetValid [1,3,2,3,1,2,3,2,3,1,0,3,1,2,3,2,3,1,2,3,1,0] (by decide +kernel) (by decide +kernel)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A08
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A08.align
