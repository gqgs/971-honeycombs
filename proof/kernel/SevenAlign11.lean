import SevenEntry11
import SmallPhysicalCensus
import SevenEntry10
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A11
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def f : Fin 88→Fin 88 := (fun i=>(#[2,3,0,1,6,7,4,5,9,8,12,13,10,11,16,17,14,15,20,21,18,19,23,22,26,27,24,25,30,31,28,29,33,32,44,45,46,47,48,49,50,51,52,53,34,35,36,37,38,39,40,41,42,43,55,54,58,59,56,57,62,63,60,61,65,64,68,69,66,67,72,73,70,71,76,77,74,75,79,78,82,83,80,81,86,87,84,85])[i.val]!)
def reading : Reader H7R2.T H7R2.T X11.mask X10.mask := ⟨f,by decide +kernel,by decide +kernel⟩
theorem align : ProperMaps X11.model.family X10.model.family := by
  exact aligned_even reading 0 0 H7R2.packetValid H7R2.packetValid [3,2,3,1,2,1,3,2,3,1,0,2,3,1,2,3,1,2,3,1,2,3,2,0] (by decide +kernel) (by decide +kernel)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A11
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A11.align
