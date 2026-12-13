import SevenEntry14
import SmallPhysicalCensus
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A14
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def f : Fin 88→Fin 44 := (fun i=>(#[2,3,0,1,6,7,4,5,9,8,12,13,10,11,16,17,14,15,20,21,18,19,23,22,26,27,24,25,30,31,28,29,33,32,43,42,41,40,39,38,37,36,35,34,34,35,36,37,38,39,40,41,42,43,32,33,29,28,31,30,25,24,27,26,22,23,19,18,21,20,15,14,17,16,11,10,13,12,8,9,5,4,7,6,1,0,3,2])[i.val]!)
def reading : Reader H7R2.T Small.H3R1.T X14.mask Small.X06.mask := ⟨f,by decide +kernel,by decide +kernel⟩
theorem align : ProperMaps X14.model.family (Small.rep 3).family := by
  exact aligned_even reading 0 0 H7R2.packetValid Small.H3R1.packetValid [3,2,3,1,2,3,2,3,1,0,3,1,2,3,2,3,1,2,3,0] (by decide +kernel) (by decide +kernel)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A14
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Seven.A14.align
