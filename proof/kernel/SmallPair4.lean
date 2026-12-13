import SmallEntry09
import SmallEntry08
import SmallEvenPlacement
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Pair4
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open H3R4
def f : Fin 44→Fin 44 := (fun i=>(#[2,3,0,1,6,7,4,5,9,8,12,13,10,11,16,17,14,15,20,21,18,19,23,22,26,27,24,25,30,31,28,29,33,32,43,42,41,40,39,38,37,36,35,34])[i.val]!)
def F : Reader T T X09.mask X08.mask := ⟨f,by decide +kernel,by decide +kernel⟩
def walk : List I4 := [3,2,1,0,1,2,3,0]
theorem proper : ProperMaps X09.model.family X08.model.family := aligned_even F 0 0 packetValid packetValid walk (by decide +kernel) (by decide +kernel)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Pair4
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Pair4.proper
