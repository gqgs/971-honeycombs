import SmallEntry05
import SmallEntry04
import SmallEvenPlacement
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Pair2
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open H2R5
def f : Fin 44→Fin 44 := (fun i=>(#[2,3,0,1,6,7,4,5,9,8,12,13,10,11,16,17,14,15,20,21,18,19,23,22,26,27,24,25,30,31,28,29,33,32,39,40,41,42,43,34,35,36,37,38])[i.val]!)
def F : Reader T T X05.mask X04.mask := ⟨f,by decide +kernel,by decide +kernel⟩
def walk : List I4 := [3,2,1,0,1,2,3,0]
theorem proper : ProperMaps X05.model.family X04.model.family := aligned_even F 0 0 packetValid packetValid walk (by decide +kernel) (by decide +kernel)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Pair2
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Pair2.proper
