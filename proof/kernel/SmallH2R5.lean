import SmallNativeModel
import MixedBatch73M0S02
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.H2R5
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
abbrev archived := MixedBatch73M0S02Cols.rows 5
def T : Table (Fin 44) := ⟨(fun i=>(#[0,0,0,0,0,3,0,3,3,3,0,2,0,2,1,1,1,1,2,0,2,0,2,2,1,1,1,1,2,0,2,0,0,0,3,0,3,0,0,3,0,3,0,0])[i.val]!),(fun i=>(#[![2,2,2,1],![3,3,4,0],![0,0,0,3],![1,1,6,2],![6,10,1,5],![7,11,8,4],![4,12,3,7],![5,13,9,6],![9,22,5,9],![8,23,7,8],![10,4,12,11],![11,5,14,10],![12,6,10,13],![13,7,16,12],![14,24,11,15],![15,25,18,14],![16,26,13,17],![17,27,20,16],![18,34,15,19],![19,35,21,18],![20,39,17,21],![21,40,19,20],![22,8,24,23],![23,9,26,22],![24,14,22,25],![25,15,28,24],![26,16,23,27],![27,17,30,26],![28,36,25,29],![29,37,32,28],![30,41,27,31],![31,42,33,30],![32,32,29,33],![33,33,31,32],![39,18,36,35],![40,19,38,34],![41,28,34,37],![42,29,37,36],![43,43,35,38],![34,20,41,40],![35,21,43,39],![36,30,39,42],![37,31,42,41],![38,38,40,43]])[i.val]!)⟩
theorem table_eq : archived=T := by
  have n : ∀ a r,archived.next a r=T.next a r := by decide +kernel
  have t : ∀ a,archived.tag a=T.tag a := by decide +kernel
  exact congrArg₂ Table.mk (funext t) (funext fun a=>funext (n a))
theorem packetValid : Valid true T := table_eq ▸ (MixedBatch73M0S02Cols.firstRanks 5).1
theorem pk : ∀ a r,Nonempty (Packet true T a r) := table_eq ▸ MixedBatch73M0S02.packets 5
def forest : FacetForest 44 := ⟨(fun i=>(#[0,0,0,0,4,4,4,4,8,8,4,4,4,4,14,14,16,16,18,18,18,18,8,8,14,14,16,16,28,28,28,28,32,32,18,18,28,28,38,18,18,28,28,38])[i.val]!),(fun i=>(#[0,1,1,2,0,1,1,2,0,1,1,2,2,3,0,1,0,1,0,1,3,4,1,2,1,2,1,2,0,1,3,4,0,1,1,2,1,2,0,2,3,2,3,1])[i.val]!),(fun i=>(#[0,3,0,3,0,3,0,3,0,0,1,3,1,3,0,3,0,3,0,3,1,3,1,1,1,3,1,3,0,3,1,3,0,3,1,3,1,3,0,0,3,0,3,0])[i.val]!)⟩
theorem forest_ok : forest.Check T := by decide +kernel
def away : Fin 44→List (Fin 3) := (fun i=>(#[[],[2],[0],[2,0],[1,2],[2,1,2],[1,2,0],[2,1,2,0],[1,2,1,2],[1,2,1,2,0],[0,1,2],[2,0,1,2],[0,1,2,0],[2,0,1,2,0],[1,2,0,1,2],[2,1,2,0,1,2],[1,2,0,1,2,0],[2,1,2,0,1,2,0],[1,2,1,2,0,1,2],[2,1,2,1,2,0,1,2],[1,2,1,2,0,1,2,0],[2,1,2,1,2,0,1,2,0],[0,1,2,1,2],[0,1,2,1,2,0],[0,1,2,0,1,2],[2,0,1,2,0,1,2],[0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0],[1,2,0,1,2,0,1,2],[2,1,2,0,1,2,0,1,2],[1,2,0,1,2,0,1,2,0],[2,1,2,0,1,2,0,1,2,0],[1,2,1,2,0,1,2,0,1,2],[1,2,1,2,0,1,2,0,1,2,0],[0,1,2,1,2,0,1,2],[2,0,1,2,1,2,0,1,2],[0,1,2,0,1,2,0,1,2],[2,0,1,2,0,1,2,0,1,2],[1,2,0,1,2,1,2,0,1,2],[0,1,2,1,2,0,1,2,0],[2,0,1,2,1,2,0,1,2,0],[0,1,2,0,1,2,0,1,2,0],[2,0,1,2,0,1,2,0,1,2,0],[1,2,0,1,2,1,2,0,1,2,0]])[i.val]!)
theorem routes : ∀ a,PathVertices.walkAway T a (away a)=0 := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.H2R5
