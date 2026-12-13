import E08Row12Register
import FrontierComposedCensus
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def zeroRead : State→Fin raw000.size := (fun i=>(#[0,1,2,3,4,0,1,0,1,2,3,2,3,4,4,5,6,5,6,7,8,7,8,9,10,9,10,5,6,7,8,9,10,11,12,13,14,15,16,11,11,12,13,12,13,14,15,14,15,16,16,17,18,19,20,21,21,20,19,18,17,17,18,19,20,21,21,20,19,18,17,17,18,19,20,21,21,20,19,18,17,16,15,14,13,12,11,16,16,15,14,15,14,13,12,13,12,11,11,10,9,10,9,8,7,8,7,6,5,6,5,10,9,8,7,6,5,4,3,2,1,0,4,4,3,2,3,2,1,0,1,0])[i.val]!)
def zeroDecoder : Reader T raw000.T (mask 0) raw000.mask := ⟨zeroRead,by decide +kernel,by decide +kernel⟩
def zeroView : LegacyView (fam (word 0)) 0 where
  size := 132
  root := 0
  T := archived
  mark := literalMask (word 0)
  ok := valid
  packet := MixedBatch73M0S08.packets 12
  symmetric := (geometry 0).sym
  walls := (geometry 0).walls
  recover := (geometry 0).intrinsic
  physicalEq := rfl
  connected := conn
  decoder := by rw [bind 0,table_eq];exact zeroDecoder
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.R12.zeroView
