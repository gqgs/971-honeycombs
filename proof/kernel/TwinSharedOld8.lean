import TwinSharedIndex
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Old8
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def decode (i : Fin 132) : Fin 66 := ⟨(Fields.digit 7 0xe20286163048a1c34001040c21b3874f1f404490f2054b132864d1730a13ab58a552f60b57326285123489533d7cfe0418301fbe7ae1cba76f1e3b74e5c3368d5b376ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 i.val)%66,Nat.mod_lt _ (by decide)⟩
def reader : Reader R137.archived (language (oldCode (oldIndex 8))).T (R137.literalMask (R137.word (repIndex (shared 8)))) (language (oldCode (oldIndex 8))).mask := by
  change Reader R137.archived raw017.T (fun a=>(2130176:Nat).testBit (facetNumber R137.archived a)) raw017.mask
  rw [R137.table_eq];simp only [←R137.forest.label_eq R137.forest_ok]
  exact ⟨decode,by decide +kernel,by decide +kernel⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Old8
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Old8.reader
