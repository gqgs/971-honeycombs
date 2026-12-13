import TwinSharedIndex
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Old0
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def decode (i : Fin 132) : Fin 22 := ⟨(Fields.digit 5 0x40110c432100110c8531d09514c531d074254952d6c6b1ae7b9f082d8d73e1194e95ad2728c653a56b49ca3194e95ad2728c20f73dcd6358b5c1ee6b16a4a0e62a92a4a0e8398a62908310c410040418820 i.val)%22,Nat.mod_lt _ (by decide)⟩
def reader : Reader R137.archived (language (oldCode (oldIndex 0))).T (R137.literalMask (R137.word (repIndex (shared 0)))) (language (oldCode (oldIndex 0))).mask := by
  change Reader R137.archived raw000.T (fun a=>(0:Nat).testBit (facetNumber R137.archived a)) raw000.mask
  rw [R137.table_eq];simp only [←R137.forest.label_eq R137.forest_ok]
  exact ⟨decode,by decide +kernel,by decide +kernel⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Old0
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.Old0.reader
