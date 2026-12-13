import FrontierRowCoding
import FrontierRow25
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D25
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open H25
private def reader0 : Reader H25.T raw000.T (H25.mask 0) raw000.mask :=
  readFull H25.B 88 raw000 H25.field (H25.word 0) 0x4001040c10308102860a183880e2048a122858b183460d1c3c70f20408922650a95284c91122489942a54a1324448101e3878e1a3068c162c5091424407101c3050c1420406081820200080 (by decide +kernel)
private def reader1 : Reader H25.T raw066.T (H25.mask 1) raw066.mask :=
  readFull H25.B 88 raw066 H25.field (H25.word 1) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader2 : Reader H25.T raw066.T (H25.mask 2) raw066.mask :=
  readFull H25.B 88 raw066 H25.field (H25.word 2) 0xab52bd6a3429d29d3e5ca9b323c693221c28b120417af1fbe72e1dba6cdd5aa52a13a64a911a26ad19b262c17ae5ab10213a70f9e3260d9a2c5c9922a5078e224058a1a304090a103860200182 (by decide +kernel)
def key : Fin 3→Code := (fun i=>(#[0,66,66])[i.val]!)
def named : (i : Fin 3)→Reader H25.T (language (key i)).T (H25.mask i) (language (key i)).mask :=
  Fin.cases reader0 (Fin.cases reader1 (Fin.cases reader2 (fun i=>Fin.elim0 i)))
def coding : RowCoding 25 H25.row where
  key := key
  decoder i := original_reader H25.same (H25.bind i) (named i)
  connected := H25.same ▸ connected_of_routes (H25.same ▸ valid 25) 0 (fun a=>⟨_,H25.routes a⟩)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D25
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D25.coding
