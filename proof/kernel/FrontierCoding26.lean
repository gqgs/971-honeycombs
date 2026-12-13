import FrontierRowCoding
import FrontierRow26
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D26
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open H26
private def reader0 : Reader H26.T raw000.T (H26.mask 0) raw000.mask :=
  readFull H26.B 88 raw000 H26.field (H26.word 0) 0x4001040c10308102860a183880e2048a122858b183460d1c3c70f20408922650a95284c91122489942a54a1324448101e3878e1a3068c162c5091424407101c3050c1420406081820200080 (by decide +kernel)
private def reader1 : Reader H26.T raw067.T (H26.mask 1) raw067.mask :=
  readFull H26.B 88 raw067 H26.field (H26.word 1) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader2 : Reader H26.T raw067.T (H26.mask 2) raw067.mask :=
  readFull H26.B 88 raw067 H26.field (H26.word 2) 0xab52bd6a3429d29d3e5ca9b323c693221c28b120417af1fbe72e1dba6cdd5aa52a13a64a911a26ad19b262c17ae5ab10213a70f9e3260d9a2c5c9922a5078e224058a1a304090a103860200182 (by decide +kernel)
def key : Fin 3→Code := (fun i=>(#[0,67,67])[i.val]!)
def named : (i : Fin 3)→Reader H26.T (language (key i)).T (H26.mask i) (language (key i)).mask :=
  Fin.cases reader0 (Fin.cases reader1 (Fin.cases reader2 (fun i=>Fin.elim0 i)))
def coding : RowCoding 26 H26.row where
  key := key
  decoder i := original_reader H26.same (H26.bind i) (named i)
  connected := H26.same ▸ connected_of_routes (H26.same ▸ valid 26) 0 (fun a=>⟨_,H26.routes a⟩)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D26
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D26.coding
