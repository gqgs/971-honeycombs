import FrontierRowCoding
import FrontierRow69
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D69
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open H69
private def reader0 : Reader H69.T raw000.T (H69.mask 0) raw000.mask :=
  readFull H69.B 88 raw000 H69.field (H69.word 0) 0x4001040c10308102860a183880e2048a122858b183460d1c3c70f20408922650a95284c91122489942a54a1324448101e3878e1a3068c162c5091424407101c3050c1420406081820200080 (by decide +kernel)
private def reader1 : Reader H69.T raw009.T (H69.mask 1) raw009.mask :=
  readFull H69.B 88 raw009 H69.field (H69.word 1) 0x41030814307102450b183470f20449132854b173064d1b3874f1f4085123489532750a552b56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader2 : Reader H69.T raw009.T (H69.mask 2) raw009.mask :=
  readFull H69.B 88 raw009 H69.field (H69.word 2) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d42815aa52a13a64a911a2448d2254c9d42954ad0213a70f9e3260d9a2c5c9922a5078e224058a1a304090a103860200182 (by decide +kernel)
def key : Fin 3→Code := (fun i=>(#[0,9,9])[i.val]!)
def named : (i : Fin 3)→Reader H69.T (language (key i)).T (H69.mask i) (language (key i)).mask :=
  Fin.cases reader0 (Fin.cases reader1 (Fin.cases reader2 (fun i=>Fin.elim0 i)))
def coding : RowCoding 69 H69.row where
  key := key
  decoder i := original_reader H69.same (H69.bind i) (named i)
  connected := H69.same ▸ connected_of_routes (H69.same ▸ valid 69) 0 (fun a=>⟨_,H69.routes a⟩)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D69
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D69.coding
