import FrontierRowCoding
import FrontierRow15
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D15
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open H15
private def reader0 : Reader H15.T raw000.T (H15.mask 0) raw000.mask :=
  readFull H15.B 88 raw000 H15.field (H15.word 0) 0x4001040c10308102860a183880e2048a122858b183460d1c3c70f20408922650a95284c91122489942a54a1324448101e3878e1a3068c162c5091424407101c3050c1420406081820200080 (by decide +kernel)
private def reader1 : Reader H15.T raw004.T (H15.mask 1) raw004.mask :=
  readFull H15.B 88 raw004 H15.field (H15.word 1) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d42813a852a95ab54a5427448d2254c992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader2 : Reader H15.T raw004.T (H15.mask 2) raw004.mask :=
  readFull H15.B 88 raw004 H15.field (H15.word 2) 0x41030814307102450b183470f20449132854b173064d1b3874f1f408512348953264a911a24ea14aa56ad529509d0213a70f9e3260d9a2c5c9922a5078e224058a1a304090a103860200182 (by decide +kernel)
def key : Fin 3→Code := (fun i=>(#[0,4,4])[i.val]!)
def named : (i : Fin 3)→Reader H15.T (language (key i)).T (H15.mask i) (language (key i)).mask :=
  Fin.cases reader0 (Fin.cases reader1 (Fin.cases reader2 (fun i=>Fin.elim0 i)))
def coding : RowCoding 15 H15.row where
  key := key
  decoder i := original_reader H15.same (H15.bind i) (named i)
  connected := H15.same ▸ connected_of_routes (H15.same ▸ valid 15) 0 (fun a=>⟨_,H15.routes a⟩)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D15
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D15.coding
