import FrontierRowCoding
import FrontierRow33
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D33
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open H33
private def reader0 : Reader H33.T raw000.T (H33.mask 0) raw000.mask :=
  readFull H33.B 88 raw000 H33.field (H33.word 0) 0x4001040c10308102860a183880e2048a122858b183460d1c3c70f20408922650a95284c91122489942a54a1324448101e3878e1a3068c162c5091424407101c3050c1420406081820200080 (by decide +kernel)
private def reader1 : Reader H33.T raw072.T (H33.mask 1) raw072.mask :=
  readFull H33.B 88 raw072 H33.field (H33.word 1) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader2 : Reader H33.T raw072.T (H33.mask 2) raw072.mask :=
  readFull H33.B 88 raw072 H33.field (H33.word 2) 0xab52bd6a3429d29d3e5ca9b323c693221c28b120417af1fbe72e1dba6cdd5aa52a13a64a911a26ad19b262c17ae5ab10213a70f9e3260d9a2c5c9922a5078e224058a1a304090a103860200182 (by decide +kernel)
private def reader3 : Reader H33.T raw072.T (H33.mask 3) raw072.mask :=
  readFull H33.B 88 raw072 H33.field (H33.word 3) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader4 : Reader H33.T raw005.T (H33.mask 4) raw005.mask :=
  readFull H33.B 88 raw005 H33.field (H33.word 4) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d42813a852a95ab54a5427448d2254c992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader5 : Reader H33.T raw008.T (H33.mask 5) raw008.mask :=
  readFull H33.B 88 raw008 H33.field (H33.word 5) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d42815aa52a13a64a911a2448d2254c9d42954ad0213a70f9e3260d9a2c5c9922a5078e224058a1a304090a103860200182 (by decide +kernel)
private def reader6 : Reader H33.T raw072.T (H33.mask 6) raw072.mask :=
  readFull H33.B 88 raw072 H33.field (H33.word 6) 0x41030814307102450b183470f20449132854b173064d1b3874f1f4085123489532750a552b58b572f60c593368d5b3770e5d3b78f5f3f81061438916347912654b993674fa146953a956b57 (by decide +kernel)
private def reader7 : Reader H33.T raw008.T (H33.mask 7) raw008.mask :=
  readFull H33.B 88 raw008 H33.field (H33.word 7) 0x41030814307102450b183470f20449132854b173064d1b3874f1f4085123489532750a552b56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader8 : Reader H33.T raw005.T (H33.mask 8) raw005.mask :=
  readFull H33.B 88 raw005 H33.field (H33.word 8) 0x41030814307102450b183470f20449132854b173064d1b3874f1f408512348953264a911a24ea14aa56ad529509d0213a70f9e3260d9a2c5c9922a5078e224058a1a304090a103860200182 (by decide +kernel)
def key : Fin 9→Code := (fun i=>(#[0,72,72,72,5,8,72,8,5])[i.val]!)
def named : (i : Fin 9)→Reader H33.T (language (key i)).T (H33.mask i) (language (key i)).mask :=
  Fin.cases reader0 (Fin.cases reader1 (Fin.cases reader2 (Fin.cases reader3 (Fin.cases reader4 (Fin.cases reader5 (Fin.cases reader6 (Fin.cases reader7 (Fin.cases reader8 (fun i=>Fin.elim0 i)))))))))
def coding : RowCoding 33 H33.row where
  key := key
  decoder i := original_reader H33.same (H33.bind i) (named i)
  connected := H33.same ▸ connected_of_routes (H33.same ▸ valid 33) 0 (fun a=>⟨_,H33.routes a⟩)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D33
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D33.coding
