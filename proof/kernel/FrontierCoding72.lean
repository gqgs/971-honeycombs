import FrontierRowCoding
import FrontierRow72
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D72
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open H72
private def reader0 : Reader H72.T raw000.T (H72.mask 0) raw000.mask :=
  readFull H72.B 88 raw000 H72.field (H72.word 0) 0x4001040c10308102860a183880e2048a122858b183460d1c3c70f20408922650a95284c91122489942a54a1324448101e3878e1a3068c162c5091424407101c3050c1420406081820200080 (by decide +kernel)
private def reader1 : Reader H72.T raw113.T (H72.mask 1) raw113.mask :=
  readFull H72.B 88 raw113 H72.field (H72.word 1) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader2 : Reader H72.T raw114.T (H72.mask 2) raw114.mask :=
  readFull H72.B 88 raw114 H72.field (H72.word 2) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader3 : Reader H72.T raw115.T (H72.mask 3) raw115.mask :=
  readFull H72.B 88 raw115 H72.field (H72.word 3) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader4 : Reader H72.T raw116.T (H72.mask 4) raw116.mask :=
  readFull H72.B 88 raw116 H72.field (H72.word 4) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader5 : Reader H72.T raw117.T (H72.mask 5) raw117.mask :=
  readFull H72.B 88 raw117 H72.field (H72.word 5) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader6 : Reader H72.T raw116.T (H72.mask 6) raw116.mask :=
  readFull H72.B 88 raw116 H72.field (H72.word 6) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader7 : Reader H72.T raw118.T (H72.mask 7) raw118.mask :=
  readFull H72.B 88 raw118 H72.field (H72.word 7) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader8 : Reader H72.T raw119.T (H72.mask 8) raw119.mask :=
  readFull H72.B 88 raw119 H72.field (H72.word 8) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader9 : Reader H72.T raw120.T (H72.mask 9) raw120.mask :=
  readFull H72.B 88 raw120 H72.field (H72.word 9) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader10 : Reader H72.T raw113.T (H72.mask 10) raw113.mask :=
  readFull H72.B 88 raw113 H72.field (H72.word 10) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader11 : Reader H72.T raw005.T (H72.mask 11) raw005.mask :=
  readFull H72.B 88 raw005 H72.field (H72.word 11) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d42813a852a95ab54a5427448d2254c992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader12 : Reader H72.T raw121.T (H72.mask 12) raw121.mask :=
  readFull H72.B 88 raw121 H72.field (H72.word 12) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader13 : Reader H72.T raw122.T (H72.mask 13) raw122.mask :=
  readFull H72.B 88 raw122 H72.field (H72.word 13) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader14 : Reader H72.T raw118.T (H72.mask 14) raw118.mask :=
  readFull H72.B 88 raw118 H72.field (H72.word 14) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader15 : Reader H72.T raw123.T (H72.mask 15) raw123.mask :=
  readFull H72.B 88 raw123 H72.field (H72.word 15) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader16 : Reader H72.T raw114.T (H72.mask 16) raw114.mask :=
  readFull H72.B 88 raw114 H72.field (H72.word 16) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader17 : Reader H72.T raw121.T (H72.mask 17) raw121.mask :=
  readFull H72.B 88 raw121 H72.field (H72.word 17) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader18 : Reader H72.T raw005.T (H72.mask 18) raw005.mask :=
  readFull H72.B 88 raw005 H72.field (H72.word 18) 0x41030814307102450b183470f20449132854b173064d1b3874f1f408512348953264a911a24ea14aa56ad529509d0213a70f9e3260d9a2c5c9922a5078e224058a1a304090a103860200182 (by decide +kernel)
private def reader19 : Reader H72.T raw124.T (H72.mask 19) raw124.mask :=
  readFull H72.B 88 raw124 H72.field (H72.word 19) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader20 : Reader H72.T raw119.T (H72.mask 20) raw119.mask :=
  readFull H72.B 88 raw119 H72.field (H72.word 20) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader21 : Reader H72.T raw125.T (H72.mask 21) raw125.mask :=
  readFull H72.B 88 raw125 H72.field (H72.word 21) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader22 : Reader H72.T raw117.T (H72.mask 22) raw117.mask :=
  readFull H72.B 88 raw117 H72.field (H72.word 22) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader23 : Reader H72.T raw123.T (H72.mask 23) raw123.mask :=
  readFull H72.B 88 raw123 H72.field (H72.word 23) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader24 : Reader H72.T raw125.T (H72.mask 24) raw125.mask :=
  readFull H72.B 88 raw125 H72.field (H72.word 24) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader25 : Reader H72.T raw126.T (H72.mask 25) raw126.mask :=
  readFull H72.B 88 raw126 H72.field (H72.word 25) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader26 : Reader H72.T raw115.T (H72.mask 26) raw115.mask :=
  readFull H72.B 88 raw115 H72.field (H72.word 26) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader27 : Reader H72.T raw122.T (H72.mask 27) raw122.mask :=
  readFull H72.B 88 raw122 H72.field (H72.word 27) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader28 : Reader H72.T raw124.T (H72.mask 28) raw124.mask :=
  readFull H72.B 88 raw124 H72.field (H72.word 28) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader29 : Reader H72.T raw120.T (H72.mask 29) raw120.mask :=
  readFull H72.B 88 raw120 H72.field (H72.word 29) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader30 : Reader H72.T raw126.T (H72.mask 30) raw126.mask :=
  readFull H72.B 88 raw126 H72.field (H72.word 30) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
def key : Fin 31→Code := (fun i=>(#[0,113,114,115,116,117,116,118,119,120,113,5,121,122,118,123,114,121,5,124,119,125,117,123,125,126,115,122,124,120,126])[i.val]!)
def named : (i : Fin 31)→Reader H72.T (language (key i)).T (H72.mask i) (language (key i)).mask :=
  Fin.cases reader0 (Fin.cases reader1 (Fin.cases reader2 (Fin.cases reader3 (Fin.cases reader4 (Fin.cases reader5 (Fin.cases reader6 (Fin.cases reader7 (Fin.cases reader8 (Fin.cases reader9 (Fin.cases reader10 (Fin.cases reader11 (Fin.cases reader12 (Fin.cases reader13 (Fin.cases reader14 (Fin.cases reader15 (Fin.cases reader16 (Fin.cases reader17 (Fin.cases reader18 (Fin.cases reader19 (Fin.cases reader20 (Fin.cases reader21 (Fin.cases reader22 (Fin.cases reader23 (Fin.cases reader24 (Fin.cases reader25 (Fin.cases reader26 (Fin.cases reader27 (Fin.cases reader28 (Fin.cases reader29 (Fin.cases reader30 (fun i=>Fin.elim0 i)))))))))))))))))))))))))))))))
def coding : RowCoding 72 H72.row where
  key := key
  decoder i := original_reader H72.same (H72.bind i) (named i)
  connected := H72.same ▸ connected_of_routes (H72.same ▸ valid 72) 0 (fun a=>⟨_,H72.routes a⟩)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D72
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D72.coding
