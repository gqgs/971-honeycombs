import FrontierRowCoding
import FrontierRow54
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D54
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open H54
private def reader0 : Reader H54.T raw000.T (H54.mask 0) raw000.mask :=
  readFull H54.B 88 raw000 H54.field (H54.word 0) 0x4001040c10308102860a183880e2048a122858b183460d1c3c70f20408922650a95284c91122489942a54a1324448101e3878e1a3068c162c5091424407101c3050c1420406081820200080 (by decide +kernel)
private def reader1 : Reader H54.T raw097.T (H54.mask 1) raw097.mask :=
  readFull H54.B 88 raw097 H54.field (H54.word 1) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader2 : Reader H54.T raw098.T (H54.mask 2) raw098.mask :=
  readFull H54.B 88 raw098 H54.field (H54.word 2) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader3 : Reader H54.T raw099.T (H54.mask 3) raw099.mask :=
  readFull H54.B 88 raw099 H54.field (H54.word 3) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader4 : Reader H54.T raw100.T (H54.mask 4) raw100.mask :=
  readFull H54.B 88 raw100 H54.field (H54.word 4) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader5 : Reader H54.T raw101.T (H54.mask 5) raw101.mask :=
  readFull H54.B 88 raw101 H54.field (H54.word 5) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader6 : Reader H54.T raw100.T (H54.mask 6) raw100.mask :=
  readFull H54.B 88 raw100 H54.field (H54.word 6) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader7 : Reader H54.T raw102.T (H54.mask 7) raw102.mask :=
  readFull H54.B 88 raw102 H54.field (H54.word 7) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader8 : Reader H54.T raw103.T (H54.mask 8) raw103.mask :=
  readFull H54.B 88 raw103 H54.field (H54.word 8) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader9 : Reader H54.T raw104.T (H54.mask 9) raw104.mask :=
  readFull H54.B 88 raw104 H54.field (H54.word 9) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader10 : Reader H54.T raw097.T (H54.mask 10) raw097.mask :=
  readFull H54.B 88 raw097 H54.field (H54.word 10) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader11 : Reader H54.T raw105.T (H54.mask 11) raw105.mask :=
  readFull H54.B 88 raw105 H54.field (H54.word 11) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader12 : Reader H54.T raw102.T (H54.mask 12) raw102.mask :=
  readFull H54.B 88 raw102 H54.field (H54.word 12) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader13 : Reader H54.T raw106.T (H54.mask 13) raw106.mask :=
  readFull H54.B 88 raw106 H54.field (H54.word 13) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader14 : Reader H54.T raw098.T (H54.mask 14) raw098.mask :=
  readFull H54.B 88 raw098 H54.field (H54.word 14) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader15 : Reader H54.T raw105.T (H54.mask 15) raw105.mask :=
  readFull H54.B 88 raw105 H54.field (H54.word 15) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader16 : Reader H54.T raw103.T (H54.mask 16) raw103.mask :=
  readFull H54.B 88 raw103 H54.field (H54.word 16) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader17 : Reader H54.T raw101.T (H54.mask 17) raw101.mask :=
  readFull H54.B 88 raw101 H54.field (H54.word 17) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader18 : Reader H54.T raw106.T (H54.mask 18) raw106.mask :=
  readFull H54.B 88 raw106 H54.field (H54.word 18) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader19 : Reader H54.T raw099.T (H54.mask 19) raw099.mask :=
  readFull H54.B 88 raw099 H54.field (H54.word 19) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader20 : Reader H54.T raw104.T (H54.mask 20) raw104.mask :=
  readFull H54.B 88 raw104 H54.field (H54.word 20) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
def key : Fin 21→Code := (fun i=>(#[0,97,98,99,100,101,100,102,103,104,97,105,102,106,98,105,103,101,106,99,104])[i.val]!)
def named : (i : Fin 21)→Reader H54.T (language (key i)).T (H54.mask i) (language (key i)).mask :=
  Fin.cases reader0 (Fin.cases reader1 (Fin.cases reader2 (Fin.cases reader3 (Fin.cases reader4 (Fin.cases reader5 (Fin.cases reader6 (Fin.cases reader7 (Fin.cases reader8 (Fin.cases reader9 (Fin.cases reader10 (Fin.cases reader11 (Fin.cases reader12 (Fin.cases reader13 (Fin.cases reader14 (Fin.cases reader15 (Fin.cases reader16 (Fin.cases reader17 (Fin.cases reader18 (Fin.cases reader19 (Fin.cases reader20 (fun i=>Fin.elim0 i)))))))))))))))))))))
def coding : RowCoding 54 H54.row where
  key := key
  decoder i := original_reader H54.same (H54.bind i) (named i)
  connected := H54.same ▸ connected_of_routes (H54.same ▸ valid 54) 0 (fun a=>⟨_,H54.routes a⟩)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D54
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D54.coding
