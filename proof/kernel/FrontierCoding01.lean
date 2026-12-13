import FrontierRowCoding
import FrontierRow01
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D01
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open H01
private def reader0 : Reader H01.T raw000.T (H01.mask 0) raw000.mask :=
  readFull H01.B 88 raw000 H01.field (H01.word 0) 0x4001040c10308102860a183880e2048a122858b183460d1c3c70f20408922650a95284c91122489942a54a1324448101e3878e1a3068c162c5091424407101c3050c1420406081820200080 (by decide +kernel)
private def reader1 : Reader H01.T raw023.T (H01.mask 1) raw023.mask :=
  readFull H01.B 88 raw023 H01.field (H01.word 1) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader2 : Reader H01.T raw024.T (H01.mask 2) raw024.mask :=
  readFull H01.B 88 raw024 H01.field (H01.word 2) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader3 : Reader H01.T raw025.T (H01.mask 3) raw025.mask :=
  readFull H01.B 88 raw025 H01.field (H01.word 3) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader4 : Reader H01.T raw024.T (H01.mask 4) raw024.mask :=
  readFull H01.B 88 raw024 H01.field (H01.word 4) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader5 : Reader H01.T raw026.T (H01.mask 5) raw026.mask :=
  readFull H01.B 88 raw026 H01.field (H01.word 5) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader6 : Reader H01.T raw023.T (H01.mask 6) raw023.mask :=
  readFull H01.B 88 raw023 H01.field (H01.word 6) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader7 : Reader H01.T raw026.T (H01.mask 7) raw026.mask :=
  readFull H01.B 88 raw026 H01.field (H01.word 7) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader8 : Reader H01.T raw025.T (H01.mask 8) raw025.mask :=
  readFull H01.B 88 raw025 H01.field (H01.word 8) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
def key : Fin 9→Code := (fun i=>(#[0,23,24,25,24,26,23,26,25])[i.val]!)
def named : (i : Fin 9)→Reader H01.T (language (key i)).T (H01.mask i) (language (key i)).mask :=
  Fin.cases reader0 (Fin.cases reader1 (Fin.cases reader2 (Fin.cases reader3 (Fin.cases reader4 (Fin.cases reader5 (Fin.cases reader6 (Fin.cases reader7 (Fin.cases reader8 (fun i=>Fin.elim0 i)))))))))
def coding : RowCoding 1 H01.row where
  key := key
  decoder i := original_reader H01.same (H01.bind i) (named i)
  connected := H01.same ▸ connected_of_routes (H01.same ▸ valid 1) 0 (fun a=>⟨_,H01.routes a⟩)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D01
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D01.coding
