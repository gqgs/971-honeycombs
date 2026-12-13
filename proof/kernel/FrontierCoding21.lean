import FrontierRowCoding
import FrontierRow21
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D21
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open H21
private def reader0 : Reader H21.T raw000.T (H21.mask 0) raw000.mask :=
  readFull H21.B 88 raw000 H21.field (H21.word 0) 0x4001040c10308102860a183880e2048a122858b183460d1c3c70f20408922650a95284c91122489942a54a1324448101e3878e1a3068c162c5091424407101c3050c1420406081820200080 (by decide +kernel)
private def reader1 : Reader H21.T raw033.T (H21.mask 1) raw033.mask :=
  readFull H21.B 88 raw033 H21.field (H21.word 1) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader2 : Reader H21.T raw034.T (H21.mask 2) raw034.mask :=
  readFull H21.B 88 raw034 H21.field (H21.word 2) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader3 : Reader H21.T raw035.T (H21.mask 3) raw035.mask :=
  readFull H21.B 88 raw035 H21.field (H21.word 3) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader4 : Reader H21.T raw036.T (H21.mask 4) raw036.mask :=
  readFull H21.B 88 raw036 H21.field (H21.word 4) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader5 : Reader H21.T raw037.T (H21.mask 5) raw037.mask :=
  readFull H21.B 88 raw037 H21.field (H21.word 5) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader6 : Reader H21.T raw038.T (H21.mask 6) raw038.mask :=
  readFull H21.B 88 raw038 H21.field (H21.word 6) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader7 : Reader H21.T raw039.T (H21.mask 7) raw039.mask :=
  readFull H21.B 88 raw039 H21.field (H21.word 7) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader8 : Reader H21.T raw040.T (H21.mask 8) raw040.mask :=
  readFull H21.B 88 raw040 H21.field (H21.word 8) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader9 : Reader H21.T raw041.T (H21.mask 9) raw041.mask :=
  readFull H21.B 88 raw041 H21.field (H21.word 9) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader10 : Reader H21.T raw042.T (H21.mask 10) raw042.mask :=
  readFull H21.B 88 raw042 H21.field (H21.word 10) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader11 : Reader H21.T raw043.T (H21.mask 11) raw043.mask :=
  readFull H21.B 88 raw043 H21.field (H21.word 11) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader12 : Reader H21.T raw044.T (H21.mask 12) raw044.mask :=
  readFull H21.B 88 raw044 H21.field (H21.word 12) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader13 : Reader H21.T raw045.T (H21.mask 13) raw045.mask :=
  readFull H21.B 88 raw045 H21.field (H21.word 13) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader14 : Reader H21.T raw046.T (H21.mask 14) raw046.mask :=
  readFull H21.B 88 raw046 H21.field (H21.word 14) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader15 : Reader H21.T raw047.T (H21.mask 15) raw047.mask :=
  readFull H21.B 88 raw047 H21.field (H21.word 15) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader16 : Reader H21.T raw048.T (H21.mask 16) raw048.mask :=
  readFull H21.B 88 raw048 H21.field (H21.word 16) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader17 : Reader H21.T raw049.T (H21.mask 17) raw049.mask :=
  readFull H21.B 88 raw049 H21.field (H21.word 17) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
def key : Fin 18→Code := (fun i=>(#[0,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49])[i.val]!)
def named : (i : Fin 18)→Reader H21.T (language (key i)).T (H21.mask i) (language (key i)).mask :=
  Fin.cases reader0 (Fin.cases reader1 (Fin.cases reader2 (Fin.cases reader3 (Fin.cases reader4 (Fin.cases reader5 (Fin.cases reader6 (Fin.cases reader7 (Fin.cases reader8 (Fin.cases reader9 (Fin.cases reader10 (Fin.cases reader11 (Fin.cases reader12 (Fin.cases reader13 (Fin.cases reader14 (Fin.cases reader15 (Fin.cases reader16 (Fin.cases reader17 (fun i=>Fin.elim0 i))))))))))))))))))
def coding : RowCoding 21 H21.row where
  key := key
  decoder i := original_reader H21.same (H21.bind i) (named i)
  connected := H21.same ▸ connected_of_routes (H21.same ▸ valid 21) 0 (fun a=>⟨_,H21.routes a⟩)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D21
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D21.coding
