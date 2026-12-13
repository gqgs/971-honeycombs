import FrontierRowCoding
import FrontierRow23
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D23
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open H23
private def reader0 : Reader H23.T raw000.T (H23.mask 0) raw000.mask :=
  readFull H23.B 88 raw000 H23.field (H23.word 0) 0x4001040c10308102860a183880e2048a122858b183460d1c3c70f20408922650a95284c91122489942a54a1324448101e3878e1a3068c162c5091424407101c3050c1420406081820200080 (by decide +kernel)
private def reader1 : Reader H23.T raw056.T (H23.mask 1) raw056.mask :=
  readFull H23.B 88 raw056 H23.field (H23.word 1) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader2 : Reader H23.T raw056.T (H23.mask 2) raw056.mask :=
  readFull H23.B 88 raw056 H23.field (H23.word 2) 0xab52bd6a3429d29d3e5ca9b323c693221c28b120417af1fbe72e1dba6cdd5aa52a13a64a911a26ad19b262c17ae5ab10213a70f9e3260d9a2c5c9922a5078e224058a1a304090a103860200182 (by decide +kernel)
private def reader3 : Reader H23.T raw057.T (H23.mask 3) raw057.mask :=
  readFull H23.B 88 raw057 H23.field (H23.word 3) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader4 : Reader H23.T raw058.T (H23.mask 4) raw058.mask :=
  readFull H23.B 88 raw058 H23.field (H23.word 4) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader5 : Reader H23.T raw059.T (H23.mask 5) raw059.mask :=
  readFull H23.B 88 raw059 H23.field (H23.word 5) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader6 : Reader H23.T raw057.T (H23.mask 6) raw057.mask :=
  readFull H23.B 88 raw057 H23.field (H23.word 6) 0xab52bd6a3429d29d3e5ca9b323c693221c28b120417af1fbe72e1dba6cdd5aa52a13a64a911a26ad19b262c17ae5ab10213a70f9e3260d9a2c5c9922a5078e224058a1a304090a103860200182 (by decide +kernel)
private def reader7 : Reader H23.T raw059.T (H23.mask 7) raw059.mask :=
  readFull H23.B 88 raw059 H23.field (H23.word 7) 0xab52bd6a3429d29d3e5ca9b323c693221c28b120417af1fbe72e1dba6cdd5aa52a13a64a911a26ad19b262c17ae5ab10213a70f9e3260d9a2c5c9922a5078e224058a1a304090a103860200182 (by decide +kernel)
private def reader8 : Reader H23.T raw058.T (H23.mask 8) raw058.mask :=
  readFull H23.B 88 raw058 H23.field (H23.word 8) 0xab52bd6a3429d29d3e5ca9b323c693221c28b120417af1fbe72e1dba6cdd5aa52a13a64a911a26ad19b262c17ae5ab10213a70f9e3260d9a2c5c9922a5078e224058a1a304090a103860200182 (by decide +kernel)
def key : Fin 9→Code := (fun i=>(#[0,56,56,57,58,59,57,59,58])[i.val]!)
def named : (i : Fin 9)→Reader H23.T (language (key i)).T (H23.mask i) (language (key i)).mask :=
  Fin.cases reader0 (Fin.cases reader1 (Fin.cases reader2 (Fin.cases reader3 (Fin.cases reader4 (Fin.cases reader5 (Fin.cases reader6 (Fin.cases reader7 (Fin.cases reader8 (fun i=>Fin.elim0 i)))))))))
def coding : RowCoding 23 H23.row where
  key := key
  decoder i := original_reader H23.same (H23.bind i) (named i)
  connected := H23.same ▸ connected_of_routes (H23.same ▸ valid 23) 0 (fun a=>⟨_,H23.routes a⟩)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D23
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D23.coding
