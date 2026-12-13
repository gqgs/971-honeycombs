import FrontierRowCoding
import FrontierRow22
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D22
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open H22
private def reader0 : Reader H22.T raw000.T (H22.mask 0) raw000.mask :=
  readFull H22.B 88 raw000 H22.field (H22.word 0) 0x4001040c10308102860a183880e2048a122858b183460d1c3c70f20408922650a95284c91122489942a54a1324448101e3878e1a3068c162c5091424407101c3050c1420406081820200080 (by decide +kernel)
private def reader1 : Reader H22.T raw050.T (H22.mask 1) raw050.mask :=
  readFull H22.B 88 raw050 H22.field (H22.word 1) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader2 : Reader H22.T raw050.T (H22.mask 2) raw050.mask :=
  readFull H22.B 88 raw050 H22.field (H22.word 2) 0xab52bd6a3429d29d3e5ca9b323c693221c28b120417af1fbe72e1dba6cdd5aa52a13a64a911a26ad19b262c17ae5ab10213a70f9e3260d9a2c5c9922a5078e224058a1a304090a103860200182 (by decide +kernel)
private def reader3 : Reader H22.T raw001.T (H22.mask 3) raw001.mask :=
  readFull H22.B 88 raw001 H22.field (H22.word 3) 0x56a95aa52a14a84e9d3254c95223488d12144850203e78f9e3a70e9c366cd19305cb15284c9113464c172c54a1324448101e3878e1a3068c162c5091424407101c3050c1420406081820200080 (by decide +kernel)
private def reader4 : Reader H22.T raw051.T (H22.mask 4) raw051.mask :=
  readFull H22.B 88 raw051 H22.field (H22.word 4) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader5 : Reader H22.T raw052.T (H22.mask 5) raw052.mask :=
  readFull H22.B 88 raw052 H22.field (H22.word 5) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader6 : Reader H22.T raw053.T (H22.mask 6) raw053.mask :=
  readFull H22.B 88 raw053 H22.field (H22.word 6) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader7 : Reader H22.T raw054.T (H22.mask 7) raw054.mask :=
  readFull H22.B 88 raw054 H22.field (H22.word 7) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader8 : Reader H22.T raw051.T (H22.mask 8) raw051.mask :=
  readFull H22.B 88 raw051 H22.field (H22.word 8) 0xab52bd6a3429d29d3e5ca9b323c693221c28b120417af1fbe72e1dba6cdd5aa52a13a64a911a26ad19b262c17ae5ab10213a70f9e3260d9a2c5c9922a5078e224058a1a304090a103860200182 (by decide +kernel)
private def reader9 : Reader H22.T raw053.T (H22.mask 9) raw053.mask :=
  readFull H22.B 88 raw053 H22.field (H22.word 9) 0xab52bd6a3429d29d3e5ca9b323c693221c28b120417af1fbe72e1dba6cdd5aa52a13a64a911a26ad19b262c17ae5ab10213a70f9e3260d9a2c5c9922a5078e224058a1a304090a103860200182 (by decide +kernel)
private def reader10 : Reader H22.T raw052.T (H22.mask 10) raw052.mask :=
  readFull H22.B 88 raw052 H22.field (H22.word 10) 0xab52bd6a3429d29d3e5ca9b323c693221c28b120417af1fbe72e1dba6cdd5aa52a13a64a911a26ad19b262c17ae5ab10213a70f9e3260d9a2c5c9922a5078e224058a1a304090a103860200182 (by decide +kernel)
private def reader11 : Reader H22.T raw054.T (H22.mask 11) raw054.mask :=
  readFull H22.B 88 raw054 H22.field (H22.word 11) 0xab52bd6a3429d29d3e5ca9b323c693221c28b120417af1fbe72e1dba6cdd5aa52a13a64a911a26ad19b262c17ae5ab10213a70f9e3260d9a2c5c9922a5078e224058a1a304090a103860200182 (by decide +kernel)
private def reader12 : Reader H22.T raw001.T (H22.mask 12) raw001.mask :=
  readFull H22.B 88 raw001 H22.field (H22.word 12) 0x4001040c10308102860a183880e2048a122858b183460d1c3c70f20408922650a962e60c9a22489942a58b983268d9b3874e1d3c7cf1f40810a242891a446912a64a993a750a542954ad52b (by decide +kernel)
private def reader13 : Reader H22.T raw055.T (H22.mask 13) raw055.mask :=
  readFull H22.B 88 raw055 H22.field (H22.word 13) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader14 : Reader H22.T raw055.T (H22.mask 14) raw055.mask :=
  readFull H22.B 88 raw055 H22.field (H22.word 14) 0xab52bd6a3429d29d3e5ca9b323c693221c28b120417af1fbe72e1dba6cdd5aa52a13a64a911a26ad19b262c17ae5ab10213a70f9e3260d9a2c5c9922a5078e224058a1a304090a103860200182 (by decide +kernel)
def key : Fin 15→Code := (fun i=>(#[0,50,50,1,51,52,53,54,51,53,52,54,1,55,55])[i.val]!)
def named : (i : Fin 15)→Reader H22.T (language (key i)).T (H22.mask i) (language (key i)).mask :=
  Fin.cases reader0 (Fin.cases reader1 (Fin.cases reader2 (Fin.cases reader3 (Fin.cases reader4 (Fin.cases reader5 (Fin.cases reader6 (Fin.cases reader7 (Fin.cases reader8 (Fin.cases reader9 (Fin.cases reader10 (Fin.cases reader11 (Fin.cases reader12 (Fin.cases reader13 (Fin.cases reader14 (fun i=>Fin.elim0 i)))))))))))))))
def coding : RowCoding 22 H22.row where
  key := key
  decoder i := original_reader H22.same (H22.bind i) (named i)
  connected := H22.same ▸ connected_of_routes (H22.same ▸ valid 22) 0 (fun a=>⟨_,H22.routes a⟩)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D22
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D22.coding
