import FrontierRowCoding
import FrontierRow34
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D34
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open H34
private def reader0 : Reader H34.T raw000.T (H34.mask 0) raw000.mask :=
  readFull H34.B 88 raw000 H34.field (H34.word 0) 0x4001040c10308102860a183880e2048a122858b183460d1c3c70f20408922650a95284c91122489942a54a1324448101e3878e1a3068c162c5091424407101c3050c1420406081820200080 (by decide +kernel)
private def reader1 : Reader H34.T raw073.T (H34.mask 1) raw073.mask :=
  readFull H34.B 88 raw073 H34.field (H34.word 1) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader2 : Reader H34.T raw074.T (H34.mask 2) raw074.mask :=
  readFull H34.B 88 raw074 H34.field (H34.word 2) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader3 : Reader H34.T raw075.T (H34.mask 3) raw075.mask :=
  readFull H34.B 88 raw075 H34.field (H34.word 3) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader4 : Reader H34.T raw076.T (H34.mask 4) raw076.mask :=
  readFull H34.B 88 raw076 H34.field (H34.word 4) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader5 : Reader H34.T raw077.T (H34.mask 5) raw077.mask :=
  readFull H34.B 88 raw077 H34.field (H34.word 5) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader6 : Reader H34.T raw076.T (H34.mask 6) raw076.mask :=
  readFull H34.B 88 raw076 H34.field (H34.word 6) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader7 : Reader H34.T raw078.T (H34.mask 7) raw078.mask :=
  readFull H34.B 88 raw078 H34.field (H34.word 7) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader8 : Reader H34.T raw079.T (H34.mask 8) raw079.mask :=
  readFull H34.B 88 raw079 H34.field (H34.word 8) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader9 : Reader H34.T raw080.T (H34.mask 9) raw080.mask :=
  readFull H34.B 88 raw080 H34.field (H34.word 9) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader10 : Reader H34.T raw073.T (H34.mask 10) raw073.mask :=
  readFull H34.B 88 raw073 H34.field (H34.word 10) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader11 : Reader H34.T raw005.T (H34.mask 11) raw005.mask :=
  readFull H34.B 88 raw005 H34.field (H34.word 11) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d42813a852a95ab54a5427448d2254c992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader12 : Reader H34.T raw081.T (H34.mask 12) raw081.mask :=
  readFull H34.B 88 raw081 H34.field (H34.word 12) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader13 : Reader H34.T raw082.T (H34.mask 13) raw082.mask :=
  readFull H34.B 88 raw082 H34.field (H34.word 13) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader14 : Reader H34.T raw078.T (H34.mask 14) raw078.mask :=
  readFull H34.B 88 raw078 H34.field (H34.word 14) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader15 : Reader H34.T raw083.T (H34.mask 15) raw083.mask :=
  readFull H34.B 88 raw083 H34.field (H34.word 15) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader16 : Reader H34.T raw074.T (H34.mask 16) raw074.mask :=
  readFull H34.B 88 raw074 H34.field (H34.word 16) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader17 : Reader H34.T raw081.T (H34.mask 17) raw081.mask :=
  readFull H34.B 88 raw081 H34.field (H34.word 17) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader18 : Reader H34.T raw005.T (H34.mask 18) raw005.mask :=
  readFull H34.B 88 raw005 H34.field (H34.word 18) 0x41030814307102450b183470f20449132854b173064d1b3874f1f408512348953264a911a24ea14aa56ad529509d0213a70f9e3260d9a2c5c9922a5078e224058a1a304090a103860200182 (by decide +kernel)
private def reader19 : Reader H34.T raw084.T (H34.mask 19) raw084.mask :=
  readFull H34.B 88 raw084 H34.field (H34.word 19) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader20 : Reader H34.T raw079.T (H34.mask 20) raw079.mask :=
  readFull H34.B 88 raw079 H34.field (H34.word 20) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader21 : Reader H34.T raw085.T (H34.mask 21) raw085.mask :=
  readFull H34.B 88 raw085 H34.field (H34.word 21) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader22 : Reader H34.T raw077.T (H34.mask 22) raw077.mask :=
  readFull H34.B 88 raw077 H34.field (H34.word 22) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader23 : Reader H34.T raw083.T (H34.mask 23) raw083.mask :=
  readFull H34.B 88 raw083 H34.field (H34.word 23) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader24 : Reader H34.T raw085.T (H34.mask 24) raw085.mask :=
  readFull H34.B 88 raw085 H34.field (H34.word 24) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader25 : Reader H34.T raw086.T (H34.mask 25) raw086.mask :=
  readFull H34.B 88 raw086 H34.field (H34.word 25) 0xaf5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080 (by decide +kernel)
private def reader26 : Reader H34.T raw075.T (H34.mask 26) raw075.mask :=
  readFull H34.B 88 raw075 H34.field (H34.word 26) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader27 : Reader H34.T raw082.T (H34.mask 27) raw082.mask :=
  readFull H34.B 88 raw082 H34.field (H34.word 27) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader28 : Reader H34.T raw084.T (H34.mask 28) raw084.mask :=
  readFull H34.B 88 raw084 H34.field (H34.word 28) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader29 : Reader H34.T raw080.T (H34.mask 29) raw080.mask :=
  readFull H34.B 88 raw080 H34.field (H34.word 29) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
private def reader30 : Reader H34.T raw086.T (H34.mask 30) raw086.mask :=
  readFull H34.B 88 raw086 H34.field (H34.word 30) 0x40c0010c1c205122060d142c8111c3ca15244cb96346cc193c7ce1d428162d5cbd83164cda35448d2254c9d42954adbb674edc397cfde3d8302245850e4498d1e64d952e7cea54e851ad5ea55 (by decide +kernel)
def key : Fin 31→Code := (fun i=>(#[0,73,74,75,76,77,76,78,79,80,73,5,81,82,78,83,74,81,5,84,79,85,77,83,85,86,75,82,84,80,86])[i.val]!)
def named : (i : Fin 31)→Reader H34.T (language (key i)).T (H34.mask i) (language (key i)).mask :=
  Fin.cases reader0 (Fin.cases reader1 (Fin.cases reader2 (Fin.cases reader3 (Fin.cases reader4 (Fin.cases reader5 (Fin.cases reader6 (Fin.cases reader7 (Fin.cases reader8 (Fin.cases reader9 (Fin.cases reader10 (Fin.cases reader11 (Fin.cases reader12 (Fin.cases reader13 (Fin.cases reader14 (Fin.cases reader15 (Fin.cases reader16 (Fin.cases reader17 (Fin.cases reader18 (Fin.cases reader19 (Fin.cases reader20 (Fin.cases reader21 (Fin.cases reader22 (Fin.cases reader23 (Fin.cases reader24 (Fin.cases reader25 (Fin.cases reader26 (Fin.cases reader27 (Fin.cases reader28 (Fin.cases reader29 (Fin.cases reader30 (fun i=>Fin.elim0 i)))))))))))))))))))))))))))))))
def coding : RowCoding 34 H34.row where
  key := key
  decoder i := original_reader H34.same (H34.bind i) (named i)
  connected := H34.same ▸ connected_of_routes (H34.same ▸ valid 34) 0 (fun a=>⟨_,H34.routes a⟩)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D34
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D34.coding
