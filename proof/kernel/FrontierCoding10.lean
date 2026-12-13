import FrontierRowCoding
import FrontierRow10
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D10
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open H10
private def reader0 : Reader H10.T raw000.T (H10.mask 0) raw000.mask :=
  readFull H10.B 88 raw000 H10.field (H10.word 0) 0x4001040c10308102860a183880e2048a122858b183460d1c3c70f20408922650a95284c91122489942a54a1324448101e3878e1a3068c162c5091424407101c3050c1420406081820200080 (by decide +kernel)
private def reader1 : Reader H10.T raw001.T (H10.mask 1) raw001.mask :=
  readFull H10.B 88 raw001 H10.field (H10.word 1) 0x56a95aa52a14a84e9d3254c95223488d12144850203e78f9e3a70e9c366cd19305cb15284c9113464c172c54a1324448101e3878e1a3068c162c5091424407101c3050c1420406081820200080 (by decide +kernel)
private def reader2 : Reader H10.T raw001.T (H10.mask 2) raw001.mask :=
  readFull H10.B 88 raw001 H10.field (H10.word 2) 0x4001040c10308102860a183880e2048a122858b183460d1c3c70f20408922650a962e60c9a22489942a58b983268d9b3874e1d3c7cf1f40810a242891a446912a64a993a750a542954ad52b (by decide +kernel)
def key : Fin 3→Code := (fun i=>(#[0,1,1])[i.val]!)
def named : (i : Fin 3)→Reader H10.T (language (key i)).T (H10.mask i) (language (key i)).mask :=
  Fin.cases reader0 (Fin.cases reader1 (Fin.cases reader2 (fun i=>Fin.elim0 i)))
def coding : RowCoding 10 H10.row where
  key := key
  decoder i := original_reader H10.same (H10.bind i) (named i)
  connected := H10.same ▸ connected_of_routes (H10.same ▸ valid 10) 0 (fun a=>⟨_,H10.routes a⟩)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D10
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D10.coding
