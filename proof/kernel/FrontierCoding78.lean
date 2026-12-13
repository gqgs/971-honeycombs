import FrontierRowCoding
import FrontierRow78
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D78
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open H78
private def reader0 : Reader H78.T raw000.T (H78.mask 0) raw000.mask :=
  readFull H78.B 88 raw000 H78.field (H78.word 0) 0x4001040c10308102860a183880e2048a122858b183460d1c3c70f20408922650a95284c91122489942a54a1324448101e3878e1a3068c162c5091424407101c3050c1420406081820200080 (by decide +kernel)
private def reader1 : Reader H78.T raw002.T (H78.mask 1) raw002.mask :=
  readFull H78.B 88 raw002 H78.field (H78.word 1) 0x56a95aa52a14a84e9d3254c95223488d12144850203e78f9e3a70e9c366cd19305cb15284c9113464c172c54a1324448101e3878e1a3068c162c5091424407101c3050c1420406081820200080 (by decide +kernel)
private def reader2 : Reader H78.T raw002.T (H78.mask 2) raw002.mask :=
  readFull H78.B 88 raw002 H78.field (H78.word 2) 0x4001040c10308102860a183880e2048a122858b183460d1c3c70f20408922650a962e60c9a22489942a58b983268d9b3874e1d3c7cf1f40810a242891a446912a64a993a750a542954ad52b (by decide +kernel)
def key : Fin 3→Code := (fun i=>(#[0,2,2])[i.val]!)
def named : (i : Fin 3)→Reader H78.T (language (key i)).T (H78.mask i) (language (key i)).mask :=
  Fin.cases reader0 (Fin.cases reader1 (Fin.cases reader2 (fun i=>Fin.elim0 i)))
def coding : RowCoding 78 H78.row where
  key := key
  decoder i := original_reader H78.same (H78.bind i) (named i)
  connected := H78.same ▸ connected_of_routes (H78.same ▸ valid 78) 0 (fun a=>⟨_,H78.routes a⟩)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D78
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D78.coding
