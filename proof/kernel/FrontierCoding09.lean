import FrontierRowCoding
import FrontierRow09
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D09
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open H09
private def reader0 : Reader H09.T raw000.T (H09.mask 0) raw000.mask :=
  readFull H09.B 88 raw000 H09.field (H09.word 0) 0x4001040c10308102860a183880e2048a122858b183460d1c3c70f20408922650a95284c91122489942a54a1324448101e3878e1a3068c162c5091424407101c3050c1420406081820200080 (by decide +kernel)
def key : Fin 1→Code := (fun i=>(#[0])[i.val]!)
def named : (i : Fin 1)→Reader H09.T (language (key i)).T (H09.mask i) (language (key i)).mask :=
  Fin.cases reader0 (fun i=>Fin.elim0 i)
def coding : RowCoding 9 H09.row where
  key := key
  decoder i := original_reader H09.same (H09.bind i) (named i)
  connected := H09.same ▸ connected_of_routes (H09.same ▸ valid 9) 0 (fun a=>⟨_,H09.routes a⟩)
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D09
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.D09.coding
