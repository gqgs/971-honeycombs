import TwinProduct139x139
import TwinRow139Geometry
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.P139x139
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem full (i : R139.Setting) (j : R139.Setting) : Census.FullMaps (R139.fam (R139.word i)) (R139.fam (R139.word j)) ↔ test (R139.word i) (R139.word j) := by
  rw [Certificates.physical_iff (R139.geometry i).toEvidence (R139.geometry j).toEvidence (MixedBatch73M0S08.packets 139) (MixedBatch73M0S08.packets 139) R139.conn]
  change (∃ t ps,shortChecks R139.archived R139.archived (fun a=>(R139.word i).testBit (facetNumber R139.archived a)) (fun a=>(R139.word j).testBit (facetNumber R139.archived a)) 0 t ps) ↔ _
  rw [R139.table_eq]
  simp only [←R139.forest.label_eq R139.forest_ok]
  exact checks (R139.word i) (R139.word j)
theorem proper (i : R139.Setting) (j : R139.Setting) : ProperMaps (R139.fam (R139.word i)) (R139.fam (R139.word j)) ↔ test (R139.word i) (R139.word j) :=
  ⟨fun ⟨g,h,_⟩=>(full i j).mp ⟨g,h⟩,fun e=>R139.achiral _ _ ((full i j).mpr e)⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.P139x139
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.P139x139.full
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.P139x139.proper
