import TwinProduct137x137
import TwinRow137Geometry
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.P137x137
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
theorem full (i : R137.Setting) (j : R137.Setting) : Census.FullMaps (R137.fam (R137.word i)) (R137.fam (R137.word j)) ↔ test (R137.word i) (R137.word j) := by
  rw [Certificates.physical_iff (R137.geometry i).toEvidence (R137.geometry j).toEvidence (MixedBatch73M0S08.packets 137) (MixedBatch73M0S08.packets 137) R137.conn]
  change (∃ t ps,shortChecks R137.archived R137.archived (fun a=>(R137.word i).testBit (facetNumber R137.archived a)) (fun a=>(R137.word j).testBit (facetNumber R137.archived a)) 0 t ps) ↔ _
  rw [R137.table_eq]
  simp only [←R137.forest.label_eq R137.forest_ok]
  exact checks (R137.word i) (R137.word j)
theorem proper (i : R137.Setting) (j : R137.Setting) : ProperMaps (R137.fam (R137.word i)) (R137.fam (R137.word j)) ↔ test (R137.word i) (R137.word j) :=
  ⟨fun ⟨g,h,_⟩=>(full i j).mp ⟨g,h⟩,fun e=>R137.achiral _ _ ((full i j).mpr e)⟩
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.P137x137
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.P137x137.full
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Small.Frontier.Eight.Twins.P137x137.proper
