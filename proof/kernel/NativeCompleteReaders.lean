import NativeReaderBalance
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
open Set _root_.Census _root_.Census.Geometry Canonical Internal SquareHex.KleinNearest
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

abbrev presentations := Census.Settings 196

theorem census_236 :
    (∀ k : presentations, ∃ (I : Type) (B : I→Set Triple),
      PhysicalTiling (length true) B ∧ Census.family allEntries k=bodyFamily B) ∧
    Nat.card presentations=236 ∧ Nat.card (Quotient (Census.ambient allEntries))=10 ∧
    Nat.card (Quotient (Census.proper allEntries))=10 := Census.realized_count allEntries

def ids := (List.finRange 196).map fun i=>
  ((allEntries i).header,(allEntries i).row,(allEntries i).candidate.word)
def targets := (List.finRange 196).map fun i=>(allEntries i).candidate.target.val

theorem ids_distinct : ids.Nodup := by decide +kernel
theorem no_zero_word : (List.finRange 196).all (fun i=>decide ((allEntries i).candidate.word≠0))=true := by decide +kernel
theorem reader_populations : targets.count 0=98 ∧ targets.count 1=98 := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.census_236
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.ids_distinct
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.no_zero_word
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.reader_populations
