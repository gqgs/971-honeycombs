import NativeReaderSelection
import NativeReaderClassCount

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer
open Set _root_.Census _root_.Census.Geometry Canonical Internal SquareHex.KleinNearest
noncomputable section
set_option maxRecDepth 65536

theorem fifty_six_physical_ten_classes :
    (∀ k : Census.Settings 16, ∃ (I : Type) (B : I→Set Triple),
      PhysicalTiling (length true) B ∧ Census.family entry k=bodyFamily B) ∧
    Nat.card (Census.Settings 16)=56 ∧ Nat.card (Quotient (Census.ambient entry))=10 ∧
    Nat.card (Quotient (Census.proper entry))=10 := Census.realized_count entry

def identifiers : List (Nat × Nat × Nat) :=
  (List.finRange 16).map fun i=>((entry i).header,(entry i).row,(entry i).candidate.word)

theorem identifiers_distinct : identifiers.Nodup := by decide +kernel

theorem reader_targets :
    (List.finRange 16).map (fun i=>(entry i).candidate.target.val) =
    [0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,1] := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.fifty_six_physical_ten_classes
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.identifiers_distinct
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.reader_targets
