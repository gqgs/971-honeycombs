import NativeThreeWordRows
import NativeReaderDegree
import NativePhysicalReaderRows

namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
open Set _root_.Census _root_.Census.Geometry Canonical Internal SquareHex.KleinNearest
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def identityOf (i : Fin 456) : Nat × Nat × Nat :=
  ((enlarged i).header,(enlarged i).row,(enlarged i).candidate.word)

def inverseKey (p : Nat × Nat × Nat) := back p.1 p.2.1 p.2.2

theorem identity_unique : Function.Injective identityOf := by
  have test : (List.finRange 456).all (fun i=>decide (inverseKey (identityOf i)=i.val))=true := by decide +kernel
  have key (i : Fin 456) : inverseKey (identityOf i)=i.val := of_decide_eq_true (List.all_eq_true.mp test i (List.mem_finRange _))
  intro a b eq
  exact Fin.ext ((key a).symm.trans ((congrArg inverseKey eq).trans (key b)))

theorem enlarged_populations :
    let targets:=(List.finRange 456).map (fun i=>(enlarged i).candidate.target.val)
    targets.count 0=228 ∧ targets.count 1=228 := by decide +kernel

theorem enlarged_nonzero : (List.finRange 456).all (fun i=>decide ((enlarged i).candidate.word≠0))=true := by decide +kernel

theorem census_496 :
    (∀ i : Census.Settings 456, ∃ (I : Type) (B : I→Set Triple),
      PhysicalTiling (length true) B ∧ Census.family enlarged i=bodyFamily B) ∧
    Nat.card (Census.Settings 456)=496 ∧ Nat.card (Quotient (Census.ambient enlarged))=10 ∧
    Nat.card (Quotient (Census.proper enlarged))=10 := Census.realized_count enlarged

end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.identity_unique
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.enlarged_populations
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.enlarged_nonzero
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.census_496
