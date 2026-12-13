import MixedAtomicCorrespondence
import MixedBatch73M0S04R2
import MixedBatch73M0S04R3
namespace SquareHex.MixedMoves.MixedBatch73M0S04
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
theorem packets (i : Fin 4) (s : Fin 66) (r : I4) : Nonempty (Packet true (MixedBatch73M0S04Cols.rows i) s r) := by
  fin_cases r
  · exact (MixedBatch73M0S04Cols.firstRanks i).2.1 s
  · exact (MixedBatch73M0S04Cols.firstRanks i).2.2 s
  · exact MixedBatch73M0S04R2.charts i s
  · exact MixedBatch73M0S04R3.charts i s
abbrev A (i : Fin 4) (s : Fin 66) := registered true (MixedBatch73M0S04Cols.rows i) s (MixedBatch73M0S04Cols.firstRanks i).1
theorem physical (i : Fin 4) (s : Fin 66) :
    Function.Bijective (Census.PieceGluing.develop ((A i s).placed representation (chambers true (MixedBatch73M0S04Cols.rows i))) (A i s).adj) :=
  (whole_space true (MixedBatch73M0S04Cols.rows i) s (MixedBatch73M0S04Cols.firstRanks i).1 (packets i)).bijective
open Marked Internal Census.Geometry
theorem atomic_symmetries (i j : Fin 4) (x : (A i 0).Label) (g : Motion) :
    (fun X : Set Point=>g.toEquiv '' X) '' modelFamily (MixedBatch73M0S04Cols.rows i) 0 (MixedBatch73M0S04Cols.firstRanks i).1=
      modelFamily (MixedBatch73M0S04Cols.rows j) 0 (MixedBatch73M0S04Cols.firstRanks j).1 ↔
    ∃ y : (A j 0).Label,g.toEquiv=(representation.motion (rootMotion x y)).toEquiv ∧
      ∃ ps,shortChecks (MixedBatch73M0S04Cols.rows i) (MixedBatch73M0S04Cols.rows j) (fun _=>false) (fun _=>false) x.val.1 y.val.1 ps :=
  atomic_motion_iff (packets i) (packets j) x g
end
end SquareHex.MixedMoves.MixedBatch73M0S04
#print axioms SquareHex.MixedMoves.MixedBatch73M0S04.packets
#print axioms SquareHex.MixedMoves.MixedBatch73M0S04.physical
#print axioms SquareHex.MixedMoves.MixedBatch73M0S04.atomic_symmetries
