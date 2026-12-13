import MixedAtomicCorrespondence
import MixedBatch40M1S08R2
import MixedBatch40M1S08R3
namespace SquareHex.MixedMoves.MixedBatch40M1S08
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
theorem packets (i : Fin 8) (s : Fin 30) (r : I4) : Nonempty (Packet false (MixedBatch40M1S08Cols.rows i) s r) := by
  fin_cases r
  · exact (MixedBatch40M1S08Cols.firstRanks i).2.1 s
  · exact (MixedBatch40M1S08Cols.firstRanks i).2.2 s
  · exact MixedBatch40M1S08R2.charts i s
  · exact MixedBatch40M1S08R3.charts i s
abbrev A (i : Fin 8) (s : Fin 30) := registered false (MixedBatch40M1S08Cols.rows i) s (MixedBatch40M1S08Cols.firstRanks i).1
theorem physical (i : Fin 8) (s : Fin 30) :
    Function.Bijective (Census.PieceGluing.develop ((A i s).placed representation (chambers false (MixedBatch40M1S08Cols.rows i))) (A i s).adj) :=
  (whole_space false (MixedBatch40M1S08Cols.rows i) s (MixedBatch40M1S08Cols.firstRanks i).1 (packets i)).bijective
open Marked Internal Census.Geometry
theorem atomic_symmetries (i j : Fin 8) (x : (A i 0).Label) (g : Motion) :
    (fun X : Set Point=>g.toEquiv '' X) '' modelFamily (MixedBatch40M1S08Cols.rows i) 0 (MixedBatch40M1S08Cols.firstRanks i).1=
      modelFamily (MixedBatch40M1S08Cols.rows j) 0 (MixedBatch40M1S08Cols.firstRanks j).1 ↔
    ∃ y : (A j 0).Label,g.toEquiv=(representation.motion (rootMotion x y)).toEquiv ∧
      ∃ ps,shortChecks (MixedBatch40M1S08Cols.rows i) (MixedBatch40M1S08Cols.rows j) (fun _=>false) (fun _=>false) x.val.1 y.val.1 ps :=
  atomic_motion_iff (packets i) (packets j) x g
end
end SquareHex.MixedMoves.MixedBatch40M1S08
#print axioms SquareHex.MixedMoves.MixedBatch40M1S08.packets
#print axioms SquareHex.MixedMoves.MixedBatch40M1S08.physical
#print axioms SquareHex.MixedMoves.MixedBatch40M1S08.atomic_symmetries
