import E01LegacyPresentationData
set_option maxHeartbeats 0
set_option maxRecDepth 65536
namespace SquareHex.MixedMoves.DevelopedE01R00W0
open Marked Marked.NativeWalls SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.E01Mass.Centered.Seams
abbrev T := MixedBatch73M0S01Cols.rows 0
abbrev ok := (MixedBatch73M0S01Cols.firstRanks 0).1
def mark (s : Fin 44) := (0 : Nat).testBit s.val
theorem marked_word (a : Fin 44) : mark a=(0:Nat).testBit (facetNumber T a) := by
  exact congrFun (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_erasure 0).symm a
theorem symmetric : erasedSymmetric (V:=T) mark := by
  have tab : T=rowTable 0 := (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 0).trans (Packed.data_binding 0).1.symm
  have eq : mark=ownerBit 0 := (Packed.data_binding 0).2.symm
  rw [tab,eq];exact row_symmetric 0
theorem supports (s : Fin 44) : supportedCuts (s:=s) (ok:=ok) mark := by
  have castSupports {v : Table (Fin 44)} (hv : Valid true v) {m : Fin 44→Bool}
      (ht : v=rowTable 0) (hm : m=ownerBit 0) : supportedCuts (s:=s) (ok:=hv) m := by
    subst v;subst m;exact row_supports 0 s
  exact castSupports ok ((SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 0).trans (Packed.data_binding 0).1.symm) (Packed.data_binding 0).2.symm
end SquareHex.MixedMoves.DevelopedE01R00W0
namespace SquareHex.MixedMoves.DevelopedE01R01W0
open Marked Marked.NativeWalls SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.E01Mass.Centered.Seams
abbrev T := MixedBatch73M0S01Cols.rows 1
abbrev ok := (MixedBatch73M0S01Cols.firstRanks 1).1
def mark (s : Fin 44) := (0 : Nat).testBit s.val
theorem marked_word (a : Fin 44) : mark a=(0:Nat).testBit (facetNumber T a) := by
  exact congrFun (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_erasure 1).symm a
theorem symmetric : erasedSymmetric (V:=T) mark := by
  have tab : T=rowTable 1 := (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 1).trans (Packed.data_binding 1).1.symm
  have eq : mark=ownerBit 1 := (Packed.data_binding 1).2.symm
  rw [tab,eq];exact row_symmetric 1
theorem supports (s : Fin 44) : supportedCuts (s:=s) (ok:=ok) mark := by
  have castSupports {v : Table (Fin 44)} (hv : Valid true v) {m : Fin 44→Bool}
      (ht : v=rowTable 1) (hm : m=ownerBit 1) : supportedCuts (s:=s) (ok:=hv) m := by
    subst v;subst m;exact row_supports 1 s
  exact castSupports ok ((SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 1).trans (Packed.data_binding 1).1.symm) (Packed.data_binding 1).2.symm
end SquareHex.MixedMoves.DevelopedE01R01W0
namespace SquareHex.MixedMoves.DevelopedE01R01W8
open Marked Marked.NativeWalls SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.E01Mass.Centered.Seams
abbrev T := MixedBatch73M0S01Cols.rows 1
abbrev ok := (MixedBatch73M0S01Cols.firstRanks 1).1
def mark (s : Fin 44) := (12672 : Nat).testBit s.val
theorem marked_word (a : Fin 44) : mark a=(8:Nat).testBit (facetNumber T a) := by
  exact congrFun (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_erasure 2).symm a
theorem symmetric : erasedSymmetric (V:=T) mark := by
  have tab : T=rowTable 2 := (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 2).trans (Packed.data_binding 2).1.symm
  have eq : mark=ownerBit 2 := (Packed.data_binding 2).2.symm
  rw [tab,eq];exact row_symmetric 2
theorem supports (s : Fin 44) : supportedCuts (s:=s) (ok:=ok) mark := by
  have castSupports {v : Table (Fin 44)} (hv : Valid true v) {m : Fin 44→Bool}
      (ht : v=rowTable 2) (hm : m=ownerBit 2) : supportedCuts (s:=s) (ok:=hv) m := by
    subst v;subst m;exact row_supports 2 s
  exact castSupports ok ((SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 2).trans (Packed.data_binding 2).1.symm) (Packed.data_binding 2).2.symm
end SquareHex.MixedMoves.DevelopedE01R01W8
namespace SquareHex.MixedMoves.DevelopedE01R01W256
open Marked Marked.NativeWalls SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.E01Mass.Centered.Seams
abbrev T := MixedBatch73M0S01Cols.rows 1
abbrev ok := (MixedBatch73M0S01Cols.firstRanks 1).1
def mark (s : Fin 44) := (106300440576 : Nat).testBit s.val
theorem marked_word (a : Fin 44) : mark a=(256:Nat).testBit (facetNumber T a) := by
  exact congrFun (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_erasure 3).symm a
theorem symmetric : erasedSymmetric (V:=T) mark := by
  have tab : T=rowTable 3 := (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 3).trans (Packed.data_binding 3).1.symm
  have eq : mark=ownerBit 3 := (Packed.data_binding 3).2.symm
  rw [tab,eq];exact row_symmetric 3
theorem supports (s : Fin 44) : supportedCuts (s:=s) (ok:=ok) mark := by
  have castSupports {v : Table (Fin 44)} (hv : Valid true v) {m : Fin 44→Bool}
      (ht : v=rowTable 3) (hm : m=ownerBit 3) : supportedCuts (s:=s) (ok:=hv) m := by
    subst v;subst m;exact row_supports 3 s
  exact castSupports ok ((SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 3).trans (Packed.data_binding 3).1.symm) (Packed.data_binding 3).2.symm
end SquareHex.MixedMoves.DevelopedE01R01W256
namespace SquareHex.MixedMoves.DevelopedE01R02W0
open Marked Marked.NativeWalls SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.E01Mass.Centered.Seams
abbrev T := MixedBatch73M0S01Cols.rows 2
abbrev ok := (MixedBatch73M0S01Cols.firstRanks 2).1
def mark (s : Fin 44) := (0 : Nat).testBit s.val
theorem marked_word (a : Fin 44) : mark a=(0:Nat).testBit (facetNumber T a) := by
  exact congrFun (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_erasure 4).symm a
theorem symmetric : erasedSymmetric (V:=T) mark := by
  have tab : T=rowTable 4 := (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 4).trans (Packed.data_binding 4).1.symm
  have eq : mark=ownerBit 4 := (Packed.data_binding 4).2.symm
  rw [tab,eq];exact row_symmetric 4
theorem supports (s : Fin 44) : supportedCuts (s:=s) (ok:=ok) mark := by
  have castSupports {v : Table (Fin 44)} (hv : Valid true v) {m : Fin 44→Bool}
      (ht : v=rowTable 4) (hm : m=ownerBit 4) : supportedCuts (s:=s) (ok:=hv) m := by
    subst v;subst m;exact row_supports 4 s
  exact castSupports ok ((SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 4).trans (Packed.data_binding 4).1.symm) (Packed.data_binding 4).2.symm
end SquareHex.MixedMoves.DevelopedE01R02W0
namespace SquareHex.MixedMoves.DevelopedE01R03W0
open Marked Marked.NativeWalls SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.E01Mass.Centered.Seams
abbrev T := MixedBatch73M0S01Cols.rows 3
abbrev ok := (MixedBatch73M0S01Cols.firstRanks 3).1
def mark (s : Fin 44) := (0 : Nat).testBit s.val
theorem marked_word (a : Fin 44) : mark a=(0:Nat).testBit (facetNumber T a) := by
  exact congrFun (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_erasure 5).symm a
theorem symmetric : erasedSymmetric (V:=T) mark := by
  have tab : T=rowTable 5 := (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 5).trans (Packed.data_binding 5).1.symm
  have eq : mark=ownerBit 5 := (Packed.data_binding 5).2.symm
  rw [tab,eq];exact row_symmetric 5
theorem supports (s : Fin 44) : supportedCuts (s:=s) (ok:=ok) mark := by
  have castSupports {v : Table (Fin 44)} (hv : Valid true v) {m : Fin 44→Bool}
      (ht : v=rowTable 5) (hm : m=ownerBit 5) : supportedCuts (s:=s) (ok:=hv) m := by
    subst v;subst m;exact row_supports 5 s
  exact castSupports ok ((SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 5).trans (Packed.data_binding 5).1.symm) (Packed.data_binding 5).2.symm
end SquareHex.MixedMoves.DevelopedE01R03W0
namespace SquareHex.MixedMoves.DevelopedE01R04W0
open Marked Marked.NativeWalls SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.E01Mass.Centered.Seams
abbrev T := MixedBatch73M0S01Cols.rows 4
abbrev ok := (MixedBatch73M0S01Cols.firstRanks 4).1
def mark (s : Fin 44) := (0 : Nat).testBit s.val
theorem marked_word (a : Fin 44) : mark a=(0:Nat).testBit (facetNumber T a) := by
  exact congrFun (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_erasure 6).symm a
theorem symmetric : erasedSymmetric (V:=T) mark := by
  have tab : T=rowTable 6 := (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 6).trans (Packed.data_binding 6).1.symm
  have eq : mark=ownerBit 6 := (Packed.data_binding 6).2.symm
  rw [tab,eq];exact row_symmetric 6
theorem supports (s : Fin 44) : supportedCuts (s:=s) (ok:=ok) mark := by
  have castSupports {v : Table (Fin 44)} (hv : Valid true v) {m : Fin 44→Bool}
      (ht : v=rowTable 6) (hm : m=ownerBit 6) : supportedCuts (s:=s) (ok:=hv) m := by
    subst v;subst m;exact row_supports 6 s
  exact castSupports ok ((SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 6).trans (Packed.data_binding 6).1.symm) (Packed.data_binding 6).2.symm
end SquareHex.MixedMoves.DevelopedE01R04W0
namespace SquareHex.MixedMoves.DevelopedE01R04W8
open Marked Marked.NativeWalls SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.E01Mass.Centered.Seams
abbrev T := MixedBatch73M0S01Cols.rows 4
abbrev ok := (MixedBatch73M0S01Cols.firstRanks 4).1
def mark (s : Fin 44) := (12672 : Nat).testBit s.val
theorem marked_word (a : Fin 44) : mark a=(8:Nat).testBit (facetNumber T a) := by
  exact congrFun (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_erasure 7).symm a
theorem symmetric : erasedSymmetric (V:=T) mark := by
  have tab : T=rowTable 7 := (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 7).trans (Packed.data_binding 7).1.symm
  have eq : mark=ownerBit 7 := (Packed.data_binding 7).2.symm
  rw [tab,eq];exact row_symmetric 7
theorem supports (s : Fin 44) : supportedCuts (s:=s) (ok:=ok) mark := by
  have castSupports {v : Table (Fin 44)} (hv : Valid true v) {m : Fin 44→Bool}
      (ht : v=rowTable 7) (hm : m=ownerBit 7) : supportedCuts (s:=s) (ok:=hv) m := by
    subst v;subst m;exact row_supports 7 s
  exact castSupports ok ((SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 7).trans (Packed.data_binding 7).1.symm) (Packed.data_binding 7).2.symm
end SquareHex.MixedMoves.DevelopedE01R04W8
namespace SquareHex.MixedMoves.DevelopedE01R04W1024
open Marked Marked.NativeWalls SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.E01Mass.Centered.Seams
abbrev T := MixedBatch73M0S01Cols.rows 4
abbrev ok := (MixedBatch73M0S01Cols.firstRanks 4).1
def mark (s : Fin 44) := (106300440576 : Nat).testBit s.val
theorem marked_word (a : Fin 44) : mark a=(1024:Nat).testBit (facetNumber T a) := by
  exact congrFun (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_erasure 8).symm a
theorem symmetric : erasedSymmetric (V:=T) mark := by
  have tab : T=rowTable 8 := (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 8).trans (Packed.data_binding 8).1.symm
  have eq : mark=ownerBit 8 := (Packed.data_binding 8).2.symm
  rw [tab,eq];exact row_symmetric 8
theorem supports (s : Fin 44) : supportedCuts (s:=s) (ok:=ok) mark := by
  have castSupports {v : Table (Fin 44)} (hv : Valid true v) {m : Fin 44→Bool}
      (ht : v=rowTable 8) (hm : m=ownerBit 8) : supportedCuts (s:=s) (ok:=hv) m := by
    subst v;subst m;exact row_supports 8 s
  exact castSupports ok ((SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 8).trans (Packed.data_binding 8).1.symm) (Packed.data_binding 8).2.symm
end SquareHex.MixedMoves.DevelopedE01R04W1024
namespace SquareHex.MixedMoves.DevelopedE01R05W0
open Marked Marked.NativeWalls SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.E01Mass.Centered.Seams
abbrev T := MixedBatch73M0S01Cols.rows 5
abbrev ok := (MixedBatch73M0S01Cols.firstRanks 5).1
def mark (s : Fin 44) := (0 : Nat).testBit s.val
theorem marked_word (a : Fin 44) : mark a=(0:Nat).testBit (facetNumber T a) := by
  exact congrFun (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_erasure 9).symm a
theorem symmetric : erasedSymmetric (V:=T) mark := by
  have tab : T=rowTable 9 := (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 9).trans (Packed.data_binding 9).1.symm
  have eq : mark=ownerBit 9 := (Packed.data_binding 9).2.symm
  rw [tab,eq];exact row_symmetric 9
theorem supports (s : Fin 44) : supportedCuts (s:=s) (ok:=ok) mark := by
  have castSupports {v : Table (Fin 44)} (hv : Valid true v) {m : Fin 44→Bool}
      (ht : v=rowTable 9) (hm : m=ownerBit 9) : supportedCuts (s:=s) (ok:=hv) m := by
    subst v;subst m;exact row_supports 9 s
  exact castSupports ok ((SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 9).trans (Packed.data_binding 9).1.symm) (Packed.data_binding 9).2.symm
end SquareHex.MixedMoves.DevelopedE01R05W0
namespace SquareHex.MixedMoves.DevelopedE01R05W8
open Marked Marked.NativeWalls SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.E01Mass.Centered.Seams
abbrev T := MixedBatch73M0S01Cols.rows 5
abbrev ok := (MixedBatch73M0S01Cols.firstRanks 5).1
def mark (s : Fin 44) := (12672 : Nat).testBit s.val
theorem marked_word (a : Fin 44) : mark a=(8:Nat).testBit (facetNumber T a) := by
  exact congrFun (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_erasure 10).symm a
theorem symmetric : erasedSymmetric (V:=T) mark := by
  have tab : T=rowTable 10 := (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 10).trans (Packed.data_binding 10).1.symm
  have eq : mark=ownerBit 10 := (Packed.data_binding 10).2.symm
  rw [tab,eq];exact row_symmetric 10
theorem supports (s : Fin 44) : supportedCuts (s:=s) (ok:=ok) mark := by
  have castSupports {v : Table (Fin 44)} (hv : Valid true v) {m : Fin 44→Bool}
      (ht : v=rowTable 10) (hm : m=ownerBit 10) : supportedCuts (s:=s) (ok:=hv) m := by
    subst v;subst m;exact row_supports 10 s
  exact castSupports ok ((SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 10).trans (Packed.data_binding 10).1.symm) (Packed.data_binding 10).2.symm
end SquareHex.MixedMoves.DevelopedE01R05W8
namespace SquareHex.MixedMoves.DevelopedE01R05W256
open Marked Marked.NativeWalls SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.E01Mass.Centered.Seams
abbrev T := MixedBatch73M0S01Cols.rows 5
abbrev ok := (MixedBatch73M0S01Cols.firstRanks 5).1
def mark (s : Fin 44) := (106300440576 : Nat).testBit s.val
theorem marked_word (a : Fin 44) : mark a=(256:Nat).testBit (facetNumber T a) := by
  exact congrFun (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_erasure 11).symm a
theorem symmetric : erasedSymmetric (V:=T) mark := by
  have tab : T=rowTable 11 := (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 11).trans (Packed.data_binding 11).1.symm
  have eq : mark=ownerBit 11 := (Packed.data_binding 11).2.symm
  rw [tab,eq];exact row_symmetric 11
theorem supports (s : Fin 44) : supportedCuts (s:=s) (ok:=ok) mark := by
  have castSupports {v : Table (Fin 44)} (hv : Valid true v) {m : Fin 44→Bool}
      (ht : v=rowTable 11) (hm : m=ownerBit 11) : supportedCuts (s:=s) (ok:=hv) m := by
    subst v;subst m;exact row_supports 11 s
  exact castSupports ok ((SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 11).trans (Packed.data_binding 11).1.symm) (Packed.data_binding 11).2.symm
end SquareHex.MixedMoves.DevelopedE01R05W256
namespace SquareHex.MixedMoves.DevelopedE01R06W0
open Marked Marked.NativeWalls SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.E01Mass.Centered.Seams
abbrev T := MixedBatch73M0S01Cols.rows 6
abbrev ok := (MixedBatch73M0S01Cols.firstRanks 6).1
def mark (s : Fin 44) := (0 : Nat).testBit s.val
theorem marked_word (a : Fin 44) : mark a=(0:Nat).testBit (facetNumber T a) := by
  exact congrFun (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_erasure 12).symm a
theorem symmetric : erasedSymmetric (V:=T) mark := by
  have tab : T=rowTable 12 := (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 12).trans (Packed.data_binding 12).1.symm
  have eq : mark=ownerBit 12 := (Packed.data_binding 12).2.symm
  rw [tab,eq];exact row_symmetric 12
theorem supports (s : Fin 44) : supportedCuts (s:=s) (ok:=ok) mark := by
  have castSupports {v : Table (Fin 44)} (hv : Valid true v) {m : Fin 44→Bool}
      (ht : v=rowTable 12) (hm : m=ownerBit 12) : supportedCuts (s:=s) (ok:=hv) m := by
    subst v;subst m;exact row_supports 12 s
  exact castSupports ok ((SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 12).trans (Packed.data_binding 12).1.symm) (Packed.data_binding 12).2.symm
end SquareHex.MixedMoves.DevelopedE01R06W0
namespace SquareHex.MixedMoves.DevelopedE01R07W0
open Marked Marked.NativeWalls SquareHex.MixedMoves.Canonical.ConvexRegions.EndpointMarks SquareHex.E01Mass.Centered.Seams
abbrev T := MixedBatch73M0S01Cols.rows 7
abbrev ok := (MixedBatch73M0S01Cols.firstRanks 7).1
def mark (s : Fin 44) := (0 : Nat).testBit s.val
theorem marked_word (a : Fin 44) : mark a=(0:Nat).testBit (facetNumber T a) := by
  exact congrFun (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_erasure 13).symm a
theorem symmetric : erasedSymmetric (V:=T) mark := by
  have tab : T=rowTable 13 := (SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 13).trans (Packed.data_binding 13).1.symm
  have eq : mark=ownerBit 13 := (Packed.data_binding 13).2.symm
  rw [tab,eq];exact row_symmetric 13
theorem supports (s : Fin 44) : supportedCuts (s:=s) (ok:=ok) mark := by
  have castSupports {v : Table (Fin 44)} (hv : Valid true v) {m : Fin 44→Bool}
      (ht : v=rowTable 13) (hm : m=ownerBit 13) : supportedCuts (s:=s) (ok:=hv) m := by
    subst v;subst m;exact row_supports 13 s
  exact castSupports ok ((SquareHex.E01Mass.Centered.Seams.Packed.Numeric.actual_table 13).trans (Packed.data_binding 13).1.symm) (Packed.data_binding 13).2.symm
end SquareHex.MixedMoves.DevelopedE01R07W0
