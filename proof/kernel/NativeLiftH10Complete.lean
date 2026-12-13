import NativeLiftH10Scan00
import NativeLiftH10Scan01
import NativeLiftH10Scan02
import NativeLiftH10Scan03
namespace SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H10
open Set Census Census.Geometry Canonical PairSearch KleinFans Template Internal MaterialCloud
open SquareHex.E01Mass.Centered.Seams SquareHex.E01Mass.Centered.Seams.Packed.Numeric
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
def zblock : Fin 19→Fin 10→Fin 132→Fin 132 := ![column0,column1,column2,column3,column4,column5,column6,column7,column8,column9,column10,column11,column12,column13,column14,column15,column16,column17,column18]
def flagBlock : Fin 19→Fin 2→Fin 10→Bool := ![pass0,pass1,pass2,pass3,pass4,pass5,pass6,pass7,pass8,pass9,pass10,pass11,pass12,pass13,pass14,pass15,pass16,pass17,pass18]
def column (j : Fin 190) := zblock ⟨j.val/10,by omega⟩ ⟨j.val%10,by omega⟩
def admits (k : Fin 2) (j : Fin 190) := flagBlock ⟨j.val/10,by omega⟩ k ⟨j.val%10,by omega⟩
theorem scan (b : Fin 19) (k : Fin 2) (j : Fin 10) : flagBlock b k j=hd.works (zblock b j) k := by
  fin_cases b
  · exact scan0 k j
  · exact scan1 k j
  · exact scan2 k j
  · exact scan3 k j
  · exact scan4 k j
  · exact scan5 k j
  · exact scan6 k j
  · exact scan7 k j
  · exact scan8 k j
  · exact scan9 k j
  · exact scan10 k j
  · exact scan11 k j
  · exact scan12 k j
  · exact scan13 k j
  · exact scan14 k j
  · exact scan15 k j
  · exact scan16 k j
  · exact scan17 k j
  · exact scan18 k j
theorem archived_iff (j : Fin 190) (k : Fin 2) :
    (∃ w,Nonempty (Reader (hd.source (column j)) (table k) (Canonical.ConvexRegions.EndpointMarks.erased (hd.source (column j)) w) (mark k))) ↔ admits k j=true :=
  (any_endpoint (column j) k).trans ((hd.works_iff (column j) k).symm.trans (by rw [admits,scan];rfl))
theorem frequencies : (∀ k : Fin 2,((List.finRange 190).filter (admits k)).length=32) ∧
    ((List.finRange 190).filter (fun j=>!(admits 0 j || admits 1 j))).length=126 ∧
    ((List.finRange 190).all (fun j=>!(admits 0 j && admits 1 j)))=true := by decide +kernel
end
end SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H10
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H10.archived_iff
#print axioms SquareHex.MixedMoves.Marked.NativeWalls.NativeTransfer.Batch.H10.frequencies
