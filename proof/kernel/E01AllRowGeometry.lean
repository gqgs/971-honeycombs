import E01PhysicalPackets00
import E01PhysicalPackets01
import E01PhysicalPackets02
import E01PhysicalPackets03
import E01PhysicalPackets04
import E01PhysicalPackets05
import E01PhysicalPackets06
import E01PhysicalPackets07
import E01RowSupport00
import E01RowSupport01
import E01RowSupport02
import E01RowSupport03
import E01RowSupport04
import E01RowSupport05
import E01RowSupport06
import E01RowSupport07
import E01RowSupport08
import E01RowSupport09
import E01RowSupport10
import E01RowSupport11
import E01RowSupport12
import E01RowSupport13
namespace SquareHex.E01Mass.Centered.Seams
open SquareHex.MixedMoves SquareHex.MixedMoves.KleinFans SquareHex.MixedMoves.Marked SquareHex.MixedMoves.Template
noncomputable section
theorem row_packets (w : Fin 14) : ∀ a r,Nonempty (Packet true (rowTable w) a r) := by
  fin_cases w
  · change ∀ a r,Nonempty (Packet true (rowTable 0) a r);rw [E01RowData00.table_eq];exact E01PhysicalPackets00.charts
  · change ∀ a r,Nonempty (Packet true (rowTable 1) a r);rw [E01RowData01.table_eq];exact E01PhysicalPackets01.charts
  · change ∀ a r,Nonempty (Packet true (rowTable 2) a r);rw [E01RowData02.table_eq];exact E01PhysicalPackets01.charts
  · change ∀ a r,Nonempty (Packet true (rowTable 3) a r);rw [E01RowData03.table_eq];exact E01PhysicalPackets01.charts
  · change ∀ a r,Nonempty (Packet true (rowTable 4) a r);rw [E01RowData04.table_eq];exact E01PhysicalPackets02.charts
  · change ∀ a r,Nonempty (Packet true (rowTable 5) a r);rw [E01RowData05.table_eq];exact E01PhysicalPackets03.charts
  · change ∀ a r,Nonempty (Packet true (rowTable 6) a r);rw [E01RowData06.table_eq];exact E01PhysicalPackets04.charts
  · change ∀ a r,Nonempty (Packet true (rowTable 7) a r);rw [E01RowData07.table_eq];exact E01PhysicalPackets04.charts
  · change ∀ a r,Nonempty (Packet true (rowTable 8) a r);rw [E01RowData08.table_eq];exact E01PhysicalPackets04.charts
  · change ∀ a r,Nonempty (Packet true (rowTable 9) a r);rw [E01RowData09.table_eq];exact E01PhysicalPackets05.charts
  · change ∀ a r,Nonempty (Packet true (rowTable 10) a r);rw [E01RowData10.table_eq];exact E01PhysicalPackets05.charts
  · change ∀ a r,Nonempty (Packet true (rowTable 11) a r);rw [E01RowData11.table_eq];exact E01PhysicalPackets05.charts
  · change ∀ a r,Nonempty (Packet true (rowTable 12) a r);rw [E01RowData12.table_eq];exact E01PhysicalPackets06.charts
  · change ∀ a r,Nonempty (Packet true (rowTable 13) a r);rw [E01RowData13.table_eq];exact E01PhysicalPackets07.charts
theorem row_supports (w : Fin 14) (s : Fin 44) : supportedCuts (s:=s) (ok:=row_valid w) (ownerBit w) := by
  fin_cases w
  · exact E01RowSupport00.supports s
  · exact E01RowSupport01.supports s
  · exact E01RowSupport02.supports s
  · exact E01RowSupport03.supports s
  · exact E01RowSupport04.supports s
  · exact E01RowSupport05.supports s
  · exact E01RowSupport06.supports s
  · exact E01RowSupport07.supports s
  · exact E01RowSupport08.supports s
  · exact E01RowSupport09.supports s
  · exact E01RowSupport10.supports s
  · exact E01RowSupport11.supports s
  · exact E01RowSupport12.supports s
  · exact E01RowSupport13.supports s
end
end SquareHex.E01Mass.Centered.Seams
#print axioms SquareHex.E01Mass.Centered.Seams.row_packets
#print axioms SquareHex.E01Mass.Centered.Seams.row_supports
