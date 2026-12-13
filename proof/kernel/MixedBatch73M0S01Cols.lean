import MixedBatchColumns
import MixedEdge73M0S01
namespace SquareHex.MixedMoves.MixedBatch73M0S01Cols
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def cols (t : Fin 44) : List (Fin 44 × Nat) := (if t.val<22 then (if t.val<11 then (if t.val<5 then (if t.val<2 then (if t.val<1 then [(0,0xf),(43,0xf0)] else [(1,0xf),(42,0xf0)]) else (if t.val<3 then [(2,0xf),(41,0xf0)] else (if t.val<4 then [(3,0xf),(40,0xf0)] else [(4,0xf),(39,0xf0)]))) else (if t.val<8 then (if t.val<6 then [(5,0x33),(38,0xcc)] else (if t.val<7 then [(6,0x33),(37,0xcc)] else [(7,0x33),(36,0xcc)])) else (if t.val<9 then [(8,0x33),(35,0xcc)] else (if t.val<10 then [(9,0x33),(34,0xcc)] else [(10,0x33),(33,0xcc)])))) else (if t.val<16 then (if t.val<13 then (if t.val<12 then [(11,0x33),(32,0xcc)] else [(12,0x33),(31,0xcc)]) else (if t.val<14 then [(13,0x33),(30,0xcc)] else (if t.val<15 then [(14,0x33),(29,0xcc)] else [(15,0x33),(28,0xcc)]))) else (if t.val<19 then (if t.val<17 then [(16,0x33),(27,0xcc)] else (if t.val<18 then [(17,0x55),(26,0xaa)] else [(18,0x55),(25,0xaa)])) else (if t.val<20 then [(19,0x55),(24,0xaa)] else (if t.val<21 then [(20,0x55),(23,0xaa)] else [(21,0x55),(22,0xaa)]))))) else (if t.val<33 then (if t.val<27 then (if t.val<24 then (if t.val<23 then [(21,0xaa),(22,0x55)] else [(20,0xaa),(23,0x55)]) else (if t.val<25 then [(19,0xaa),(24,0x55)] else (if t.val<26 then [(18,0xaa),(25,0x55)] else [(17,0xaa),(26,0x55)]))) else (if t.val<30 then (if t.val<28 then [(16,0xcc),(27,0x33)] else (if t.val<29 then [(15,0xcc),(28,0x33)] else [(14,0xcc),(29,0x33)])) else (if t.val<31 then [(13,0xcc),(30,0x33)] else (if t.val<32 then [(12,0xcc),(31,0x33)] else [(11,0xcc),(32,0x33)])))) else (if t.val<38 then (if t.val<35 then (if t.val<34 then [(10,0xcc),(33,0x33)] else [(9,0xcc),(34,0x33)]) else (if t.val<36 then [(8,0xcc),(35,0x33)] else (if t.val<37 then [(7,0xcc),(36,0x33)] else [(6,0xcc),(37,0x33)]))) else (if t.val<41 then (if t.val<39 then [(5,0xcc),(38,0x33)] else (if t.val<40 then [(4,0xf0),(39,0xf)] else [(3,0xf0),(40,0xf)])) else (if t.val<42 then [(2,0xf0),(41,0xf)] else (if t.val<43 then [(1,0xf0),(42,0xf)] else [(0,0xf0),(43,0xf)]))))))
def rows (i : Fin 8) := withZero MixedVertex73M0S01.base (fun a=>readColumn i.val a (cols a))
theorem distinct : ∀ s,disjoint (cols s)=true := by decide
private theorem flags : ∀ s,checkColumn MixedVertex73M0S01.base cols (2^8-1) s=true := by decide
theorem firstRanks (i : Fin 8) : Valid true (rows i) ∧
    (∀ s,Nonempty (Packet true (rows i) s 0)) ∧ ∀ s,Nonempty (Packet true (rows i) s 1) :=
  lower_packets MixedVertex73M0S01.base MixedEdge73M0S01.base_valid MixedEdge73M0S01.base_fixed MixedVertex73M0S01.charts MixedEdge73M0S01.rings 8 cols flags i
end
end SquareHex.MixedMoves.MixedBatch73M0S01Cols
#print axioms SquareHex.MixedMoves.MixedBatch73M0S01Cols.firstRanks
