import MixedBatchColumns
import MixedEdge73M0S02
namespace SquareHex.MixedMoves.MixedBatch73M0S02Cols
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def cols (t : Fin 44) : List (Fin 44 × Nat) := (if t.val<22 then (if t.val<11 then (if t.val<5 then (if t.val<2 then (if t.val<1 then [(0,0xf),(2,0xf0)] else [(1,0xf),(3,0xf0)]) else (if t.val<3 then [(0,0xf0),(2,0xf)] else (if t.val<4 then [(1,0xf0),(3,0xf)] else [(4,0xf),(6,0xf0)]))) else (if t.val<8 then (if t.val<6 then [(5,0xf),(7,0xf0)] else (if t.val<7 then [(4,0xf0),(6,0xf)] else [(5,0xf0),(7,0xf)])) else (if t.val<9 then [(8,0xf),(9,0xf0)] else (if t.val<10 then [(8,0xf0),(9,0xf)] else [(10,0x33),(12,0xcc)])))) else (if t.val<16 then (if t.val<13 then (if t.val<12 then [(11,0x33),(13,0xcc)] else [(10,0xcc),(12,0x33)]) else (if t.val<14 then [(11,0xcc),(13,0x33)] else (if t.val<15 then [(14,0x33),(16,0xcc)] else [(15,0x33),(17,0xcc)]))) else (if t.val<19 then (if t.val<17 then [(14,0xcc),(16,0x33)] else (if t.val<18 then [(15,0xcc),(17,0x33)] else [(18,0x33),(20,0xcc)])) else (if t.val<20 then [(19,0x33),(21,0xcc)] else (if t.val<21 then [(18,0xcc),(20,0x33)] else [(19,0xcc),(21,0x33)]))))) else (if t.val<33 then (if t.val<27 then (if t.val<24 then (if t.val<23 then [(22,0x33),(23,0xcc)] else [(22,0xcc),(23,0x33)]) else (if t.val<25 then [(24,0x33),(26,0xcc)] else (if t.val<26 then [(25,0x33),(27,0xcc)] else [(24,0xcc),(26,0x33)]))) else (if t.val<30 then (if t.val<28 then [(25,0xcc),(27,0x33)] else (if t.val<29 then [(28,0x33),(30,0xcc)] else [(29,0x33),(31,0xcc)])) else (if t.val<31 then [(28,0xcc),(30,0x33)] else (if t.val<32 then [(29,0xcc),(31,0x33)] else [(32,0x33),(33,0xcc)])))) else (if t.val<38 then (if t.val<35 then (if t.val<34 then [(32,0xcc),(33,0x33)] else [(34,0x55),(39,0xaa)]) else (if t.val<36 then [(35,0x55),(40,0xaa)] else (if t.val<37 then [(36,0x55),(41,0xaa)] else [(37,0x55),(42,0xaa)]))) else (if t.val<41 then (if t.val<39 then [(38,0x55),(43,0xaa)] else (if t.val<40 then [(34,0xaa),(39,0x55)] else [(35,0xaa),(40,0x55)])) else (if t.val<42 then [(36,0xaa),(41,0x55)] else (if t.val<43 then [(37,0xaa),(42,0x55)] else [(38,0xaa),(43,0x55)]))))))
def rows (i : Fin 8) := withZero MixedVertex73M0S02.base (fun a=>readColumn i.val a (cols a))
theorem distinct : ∀ s,disjoint (cols s)=true := by decide
private theorem flags : ∀ s,checkColumn MixedVertex73M0S02.base cols (2^8-1) s=true := by decide
theorem firstRanks (i : Fin 8) : Valid true (rows i) ∧
    (∀ s,Nonempty (Packet true (rows i) s 0)) ∧ ∀ s,Nonempty (Packet true (rows i) s 1) :=
  lower_packets MixedVertex73M0S02.base MixedEdge73M0S02.base_valid MixedEdge73M0S02.base_fixed MixedVertex73M0S02.charts MixedEdge73M0S02.rings 8 cols flags i
end
end SquareHex.MixedMoves.MixedBatch73M0S02Cols
#print axioms SquareHex.MixedMoves.MixedBatch73M0S02Cols.firstRanks
