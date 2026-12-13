import MixedBatchColumns
import MixedEdge40M1S08
namespace SquareHex.MixedMoves.MixedBatch40M1S08Cols
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
def cols (t : Fin 30) : List (Fin 30 × Nat) := (if t.val<15 then (if t.val<7 then (if t.val<3 then (if t.val<1 then [(0,0xf),(5,0xf0)] else (if t.val<2 then [(1,0xf),(6,0xf0)] else [(2,0xf),(7,0xf0)])) else (if t.val<5 then (if t.val<4 then [(3,0xf),(8,0xf0)] else [(4,0xf),(9,0xf0)]) else (if t.val<6 then [(0,0xf0),(5,0xf)] else [(1,0xf0),(6,0xf)]))) else (if t.val<11 then (if t.val<9 then (if t.val<8 then [(2,0xf0),(7,0xf)] else [(3,0xf0),(8,0xf)]) else (if t.val<10 then [(4,0xf0),(9,0xf)] else [(10,0x33),(12,0xcc)])) else (if t.val<13 then (if t.val<12 then [(11,0x33),(13,0xcc)] else [(10,0xcc),(12,0x33)]) else (if t.val<14 then [(11,0xcc),(13,0x33)] else [(14,0x33),(16,0xcc)])))) else (if t.val<22 then (if t.val<18 then (if t.val<16 then [(15,0x33),(17,0xcc)] else (if t.val<17 then [(14,0xcc),(16,0x33)] else [(15,0xcc),(17,0x33)])) else (if t.val<20 then (if t.val<19 then [(18,0x33),(19,0xcc)] else [(18,0xcc),(19,0x33)]) else (if t.val<21 then [(20,0x55),(29,0xaa)] else [(21,0x55),(28,0xaa)]))) else (if t.val<26 then (if t.val<24 then (if t.val<23 then [(22,0x55),(27,0xaa)] else [(23,0x55),(26,0xaa)]) else (if t.val<25 then [(24,0x55),(25,0xaa)] else [(24,0xaa),(25,0x55)])) else (if t.val<28 then (if t.val<27 then [(23,0xaa),(26,0x55)] else [(22,0xaa),(27,0x55)]) else (if t.val<29 then [(21,0xaa),(28,0x55)] else [(20,0xaa),(29,0x55)])))))
def rows (i : Fin 8) := withZero MixedVertex40M1S08.base (fun a=>readColumn i.val a (cols a))
theorem distinct : ∀ s,disjoint (cols s)=true := by decide
private theorem flags : ∀ s,checkColumn MixedVertex40M1S08.base cols (2^8-1) s=true := by decide
theorem firstRanks (i : Fin 8) : Valid false (rows i) ∧
    (∀ s,Nonempty (Packet false (rows i) s 0)) ∧ ∀ s,Nonempty (Packet false (rows i) s 1) :=
  lower_packets MixedVertex40M1S08.base MixedEdge40M1S08.base_valid MixedEdge40M1S08.base_fixed MixedVertex40M1S08.charts MixedEdge40M1S08.rings 8 cols flags i
end
end SquareHex.MixedMoves.MixedBatch40M1S08Cols
#print axioms SquareHex.MixedMoves.MixedBatch40M1S08Cols.firstRanks
