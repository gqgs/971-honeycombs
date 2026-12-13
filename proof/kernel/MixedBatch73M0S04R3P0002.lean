import MixedBatch73M0S04Cols
import MixedFan73T10Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S04R3P0002
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 48) : Fin 66 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 48 else (if t.val<2 then 48 else 64)) else (if t.val<4 then 50 else (if t.val<5 then 64 else 50))) else (if t.val<9 then (if t.val<7 then 64 else (if t.val<8 then 64 else 50)) else (if t.val<10 then 64 else (if t.val<11 then 64 else 50)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 48 else (if t.val<14 then 64 else 48)) else (if t.val<16 then 50 else (if t.val<17 then 48 else 64))) else (if t.val<21 then (if t.val<19 then 48 else (if t.val<20 then 50 else 50)) else (if t.val<22 then 48 else (if t.val<23 then 48 else 50))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 50 else (if t.val<26 then 48 else 48)) else (if t.val<28 then 50 else (if t.val<29 then 50 else 48))) else (if t.val<33 then (if t.val<31 then 64 else (if t.val<32 then 48 else 50)) else (if t.val<34 then 48 else (if t.val<35 then 64 else 48)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 50 else (if t.val<38 then 64 else 64)) else (if t.val<40 then 50 else (if t.val<41 then 64 else 64))) else (if t.val<45 then (if t.val<43 then 50 else (if t.val<44 then 64 else 50)) else (if t.val<46 then 64 else (if t.val<47 then 48 else 48))))))
def C0 : Image (b:=true) MixedVertex73M0S04.base 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  physical := MixedFan73T10.checked
  separate := MixedFan73T10Sep.separated
  back := by decide
  held := rfl
  image := p0
  tags := by decide
  fixed := by decide
def slot0 (s : Fin 66) (t : Fin 48) (h : p0 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C0.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x3 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S04R3P0002
