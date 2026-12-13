import MixedBatch73M0S02Cols
import MixedFan73T05Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S02R2P0002
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 32 else 32) else (if t.val<3 then 32 else 33)) else (if t.val<6 then (if t.val<5 then 32 else 33) else (if t.val<7 then 32 else 33))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 32 else 33) else (if t.val<11 then 32 else 33)) else (if t.val<14 then (if t.val<13 then 32 else 33) else (if t.val<15 then 33 else 33))))
def C0 : Image (b:=true) MixedVertex73M0S02.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p0
  tags := by decide
  fixed := by decide
def slot0 (s : Fin 44) (t : Fin 16) (h : p0 t=s) :
    Entry 8 MixedBatch73M0S02Cols.rows s 2 true :=
  C0.entry 8 MixedBatch73M0S02Cols.cols MixedBatch73M0S02Cols.distinct 0x33 (by decide) s t h
private def p1 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 32 else 33) else (if t.val<3 then 32 else 33)) else (if t.val<6 then (if t.val<5 then 33 else 32) else (if t.val<7 then 33 else 33))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 32 else 32) else (if t.val<11 then 33 else 32)) else (if t.val<14 then (if t.val<13 then 32 else 33) else (if t.val<15 then 32 else 33))))
def C1 : Image (b:=true) MixedVertex73M0S02.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p1
  tags := by decide
  fixed := by decide
def slot1 (s : Fin 44) (t : Fin 16) (h : p1 t=s) :
    Entry 8 MixedBatch73M0S02Cols.rows s 2 true :=
  C1.entry 8 MixedBatch73M0S02Cols.cols MixedBatch73M0S02Cols.distinct 0xcc (by decide) s t h
private def p2 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 38 else 38) else (if t.val<3 then 43 else 38)) else (if t.val<6 then (if t.val<5 then 43 else 38) else (if t.val<7 then 43 else 43))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 43 else 43) else (if t.val<11 then 38 else 43)) else (if t.val<14 then (if t.val<13 then 38 else 43) else (if t.val<15 then 38 else 38))))
def C2 : Image (b:=true) MixedVertex73M0S02.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p2
  tags := by decide
  fixed := by decide
def slot2 (s : Fin 44) (t : Fin 16) (h : p2 t=s) :
    Entry 8 MixedBatch73M0S02Cols.rows s 2 true :=
  C2.entry 8 MixedBatch73M0S02Cols.cols MixedBatch73M0S02Cols.distinct 0x55 (by decide) s t h
private def p3 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 38 else 43) else (if t.val<3 then 43 else 38)) else (if t.val<6 then (if t.val<5 then 38 else 43) else (if t.val<7 then 38 else 43))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 43 else 38) else (if t.val<11 then 43 else 38)) else (if t.val<14 then (if t.val<13 then 38 else 43) else (if t.val<15 then 43 else 38))))
def C3 : Image (b:=true) MixedVertex73M0S02.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p3
  tags := by decide
  fixed := by decide
def slot3 (s : Fin 44) (t : Fin 16) (h : p3 t=s) :
    Entry 8 MixedBatch73M0S02Cols.rows s 2 true :=
  C3.entry 8 MixedBatch73M0S02Cols.cols MixedBatch73M0S02Cols.distinct 0xaa (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S02R2P0002
