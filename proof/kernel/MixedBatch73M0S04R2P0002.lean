import MixedBatch73M0S04Cols
import MixedFan73T05Sep
import MixedFan73T06Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S04R2P0002
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 16) : Fin 66 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 46 else 46) else (if t.val<3 then 59 else 45)) else (if t.val<6 then (if t.val<5 then 59 else 45) else (if t.val<7 then 59 else 58))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 59 else 58) else (if t.val<11 then 46 else 58)) else (if t.val<14 then (if t.val<13 then 46 else 58) else (if t.val<15 then 45 else 45))))
def C0 : Image (b:=true) MixedVertex73M0S04.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T06.atlas
  bank := MixedFan73T06Sep.bank
  physical := MixedFan73T06.checked
  separate := MixedFan73T06Sep.separated
  back := by decide
  held := rfl
  image := p0
  tags := by decide
  fixed := by decide
def slot0 (s : Fin 66) (t : Fin 16) (h : p0 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C0.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x1 (by decide) s t h
private def p1 (t : Fin 16) : Fin 66 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 46 else 48) else (if t.val<3 then 59 else 45)) else (if t.val<6 then (if t.val<5 then 64 else 47) else (if t.val<7 then 59 else 58))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 64 else 63) else (if t.val<11 then 46 else 58)) else (if t.val<14 then (if t.val<13 then 48 else 63) else (if t.val<15 then 45 else 47))))
def C1 : Image (b:=true) MixedVertex73M0S04.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T06.atlas
  bank := MixedFan73T06Sep.bank
  physical := MixedFan73T06.checked
  separate := MixedFan73T06Sep.separated
  back := by decide
  held := rfl
  image := p1
  tags := by decide
  fixed := by decide
def slot1 (s : Fin 66) (t : Fin 16) (h : p1 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C1.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0xc (by decide) s t h
private def p2 (t : Fin 16) : Fin 66 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 48 else 48) else (if t.val<3 then 64 else 47)) else (if t.val<6 then (if t.val<5 then 64 else 47) else (if t.val<7 then 64 else 63))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 64 else 63) else (if t.val<11 then 48 else 63)) else (if t.val<14 then (if t.val<13 then 48 else 63) else (if t.val<15 then 47 else 47))))
def C2 : Image (b:=true) MixedVertex73M0S04.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T06.atlas
  bank := MixedFan73T06Sep.bank
  physical := MixedFan73T06.checked
  separate := MixedFan73T06Sep.separated
  back := by decide
  held := rfl
  image := p2
  tags := by decide
  fixed := by decide
def slot2 (s : Fin 66) (t : Fin 16) (h : p2 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C2.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x3 (by decide) s t h
private def p3 (t : Fin 16) : Fin 66 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 49 else 49) else (if t.val<3 then 49 else 50)) else (if t.val<6 then (if t.val<5 then 49 else 50) else (if t.val<7 then 49 else 50))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 49 else 50) else (if t.val<11 then 49 else 50)) else (if t.val<14 then (if t.val<13 then 49 else 50) else (if t.val<15 then 50 else 50))))
def C3 : Image (b:=true) MixedVertex73M0S04.base 2 where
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
def slot3 (s : Fin 66) (t : Fin 16) (h : p3 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C3.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x3 (by decide) s t h
private def p4 (t : Fin 16) : Fin 66 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 49 else 50) else (if t.val<3 then 49 else 50)) else (if t.val<6 then (if t.val<5 then 50 else 49) else (if t.val<7 then 50 else 50))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 49 else 49) else (if t.val<11 then 50 else 49)) else (if t.val<14 then (if t.val<13 then 49 else 50) else (if t.val<15 then 49 else 50))))
def C4 : Image (b:=true) MixedVertex73M0S04.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p4
  tags := by decide
  fixed := by decide
def slot4 (s : Fin 66) (t : Fin 16) (h : p4 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C4.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0xc (by decide) s t h
private def p5 (t : Fin 16) : Fin 66 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 55 else 55) else (if t.val<3 then 60 else 55)) else (if t.val<6 then (if t.val<5 then 60 else 55) else (if t.val<7 then 60 else 60))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 60 else 60) else (if t.val<11 then 55 else 60)) else (if t.val<14 then (if t.val<13 then 55 else 60) else (if t.val<15 then 55 else 55))))
def C5 : Image (b:=true) MixedVertex73M0S04.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p5
  tags := by decide
  fixed := by decide
def slot5 (s : Fin 66) (t : Fin 16) (h : p5 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C5.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0xd (by decide) s t h
private def p6 (t : Fin 16) : Fin 66 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 55 else 60) else (if t.val<3 then 60 else 55)) else (if t.val<6 then (if t.val<5 then 55 else 60) else (if t.val<7 then 55 else 60))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 60 else 55) else (if t.val<11 then 60 else 55)) else (if t.val<14 then (if t.val<13 then 55 else 60) else (if t.val<15 then 60 else 55))))
def C6 : Image (b:=true) MixedVertex73M0S04.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p6
  tags := by decide
  fixed := by decide
def slot6 (s : Fin 66) (t : Fin 16) (h : p6 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C6.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x2 (by decide) s t h
private def p7 (t : Fin 16) : Fin 66 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 65 else 65) else (if t.val<3 then 65 else 65)) else (if t.val<6 then (if t.val<5 then 65 else 65) else (if t.val<7 then 65 else 65))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 65 else 65) else (if t.val<11 then 65 else 65)) else (if t.val<14 then (if t.val<13 then 65 else 65) else (if t.val<15 then 65 else 65))))
def C7 : Image (b:=true) MixedVertex73M0S04.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p7
  tags := by decide
  fixed := by decide
def slot7 (s : Fin 66) (t : Fin 16) (h : p7 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C7.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0xf (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S04R2P0002
