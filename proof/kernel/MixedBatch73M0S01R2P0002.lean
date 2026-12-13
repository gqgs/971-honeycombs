import MixedBatch73M0S01Cols
import MixedFan73T05Sep
import MixedFan73T06Sep
import MixedFan73T07Sep
import MixedFan73T08Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S01R2P0002
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 28 else 28) else (if t.val<3 then 23 else 29)) else (if t.val<6 then (if t.val<5 then 23 else 29) else (if t.val<7 then 23 else 24))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 23 else 24) else (if t.val<11 then 28 else 24)) else (if t.val<14 then (if t.val<13 then 28 else 24) else (if t.val<15 then 29 else 29))))
def C0 : Image (b:=true) MixedVertex73M0S01.base 2 where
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
def slot0 (s : Fin 44) (t : Fin 16) (h : p0 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 2 true :=
  C0.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0x11 (by decide) s t h
private def p1 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 33 else 33) else (if t.val<3 then 25 else 34)) else (if t.val<6 then (if t.val<5 then 25 else 34) else (if t.val<7 then 25 else 26))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 25 else 26) else (if t.val<11 then 33 else 26)) else (if t.val<14 then (if t.val<13 then 33 else 26) else (if t.val<15 then 34 else 34))))
def C1 : Image (b:=true) MixedVertex73M0S01.base 2 where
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
def slot1 (s : Fin 44) (t : Fin 16) (h : p1 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 2 true :=
  C1.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0x11 (by decide) s t h
private def p2 (t : Fin 24) : Fin 44 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 30 else (if t.val<2 then 30 else 35)) else (if t.val<4 then 31 else (if t.val<5 then 35 else 31))) else (if t.val<9 then (if t.val<7 then 35 else (if t.val<8 then 36 else 35)) else (if t.val<10 then 36 else (if t.val<11 then 30 else 36)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 30 else (if t.val<14 then 36 else 30)) else (if t.val<16 then 31 else (if t.val<17 then 30 else 31))) else (if t.val<21 then (if t.val<19 then 35 else (if t.val<20 then 31 else 35)) else (if t.val<22 then 31 else (if t.val<23 then 36 else 36)))))
def C2 : Image (b:=true) MixedVertex73M0S01.base 2 where
  size := 24
  width := _
  atlas := MixedFan73T07.atlas
  bank := MixedFan73T07Sep.bank
  physical := MixedFan73T07.checked
  separate := MixedFan73T07Sep.separated
  back := by decide
  held := rfl
  image := p2
  tags := by decide
  fixed := by decide
def slot2 (s : Fin 44) (t : Fin 24) (h : p2 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 2 true :=
  C2.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0x33 (by decide) s t h
private def p3 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 32 else 32) else (if t.val<3 then 39 else 32)) else (if t.val<6 then (if t.val<5 then 39 else 32) else (if t.val<7 then 39 else 39))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 39 else 39) else (if t.val<11 then 32 else 39)) else (if t.val<14 then (if t.val<13 then 32 else 39) else (if t.val<15 then 32 else 32))))
def C3 : Image (b:=true) MixedVertex73M0S01.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T08.atlas
  bank := MixedFan73T08Sep.bank
  physical := MixedFan73T08.checked
  separate := MixedFan73T08Sep.separated
  back := by decide
  held := rfl
  image := p3
  tags := by decide
  fixed := by decide
def slot3 (s : Fin 44) (t : Fin 16) (h : p3 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 2 true :=
  C3.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0x3 (by decide) s t h
private def p4 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 38 else 38) else (if t.val<3 then 41 else 37)) else (if t.val<6 then (if t.val<5 then 41 else 37) else (if t.val<7 then 41 else 40))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 41 else 40) else (if t.val<11 then 38 else 40)) else (if t.val<14 then (if t.val<13 then 38 else 40) else (if t.val<15 then 37 else 37))))
def C4 : Image (b:=true) MixedVertex73M0S01.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T06.atlas
  bank := MixedFan73T06Sep.bank
  physical := MixedFan73T06.checked
  separate := MixedFan73T06Sep.separated
  back := by decide
  held := rfl
  image := p4
  tags := by decide
  fixed := by decide
def slot4 (s : Fin 44) (t : Fin 16) (h : p4 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 2 true :=
  C4.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0x3 (by decide) s t h
private def p5 (t : Fin 16) : Fin 44 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 42 else 42) else (if t.val<3 then 42 else 43)) else (if t.val<6 then (if t.val<5 then 42 else 43) else (if t.val<7 then 42 else 43))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 42 else 43) else (if t.val<11 then 42 else 43)) else (if t.val<14 then (if t.val<13 then 42 else 43) else (if t.val<15 then 43 else 43))))
def C5 : Image (b:=true) MixedVertex73M0S01.base 2 where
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
def slot5 (s : Fin 44) (t : Fin 16) (h : p5 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 2 true :=
  C5.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0xf (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S01R2P0002
