import MixedBatch73M0S07Cols
import MixedFan73T07Sep
import MixedFan73T08Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S07R2P0003
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 22 else 23) else (if t.val<3 then 8 else 23)) else (if t.val<6 then (if t.val<5 then 9 else 22) else (if t.val<7 then 78 else 9))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 79 else 8) else (if t.val<11 then 64 else 79)) else (if t.val<14 then (if t.val<13 then 65 else 78) else (if t.val<15 then 65 else 64))))
def C0 : Image (b:=true) MixedVertex73M0S07.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T08.atlas
  bank := MixedFan73T08Sep.bank
  physical := MixedFan73T08.checked
  separate := MixedFan73T08Sep.separated
  back := by decide
  held := rfl
  image := p0
  tags := by decide
  fixed := by decide
def slot0 (s : Fin 88) (t : Fin 16) (h : p0 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C0.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x3c00000000000000 (by decide) s t h
private def p1 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 22 else 64) else (if t.val<3 then 8 else 23)) else (if t.val<6 then (if t.val<5 then 78 else 65) else (if t.val<7 then 78 else 9))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 8 else 79) else (if t.val<11 then 64 else 79)) else (if t.val<14 then (if t.val<13 then 22 else 9) else (if t.val<15 then 65 else 23))))
def C1 : Image (b:=true) MixedVertex73M0S07.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T08.atlas
  bank := MixedFan73T08Sep.bank
  physical := MixedFan73T08.checked
  separate := MixedFan73T08Sep.separated
  back := by decide
  held := rfl
  image := p1
  tags := by decide
  fixed := by decide
def slot1 (s : Fin 88) (t : Fin 16) (h : p1 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C1.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x7c000000000000000 (by decide) s t h
private def p2 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 22 else 65) else (if t.val<3 then 8 else 23)) else (if t.val<6 then (if t.val<5 then 79 else 64) else (if t.val<7 then 78 else 9))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 9 else 78) else (if t.val<11 then 64 else 79)) else (if t.val<14 then (if t.val<13 then 23 else 8) else (if t.val<15 then 65 else 22))))
def C2 : Image (b:=true) MixedVertex73M0S07.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T08.atlas
  bank := MixedFan73T08Sep.bank
  physical := MixedFan73T08.checked
  separate := MixedFan73T08Sep.separated
  back := by decide
  held := rfl
  image := p2
  tags := by decide
  fixed := by decide
def slot2 (s : Fin 88) (t : Fin 16) (h : p2 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C2.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x780000000000000000 (by decide) s t h
private def p3 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 22 else 22) else (if t.val<3 then 8 else 23)) else (if t.val<6 then (if t.val<5 then 8 else 23) else (if t.val<7 then 79 else 9))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 79 else 9) else (if t.val<11 then 65 else 78)) else (if t.val<14 then (if t.val<13 then 65 else 78) else (if t.val<15 then 64 else 64))))
def C3 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot3 (s : Fin 88) (t : Fin 16) (h : p3 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C3.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xf800000000000000000 (by decide) s t h
private def p4 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 22 else 23) else (if t.val<3 then 8 else 23)) else (if t.val<6 then (if t.val<5 then 9 else 22) else (if t.val<7 then 79 else 9))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 78 else 8) else (if t.val<11 then 65 else 78)) else (if t.val<14 then (if t.val<13 then 64 else 79) else (if t.val<15 then 64 else 65))))
def C4 : Image (b:=true) MixedVertex73M0S07.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T08.atlas
  bank := MixedFan73T08Sep.bank
  physical := MixedFan73T08.checked
  separate := MixedFan73T08Sep.separated
  back := by decide
  held := rfl
  image := p4
  tags := by decide
  fixed := by decide
def slot4 (s : Fin 88) (t : Fin 16) (h : p4 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C4.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xf0000000000000000000 (by decide) s t h
private def p5 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 22 else 64) else (if t.val<3 then 8 else 23)) else (if t.val<6 then (if t.val<5 then 78 else 65) else (if t.val<7 then 79 else 9))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 9 else 79) else (if t.val<11 then 65 else 78)) else (if t.val<14 then (if t.val<13 then 23 else 8) else (if t.val<15 then 64 else 22))))
def C5 : Image (b:=true) MixedVertex73M0S07.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T08.atlas
  bank := MixedFan73T08Sep.bank
  physical := MixedFan73T08.checked
  separate := MixedFan73T08Sep.separated
  back := by decide
  held := rfl
  image := p5
  tags := by decide
  fixed := by decide
def slot5 (s : Fin 88) (t : Fin 16) (h : p5 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C5.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1f00000000000000000000 (by decide) s t h
private def p6 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 22 else 65) else (if t.val<3 then 8 else 23)) else (if t.val<6 then (if t.val<5 then 79 else 64) else (if t.val<7 then 79 else 9))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 8 else 78) else (if t.val<11 then 65 else 78)) else (if t.val<14 then (if t.val<13 then 22 else 9) else (if t.val<15 then 64 else 23))))
def C6 : Image (b:=true) MixedVertex73M0S07.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T08.atlas
  bank := MixedFan73T08Sep.bank
  physical := MixedFan73T08.checked
  separate := MixedFan73T08Sep.separated
  back := by decide
  held := rfl
  image := p6
  tags := by decide
  fixed := by decide
def slot6 (s : Fin 88) (t : Fin 16) (h : p6 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C6.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1e000000000000000000000 (by decide) s t h
private def p7 (t : Fin 24) : Fin 88 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 14 else (if t.val<2 then 14 else 24)) else (if t.val<4 then 15 else (if t.val<5 then 24 else 15))) else (if t.val<9 then (if t.val<7 then 24 else (if t.val<8 then 25 else 24)) else (if t.val<10 then 25 else (if t.val<11 then 14 else 25)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 14 else (if t.val<14 then 25 else 14)) else (if t.val<16 then 15 else (if t.val<17 then 14 else 15))) else (if t.val<21 then (if t.val<19 then 24 else (if t.val<20 then 15 else 24)) else (if t.val<22 then 15 else (if t.val<23 then 25 else 25)))))
def C7 : Image (b:=true) MixedVertex73M0S07.base 2 where
  size := 24
  width := _
  atlas := MixedFan73T07.atlas
  bank := MixedFan73T07Sep.bank
  physical := MixedFan73T07.checked
  separate := MixedFan73T07Sep.separated
  back := by decide
  held := rfl
  image := p7
  tags := by decide
  fixed := by decide
def slot7 (s : Fin 88) (t : Fin 24) (h : p7 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C7.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xf8003e000fe07f0007f (by decide) s t h
private def p8 (t : Fin 24) : Fin 88 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 14 else (if t.val<2 then 16 else 24)) else (if t.val<4 then 15 else (if t.val<5 then 26 else 17))) else (if t.val<9 then (if t.val<7 then 26 else (if t.val<8 then 25 else 24)) else (if t.val<10 then 27 else (if t.val<11 then 16 else 27)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 14 else (if t.val<14 then 25 else 14)) else (if t.val<16 then 17 else (if t.val<17 then 16 else 15))) else (if t.val<21 then (if t.val<19 then 24 else (if t.val<20 then 15 else 26)) else (if t.val<22 then 17 else (if t.val<23 then 25 else 27)))))
def C8 : Image (b:=true) MixedVertex73M0S07.base 2 where
  size := 24
  width := _
  atlas := MixedFan73T07.atlas
  bank := MixedFan73T07Sep.bank
  physical := MixedFan73T07.checked
  separate := MixedFan73T07Sep.separated
  back := by decide
  held := rfl
  image := p8
  tags := by decide
  fixed := by decide
def slot8 (s : Fin 88) (t : Fin 24) (h : p8 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C8.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xf0003c000f01f8000780 (by decide) s t h
private def p9 (t : Fin 24) : Fin 88 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 14 else (if t.val<2 then 71 else 24)) else (if t.val<4 then 15 else (if t.val<5 then 61 else 70))) else (if t.val<9 then (if t.val<7 then 61 else (if t.val<8 then 25 else 24)) else (if t.val<10 then 60 else (if t.val<11 then 71 else 60)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 14 else (if t.val<14 then 25 else 14)) else (if t.val<16 then 70 else (if t.val<17 then 71 else 15))) else (if t.val<21 then (if t.val<19 then 24 else (if t.val<20 then 15 else 61)) else (if t.val<22 then 70 else (if t.val<23 then 25 else 60)))))
def C9 : Image (b:=true) MixedVertex73M0S07.base 2 where
  size := 24
  width := _
  atlas := MixedFan73T07.atlas
  bank := MixedFan73T07Sep.bank
  physical := MixedFan73T07.checked
  separate := MixedFan73T07Sep.separated
  back := by decide
  held := rfl
  image := p9
  tags := by decide
  fixed := by decide
def slot9 (s : Fin 88) (t : Fin 24) (h : p9 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C9.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1f0007c001f0000000f800 (by decide) s t h
private def p10 (t : Fin 24) : Fin 88 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 14 else (if t.val<2 then 73 else 24)) else (if t.val<4 then 15 else (if t.val<5 then 63 else 72))) else (if t.val<9 then (if t.val<7 then 63 else (if t.val<8 then 25 else 24)) else (if t.val<10 then 62 else (if t.val<11 then 73 else 62)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 14 else (if t.val<14 then 25 else 14)) else (if t.val<16 then 72 else (if t.val<17 then 73 else 15))) else (if t.val<21 then (if t.val<19 then 24 else (if t.val<20 then 15 else 63)) else (if t.val<22 then 72 else (if t.val<23 then 25 else 62)))))
def C10 : Image (b:=true) MixedVertex73M0S07.base 2 where
  size := 24
  width := _
  atlas := MixedFan73T07.atlas
  bank := MixedFan73T07Sep.bank
  physical := MixedFan73T07.checked
  separate := MixedFan73T07Sep.separated
  back := by decide
  held := rfl
  image := p10
  tags := by decide
  fixed := by decide
def slot10 (s : Fin 88) (t : Fin 24) (h : p10 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C10.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1e00078001e0000000f0000 (by decide) s t h
private def p11 (t : Fin 24) : Fin 88 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 16 else (if t.val<2 then 16 else 26)) else (if t.val<4 then 17 else (if t.val<5 then 26 else 17))) else (if t.val<9 then (if t.val<7 then 26 else (if t.val<8 then 27 else 26)) else (if t.val<10 then 27 else (if t.val<11 then 16 else 27)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 16 else (if t.val<14 then 27 else 16)) else (if t.val<16 then 17 else (if t.val<17 then 16 else 17))) else (if t.val<21 then (if t.val<19 then 26 else (if t.val<20 then 17 else 26)) else (if t.val<22 then 17 else (if t.val<23 then 27 else 27)))))
def C11 : Image (b:=true) MixedVertex73M0S07.base 2 where
  size := 24
  width := _
  atlas := MixedFan73T07.atlas
  bank := MixedFan73T07Sep.bank
  physical := MixedFan73T07.checked
  separate := MixedFan73T07Sep.separated
  back := by decide
  held := rfl
  image := p11
  tags := by decide
  fixed := by decide
def slot11 (s : Fin 88) (t : Fin 24) (h : p11 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C11.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xf8003e000fe07f0007f (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S07R2P0003
