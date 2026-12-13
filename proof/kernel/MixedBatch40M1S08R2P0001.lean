import MixedBatch40M1S08Cols
import MixedFan40T05Sep
import MixedFan40T06Sep
namespace SquareHex.MixedMoves.MixedBatch40M1S08R2P0001
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 16) : Fin 30 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 14 else 14) else (if t.val<3 then 22 else 15)) else (if t.val<6 then (if t.val<5 then 22 else 15) else (if t.val<7 then 22 else 23))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 22 else 23) else (if t.val<11 then 14 else 23)) else (if t.val<14 then (if t.val<13 then 14 else 23) else (if t.val<15 then 15 else 15))))
def C0 : Image (b:=false) MixedVertex40M1S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan40T05.atlas
  bank := MixedFan40T05Sep.bank
  physical := MixedFan40T05.checked
  separate := MixedFan40T05Sep.separated
  back := by decide
  held := rfl
  image := p0
  tags := by decide
  fixed := by decide
def slot0 (s : Fin 30) (t : Fin 16) (h : p0 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 2 false :=
  C0.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x11 (by decide) s t h
private def p1 (t : Fin 16) : Fin 30 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 14 else 14) else (if t.val<3 then 22 else 15)) else (if t.val<6 then (if t.val<5 then 22 else 15) else (if t.val<7 then 27 else 23))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 27 else 23) else (if t.val<11 then 16 else 26)) else (if t.val<14 then (if t.val<13 then 16 else 26) else (if t.val<15 then 17 else 17))))
def C1 : Image (b:=false) MixedVertex40M1S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan40T05.atlas
  bank := MixedFan40T05Sep.bank
  physical := MixedFan40T05.checked
  separate := MixedFan40T05Sep.separated
  back := by decide
  held := rfl
  image := p1
  tags := by decide
  fixed := by decide
def slot1 (s : Fin 30) (t : Fin 16) (h : p1 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 2 false :=
  C1.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x22 (by decide) s t h
private def p2 (t : Fin 16) : Fin 30 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 14 else 16) else (if t.val<3 then 22 else 15)) else (if t.val<6 then (if t.val<5 then 27 else 17) else (if t.val<7 then 22 else 23))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 27 else 26) else (if t.val<11 then 14 else 23)) else (if t.val<14 then (if t.val<13 then 16 else 26) else (if t.val<15 then 15 else 17))))
def C2 : Image (b:=false) MixedVertex40M1S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan40T05.atlas
  bank := MixedFan40T05Sep.bank
  physical := MixedFan40T05.checked
  separate := MixedFan40T05Sep.separated
  back := by decide
  held := rfl
  image := p2
  tags := by decide
  fixed := by decide
def slot2 (s : Fin 30) (t : Fin 16) (h : p2 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 2 false :=
  C2.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x44 (by decide) s t h
private def p3 (t : Fin 16) : Fin 30 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 14 else 16) else (if t.val<3 then 22 else 15)) else (if t.val<6 then (if t.val<5 then 27 else 17) else (if t.val<7 then 27 else 23))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 22 else 26) else (if t.val<11 then 16 else 26)) else (if t.val<14 then (if t.val<13 then 14 else 23) else (if t.val<15 then 17 else 15))))
def C3 : Image (b:=false) MixedVertex40M1S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan40T05.atlas
  bank := MixedFan40T05Sep.bank
  physical := MixedFan40T05.checked
  separate := MixedFan40T05Sep.separated
  back := by decide
  held := rfl
  image := p3
  tags := by decide
  fixed := by decide
def slot3 (s : Fin 30) (t : Fin 16) (h : p3 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 2 false :=
  C3.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x88 (by decide) s t h
private def p4 (t : Fin 16) : Fin 30 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 16 else 16) else (if t.val<3 then 27 else 17)) else (if t.val<6 then (if t.val<5 then 27 else 17) else (if t.val<7 then 27 else 26))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 27 else 26) else (if t.val<11 then 16 else 26)) else (if t.val<14 then (if t.val<13 then 16 else 26) else (if t.val<15 then 17 else 17))))
def C4 : Image (b:=false) MixedVertex40M1S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan40T05.atlas
  bank := MixedFan40T05Sep.bank
  physical := MixedFan40T05.checked
  separate := MixedFan40T05Sep.separated
  back := by decide
  held := rfl
  image := p4
  tags := by decide
  fixed := by decide
def slot4 (s : Fin 30) (t : Fin 16) (h : p4 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 2 false :=
  C4.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x11 (by decide) s t h
private def p5 (t : Fin 24) : Fin 30 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 18 else (if t.val<2 then 18 else 19)) else (if t.val<4 then 19 else (if t.val<5 then 19 else 19))) else (if t.val<9 then (if t.val<7 then 19 else (if t.val<8 then 18 else 19)) else (if t.val<10 then 18 else (if t.val<11 then 18 else 18)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 18 else (if t.val<14 then 18 else 18)) else (if t.val<16 then 19 else (if t.val<17 then 18 else 19))) else (if t.val<21 then (if t.val<19 then 19 else (if t.val<20 then 19 else 19)) else (if t.val<22 then 19 else (if t.val<23 then 18 else 18)))))
def C5 : Image (b:=false) MixedVertex40M1S08.base 2 where
  size := 24
  width := _
  atlas := MixedFan40T06.atlas
  bank := MixedFan40T06Sep.bank
  physical := MixedFan40T06.checked
  separate := MixedFan40T06Sep.separated
  back := by decide
  held := rfl
  image := p5
  tags := by decide
  fixed := by decide
def slot5 (s : Fin 30) (t : Fin 24) (h : p5 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 2 false :=
  C5.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x33 (by decide) s t h
private def p6 (t : Fin 24) : Fin 30 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 18 else (if t.val<2 then 19 else 19)) else (if t.val<4 then 19 else (if t.val<5 then 18 else 18))) else (if t.val<9 then (if t.val<7 then 18 else (if t.val<8 then 18 else 19)) else (if t.val<10 then 19 else (if t.val<11 then 19 else 19)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 18 else (if t.val<14 then 18 else 18)) else (if t.val<16 then 18 else (if t.val<17 then 19 else 19))) else (if t.val<21 then (if t.val<19 then 19 else (if t.val<20 then 19 else 18)) else (if t.val<22 then 18 else (if t.val<23 then 18 else 19)))))
def C6 : Image (b:=false) MixedVertex40M1S08.base 2 where
  size := 24
  width := _
  atlas := MixedFan40T06.atlas
  bank := MixedFan40T06Sep.bank
  physical := MixedFan40T06.checked
  separate := MixedFan40T06Sep.separated
  back := by decide
  held := rfl
  image := p6
  tags := by decide
  fixed := by decide
def slot6 (s : Fin 30) (t : Fin 24) (h : p6 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 2 false :=
  C6.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0xcc (by decide) s t h
private def p7 (t : Fin 24) : Fin 30 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 24 else (if t.val<2 then 24 else 24)) else (if t.val<4 then 25 else (if t.val<5 then 24 else 25))) else (if t.val<9 then (if t.val<7 then 24 else (if t.val<8 then 25 else 24)) else (if t.val<10 then 25 else (if t.val<11 then 24 else 25)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 24 else (if t.val<14 then 25 else 24)) else (if t.val<16 then 25 else (if t.val<17 then 24 else 25))) else (if t.val<21 then (if t.val<19 then 24 else (if t.val<20 then 25 else 24)) else (if t.val<22 then 25 else (if t.val<23 then 25 else 25)))))
def C7 : Image (b:=false) MixedVertex40M1S08.base 2 where
  size := 24
  width := _
  atlas := MixedFan40T06.atlas
  bank := MixedFan40T06Sep.bank
  physical := MixedFan40T06.checked
  separate := MixedFan40T06Sep.separated
  back := by decide
  held := rfl
  image := p7
  tags := by decide
  fixed := by decide
def slot7 (s : Fin 30) (t : Fin 24) (h : p7 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 2 false :=
  C7.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x55 (by decide) s t h
private def p8 (t : Fin 24) : Fin 30 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 24 else (if t.val<2 then 25 else 24)) else (if t.val<4 then 25 else (if t.val<5 then 25 else 24))) else (if t.val<9 then (if t.val<7 then 25 else (if t.val<8 then 25 else 24)) else (if t.val<10 then 24 else (if t.val<11 then 25 else 24)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 24 else (if t.val<14 then 25 else 24)) else (if t.val<16 then 24 else (if t.val<17 then 25 else 25))) else (if t.val<21 then (if t.val<19 then 24 else (if t.val<20 then 25 else 25)) else (if t.val<22 then 24 else (if t.val<23 then 25 else 24)))))
def C8 : Image (b:=false) MixedVertex40M1S08.base 2 where
  size := 24
  width := _
  atlas := MixedFan40T06.atlas
  bank := MixedFan40T06Sep.bank
  physical := MixedFan40T06.checked
  separate := MixedFan40T06Sep.separated
  back := by decide
  held := rfl
  image := p8
  tags := by decide
  fixed := by decide
def slot8 (s : Fin 30) (t : Fin 24) (h : p8 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 2 false :=
  C8.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0xaa (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch40M1S08R2P0001
