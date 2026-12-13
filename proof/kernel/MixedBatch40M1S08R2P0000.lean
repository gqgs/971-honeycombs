import MixedBatch40M1S08Cols
import MixedFan40T05Sep
import MixedFan40T06Sep
namespace SquareHex.MixedMoves.MixedBatch40M1S08R2P0000
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 24) : Fin 30 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 0 else (if t.val<2 then 0 else 5)) else (if t.val<4 then 0 else (if t.val<5 then 5 else 0))) else (if t.val<9 then (if t.val<7 then 5 else (if t.val<8 then 5 else 5)) else (if t.val<10 then 5 else (if t.val<11 then 0 else 5)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 0 else (if t.val<14 then 5 else 0)) else (if t.val<16 then 0 else (if t.val<17 then 0 else 0))) else (if t.val<21 then (if t.val<19 then 5 else (if t.val<20 then 0 else 5)) else (if t.val<22 then 0 else (if t.val<23 then 5 else 5)))))
def C0 : Image (b:=false) MixedVertex40M1S08.base 2 where
  size := 24
  width := _
  atlas := MixedFan40T06.atlas
  bank := MixedFan40T06Sep.bank
  physical := MixedFan40T06.checked
  separate := MixedFan40T06Sep.separated
  back := by decide
  held := rfl
  image := p0
  tags := by decide
  fixed := by decide
def slot0 (s : Fin 30) (t : Fin 24) (h : p0 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 2 false :=
  C0.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0xf (by decide) s t h
private def p1 (t : Fin 24) : Fin 30 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 0 else (if t.val<2 then 5 else 5)) else (if t.val<4 then 0 else (if t.val<5 then 0 else 5))) else (if t.val<9 then (if t.val<7 then 0 else (if t.val<8 then 5 else 5)) else (if t.val<10 then 0 else (if t.val<11 then 5 else 0)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 0 else (if t.val<14 then 5 else 0)) else (if t.val<16 then 5 else (if t.val<17 then 5 else 0))) else (if t.val<21 then (if t.val<19 then 5 else (if t.val<20 then 0 else 0)) else (if t.val<22 then 5 else (if t.val<23 then 5 else 0)))))
def C1 : Image (b:=false) MixedVertex40M1S08.base 2 where
  size := 24
  width := _
  atlas := MixedFan40T06.atlas
  bank := MixedFan40T06Sep.bank
  physical := MixedFan40T06.checked
  separate := MixedFan40T06Sep.separated
  back := by decide
  held := rfl
  image := p1
  tags := by decide
  fixed := by decide
def slot1 (s : Fin 30) (t : Fin 24) (h : p1 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 2 false :=
  C1.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0xf0 (by decide) s t h
private def p2 (t : Fin 16) : Fin 30 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 2 else 2) else (if t.val<3 then 11 else 1)) else (if t.val<6 then (if t.val<5 then 11 else 1) else (if t.val<7 then 11 else 10))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 11 else 10) else (if t.val<11 then 2 else 10)) else (if t.val<14 then (if t.val<13 then 2 else 10) else (if t.val<15 then 1 else 1))))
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
  C2.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x3 (by decide) s t h
private def p3 (t : Fin 16) : Fin 30 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 2 else 2) else (if t.val<3 then 11 else 1)) else (if t.val<6 then (if t.val<5 then 11 else 1) else (if t.val<7 then 13 else 10))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 13 else 10) else (if t.val<11 then 7 else 12)) else (if t.val<14 then (if t.val<13 then 7 else 12) else (if t.val<15 then 6 else 6))))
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
  C3.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0xc (by decide) s t h
private def p4 (t : Fin 16) : Fin 30 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 2 else 7) else (if t.val<3 then 11 else 1)) else (if t.val<6 then (if t.val<5 then 13 else 6) else (if t.val<7 then 11 else 10))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 13 else 12) else (if t.val<11 then 2 else 10)) else (if t.val<14 then (if t.val<13 then 7 else 12) else (if t.val<15 then 1 else 6))))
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
  C4.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x30 (by decide) s t h
private def p5 (t : Fin 16) : Fin 30 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 2 else 7) else (if t.val<3 then 11 else 1)) else (if t.val<6 then (if t.val<5 then 13 else 6) else (if t.val<7 then 13 else 10))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 11 else 12) else (if t.val<11 then 7 else 12)) else (if t.val<14 then (if t.val<13 then 2 else 10) else (if t.val<15 then 6 else 1))))
def C5 : Image (b:=false) MixedVertex40M1S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan40T05.atlas
  bank := MixedFan40T05Sep.bank
  physical := MixedFan40T05.checked
  separate := MixedFan40T05Sep.separated
  back := by decide
  held := rfl
  image := p5
  tags := by decide
  fixed := by decide
def slot5 (s : Fin 30) (t : Fin 16) (h : p5 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 2 false :=
  C5.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0xc0 (by decide) s t h
private def p6 (t : Fin 16) : Fin 30 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 29) else (if t.val<3 then 3 else 28)) else (if t.val<6 then (if t.val<5 then 3 else 28) else (if t.val<7 then 3 else 4))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 3 else 4) else (if t.val<11 then 29 else 4)) else (if t.val<14 then (if t.val<13 then 29 else 4) else (if t.val<15 then 28 else 28))))
def C6 : Image (b:=false) MixedVertex40M1S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan40T05.atlas
  bank := MixedFan40T05Sep.bank
  physical := MixedFan40T05.checked
  separate := MixedFan40T05Sep.separated
  back := by decide
  held := rfl
  image := p6
  tags := by decide
  fixed := by decide
def slot6 (s : Fin 30) (t : Fin 16) (h : p6 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 2 false :=
  C6.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x5 (by decide) s t h
private def p7 (t : Fin 16) : Fin 30 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 20) else (if t.val<3 then 3 else 28)) else (if t.val<6 then (if t.val<5 then 8 else 21) else (if t.val<7 then 3 else 4))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 8 else 9) else (if t.val<11 then 29 else 4)) else (if t.val<14 then (if t.val<13 then 20 else 9) else (if t.val<15 then 28 else 21))))
def C7 : Image (b:=false) MixedVertex40M1S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan40T05.atlas
  bank := MixedFan40T05Sep.bank
  physical := MixedFan40T05.checked
  separate := MixedFan40T05Sep.separated
  back := by decide
  held := rfl
  image := p7
  tags := by decide
  fixed := by decide
def slot7 (s : Fin 30) (t : Fin 16) (h : p7 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 2 false :=
  C7.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0xa (by decide) s t h
private def p8 (t : Fin 16) : Fin 30 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 29) else (if t.val<3 then 3 else 28)) else (if t.val<6 then (if t.val<5 then 3 else 28) else (if t.val<7 then 8 else 4))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 8 else 4) else (if t.val<11 then 20 else 9)) else (if t.val<14 then (if t.val<13 then 20 else 9) else (if t.val<15 then 21 else 21))))
def C8 : Image (b:=false) MixedVertex40M1S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan40T05.atlas
  bank := MixedFan40T05Sep.bank
  physical := MixedFan40T05.checked
  separate := MixedFan40T05Sep.separated
  back := by decide
  held := rfl
  image := p8
  tags := by decide
  fixed := by decide
def slot8 (s : Fin 30) (t : Fin 16) (h : p8 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 2 false :=
  C8.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x50 (by decide) s t h
private def p9 (t : Fin 16) : Fin 30 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 20) else (if t.val<3 then 3 else 28)) else (if t.val<6 then (if t.val<5 then 8 else 21) else (if t.val<7 then 8 else 4))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 3 else 9) else (if t.val<11 then 20 else 9)) else (if t.val<14 then (if t.val<13 then 29 else 4) else (if t.val<15 then 21 else 28))))
def C9 : Image (b:=false) MixedVertex40M1S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan40T05.atlas
  bank := MixedFan40T05Sep.bank
  physical := MixedFan40T05.checked
  separate := MixedFan40T05Sep.separated
  back := by decide
  held := rfl
  image := p9
  tags := by decide
  fixed := by decide
def slot9 (s : Fin 30) (t : Fin 16) (h : p9 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 2 false :=
  C9.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0xa0 (by decide) s t h
private def p10 (t : Fin 16) : Fin 30 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 7 else 7) else (if t.val<3 then 13 else 6)) else (if t.val<6 then (if t.val<5 then 13 else 6) else (if t.val<7 then 13 else 12))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 13 else 12) else (if t.val<11 then 7 else 12)) else (if t.val<14 then (if t.val<13 then 7 else 12) else (if t.val<15 then 6 else 6))))
def C10 : Image (b:=false) MixedVertex40M1S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan40T05.atlas
  bank := MixedFan40T05Sep.bank
  physical := MixedFan40T05.checked
  separate := MixedFan40T05Sep.separated
  back := by decide
  held := rfl
  image := p10
  tags := by decide
  fixed := by decide
def slot10 (s : Fin 30) (t : Fin 16) (h : p10 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 2 false :=
  C10.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x3 (by decide) s t h
private def p11 (t : Fin 16) : Fin 30 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 20 else 20) else (if t.val<3 then 8 else 21)) else (if t.val<6 then (if t.val<5 then 8 else 21) else (if t.val<7 then 8 else 9))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 8 else 9) else (if t.val<11 then 20 else 9)) else (if t.val<14 then (if t.val<13 then 20 else 9) else (if t.val<15 then 21 else 21))))
def C11 : Image (b:=false) MixedVertex40M1S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan40T05.atlas
  bank := MixedFan40T05Sep.bank
  physical := MixedFan40T05.checked
  separate := MixedFan40T05Sep.separated
  back := by decide
  held := rfl
  image := p11
  tags := by decide
  fixed := by decide
def slot11 (s : Fin 30) (t : Fin 16) (h : p11 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 2 false :=
  C11.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x5 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch40M1S08R2P0000
