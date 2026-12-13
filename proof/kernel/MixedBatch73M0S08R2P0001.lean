import MixedBatch73M0S08Cols
import MixedFan73T05Sep
import MixedFan73T06Sep
import MixedFan73T08Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S08R2P0001
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 17) else (if t.val<3 then 2 else 16)) else (if t.val<6 then (if t.val<5 then 9 else 18) else (if t.val<7 then 119 else 3))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 125 else 10) else (if t.val<11 then 108 else 118)) else (if t.val<14 then (if t.val<13 then 110 else 124) else (if t.val<15 then 107 else 109))))
def C0 : Image (b:=true) MixedVertex73M0S08.base 2 where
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
def slot0 (s : Fin 132) (t : Fin 16) (h : p0 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C0.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x1800060000018600000000000000000000000000000 (by decide) s t h
private def p1 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 26) else (if t.val<3 then 2 else 16)) else (if t.val<6 then (if t.val<5 then 62 else 25) else (if t.val<7 then 119 else 3))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 69 else 61) else (if t.val<11 then 108 else 118)) else (if t.val<14 then (if t.val<13 then 101 else 70) else (if t.val<15 then 107 else 102))))
def C1 : Image (b:=true) MixedVertex73M0S08.base 2 where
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
def slot1 (s : Fin 132) (t : Fin 16) (h : p1 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C1.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x200082000080a00020800000000000000000000000000000 (by decide) s t h
private def p2 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 101) else (if t.val<3 then 2 else 16)) else (if t.val<6 then (if t.val<5 then 69 else 102) else (if t.val<7 then 119 else 3))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 62 else 70) else (if t.val<11 then 108 else 118)) else (if t.val<14 then (if t.val<13 then 26 else 61) else (if t.val<15 then 107 else 25))))
def C2 : Image (b:=true) MixedVertex73M0S08.base 2 where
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
def slot2 (s : Fin 132) (t : Fin 16) (h : p2 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C2.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x100044000100500041000000000000000000000000000000 (by decide) s t h
private def p3 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 108) else (if t.val<3 then 2 else 16)) else (if t.val<6 then (if t.val<5 then 119 else 107) else (if t.val<7 then 119 else 3))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 2 else 118) else (if t.val<11 then 108 else 118)) else (if t.val<14 then (if t.val<13 then 15 else 3) else (if t.val<15 then 107 else 16))))
def C3 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T06.atlas
  bank := MixedFan73T06Sep.bank
  physical := MixedFan73T06.checked
  separate := MixedFan73T06Sep.separated
  back := by decide
  held := rfl
  image := p3
  tags := by decide
  fixed := by decide
def slot3 (s : Fin 132) (t : Fin 16) (h : p3 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C3.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfff303ffc00000000000000000000000000000000000000 (by decide) s t h
private def p4 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 33 else 33) else (if t.val<3 then 4 else 33)) else (if t.val<6 then (if t.val<5 then 4 else 33) else (if t.val<7 then 4 else 4))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 4 else 4) else (if t.val<11 then 33 else 4)) else (if t.val<14 then (if t.val<13 then 33 else 4) else (if t.val<15 then 33 else 33))))
def C4 : Image (b:=true) MixedVertex73M0S08.base 2 where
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
def slot4 (s : Fin 132) (t : Fin 16) (h : p4 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C4.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfffffffffffff (by decide) s t h
private def p5 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 33 else 86) else (if t.val<3 then 4 else 33)) else (if t.val<6 then (if t.val<5 then 117 else 86) else (if t.val<7 then 4 else 4))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 117 else 117) else (if t.val<11 then 33 else 4)) else (if t.val<14 then (if t.val<13 then 86 else 117) else (if t.val<15 then 33 else 86))))
def C5 : Image (b:=true) MixedVertex73M0S08.base 2 where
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
def slot5 (s : Fin 132) (t : Fin 16) (h : p5 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C5.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfffffffffffff0000000000000 (by decide) s t h
private def p6 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 33 else 33) else (if t.val<3 then 4 else 33)) else (if t.val<6 then (if t.val<5 then 4 else 33) else (if t.val<7 then 117 else 4))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 117 else 4) else (if t.val<11 then 86 else 117)) else (if t.val<14 then (if t.val<13 then 86 else 117) else (if t.val<15 then 86 else 86))))
def C6 : Image (b:=true) MixedVertex73M0S08.base 2 where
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
def slot6 (s : Fin 132) (t : Fin 16) (h : p6 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C6.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfffffffffff00000000000000000000000000 (by decide) s t h
private def p7 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 33 else 86) else (if t.val<3 then 4 else 33)) else (if t.val<6 then (if t.val<5 then 117 else 86) else (if t.val<7 then 117 else 4))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 4 else 117) else (if t.val<11 then 86 else 117)) else (if t.val<14 then (if t.val<13 then 33 else 4) else (if t.val<15 then 86 else 33))))
def C7 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T08.atlas
  bank := MixedFan73T08Sep.bank
  physical := MixedFan73T08.checked
  separate := MixedFan73T08Sep.separated
  back := by decide
  held := rfl
  image := p7
  tags := by decide
  fixed := by decide
def slot7 (s : Fin 132) (t : Fin 16) (h : p7 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C7.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3ffffffffff0000000000000000000000000000000000000 (by decide) s t h
private def p8 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 7 else 7) else (if t.val<3 then 7 else 8)) else (if t.val<6 then (if t.val<5 then 7 else 8) else (if t.val<7 then 7 else 8))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 7 else 8) else (if t.val<11 then 7 else 8)) else (if t.val<14 then (if t.val<13 then 7 else 8) else (if t.val<15 then 8 else 8))))
def C8 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p8
  tags := by decide
  fixed := by decide
def slot8 (s : Fin 132) (t : Fin 16) (h : p8 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C8.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3ffff000000fffff0000000000fffffffff0000fffffffff (by decide) s t h
private def p9 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 7 else 131) else (if t.val<3 then 7 else 8)) else (if t.val<6 then (if t.val<5 then 131 else 130) else (if t.val<7 then 131 else 8))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 7 else 130) else (if t.val<11 then 131 else 130)) else (if t.val<14 then (if t.val<13 then 7 else 8) else (if t.val<15 then 130 else 8))))
def C9 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p9
  tags := by decide
  fixed := by decide
def slot9 (s : Fin 132) (t : Fin 16) (h : p9 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C9.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xffffff00000ffffffffff000000000ffff000000000 (by decide) s t h
private def p10 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 17 else 17) else (if t.val<3 then 9 else 18)) else (if t.val<6 then (if t.val<5 then 9 else 18) else (if t.val<7 then 9 else 10))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 9 else 10) else (if t.val<11 then 17 else 10)) else (if t.val<14 then (if t.val<13 then 17 else 10) else (if t.val<15 then 18 else 18))))
def C10 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T06.atlas
  bank := MixedFan73T06Sep.bank
  physical := MixedFan73T06.checked
  separate := MixedFan73T06Sep.separated
  back := by decide
  held := rfl
  image := p10
  tags := by decide
  fixed := by decide
def slot10 (s : Fin 132) (t : Fin 16) (h : p10 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C10.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xf0fff0000000000000000ccf0000ff0003fff (by decide) s t h
private def p11 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 17 else 24) else (if t.val<3 then 9 else 18)) else (if t.val<6 then (if t.val<5 then 52 else 23) else (if t.val<7 then 9 else 10))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 52 else 51) else (if t.val<11 then 17 else 10)) else (if t.val<14 then (if t.val<13 then 24 else 51) else (if t.val<15 then 18 else 23))))
def C11 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T06.atlas
  bank := MixedFan73T06Sep.bank
  physical := MixedFan73T06.checked
  separate := MixedFan73T06Sep.separated
  back := by decide
  held := rfl
  image := p11
  tags := by decide
  fixed := by decide
def slot11 (s : Fin 132) (t : Fin 16) (h : p11 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C11.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x200080000000a00000000000000800020000000000810000 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S08R2P0001
