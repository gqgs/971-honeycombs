import MixedBatch73M0S08Cols
import MixedFan73T06Sep
import MixedFan73T07Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S08R2P0006
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 24) : Fin 132 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 21 else (if t.val<2 then 21 else 41)) else (if t.val<4 then 22 else (if t.val<5 then 41 else 22))) else (if t.val<9 then (if t.val<7 then 94 else (if t.val<8 then 42 else 94)) else (if t.val<10 then 42 else (if t.val<11 then 106 else 93)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 106 else (if t.val<14 then 93 else 103)) else (if t.val<16 then 105 else (if t.val<17 then 103 else 105))) else (if t.val<21 then (if t.val<19 then 84 else (if t.val<20 then 104 else 84)) else (if t.val<22 then 104 else (if t.val<23 then 85 else 85)))))
def C0 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 24
  width := _
  atlas := MixedFan73T07.atlas
  bank := MixedFan73T07Sep.bank
  physical := MixedFan73T07.checked
  separate := MixedFan73T07Sep.separated
  back := by decide
  held := rfl
  image := p0
  tags := by decide
  fixed := by decide
def slot0 (s : Fin 132) (t : Fin 24) (h : p0 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C0.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xa00000000 (by decide) s t h
private def p1 (t : Fin 24) : Fin 132 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 21 else (if t.val<2 then 106 else 41)) else (if t.val<4 then 22 else (if t.val<5 then 94 else 105))) else (if t.val<9 then (if t.val<7 then 41 else (if t.val<8 then 42 else 96)) else (if t.val<10 then 93 else (if t.val<11 then 21 else 42)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 114 else (if t.val<14 then 95 else 106)) else (if t.val<16 then 22 else (if t.val<17 then 114 else 113))) else (if t.val<21 then (if t.val<19 then 94 else (if t.val<20 then 105 else 96)) else (if t.val<22 then 113 else (if t.val<23 then 93 else 95)))))
def C1 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 24
  width := _
  atlas := MixedFan73T07.atlas
  bank := MixedFan73T07Sep.bank
  physical := MixedFan73T07.checked
  separate := MixedFan73T07Sep.separated
  back := by decide
  held := rfl
  image := p1
  tags := by decide
  fixed := by decide
def slot1 (s : Fin 132) (t : Fin 24) (h : p1 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C1.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x30000000000000000000000000000300000000000000 (by decide) s t h
private def p2 (t : Fin 24) : Fin 132 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 21 else (if t.val<2 then 21 else 41)) else (if t.val<4 then 22 else (if t.val<5 then 41 else 22))) else (if t.val<9 then (if t.val<7 then 43 else (if t.val<8 then 42 else 43)) else (if t.val<10 then 42 else (if t.val<11 then 29 else 44)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 29 else (if t.val<14 then 44 else 113)) else (if t.val<16 then 30 else (if t.val<17 then 113 else 30))) else (if t.val<21 then (if t.val<19 then 95 else (if t.val<20 then 114 else 95)) else (if t.val<22 then 114 else (if t.val<23 then 96 else 96)))))
def C2 : Image (b:=true) MixedVertex73M0S08.base 2 where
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
def slot2 (s : Fin 132) (t : Fin 24) (h : p2 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C2.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc00000000000000 (by decide) s t h
private def p3 (t : Fin 24) : Fin 132 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 21 else (if t.val<2 then 21 else 41)) else (if t.val<4 then 22 else (if t.val<5 then 41 else 22))) else (if t.val<9 then (if t.val<7 then 43 else (if t.val<8 then 42 else 43)) else (if t.val<10 then 42 else (if t.val<11 then 29 else 44)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 29 else (if t.val<14 then 44 else 114)) else (if t.val<16 then 30 else (if t.val<17 then 114 else 30))) else (if t.val<21 then (if t.val<19 then 96 else (if t.val<20 then 113 else 96)) else (if t.val<22 then 113 else (if t.val<23 then 95 else 95)))))
def C3 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 24
  width := _
  atlas := MixedFan73T07.atlas
  bank := MixedFan73T07Sep.bank
  physical := MixedFan73T07.checked
  separate := MixedFan73T07Sep.separated
  back := by decide
  held := rfl
  image := p3
  tags := by decide
  fixed := by decide
def slot3 (s : Fin 132) (t : Fin 24) (h : p3 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C3.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc000000000000000 (by decide) s t h
private def p4 (t : Fin 24) : Fin 132 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 21 else (if t.val<2 then 106 else 41)) else (if t.val<4 then 22 else (if t.val<5 then 94 else 105))) else (if t.val<9 then (if t.val<7 then 94 else (if t.val<8 then 42 else 41)) else (if t.val<10 then 93 else (if t.val<11 then 106 else 93)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 21 else (if t.val<14 then 42 else 21)) else (if t.val<16 then 105 else (if t.val<17 then 106 else 22))) else (if t.val<21 then (if t.val<19 then 41 else (if t.val<20 then 22 else 94)) else (if t.val<22 then 105 else (if t.val<23 then 42 else 93)))))
def C4 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 24
  width := _
  atlas := MixedFan73T07.atlas
  bank := MixedFan73T07Sep.bank
  physical := MixedFan73T07.checked
  separate := MixedFan73T07Sep.separated
  back := by decide
  held := rfl
  image := p4
  tags := by decide
  fixed := by decide
def slot4 (s : Fin 132) (t : Fin 24) (h : p4 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C4.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfff003ffc0000000000003ffc03ffc00000000000000000 (by decide) s t h
private def p5 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 24 else 24) else (if t.val<3 then 52 else 23)) else (if t.val<6 then (if t.val<5 then 52 else 23) else (if t.val<7 then 52 else 51))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 52 else 51) else (if t.val<11 then 24 else 51)) else (if t.val<14 then (if t.val<13 then 24 else 51) else (if t.val<15 then 23 else 23))))
def C5 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T06.atlas
  bank := MixedFan73T06Sep.bank
  physical := MixedFan73T06.checked
  separate := MixedFan73T06Sep.separated
  back := by decide
  held := rfl
  image := p5
  tags := by decide
  fixed := by decide
def slot5 (s : Fin 132) (t : Fin 16) (h : p5 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C5.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x5000f00000f0000000000ccf000ff5000300f (by decide) s t h
private def p6 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 24 else 24) else (if t.val<3 then 52 else 23)) else (if t.val<6 then (if t.val<5 then 52 else 23) else (if t.val<7 then 59 else 51))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 59 else 51) else (if t.val<11 then 99 else 60)) else (if t.val<14 then (if t.val<13 then 99 else 60) else (if t.val<15 then 100 else 100))))
def C6 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T06.atlas
  bank := MixedFan73T06Sep.bank
  physical := MixedFan73T06.checked
  separate := MixedFan73T06Sep.separated
  back := by decide
  held := rfl
  image := p6
  tags := by decide
  fixed := by decide
def slot6 (s : Fin 132) (t : Fin 16) (h : p6 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C6.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xa00f00000f0000000000000000f00a00000f0 (by decide) s t h
private def p7 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 24 else 24) else (if t.val<3 then 52 else 23)) else (if t.val<6 then (if t.val<5 then 52 else 23) else (if t.val<7 then 62 else 51))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 62 else 51) else (if t.val<11 then 26 else 61)) else (if t.val<14 then (if t.val<13 then 26 else 61) else (if t.val<15 then 25 else 25))))
def C7 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T06.atlas
  bank := MixedFan73T06Sep.bank
  physical := MixedFan73T06.checked
  separate := MixedFan73T06Sep.separated
  back := by decide
  held := rfl
  image := p7
  tags := by decide
  fixed := by decide
def slot7 (s : Fin 132) (t : Fin 16) (h : p7 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C7.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x30000030000000000000000300000000300 (by decide) s t h
private def p8 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 24 else 24) else (if t.val<3 then 52 else 23)) else (if t.val<6 then (if t.val<5 then 52 else 23) else (if t.val<7 then 69 else 51))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 69 else 51) else (if t.val<11 then 101 else 70)) else (if t.val<14 then (if t.val<13 then 101 else 70) else (if t.val<15 then 102 else 102))))
def C8 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T06.atlas
  bank := MixedFan73T06Sep.bank
  physical := MixedFan73T06.checked
  separate := MixedFan73T06Sep.separated
  back := by decide
  held := rfl
  image := p8
  tags := by decide
  fixed := by decide
def slot8 (s : Fin 132) (t : Fin 16) (h : p8 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C8.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc00000c0000000000000000c00000000c00 (by decide) s t h
private def p9 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 24 else 26) else (if t.val<3 then 52 else 23)) else (if t.val<6 then (if t.val<5 then 62 else 25) else (if t.val<7 then 52 else 51))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 62 else 61) else (if t.val<11 then 24 else 51)) else (if t.val<14 then (if t.val<13 then 26 else 61) else (if t.val<15 then 23 else 25))))
def C9 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T06.atlas
  bank := MixedFan73T06Sep.bank
  physical := MixedFan73T06.checked
  separate := MixedFan73T06Sep.separated
  back := by decide
  held := rfl
  image := p9
  tags := by decide
  fixed := by decide
def slot9 (s : Fin 132) (t : Fin 16) (h : p9 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C9.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x80002000000820000000040001300000000060c000 (by decide) s t h
private def p10 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 24 else 110) else (if t.val<3 then 52 else 23)) else (if t.val<6 then (if t.val<5 then 125 else 109) else (if t.val<7 then 52 else 51))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 125 else 124) else (if t.val<11 then 24 else 51)) else (if t.val<14 then (if t.val<13 then 110 else 124) else (if t.val<15 then 23 else 109))))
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
  C10.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x100040000000500000000000001000040000000001020000 (by decide) s t h
private def p11 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 24 else 101) else (if t.val<3 then 52 else 23)) else (if t.val<6 then (if t.val<5 then 69 else 102) else (if t.val<7 then 52 else 51))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 69 else 70) else (if t.val<11 then 24 else 51)) else (if t.val<14 then (if t.val<13 then 101 else 70) else (if t.val<15 then 23 else 102))))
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
  C11.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x400010000004100000002000080000000002040000 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S08R2P0006
