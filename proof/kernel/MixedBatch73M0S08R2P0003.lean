import MixedBatch73M0S08Cols
import MixedFan73T07Sep
import MixedFan73T08Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S08R2P0003
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 39 else 39) else (if t.val<3 then 13 else 40)) else (if t.val<6 then (if t.val<5 then 13 else 40) else (if t.val<7 then 13 else 14))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 13 else 14) else (if t.val<11 then 39 else 14)) else (if t.val<14 then (if t.val<13 then 39 else 14) else (if t.val<15 then 40 else 40))))
def C0 : Image (b:=true) MixedVertex73M0S08.base 2 where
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
def slot0 (s : Fin 132) (t : Fin 16) (h : p0 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C0.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3000000f0fff000000000000000003f00000f0003fff (by decide) s t h
private def p1 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 39 else 40) else (if t.val<3 then 13 else 40)) else (if t.val<6 then (if t.val<5 then 14 else 39) else (if t.val<7 then 13 else 14))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 14 else 13) else (if t.val<11 then 39 else 14)) else (if t.val<14 then (if t.val<13 then 40 else 13) else (if t.val<15 then 40 else 39))))
def C1 : Image (b:=true) MixedVertex73M0S08.base 2 where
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
def slot1 (s : Fin 132) (t : Fin 16) (h : p1 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C1.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc00000003000000000000000003fdc000000001fc000 (by decide) s t h
private def p2 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 39 else 98) else (if t.val<3 then 13 else 40)) else (if t.val<6 then (if t.val<5 then 123 else 97) else (if t.val<7 then 13 else 14))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 123 else 122) else (if t.val<11 then 39 else 14)) else (if t.val<14 then (if t.val<13 then 98 else 122) else (if t.val<15 then 40 else 97))))
def C2 : Image (b:=true) MixedVertex73M0S08.base 2 where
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
def slot2 (s : Fin 132) (t : Fin 16) (h : p2 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C2.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x300000000000c0000000000000fc0000200000000fe00000 (by decide) s t h
private def p3 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 39 else 97) else (if t.val<3 then 13 else 40)) else (if t.val<6 then (if t.val<5 then 122 else 98) else (if t.val<7 then 13 else 14))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 122 else 123) else (if t.val<11 then 39 else 14)) else (if t.val<14 then (if t.val<13 then 97 else 123) else (if t.val<15 then 40 else 98))))
def C3 : Image (b:=true) MixedVertex73M0S08.base 2 where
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
def slot3 (s : Fin 132) (t : Fin 16) (h : p3 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C3.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfff000000000000000000000003ffc00000000f00000000 (by decide) s t h
private def p4 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 39 else 39) else (if t.val<3 then 13 else 40)) else (if t.val<6 then (if t.val<5 then 13 else 40) else (if t.val<7 then 122 else 14))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 122 else 14) else (if t.val<11 then 97 else 123)) else (if t.val<14 then (if t.val<13 then 97 else 123) else (if t.val<15 then 98 else 98))))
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
  C4.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfff00000000000000fff000000000 (by decide) s t h
private def p5 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 39 else 40) else (if t.val<3 then 13 else 40)) else (if t.val<6 then (if t.val<5 then 14 else 39) else (if t.val<7 then 122 else 14))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 123 else 13) else (if t.val<11 then 97 else 123)) else (if t.val<14 then (if t.val<13 then 98 else 122) else (if t.val<15 then 98 else 97))))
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
  C5.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3f0000003f00000030000000003000000000000 (by decide) s t h
private def p6 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 39 else 98) else (if t.val<3 then 13 else 40)) else (if t.val<6 then (if t.val<5 then 123 else 97) else (if t.val<7 then 122 else 14))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 14 else 122) else (if t.val<11 then 97 else 123)) else (if t.val<14 then (if t.val<13 then 40 else 13) else (if t.val<15 then 98 else 39))))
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
  C6.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfc000000000fc0000c000000000000c000000000000 (by decide) s t h
private def p7 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 39 else 97) else (if t.val<3 then 13 else 40)) else (if t.val<6 then (if t.val<5 then 122 else 98) else (if t.val<7 then 122 else 14))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 13 else 123) else (if t.val<11 then 97 else 123)) else (if t.val<14 then (if t.val<13 then 39 else 14) else (if t.val<15 then 98 else 40))))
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
  C7.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3ffc0000000000003ffc0000000000000000000000 (by decide) s t h
private def p8 (t : Fin 24) : Fin 132 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 19 else 34)) else (if t.val<4 then 20 else (if t.val<5 then 34 else 20))) else (if t.val<9 then (if t.val<7 then 34 else (if t.val<8 then 35 else 34)) else (if t.val<10 then 35 else (if t.val<11 then 19 else 35)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 19 else (if t.val<14 then 35 else 19)) else (if t.val<16 then 20 else (if t.val<17 then 19 else 20))) else (if t.val<21 then (if t.val<19 then 34 else (if t.val<20 then 20 else 34)) else (if t.val<22 then 20 else (if t.val<23 then 35 else 35)))))
def C8 : Image (b:=true) MixedVertex73M0S08.base 2 where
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
def slot8 (s : Fin 132) (t : Fin 24) (h : p8 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C8.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xf0fff000fff00000000000000fffff0003fff (by decide) s t h
private def p9 (t : Fin 24) : Fin 132 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 21 else 34)) else (if t.val<4 then 20 else (if t.val<5 then 41 else 22))) else (if t.val<9 then (if t.val<7 then 34 else (if t.val<8 then 35 else 43)) else (if t.val<10 then 42 else (if t.val<11 then 19 else 35)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 29 else (if t.val<14 then 44 else 21)) else (if t.val<16 then 20 else (if t.val<17 then 29 else 30))) else (if t.val<21 then (if t.val<19 then 41 else (if t.val<20 then 22 else 43)) else (if t.val<22 then 30 else (if t.val<23 then 42 else 44)))))
def C9 : Image (b:=true) MixedVertex73M0S08.base 2 where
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
def slot9 (s : Fin 132) (t : Fin 24) (h : p9 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C9.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x60000000000000000000000008c000 (by decide) s t h
private def p10 (t : Fin 24) : Fin 132 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 22 else 34)) else (if t.val<4 then 20 else (if t.val<5 then 42 else 21))) else (if t.val<9 then (if t.val<7 then 34 else (if t.val<8 then 35 else 44)) else (if t.val<10 then 41 else (if t.val<11 then 19 else 35)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 30 else (if t.val<14 then 43 else 22)) else (if t.val<16 then 20 else (if t.val<17 then 30 else 29))) else (if t.val<21 then (if t.val<19 then 42 else (if t.val<20 then 21 else 44)) else (if t.val<22 then 29 else (if t.val<23 then 41 else 43)))))
def C10 : Image (b:=true) MixedVertex73M0S08.base 2 where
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
def slot10 (s : Fin 132) (t : Fin 24) (h : p10 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C10.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x200000800000000000000001000000010000 (by decide) s t h
private def p11 (t : Fin 24) : Fin 132 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 105 else 34)) else (if t.val<4 then 20 else (if t.val<5 then 93 else 106))) else (if t.val<9 then (if t.val<7 then 34 else (if t.val<8 then 35 else 95)) else (if t.val<10 then 94 else (if t.val<11 then 19 else 35)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 113 else (if t.val<14 then 96 else 105)) else (if t.val<16 then 20 else (if t.val<17 then 113 else 114))) else (if t.val<21 then (if t.val<19 then 93 else (if t.val<20 then 106 else 95)) else (if t.val<22 then 114 else (if t.val<23 then 94 else 96)))))
def C11 : Image (b:=true) MixedVertex73M0S08.base 2 where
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
def slot11 (s : Fin 132) (t : Fin 24) (h : p11 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C11.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x100001000000000000000002000000020000 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S08R2P0003
