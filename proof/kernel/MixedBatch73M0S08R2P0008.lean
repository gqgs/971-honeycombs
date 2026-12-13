import MixedBatch73M0S08Cols
import MixedFan73T06Sep
import MixedFan73T07Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S08R2P0008
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 26 else 101) else (if t.val<3 then 62 else 25)) else (if t.val<6 then (if t.val<5 then 69 else 102) else (if t.val<7 then 69 else 61))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 62 else 70) else (if t.val<11 then 101 else 70)) else (if t.val<14 then (if t.val<13 then 26 else 61) else (if t.val<15 then 102 else 25))))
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
  C0.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xcc00033000000000000003300033000000000000000000 (by decide) s t h
private def p1 (t : Fin 24) : Fin 132 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 29 else (if t.val<2 then 29 else 43)) else (if t.val<4 then 30 else (if t.val<5 then 43 else 30))) else (if t.val<9 then (if t.val<7 then 43 else (if t.val<8 then 44 else 43)) else (if t.val<10 then 44 else (if t.val<11 then 29 else 44)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 29 else (if t.val<14 then 44 else 29)) else (if t.val<16 then 30 else (if t.val<17 then 29 else 30))) else (if t.val<21 then (if t.val<19 then 43 else (if t.val<20 then 30 else 43)) else (if t.val<22 then 30 else (if t.val<23 then 44 else 44)))))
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
  C1.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x300000000fff000fff000000000003f0fff000003fff (by decide) s t h
private def p2 (t : Fin 24) : Fin 132 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 29 else (if t.val<2 then 29 else 43)) else (if t.val<4 then 30 else (if t.val<5 then 43 else 30))) else (if t.val<9 then (if t.val<7 then 94 else (if t.val<8 then 44 else 94)) else (if t.val<10 then 44 else (if t.val<11 then 106 else 93)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 106 else (if t.val<14 then 93 else 104)) else (if t.val<16 then 105 else (if t.val<17 then 104 else 105))) else (if t.val<21 then (if t.val<19 then 85 else (if t.val<20 then 103 else 85)) else (if t.val<22 then 103 else (if t.val<23 then 84 else 84)))))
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
  C2.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x18000000000000000000000004200000 (by decide) s t h
private def p3 (t : Fin 24) : Fin 132 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 29 else (if t.val<2 then 29 else 43)) else (if t.val<4 then 30 else (if t.val<5 then 43 else 30))) else (if t.val<9 then (if t.val<7 then 94 else (if t.val<8 then 44 else 94)) else (if t.val<10 then 44 else (if t.val<11 then 106 else 93)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 106 else (if t.val<14 then 93 else 103)) else (if t.val<16 then 105 else (if t.val<17 then 103 else 105))) else (if t.val<21 then (if t.val<19 then 84 else (if t.val<20 then 104 else 84)) else (if t.val<22 then 104 else (if t.val<23 then 85 else 85)))))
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
  C3.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x800020000000000000000004000000c00000 (by decide) s t h
private def p4 (t : Fin 24) : Fin 132 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 29 else (if t.val<2 then 113 else 43)) else (if t.val<4 then 30 else (if t.val<5 then 95 else 114))) else (if t.val<9 then (if t.val<7 then 43 else (if t.val<8 then 44 else 93)) else (if t.val<10 then 96 else (if t.val<11 then 29 else 44)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 105 else (if t.val<14 then 94 else 113)) else (if t.val<16 then 30 else (if t.val<17 then 105 else 106))) else (if t.val<21 then (if t.val<19 then 95 else (if t.val<20 then 114 else 93)) else (if t.val<22 then 106 else (if t.val<23 then 96 else 94)))))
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
  C4.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3000000000000000000000000000030000000 (by decide) s t h
private def p5 (t : Fin 24) : Fin 132 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 29 else (if t.val<2 then 114 else 43)) else (if t.val<4 then 30 else (if t.val<5 then 96 else 113))) else (if t.val<9 then (if t.val<7 then 43 else (if t.val<8 then 44 else 94)) else (if t.val<10 then 95 else (if t.val<11 then 29 else 44)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 106 else (if t.val<14 then 93 else 114)) else (if t.val<16 then 30 else (if t.val<17 then 106 else 105))) else (if t.val<21 then (if t.val<19 then 96 else (if t.val<20 then 113 else 94)) else (if t.val<22 then 105 else (if t.val<23 then 95 else 93)))))
def C5 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 24
  width := _
  atlas := MixedFan73T07.atlas
  bank := MixedFan73T07Sep.bank
  physical := MixedFan73T07.checked
  separate := MixedFan73T07Sep.separated
  back := by decide
  held := rfl
  image := p5
  tags := by decide
  fixed := by decide
def slot5 (s : Fin 132) (t : Fin 24) (h : p5 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C5.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc0000000000000000000000000000c0000000 (by decide) s t h
private def p6 (t : Fin 24) : Fin 132 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 29 else (if t.val<2 then 114 else 43)) else (if t.val<4 then 30 else (if t.val<5 then 96 else 113))) else (if t.val<9 then (if t.val<7 then 96 else (if t.val<8 then 44 else 43)) else (if t.val<10 then 95 else (if t.val<11 then 114 else 95)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 29 else (if t.val<14 then 44 else 29)) else (if t.val<16 then 113 else (if t.val<17 then 114 else 30))) else (if t.val<21 then (if t.val<19 then 43 else (if t.val<20 then 30 else 96)) else (if t.val<22 then 113 else (if t.val<23 then 44 else 95)))))
def C6 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 24
  width := _
  atlas := MixedFan73T07.atlas
  bank := MixedFan73T07Sep.bank
  physical := MixedFan73T07.checked
  separate := MixedFan73T07Sep.separated
  back := by decide
  held := rfl
  image := p6
  tags := by decide
  fixed := by decide
def slot6 (s : Fin 132) (t : Fin 24) (h : p6 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C6.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfff003ffc0000000000003ffc03ffc00000000f00000000 (by decide) s t h
private def p7 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 32 else 32) else (if t.val<3 then 72 else 31)) else (if t.val<6 then (if t.val<5 then 72 else 31) else (if t.val<7 then 72 else 71))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 72 else 71) else (if t.val<11 then 32 else 71)) else (if t.val<14 then (if t.val<13 then 32 else 71) else (if t.val<15 then 31 else 31))))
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
  C7.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3000000005550c35550000000000033f555003e7f555 (by decide) s t h
private def p8 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 32 else 32) else (if t.val<3 then 72 else 31)) else (if t.val<6 then (if t.val<5 then 72 else 31) else (if t.val<7 then 79 else 71))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 79 else 71) else (if t.val<11 then 111 else 80)) else (if t.val<14 then (if t.val<13 then 111 else 80) else (if t.val<15 then 112 else 112))))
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
  C8.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfaaaf3caaa000000000000c0aaa00c180aaa (by decide) s t h
private def p9 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 32 else 116) else (if t.val<3 then 72 else 31)) else (if t.val<6 then (if t.val<5 then 127 else 115) else (if t.val<7 then 72 else 71))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 127 else 126) else (if t.val<11 then 32 else 71)) else (if t.val<14 then (if t.val<13 then 116 else 126) else (if t.val<15 then 31 else 115))))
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
  C9.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3000000000000000000003c00000030000000 (by decide) s t h
private def p10 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 32 else 111) else (if t.val<3 then 72 else 31)) else (if t.val<6 then (if t.val<5 then 79 else 112) else (if t.val<7 then 72 else 71))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 79 else 80) else (if t.val<11 then 32 else 71)) else (if t.val<14 then (if t.val<13 then 111 else 80) else (if t.val<15 then 31 else 112))))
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
  C10.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x55500d5543c0000000000d5573d554fc0000003c0000000 (by decide) s t h
private def p11 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 32 else 111) else (if t.val<3 then 72 else 31)) else (if t.val<6 then (if t.val<5 then 79 else 112) else (if t.val<7 then 79 else 71))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 72 else 80) else (if t.val<11 then 111 else 80)) else (if t.val<14 then (if t.val<13 then 32 else 71) else (if t.val<15 then 112 else 31))))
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
  C11.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3aaacf2aabc000000000002aa8c2aab00000000c00000000 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S08R2P0008
