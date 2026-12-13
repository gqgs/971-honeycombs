import MixedBatch73M0S08Cols
import MixedFan73T05Sep
import MixedFan73T06Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S08R2P0012
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 82 else 82) else (if t.val<3 then 57 else 83)) else (if t.val<6 then (if t.val<5 then 57 else 83) else (if t.val<7 then 57 else 58))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 57 else 58) else (if t.val<11 then 82 else 58)) else (if t.val<14 then (if t.val<13 then 82 else 58) else (if t.val<15 then 83 else 83))))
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
  C0.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x5f00f0c300f0000000000000000ff53e7f00f (by decide) s t h
private def p1 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 82 else 82) else (if t.val<3 then 57 else 83)) else (if t.val<6 then (if t.val<5 then 57 else 83) else (if t.val<7 then 67 else 58))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 67 else 58) else (if t.val<11 then 89 else 68)) else (if t.val<14 then (if t.val<13 then 89 else 68) else (if t.val<15 then 90 else 90))))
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
  C1.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x30000030000000000000000300000000300 (by decide) s t h
private def p2 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 99 else 99) else (if t.val<3 then 59 else 100)) else (if t.val<6 then (if t.val<5 then 59 else 100) else (if t.val<7 then 59 else 60))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 59 else 60) else (if t.val<11 then 99 else 60)) else (if t.val<14 then (if t.val<13 then 99 else 60) else (if t.val<15 then 100 else 100))))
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
  C2.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x5000f00000f0000000000000000f05000000f (by decide) s t h
private def p3 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 99 else 99) else (if t.val<3 then 59 else 100)) else (if t.val<6 then (if t.val<5 then 59 else 100) else (if t.val<7 then 69 else 60))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 69 else 60) else (if t.val<11 then 101 else 70)) else (if t.val<14 then (if t.val<13 then 101 else 70) else (if t.val<15 then 102 else 102))))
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
  C3.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x30000030000000000000000300000000300 (by decide) s t h
private def p4 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 99 else 101) else (if t.val<3 then 59 else 100)) else (if t.val<6 then (if t.val<5 then 69 else 102) else (if t.val<7 then 59 else 60))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 69 else 70) else (if t.val<11 then 99 else 60)) else (if t.val<14 then (if t.val<13 then 101 else 70) else (if t.val<15 then 100 else 102))))
def C4 : Image (b:=true) MixedVertex73M0S08.base 2 where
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
def slot4 (s : Fin 132) (t : Fin 16) (h : p4 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C4.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x800020000008200000000400014450000500205000 (by decide) s t h
private def p5 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 99 else 110) else (if t.val<3 then 59 else 100)) else (if t.val<6 then (if t.val<5 then 125 else 109) else (if t.val<7 then 59 else 60))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 125 else 124) else (if t.val<11 then 99 else 60)) else (if t.val<14 then (if t.val<13 then 110 else 124) else (if t.val<15 then 100 else 109))))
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
  C5.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x200080000000a0000000000000080002b8a0000a00c1a000 (by decide) s t h
private def p6 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 89 else 89) else (if t.val<3 then 67 else 90)) else (if t.val<6 then (if t.val<5 then 67 else 90) else (if t.val<7 then 67 else 68))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 67 else 68) else (if t.val<11 then 89 else 68)) else (if t.val<14 then (if t.val<13 then 89 else 68) else (if t.val<15 then 90 else 90))))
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
  C6.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x330000330000000000ccf0033000000033 (by decide) s t h
private def p7 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 89 else 91) else (if t.val<3 then 67 else 90)) else (if t.val<6 then (if t.val<5 then 77 else 92) else (if t.val<7 then 67 else 68))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 77 else 78) else (if t.val<11 then 89 else 68)) else (if t.val<14 then (if t.val<13 then 91 else 78) else (if t.val<15 then 90 else 92))))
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
  C7.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3000003f0000003000000300000f13030000f007f000 (by decide) s t h
private def p8 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 101 else 101) else (if t.val<3 then 69 else 102)) else (if t.val<6 then (if t.val<5 then 69 else 102) else (if t.val<7 then 69 else 70))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 69 else 70) else (if t.val<11 then 101 else 70)) else (if t.val<14 then (if t.val<13 then 101 else 70) else (if t.val<15 then 102 else 102))))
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
  C8.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xf0033000033000000000000000330f0000033 (by decide) s t h
private def p9 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 101 else 108) else (if t.val<3 then 69 else 102)) else (if t.val<6 then (if t.val<5 then 119 else 107) else (if t.val<7 then 69 else 70))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 119 else 118) else (if t.val<11 then 101 else 70)) else (if t.val<14 then (if t.val<13 then 108 else 118) else (if t.val<15 then 102 else 107))))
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
  C9.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x4001080002b8a5000a00c1a000 (by decide) s t h
private def p10 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 75 else 75) else (if t.val<3 then 75 else 76)) else (if t.val<6 then (if t.val<5 then 75 else 76) else (if t.val<7 then 75 else 76))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 75 else 76) else (if t.val<11 then 75 else 76)) else (if t.val<14 then (if t.val<13 then 75 else 76) else (if t.val<15 then 76 else 76))))
def C10 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p10
  tags := by decide
  fixed := by decide
def slot10 (s : Fin 132) (t : Fin 16) (h : p10 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C10.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x55530d5543f05550c3555d5573d554fff3f5553f3e7f555 (by decide) s t h
private def p11 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 75 else 76) else (if t.val<3 then 75 else 76)) else (if t.val<6 then (if t.val<5 then 76 else 75) else (if t.val<7 then 76 else 76))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 75 else 75) else (if t.val<11 then 76 else 75)) else (if t.val<14 then (if t.val<13 then 75 else 76) else (if t.val<15 then 75 else 76))))
def C11 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p11
  tags := by decide
  fixed := by decide
def slot11 (s : Fin 132) (t : Fin 16) (h : p11 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C11.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3aaacf2aabc0faaaf3caaa2aa8c2aab000c0aaac0c180aaa (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S08R2P0012
