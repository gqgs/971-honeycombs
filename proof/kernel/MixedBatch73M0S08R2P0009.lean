import MixedBatch73M0S08Cols
import MixedFan73T05Sep
import MixedFan73T06Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S08R2P0009
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 37 else 37) else (if t.val<3 then 54 else 36)) else (if t.val<6 then (if t.val<5 then 54 else 36) else (if t.val<7 then 54 else 53))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 54 else 53) else (if t.val<11 then 37 else 53)) else (if t.val<14 then (if t.val<13 then 37 else 53) else (if t.val<15 then 36 else 36))))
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
private def p1 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 37 else 37) else (if t.val<3 then 54 else 36)) else (if t.val<6 then (if t.val<5 then 54 else 36) else (if t.val<7 then 57 else 53))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 57 else 53) else (if t.val<11 then 82 else 58)) else (if t.val<14 then (if t.val<13 then 82 else 58) else (if t.val<15 then 83 else 83))))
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
  C1.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xa00f0f3c0f00000000000000f0f00ac1800f0 (by decide) s t h
private def p2 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 37 else 37) else (if t.val<3 then 54 else 36)) else (if t.val<6 then (if t.val<5 then 54 else 36) else (if t.val<7 then 64 else 53))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 64 else 53) else (if t.val<11 then 46 else 63)) else (if t.val<14 then (if t.val<13 then 46 else 63) else (if t.val<15 then 45 else 45))))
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
  C2.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x30000030000000000000000300000000300 (by decide) s t h
private def p3 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 37 else 37) else (if t.val<3 then 54 else 36)) else (if t.val<6 then (if t.val<5 then 54 else 36) else (if t.val<7 then 67 else 53))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 67 else 53) else (if t.val<11 then 89 else 68)) else (if t.val<14 then (if t.val<13 then 89 else 68) else (if t.val<15 then 90 else 90))))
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
  C3.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc00000c0000000000000000c00000000c00 (by decide) s t h
private def p4 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 37 else 82) else (if t.val<3 then 54 else 36)) else (if t.val<6 then (if t.val<5 then 57 else 83) else (if t.val<7 then 54 else 53))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 57 else 58) else (if t.val<11 then 37 else 53)) else (if t.val<14 then (if t.val<13 then 82 else 58) else (if t.val<15 then 36 else 83))))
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
  C4.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x300fd0c03c300000000000003c3c03cffdf0000000000000 (by decide) s t h
private def p5 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 37 else 82) else (if t.val<3 then 54 else 36)) else (if t.val<6 then (if t.val<5 then 57 else 83) else (if t.val<7 then 57 else 53))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 54 else 58) else (if t.val<11 then 82 else 58)) else (if t.val<14 then (if t.val<13 then 37 else 53) else (if t.val<15 then 83 else 36))))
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
  C5.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xf02f03c3c00000000000c3c3c03c300200000000000000 (by decide) s t h
private def p6 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 37 else 82) else (if t.val<3 then 54 else 36)) else (if t.val<6 then (if t.val<5 then 57 else 83) else (if t.val<7 then 64 else 53))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 67 else 58) else (if t.val<11 then 46 else 63)) else (if t.val<14 then (if t.val<13 then 89 else 68) else (if t.val<15 then 45 else 90))))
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
  C6.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x300000c000000000000000c0000c0000000000000000000 (by decide) s t h
private def p7 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 37 else 82) else (if t.val<3 then 54 else 36)) else (if t.val<6 then (if t.val<5 then 57 else 83) else (if t.val<7 then 67 else 53))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 64 else 58) else (if t.val<11 then 89 else 68)) else (if t.val<14 then (if t.val<13 then 46 else 63) else (if t.val<15 then 90 else 45))))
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
  C7.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc0000300000000000000030000300000000000000000000 (by decide) s t h
private def p8 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 38 else 38) else (if t.val<3 then 81 else 38)) else (if t.val<6 then (if t.val<5 then 81 else 38) else (if t.val<7 then 81 else 81))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 81 else 81) else (if t.val<11 then 38 else 81)) else (if t.val<14 then (if t.val<13 then 38 else 81) else (if t.val<15 then 38 else 38))))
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
  C8.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfffffffffff0000000000000fffffffffffff (by decide) s t h
private def p9 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 38 else 81) else (if t.val<3 then 81 else 38)) else (if t.val<6 then (if t.val<5 then 38 else 81) else (if t.val<7 then 38 else 81))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 81 else 38) else (if t.val<11 then 81 else 38)) else (if t.val<14 then (if t.val<13 then 38 else 81) else (if t.val<15 then 81 else 38))))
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
  C9.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3ffffffffff00000000000fffffffffffff0000000000000 (by decide) s t h
private def p10 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 46 else 46) else (if t.val<3 then 64 else 45)) else (if t.val<6 then (if t.val<5 then 64 else 45) else (if t.val<7 then 64 else 63))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 64 else 63) else (if t.val<11 then 46 else 63)) else (if t.val<14 then (if t.val<13 then 46 else 63) else (if t.val<15 then 45 else 45))))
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
  C10.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3000000f0033000033000000000003f00330f0003033 (by decide) s t h
private def p11 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 46 else 46) else (if t.val<3 then 64 else 45)) else (if t.val<6 then (if t.val<5 then 64 else 45) else (if t.val<7 then 67 else 63))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 67 else 63) else (if t.val<11 then 89 else 68)) else (if t.val<14 then (if t.val<13 then 89 else 68) else (if t.val<15 then 90 else 90))))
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
  C11.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xcc0000cc000000000000000cc0000000cc (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S08R2P0009
