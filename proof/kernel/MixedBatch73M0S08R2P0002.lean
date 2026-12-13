import MixedBatch73M0S08Cols
import MixedFan73T06Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S08R2P0002
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 17 else 99) else (if t.val<3 then 9 else 18)) else (if t.val<6 then (if t.val<5 then 59 else 100) else (if t.val<7 then 9 else 10))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 59 else 60) else (if t.val<11 then 17 else 10)) else (if t.val<14 then (if t.val<13 then 99 else 60) else (if t.val<15 then 18 else 100))))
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
  C0.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x100040000000500000000000001000040000000001020000 (by decide) s t h
private def p1 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 17 else 108) else (if t.val<3 then 9 else 18)) else (if t.val<6 then (if t.val<5 then 119 else 107) else (if t.val<7 then 9 else 10))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 119 else 118) else (if t.val<11 then 17 else 10)) else (if t.val<14 then (if t.val<13 then 108 else 118) else (if t.val<15 then 18 else 107))))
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
  C1.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xa00028000000000a140000 (by decide) s t h
private def p2 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 17 else 17) else (if t.val<3 then 9 else 18)) else (if t.val<6 then (if t.val<5 then 9 else 18) else (if t.val<7 then 125 else 10))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 125 else 10) else (if t.val<11 then 110 else 124)) else (if t.val<14 then (if t.val<13 then 110 else 124) else (if t.val<15 then 109 else 109))))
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
  C2.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfff00000000000000fff000000000 (by decide) s t h
private def p3 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 17 else 24) else (if t.val<3 then 9 else 18)) else (if t.val<6 then (if t.val<5 then 52 else 23) else (if t.val<7 then 125 else 10))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 59 else 51) else (if t.val<11 then 110 else 124)) else (if t.val<14 then (if t.val<13 then 99 else 60) else (if t.val<15 then 109 else 100))))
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
  C3.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x2000080000020800040010000000005000000000000 (by decide) s t h
private def p4 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 17 else 99) else (if t.val<3 then 9 else 18)) else (if t.val<6 then (if t.val<5 then 59 else 100) else (if t.val<7 then 125 else 10))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 52 else 60) else (if t.val<11 then 110 else 124)) else (if t.val<14 then (if t.val<13 then 24 else 51) else (if t.val<15 then 109 else 23))))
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
  C4.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x400010000004100008002000000000a000000000000 (by decide) s t h
private def p5 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 17 else 110) else (if t.val<3 then 9 else 18)) else (if t.val<6 then (if t.val<5 then 125 else 109) else (if t.val<7 then 9 else 10))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 125 else 124) else (if t.val<11 then 17 else 10)) else (if t.val<14 then (if t.val<13 then 110 else 124) else (if t.val<15 then 18 else 109))))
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
  C5.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfff300000000000000000000003ffc00300000000000000 (by decide) s t h
private def p6 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 17 else 110) else (if t.val<3 then 9 else 18)) else (if t.val<6 then (if t.val<5 then 125 else 109) else (if t.val<7 then 125 else 10))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 9 else 124) else (if t.val<11 then 110 else 124)) else (if t.val<14 then (if t.val<13 then 17 else 10) else (if t.val<15 then 109 else 18))))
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
  C6.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3ffc0000000000003ffc0000000000000000000000 (by decide) s t h
private def p7 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 27 else 27) else (if t.val<3 then 11 else 28)) else (if t.val<6 then (if t.val<5 then 11 else 28) else (if t.val<7 then 11 else 12))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 11 else 12) else (if t.val<11 then 27 else 12)) else (if t.val<14 then (if t.val<13 then 27 else 12) else (if t.val<15 then 28 else 28))))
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
  C7.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x30000000ffff000000000000000003f000000fffffff (by decide) s t h
private def p8 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 27 else 111) else (if t.val<3 then 11 else 28)) else (if t.val<6 then (if t.val<5 then 79 else 112) else (if t.val<7 then 11 else 12))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 79 else 80) else (if t.val<11 then 27 else 12)) else (if t.val<14 then (if t.val<13 then 111 else 80) else (if t.val<15 then 28 else 112))))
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
  C8.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3000000000000000000003c00000030000000 (by decide) s t h
private def p9 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 27 else 116) else (if t.val<3 then 11 else 28)) else (if t.val<6 then (if t.val<5 then 127 else 115) else (if t.val<7 then 11 else 12))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 127 else 126) else (if t.val<11 then 27 else 12)) else (if t.val<14 then (if t.val<13 then 116 else 126) else (if t.val<15 then 28 else 115))))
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
  C9.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3fffc000000c00000000000000ffffffc000000fc0000000 (by decide) s t h
private def p10 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 27 else 27) else (if t.val<3 then 11 else 28)) else (if t.val<6 then (if t.val<5 then 11 else 28) else (if t.val<7 then 127 else 12))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 127 else 12) else (if t.val<11 then 116 else 126)) else (if t.val<14 then (if t.val<13 then 116 else 126) else (if t.val<15 then 115 else 115))))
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
  C10.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xffffff0000000000000ffff000000000 (by decide) s t h
private def p11 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 27 else 116) else (if t.val<3 then 11 else 28)) else (if t.val<6 then (if t.val<5 then 127 else 115) else (if t.val<7 then 127 else 12))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 11 else 126) else (if t.val<11 then 116 else 126)) else (if t.val<14 then (if t.val<13 then 27 else 12) else (if t.val<15 then 115 else 28))))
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
  C11.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xffffff00000000000ffff0000000000000000000000 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S08R2P0002
