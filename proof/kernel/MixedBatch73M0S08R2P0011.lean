import MixedBatch73M0S08Cols
import MixedFan73T05Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S08R2P0011
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 49 else 49) else (if t.val<3 then 87 else 50)) else (if t.val<6 then (if t.val<5 then 87 else 50) else (if t.val<7 then 87 else 88))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 87 else 88) else (if t.val<11 then 49 else 88)) else (if t.val<14 then (if t.val<13 then 49 else 88) else (if t.val<15 then 50 else 50))))
def C0 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p0
  tags := by decide
  fixed := by decide
def slot0 (s : Fin 132) (t : Fin 16) (h : p0 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C0.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfff000fff000000000000f0fff000000fff (by decide) s t h
private def p1 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 49 else 49) else (if t.val<3 then 87 else 50)) else (if t.val<6 then (if t.val<5 then 87 else 50) else (if t.val<7 then 88 else 88))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 88 else 88) else (if t.val<11 then 50 else 87)) else (if t.val<14 then (if t.val<13 then 50 else 87) else (if t.val<15 then 49 else 49))))
def C1 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p1
  tags := by decide
  fixed := by decide
def slot1 (s : Fin 132) (t : Fin 16) (h : p1 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C1.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3000000f0000000000000000000003000000f0003000 (by decide) s t h
private def p2 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 49 else 50) else (if t.val<3 then 87 else 50)) else (if t.val<6 then (if t.val<5 then 88 else 49) else (if t.val<7 then 88 else 88))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 87 else 87) else (if t.val<11 then 50 else 87)) else (if t.val<14 then (if t.val<13 then 49 else 88) else (if t.val<15 then 49 else 50))))
def C2 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p2
  tags := by decide
  fixed := by decide
def slot2 (s : Fin 132) (t : Fin 16) (h : p2 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C2.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc00003f0300003f000000300003f10030000001fc000 (by decide) s t h
private def p3 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 49 else 88) else (if t.val<3 then 87 else 50)) else (if t.val<6 then (if t.val<5 then 50 else 87) else (if t.val<7 then 50 else 88))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 87 else 49) else (if t.val<11 then 88 else 49)) else (if t.val<14 then (if t.val<13 then 49 else 88) else (if t.val<15 then 87 else 50))))
def C3 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p3
  tags := by decide
  fixed := by decide
def slot3 (s : Fin 132) (t : Fin 16) (h : p3 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C3.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x30000fc00000c000fc0000c000fc0000200c00000fe00000 (by decide) s t h
private def p4 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 49 else 87) else (if t.val<3 then 87 else 50)) else (if t.val<6 then (if t.val<5 then 49 else 88) else (if t.val<7 then 49 else 88))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 87 else 50) else (if t.val<11 then 87 else 50)) else (if t.val<14 then (if t.val<13 then 49 else 88) else (if t.val<15 then 88 else 50))))
def C4 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p4
  tags := by decide
  fixed := by decide
def slot4 (s : Fin 132) (t : Fin 16) (h : p4 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C4.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfff003ffc0000000000003ffc03ffc00000000f00000000 (by decide) s t h
private def p5 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 49 else 50) else (if t.val<3 then 87 else 50)) else (if t.val<6 then (if t.val<5 then 88 else 49) else (if t.val<7 then 87 else 88))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 88 else 87) else (if t.val<11 then 49 else 88)) else (if t.val<14 then (if t.val<13 then 50 else 87) else (if t.val<15 then 50 else 49))))
def C5 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p5
  tags := by decide
  fixed := by decide
def slot5 (s : Fin 132) (t : Fin 16) (h : p5 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C5.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xcc00000000000000 (by decide) s t h
private def p6 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 55 else 55) else (if t.val<3 then 65 else 56)) else (if t.val<6 then (if t.val<5 then 65 else 56) else (if t.val<7 then 65 else 66))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 65 else 66) else (if t.val<11 then 55 else 66)) else (if t.val<14 then (if t.val<13 then 55 else 66) else (if t.val<15 then 56 else 56))))
def C6 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p6
  tags := by decide
  fixed := by decide
def slot6 (s : Fin 132) (t : Fin 16) (h : p6 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C6.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x310c00c3500030c3003000c3c00cffdf0003f53e7f003 (by decide) s t h
private def p7 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 55 else 55) else (if t.val<3 then 65 else 56)) else (if t.val<6 then (if t.val<5 then 65 else 56) else (if t.val<7 then 66 else 66))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 66 else 66) else (if t.val<11 then 56 else 65)) else (if t.val<14 then (if t.val<13 then 56 else 65) else (if t.val<15 then 55 else 55))))
def C7 : Image (b:=true) MixedVertex73M0S08.base 2 where
  size := 16
  width := _
  atlas := MixedFan73T05.atlas
  bank := MixedFan73T05Sep.bank
  physical := MixedFan73T05.checked
  separate := MixedFan73T05Sep.separated
  back := by decide
  held := rfl
  image := p7
  tags := by decide
  fixed := by decide
def slot7 (s : Fin 132) (t : Fin 16) (h : p7 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 2 true :=
  C7.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x300cc0003000f00c00000c0030000300000000c00000000c (by decide) s t h
private def p8 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 55 else 56) else (if t.val<3 then 65 else 56)) else (if t.val<6 then (if t.val<5 then 66 else 55) else (if t.val<7 then 65 else 66))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 66 else 65) else (if t.val<11 then 55 else 66)) else (if t.val<14 then (if t.val<13 then 56 else 65) else (if t.val<15 then 56 else 55))))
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
  C8.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x302000c00a0030000030c0c3000c00020f0300a0000030 (by decide) s t h
private def p9 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 55 else 56) else (if t.val<3 then 65 else 56)) else (if t.val<6 then (if t.val<5 then 66 else 55) else (if t.val<7 then 66 else 66))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 65 else 65) else (if t.val<11 then 56 else 65)) else (if t.val<14 then (if t.val<13 then 55 else 66) else (if t.val<15 then 55 else 56))))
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
  C9.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc00f0303c000c0f3c0c00300c0303000000c000c1800c0 (by decide) s t h
private def p10 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 55 else 65) else (if t.val<3 then 65 else 56)) else (if t.val<6 then (if t.val<5 then 55 else 66) else (if t.val<7 then 55 else 66))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 65 else 56) else (if t.val<11 then 65 else 56)) else (if t.val<14 then (if t.val<13 then 55 else 66) else (if t.val<15 then 66 else 56))))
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
  C10.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x300000c000003000003000c0000c0000000300000000300 (by decide) s t h
private def p11 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 55 else 66) else (if t.val<3 then 65 else 56)) else (if t.val<6 then (if t.val<5 then 56 else 65) else (if t.val<7 then 56 else 66))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 65 else 55) else (if t.val<11 then 66 else 55)) else (if t.val<14 then (if t.val<13 then 55 else 66) else (if t.val<15 then 65 else 56))))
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
  C11.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc00003000000c00000c0030000300000000c00000000c00 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S08R2P0011
