import MixedBatch73M0S07Cols
import MixedFan73T06Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S07R2P0007
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 56) else (if t.val<3 then 37 else 28)) else (if t.val<6 then (if t.val<5 then 40 else 57) else (if t.val<7 then 50 else 36))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 47 else 41) else (if t.val<11 then 58 else 51)) else (if t.val<14 then (if t.val<13 then 31 else 46) else (if t.val<15 then 59 else 30))))
def C0 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot0 (s : Fin 88) (t : Fin 16) (h : p0 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C0.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1000040001000000008000 (by decide) s t h
private def p1 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 58) else (if t.val<3 then 37 else 28)) else (if t.val<6 then (if t.val<5 then 50 else 59) else (if t.val<7 then 37 else 36))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 50 else 51) else (if t.val<11 then 29 else 36)) else (if t.val<14 then (if t.val<13 then 58 else 51) else (if t.val<15 then 28 else 59))))
def C1 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot1 (s : Fin 88) (t : Fin 16) (h : p1 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C1.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x2000080002000000010000 (by decide) s t h
private def p2 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 58) else (if t.val<3 then 37 else 28)) else (if t.val<6 then (if t.val<5 then 50 else 59) else (if t.val<7 then 40 else 36))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 47 else 51) else (if t.val<11 then 56 else 41)) else (if t.val<14 then (if t.val<13 then 31 else 46) else (if t.val<15 then 57 else 30))))
def C2 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot2 (s : Fin 88) (t : Fin 16) (h : p2 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C2.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x4000100004000000020000 (by decide) s t h
private def p3 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 58) else (if t.val<3 then 37 else 28)) else (if t.val<6 then (if t.val<5 then 50 else 59) else (if t.val<7 then 47 else 36))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 40 else 51) else (if t.val<11 then 31 else 46)) else (if t.val<14 then (if t.val<13 then 56 else 41) else (if t.val<15 then 30 else 57))))
def C3 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot3 (s : Fin 88) (t : Fin 16) (h : p3 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C3.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x8000200008000000040000 (by decide) s t h
private def p4 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 58) else (if t.val<3 then 37 else 28)) else (if t.val<6 then (if t.val<5 then 50 else 59) else (if t.val<7 then 50 else 36))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 37 else 51) else (if t.val<11 then 58 else 51)) else (if t.val<14 then (if t.val<13 then 29 else 36) else (if t.val<15 then 59 else 28))))
def C4 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot4 (s : Fin 88) (t : Fin 16) (h : p4 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C4.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x10000400010000000080000 (by decide) s t h
private def p5 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 31 else 31) else (if t.val<3 then 47 else 30)) else (if t.val<6 then (if t.val<5 then 47 else 30) else (if t.val<7 then 47 else 46))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 47 else 46) else (if t.val<11 then 31 else 46)) else (if t.val<14 then (if t.val<13 then 31 else 46) else (if t.val<15 then 30 else 30))))
def C5 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot5 (s : Fin 88) (t : Fin 16) (h : p5 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C5.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x800020004202100021 (by decide) s t h
private def p6 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 31 else 31) else (if t.val<3 then 47 else 30)) else (if t.val<6 then (if t.val<5 then 47 else 30) else (if t.val<7 then 50 else 46))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 50 else 46) else (if t.val<11 then 58 else 51)) else (if t.val<14 then (if t.val<13 then 58 else 51) else (if t.val<15 then 59 else 59))))
def C6 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot6 (s : Fin 88) (t : Fin 16) (h : p6 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C6.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x30000c0000c00600006 (by decide) s t h
private def p7 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 31 else 31) else (if t.val<3 then 47 else 30)) else (if t.val<6 then (if t.val<5 then 47 else 30) else (if t.val<7 then 40 else 46))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 40 else 46) else (if t.val<11 then 56 else 41)) else (if t.val<14 then (if t.val<13 then 56 else 41) else (if t.val<15 then 57 else 57))))
def C7 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot7 (s : Fin 88) (t : Fin 16) (h : p7 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C7.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x8000200002001000010 (by decide) s t h
private def p8 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 31 else 58) else (if t.val<3 then 47 else 30)) else (if t.val<6 then (if t.val<5 then 50 else 59) else (if t.val<7 then 47 else 46))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 50 else 51) else (if t.val<11 then 31 else 46)) else (if t.val<14 then (if t.val<13 then 58 else 51) else (if t.val<15 then 30 else 59))))
def C8 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot8 (s : Fin 88) (t : Fin 16) (h : p8 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C8.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x100004000100000000800 (by decide) s t h
private def p9 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 31 else 58) else (if t.val<3 then 47 else 30)) else (if t.val<6 then (if t.val<5 then 50 else 59) else (if t.val<7 then 50 else 46))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 47 else 51) else (if t.val<11 then 58 else 51)) else (if t.val<14 then (if t.val<13 then 31 else 46) else (if t.val<15 then 59 else 30))))
def C9 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot9 (s : Fin 88) (t : Fin 16) (h : p9 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C9.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x600018000600000003000 (by decide) s t h
private def p10 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 31 else 56) else (if t.val<3 then 47 else 30)) else (if t.val<6 then (if t.val<5 then 40 else 57) else (if t.val<7 then 47 else 46))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 40 else 41) else (if t.val<11 then 31 else 46)) else (if t.val<14 then (if t.val<13 then 56 else 41) else (if t.val<15 then 30 else 57))))
def C10 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot10 (s : Fin 88) (t : Fin 16) (h : p10 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C10.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x2000080002000000010000 (by decide) s t h
private def p11 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 31 else 56) else (if t.val<3 then 47 else 30)) else (if t.val<6 then (if t.val<5 then 40 else 57) else (if t.val<7 then 40 else 46))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 47 else 41) else (if t.val<11 then 56 else 41)) else (if t.val<14 then (if t.val<13 then 31 else 46) else (if t.val<15 then 57 else 30))))
def C11 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot11 (s : Fin 88) (t : Fin 16) (h : p11 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 2 true :=
  C11.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x10000400010000000080000 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S07R2P0007
