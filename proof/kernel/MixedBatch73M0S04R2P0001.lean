import MixedBatch73M0S04Cols
import MixedFan73T05Sep
import MixedFan73T06Sep
import MixedFan73T07Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S04R2P0001
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 24) : Fin 66 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 21 else 34)) else (if t.val<4 then 20 else (if t.val<5 then 41 else 22))) else (if t.val<9 then (if t.val<7 then 34 else (if t.val<8 then 35 else 43)) else (if t.val<10 then 42 else (if t.val<11 then 19 else 35)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 29 else (if t.val<14 then 44 else 21)) else (if t.val<16 then 20 else (if t.val<17 then 29 else 30))) else (if t.val<21 then (if t.val<19 then 41 else (if t.val<20 then 22 else 43)) else (if t.val<22 then 30 else (if t.val<23 then 42 else 44)))))
def C0 : Image (b:=true) MixedVertex73M0S04.base 2 where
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
def slot0 (s : Fin 66) (t : Fin 24) (h : p0 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C0.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x4 (by decide) s t h
private def p1 (t : Fin 24) : Fin 66 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 22 else 34)) else (if t.val<4 then 20 else (if t.val<5 then 42 else 21))) else (if t.val<9 then (if t.val<7 then 34 else (if t.val<8 then 35 else 44)) else (if t.val<10 then 41 else (if t.val<11 then 19 else 35)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 30 else (if t.val<14 then 43 else 22)) else (if t.val<16 then 20 else (if t.val<17 then 30 else 29))) else (if t.val<21 then (if t.val<19 then 42 else (if t.val<20 then 21 else 44)) else (if t.val<22 then 29 else (if t.val<23 then 41 else 43)))))
def C1 : Image (b:=true) MixedVertex73M0S04.base 2 where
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
def slot1 (s : Fin 66) (t : Fin 24) (h : p1 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C1.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x8 (by decide) s t h
private def p2 (t : Fin 24) : Fin 66 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 21 else (if t.val<2 then 21 else 41)) else (if t.val<4 then 22 else (if t.val<5 then 41 else 22))) else (if t.val<9 then (if t.val<7 then 41 else (if t.val<8 then 42 else 41)) else (if t.val<10 then 42 else (if t.val<11 then 21 else 42)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 21 else (if t.val<14 then 42 else 21)) else (if t.val<16 then 22 else (if t.val<17 then 21 else 22))) else (if t.val<21 then (if t.val<19 then 41 else (if t.val<20 then 22 else 41)) else (if t.val<22 then 22 else (if t.val<23 then 42 else 42)))))
def C2 : Image (b:=true) MixedVertex73M0S04.base 2 where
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
def slot2 (s : Fin 66) (t : Fin 24) (h : p2 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C2.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x3 (by decide) s t h
private def p3 (t : Fin 16) : Fin 66 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 24 else 24) else (if t.val<3 then 52 else 23)) else (if t.val<6 then (if t.val<5 then 52 else 23) else (if t.val<7 then 52 else 51))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 52 else 51) else (if t.val<11 then 24 else 51)) else (if t.val<14 then (if t.val<13 then 24 else 51) else (if t.val<15 then 23 else 23))))
def C3 : Image (b:=true) MixedVertex73M0S04.base 2 where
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
def slot3 (s : Fin 66) (t : Fin 16) (h : p3 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C3.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x1 (by decide) s t h
private def p4 (t : Fin 16) : Fin 66 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 24 else 24) else (if t.val<3 then 52 else 23)) else (if t.val<6 then (if t.val<5 then 52 else 23) else (if t.val<7 then 57 else 51))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 57 else 51) else (if t.val<11 then 26 else 56)) else (if t.val<14 then (if t.val<13 then 26 else 56) else (if t.val<15 then 25 else 25))))
def C4 : Image (b:=true) MixedVertex73M0S04.base 2 where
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
def slot4 (s : Fin 66) (t : Fin 16) (h : p4 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C4.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x2 (by decide) s t h
private def p5 (t : Fin 16) : Fin 66 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 24 else 26) else (if t.val<3 then 52 else 23)) else (if t.val<6 then (if t.val<5 then 57 else 25) else (if t.val<7 then 52 else 51))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 57 else 56) else (if t.val<11 then 24 else 51)) else (if t.val<14 then (if t.val<13 then 26 else 56) else (if t.val<15 then 23 else 25))))
def C5 : Image (b:=true) MixedVertex73M0S04.base 2 where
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
def slot5 (s : Fin 66) (t : Fin 16) (h : p5 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C5.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x4 (by decide) s t h
private def p6 (t : Fin 16) : Fin 66 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 26 else 26) else (if t.val<3 then 57 else 25)) else (if t.val<6 then (if t.val<5 then 57 else 25) else (if t.val<7 then 57 else 56))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 57 else 56) else (if t.val<11 then 26 else 56)) else (if t.val<14 then (if t.val<13 then 26 else 56) else (if t.val<15 then 25 else 25))))
def C6 : Image (b:=true) MixedVertex73M0S04.base 2 where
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
def slot6 (s : Fin 66) (t : Fin 16) (h : p6 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C6.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x1 (by decide) s t h
private def p7 (t : Fin 24) : Fin 66 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 29 else (if t.val<2 then 29 else 43)) else (if t.val<4 then 30 else (if t.val<5 then 43 else 30))) else (if t.val<9 then (if t.val<7 then 43 else (if t.val<8 then 44 else 43)) else (if t.val<10 then 44 else (if t.val<11 then 29 else 44)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 29 else (if t.val<14 then 44 else 29)) else (if t.val<16 then 30 else (if t.val<17 then 29 else 30))) else (if t.val<21 then (if t.val<19 then 43 else (if t.val<20 then 30 else 43)) else (if t.val<22 then 30 else (if t.val<23 then 44 else 44)))))
def C7 : Image (b:=true) MixedVertex73M0S04.base 2 where
  size := 24
  width := _
  atlas := MixedFan73T07.atlas
  bank := MixedFan73T07Sep.bank
  physical := MixedFan73T07.checked
  separate := MixedFan73T07Sep.separated
  back := by decide
  held := rfl
  image := p7
  tags := by decide
  fixed := by decide
def slot7 (s : Fin 66) (t : Fin 24) (h : p7 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C7.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x3 (by decide) s t h
private def p8 (t : Fin 16) : Fin 66 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 32 else 32) else (if t.val<3 then 62 else 31)) else (if t.val<6 then (if t.val<5 then 62 else 31) else (if t.val<7 then 62 else 61))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 62 else 61) else (if t.val<11 then 32 else 61)) else (if t.val<14 then (if t.val<13 then 32 else 61) else (if t.val<15 then 31 else 31))))
def C8 : Image (b:=true) MixedVertex73M0S04.base 2 where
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
def slot8 (s : Fin 66) (t : Fin 16) (h : p8 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C8.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0xf (by decide) s t h
private def p9 (t : Fin 16) : Fin 66 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 37 else 37) else (if t.val<3 then 54 else 36)) else (if t.val<6 then (if t.val<5 then 54 else 36) else (if t.val<7 then 54 else 53))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 54 else 53) else (if t.val<11 then 37 else 53)) else (if t.val<14 then (if t.val<13 then 37 else 53) else (if t.val<15 then 36 else 36))))
def C9 : Image (b:=true) MixedVertex73M0S04.base 2 where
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
def slot9 (s : Fin 66) (t : Fin 16) (h : p9 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C9.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0xd (by decide) s t h
private def p10 (t : Fin 16) : Fin 66 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 37 else 37) else (if t.val<3 then 54 else 36)) else (if t.val<6 then (if t.val<5 then 54 else 36) else (if t.val<7 then 59 else 53))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 59 else 53) else (if t.val<11 then 46 else 58)) else (if t.val<14 then (if t.val<13 then 46 else 58) else (if t.val<15 then 45 else 45))))
def C10 : Image (b:=true) MixedVertex73M0S04.base 2 where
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
def slot10 (s : Fin 66) (t : Fin 16) (h : p10 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C10.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x2 (by decide) s t h
private def p11 (t : Fin 16) : Fin 66 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 38 else 38) else (if t.val<3 then 38 else 38)) else (if t.val<6 then (if t.val<5 then 38 else 38) else (if t.val<7 then 38 else 38))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 38 else 38) else (if t.val<11 then 38 else 38)) else (if t.val<14 then (if t.val<13 then 38 else 38) else (if t.val<15 then 38 else 38))))
def C11 : Image (b:=true) MixedVertex73M0S04.base 2 where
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
def slot11 (s : Fin 66) (t : Fin 16) (h : p11 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 2 true :=
  C11.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0xf (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S04R2P0001
