import MixedBatch73M0S07W1N2Cols
import MixedFan73T05Sep
import MixedFan73T06Sep
import MixedFan73T07Sep
import MixedFan73T08Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S07W1N2R2P0001
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 32 else 32) else (if t.val<3 then 54 else 33)) else (if t.val<6 then (if t.val<5 then 54 else 33) else (if t.val<7 then 54 else 55))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 54 else 55) else (if t.val<11 then 32 else 55)) else (if t.val<14 then (if t.val<13 then 32 else 55) else (if t.val<15 then 33 else 33))))
def C0 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot0 (s : Fin 88) (t : Fin 16) (h : p0 t=s) :
    Entry 2 MixedBatch73M0S07W1N2Cols.rows s 2 true :=
  C0.entry 2 MixedBatch73M0S07W1N2Cols.cols MixedBatch73M0S07W1N2Cols.distinct 0x3 (by decide) s t h
private def p1 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 38 else 38) else (if t.val<3 then 48 else 39)) else (if t.val<6 then (if t.val<5 then 48 else 39) else (if t.val<7 then 49 else 49))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 49 else 49) else (if t.val<11 then 39 else 48)) else (if t.val<14 then (if t.val<13 then 39 else 48) else (if t.val<15 then 38 else 38))))
def C1 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot1 (s : Fin 88) (t : Fin 16) (h : p1 t=s) :
    Entry 2 MixedBatch73M0S07W1N2Cols.rows s 2 true :=
  C1.entry 2 MixedBatch73M0S07W1N2Cols.cols MixedBatch73M0S07W1N2Cols.distinct 0x1 (by decide) s t h
private def p2 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 38 else 39) else (if t.val<3 then 48 else 39)) else (if t.val<6 then (if t.val<5 then 49 else 38) else (if t.val<7 then 49 else 49))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 48 else 48) else (if t.val<11 then 39 else 48)) else (if t.val<14 then (if t.val<13 then 38 else 49) else (if t.val<15 then 38 else 39))))
def C2 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot2 (s : Fin 88) (t : Fin 16) (h : p2 t=s) :
    Entry 2 MixedBatch73M0S07W1N2Cols.rows s 2 true :=
  C2.entry 2 MixedBatch73M0S07W1N2Cols.cols MixedBatch73M0S07W1N2Cols.distinct 0x2 (by decide) s t h
private def p3 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 56 else 56) else (if t.val<3 then 40 else 57)) else (if t.val<6 then (if t.val<5 then 40 else 57) else (if t.val<7 then 40 else 41))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 40 else 41) else (if t.val<11 then 56 else 41)) else (if t.val<14 then (if t.val<13 then 56 else 41) else (if t.val<15 then 57 else 57))))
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
    Entry 2 MixedBatch73M0S07W1N2Cols.rows s 2 true :=
  C3.entry 2 MixedBatch73M0S07W1N2Cols.cols MixedBatch73M0S07W1N2Cols.distinct 0x1 (by decide) s t h
private def p4 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 66 else 66) else (if t.val<3 then 42 else 67)) else (if t.val<6 then (if t.val<5 then 42 else 67) else (if t.val<7 then 42 else 43))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 42 else 43) else (if t.val<11 then 66 else 43)) else (if t.val<14 then (if t.val<13 then 66 else 43) else (if t.val<15 then 67 else 67))))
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
    Entry 2 MixedBatch73M0S07W1N2Cols.rows s 2 true :=
  C4.entry 2 MixedBatch73M0S07W1N2Cols.cols MixedBatch73M0S07W1N2Cols.distinct 0x1 (by decide) s t h
private def p5 (t : Fin 24) : Fin 88 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 60 else (if t.val<2 then 60 else 70)) else (if t.val<4 then 61 else (if t.val<5 then 70 else 61))) else (if t.val<9 then (if t.val<7 then 70 else (if t.val<8 then 71 else 70)) else (if t.val<10 then 71 else (if t.val<11 then 60 else 71)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 60 else (if t.val<14 then 71 else 60)) else (if t.val<16 then 61 else (if t.val<17 then 60 else 61))) else (if t.val<21 then (if t.val<19 then 70 else (if t.val<20 then 61 else 70)) else (if t.val<22 then 61 else (if t.val<23 then 71 else 71)))))
def C5 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot5 (s : Fin 88) (t : Fin 24) (h : p5 t=s) :
    Entry 2 MixedBatch73M0S07W1N2Cols.rows s 2 true :=
  C5.entry 2 MixedBatch73M0S07W1N2Cols.cols MixedBatch73M0S07W1N2Cols.distinct 0x3 (by decide) s t h
private def p6 (t : Fin 24) : Fin 88 := (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 62 else (if t.val<2 then 62 else 72)) else (if t.val<4 then 63 else (if t.val<5 then 72 else 63))) else (if t.val<9 then (if t.val<7 then 72 else (if t.val<8 then 73 else 72)) else (if t.val<10 then 73 else (if t.val<11 then 62 else 73)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 62 else (if t.val<14 then 73 else 62)) else (if t.val<16 then 63 else (if t.val<17 then 62 else 63))) else (if t.val<21 then (if t.val<19 then 72 else (if t.val<20 then 63 else 72)) else (if t.val<22 then 63 else (if t.val<23 then 73 else 73)))))
def C6 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot6 (s : Fin 88) (t : Fin 24) (h : p6 t=s) :
    Entry 2 MixedBatch73M0S07W1N2Cols.rows s 2 true :=
  C6.entry 2 MixedBatch73M0S07W1N2Cols.cols MixedBatch73M0S07W1N2Cols.distinct 0x3 (by decide) s t h
private def p7 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 64 else 64) else (if t.val<3 then 78 else 65)) else (if t.val<6 then (if t.val<5 then 78 else 65) else (if t.val<7 then 78 else 79))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 78 else 79) else (if t.val<11 then 64 else 79)) else (if t.val<14 then (if t.val<13 then 64 else 79) else (if t.val<15 then 65 else 65))))
def C7 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot7 (s : Fin 88) (t : Fin 16) (h : p7 t=s) :
    Entry 2 MixedBatch73M0S07W1N2Cols.rows s 2 true :=
  C7.entry 2 MixedBatch73M0S07W1N2Cols.cols MixedBatch73M0S07W1N2Cols.distinct 0x3 (by decide) s t h
private def p8 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 75 else 75) else (if t.val<3 then 81 else 74)) else (if t.val<6 then (if t.val<5 then 81 else 74) else (if t.val<7 then 81 else 80))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 81 else 80) else (if t.val<11 then 75 else 80)) else (if t.val<14 then (if t.val<13 then 75 else 80) else (if t.val<15 then 74 else 74))))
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
    Entry 2 MixedBatch73M0S07W1N2Cols.rows s 2 true :=
  C8.entry 2 MixedBatch73M0S07W1N2Cols.cols MixedBatch73M0S07W1N2Cols.distinct 0x3 (by decide) s t h
private def p9 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 77 else 77) else (if t.val<3 then 83 else 76)) else (if t.val<6 then (if t.val<5 then 83 else 76) else (if t.val<7 then 83 else 82))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 83 else 82) else (if t.val<11 then 77 else 82)) else (if t.val<14 then (if t.val<13 then 77 else 82) else (if t.val<15 then 76 else 76))))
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
    Entry 2 MixedBatch73M0S07W1N2Cols.rows s 2 true :=
  C9.entry 2 MixedBatch73M0S07W1N2Cols.cols MixedBatch73M0S07W1N2Cols.distinct 0x3 (by decide) s t h
private def p10 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 84 else 84) else (if t.val<3 then 86 else 85)) else (if t.val<6 then (if t.val<5 then 86 else 85) else (if t.val<7 then 86 else 87))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 86 else 87) else (if t.val<11 then 84 else 87)) else (if t.val<14 then (if t.val<13 then 84 else 87) else (if t.val<15 then 85 else 85))))
def C10 : Image (b:=true) MixedVertex73M0S07.base 2 where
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
def slot10 (s : Fin 88) (t : Fin 16) (h : p10 t=s) :
    Entry 2 MixedBatch73M0S07W1N2Cols.rows s 2 true :=
  C10.entry 2 MixedBatch73M0S07W1N2Cols.cols MixedBatch73M0S07W1N2Cols.distinct 0x3 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S07W1N2R2P0001
