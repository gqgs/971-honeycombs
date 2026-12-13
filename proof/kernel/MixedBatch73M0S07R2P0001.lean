import MixedBatch73M0S07Cols
import MixedFan73T06Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S07R2P0001
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 10 else 10) else (if t.val<3 then 4 else 11)) else (if t.val<6 then (if t.val<5 then 4 else 11) else (if t.val<7 then 81 else 5))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 81 else 5) else (if t.val<11 then 75 else 80)) else (if t.val<14 then (if t.val<13 then 75 else 80) else (if t.val<15 then 74 else 74))))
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
  C0.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x3e0000000000000 (by decide) s t h
private def p1 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 10 else 12) else (if t.val<3 then 4 else 11)) else (if t.val<6 then (if t.val<5 then 6 else 13) else (if t.val<7 then 81 else 5))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 83 else 7) else (if t.val<11 then 75 else 80)) else (if t.val<14 then (if t.val<13 then 77 else 82) else (if t.val<15 then 74 else 76))))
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
  C1.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x3c00000000000000 (by decide) s t h
private def p2 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 10 else 75) else (if t.val<3 then 4 else 11)) else (if t.val<6 then (if t.val<5 then 81 else 74) else (if t.val<7 then 81 else 5))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 4 else 80) else (if t.val<11 then 75 else 80)) else (if t.val<14 then (if t.val<13 then 10 else 5) else (if t.val<15 then 74 else 11))))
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
  C2.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x7c000000000000000 (by decide) s t h
private def p3 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 10 else 77) else (if t.val<3 then 4 else 11)) else (if t.val<6 then (if t.val<5 then 83 else 76) else (if t.val<7 then 81 else 5))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 6 else 82) else (if t.val<11 then 75 else 80)) else (if t.val<14 then (if t.val<13 then 12 else 7) else (if t.val<15 then 74 else 13))))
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
  C3.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x780000000000000000 (by decide) s t h
private def p4 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 10 else 10) else (if t.val<3 then 4 else 11)) else (if t.val<6 then (if t.val<5 then 4 else 11) else (if t.val<7 then 83 else 5))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 83 else 5) else (if t.val<11 then 77 else 82)) else (if t.val<14 then (if t.val<13 then 77 else 82) else (if t.val<15 then 76 else 76))))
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
  C4.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xf800000000000000000 (by decide) s t h
private def p5 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 10 else 12) else (if t.val<3 then 4 else 11)) else (if t.val<6 then (if t.val<5 then 6 else 13) else (if t.val<7 then 83 else 5))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 81 else 7) else (if t.val<11 then 77 else 82)) else (if t.val<14 then (if t.val<13 then 75 else 80) else (if t.val<15 then 76 else 74))))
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
  C5.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xf0000000000000000000 (by decide) s t h
private def p6 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 10 else 75) else (if t.val<3 then 4 else 11)) else (if t.val<6 then (if t.val<5 then 81 else 74) else (if t.val<7 then 83 else 5))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 6 else 80) else (if t.val<11 then 77 else 82)) else (if t.val<14 then (if t.val<13 then 12 else 7) else (if t.val<15 then 76 else 13))))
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
  C6.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1f00000000000000000000 (by decide) s t h
private def p7 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 10 else 77) else (if t.val<3 then 4 else 11)) else (if t.val<6 then (if t.val<5 then 83 else 76) else (if t.val<7 then 83 else 5))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 4 else 82) else (if t.val<11 then 77 else 82)) else (if t.val<14 then (if t.val<13 then 10 else 5) else (if t.val<15 then 76 else 11))))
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
  C7.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1e000000000000000000000 (by decide) s t h
private def p8 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 12 else 12) else (if t.val<3 then 6 else 13)) else (if t.val<6 then (if t.val<5 then 6 else 13) else (if t.val<7 then 6 else 7))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 6 else 7) else (if t.val<11 then 12 else 7)) else (if t.val<14 then (if t.val<13 then 12 else 7) else (if t.val<15 then 13 else 13))))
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
  C8.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x7f0007f (by decide) s t h
private def p9 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 12 else 77) else (if t.val<3 then 6 else 13)) else (if t.val<6 then (if t.val<5 then 83 else 76) else (if t.val<7 then 6 else 7))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 83 else 82) else (if t.val<11 then 12 else 7)) else (if t.val<14 then (if t.val<13 then 77 else 82) else (if t.val<15 then 13 else 76))))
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
  C9.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xf800 (by decide) s t h
private def p10 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 12 else 75) else (if t.val<3 then 6 else 13)) else (if t.val<6 then (if t.val<5 then 81 else 74) else (if t.val<7 then 6 else 7))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 81 else 80) else (if t.val<11 then 12 else 7)) else (if t.val<14 then (if t.val<13 then 75 else 80) else (if t.val<15 then 13 else 74))))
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
  C10.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xf0000 (by decide) s t h
private def p11 (t : Fin 16) : Fin 88 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 12 else 12) else (if t.val<3 then 6 else 13)) else (if t.val<6 then (if t.val<5 then 6 else 13) else (if t.val<7 then 83 else 7))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 83 else 7) else (if t.val<11 then 77 else 82)) else (if t.val<14 then (if t.val<13 then 77 else 82) else (if t.val<15 then 76 else 76))))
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
  C11.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x3e0000000000000 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S07R2P0001
