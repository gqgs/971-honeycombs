import MixedBatch73M0S08Cols
import MixedFan73T05Sep
import MixedFan73T06Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S08R2P0014
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 110 else 110) else (if t.val<3 then 125 else 109)) else (if t.val<6 then (if t.val<5 then 125 else 109) else (if t.val<7 then 125 else 124))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 125 else 124) else (if t.val<11 then 110 else 124)) else (if t.val<14 then (if t.val<13 then 110 else 124) else (if t.val<15 then 109 else 109))))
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
  C0.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xf0fff000000000000000000000000f0000fff (by decide) s t h
private def p1 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 116 else 116) else (if t.val<3 then 127 else 115)) else (if t.val<6 then (if t.val<5 then 127 else 115) else (if t.val<7 then 127 else 126))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 127 else 126) else (if t.val<11 then 116 else 126)) else (if t.val<14 then (if t.val<13 then 116 else 126) else (if t.val<15 then 115 else 115))))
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
  C1.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x30000000ffff000000000000000003f000000fffffff (by decide) s t h
private def p2 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 120 else 120) else (if t.val<3 then 128 else 121)) else (if t.val<6 then (if t.val<5 then 128 else 121) else (if t.val<7 then 128 else 129))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 128 else 129) else (if t.val<11 then 120 else 129)) else (if t.val<14 then (if t.val<13 then 120 else 129) else (if t.val<15 then 121 else 121))))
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
  C2.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfffffffff0000fffffffff (by decide) s t h
private def p3 (t : Fin 16) : Fin 132 := (if t.val<8 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 130 else 130) else (if t.val<3 then 130 else 131)) else (if t.val<6 then (if t.val<5 then 130 else 131) else (if t.val<7 then 130 else 131))) else (if t.val<12 then (if t.val<10 then (if t.val<9 then 130 else 131) else (if t.val<11 then 130 else 131)) else (if t.val<14 then (if t.val<13 then 130 else 131) else (if t.val<15 then 131 else 131))))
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
  C3.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3ffff000000fffff0000000000fffffffff0000fffffffff (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S08R2P0014
