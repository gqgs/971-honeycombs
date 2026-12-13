import MixedBatch73M0S07Cols
import MixedFan73T10Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S07R3P0000
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 0 else (if t.val<2 then 0 else 2)) else (if t.val<4 then 2 else (if t.val<5 then 2 else 2))) else (if t.val<9 then (if t.val<7 then 2 else (if t.val<8 then 0 else 0)) else (if t.val<10 then 2 else (if t.val<11 then 0 else 0)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 0 else (if t.val<14 then 0 else 2)) else (if t.val<16 then 0 else (if t.val<17 then 0 else 0))) else (if t.val<21 then (if t.val<19 then 2 else (if t.val<20 then 0 else 2)) else (if t.val<22 then 2 else (if t.val<23 then 2 else 2))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 2 else (if t.val<26 then 2 else 2)) else (if t.val<28 then 2 else (if t.val<29 then 0 else 2))) else (if t.val<33 then (if t.val<31 then 0 else (if t.val<32 then 0 else 0)) else (if t.val<34 then 2 else (if t.val<35 then 0 else 0)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 0 else (if t.val<38 then 0 else 2)) else (if t.val<40 then 0 else (if t.val<41 then 0 else 2))) else (if t.val<45 then (if t.val<43 then 2 else (if t.val<44 then 2 else 2)) else (if t.val<46 then 2 else (if t.val<47 then 0 else 0))))))
def C0 : Image (b:=true) MixedVertex73M0S07.base 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  physical := MixedFan73T10.checked
  separate := MixedFan73T10Sep.separated
  back := by decide
  held := rfl
  image := p0
  tags := by decide
  fixed := by decide
def slot0 (s : Fin 88) (t : Fin 48) (h : p0 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C0.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1ffffffff (by decide) s t h
private def p1 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 0 else (if t.val<2 then 2 else 2)) else (if t.val<4 then 2 else (if t.val<5 then 0 else 0))) else (if t.val<9 then (if t.val<7 then 0 else (if t.val<8 then 0 else 0)) else (if t.val<10 then 2 else (if t.val<11 then 2 else 2)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 2 else (if t.val<14 then 2 else 2)) else (if t.val<16 then 2 else (if t.val<17 then 0 else 0))) else (if t.val<21 then (if t.val<19 then 0 else (if t.val<20 then 0 else 0)) else (if t.val<22 then 0 else (if t.val<23 then 0 else 0))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 2 else (if t.val<26 then 2 else 2)) else (if t.val<28 then 2 else (if t.val<29 then 2 else 2))) else (if t.val<33 then (if t.val<31 then 2 else (if t.val<32 then 2 else 0)) else (if t.val<34 then 0 else (if t.val<35 then 0 else 0)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 0 else (if t.val<38 then 0 else 0)) else (if t.val<40 then 2 else (if t.val<41 then 2 else 2))) else (if t.val<45 then (if t.val<43 then 2 else (if t.val<44 then 2 else 0)) else (if t.val<46 then 0 else (if t.val<47 then 0 else 2))))))
def C1 : Image (b:=true) MixedVertex73M0S07.base 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  physical := MixedFan73T10.checked
  separate := MixedFan73T10Sep.separated
  back := by decide
  held := rfl
  image := p1
  tags := by decide
  fixed := by decide
def slot1 (s : Fin 88) (t : Fin 48) (h : p1 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C1.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1ffffe00000000 (by decide) s t h
private def p2 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 0 else (if t.val<2 then 85 else 2)) else (if t.val<4 then 2 else (if t.val<5 then 87 else 87))) else (if t.val<9 then (if t.val<7 then 87 else (if t.val<8 then 0 else 0)) else (if t.val<10 then 2 else (if t.val<11 then 85 else 85)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 85 else (if t.val<14 then 85 else 2)) else (if t.val<16 then 85 else (if t.val<17 then 0 else 0))) else (if t.val<21 then (if t.val<19 then 87 else (if t.val<20 then 0 else 87)) else (if t.val<22 then 87 else (if t.val<23 then 87 else 87))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 2 else (if t.val<26 then 2 else 2)) else (if t.val<28 then 2 else (if t.val<29 then 85 else 2))) else (if t.val<33 then (if t.val<31 then 85 else (if t.val<32 then 85 else 0)) else (if t.val<34 then 87 else (if t.val<35 then 0 else 0)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 0 else (if t.val<38 then 0 else 87)) else (if t.val<40 then 85 else (if t.val<41 then 85 else 2))) else (if t.val<45 then (if t.val<43 then 2 else (if t.val<44 then 2 else 87)) else (if t.val<46 then 87 else (if t.val<47 then 0 else 85))))))
def C2 : Image (b:=true) MixedVertex73M0S07.base 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  physical := MixedFan73T10.checked
  separate := MixedFan73T10Sep.separated
  back := by decide
  held := rfl
  image := p2
  tags := by decide
  fixed := by decide
def slot2 (s : Fin 88) (t : Fin 48) (h : p2 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C2.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x7fffe0000000000000 (by decide) s t h
private def p3 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 0 else (if t.val<2 then 87 else 2)) else (if t.val<4 then 2 else (if t.val<5 then 85 else 85))) else (if t.val<9 then (if t.val<7 then 85 else (if t.val<8 then 0 else 0)) else (if t.val<10 then 2 else (if t.val<11 then 87 else 87)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 87 else (if t.val<14 then 87 else 2)) else (if t.val<16 then 87 else (if t.val<17 then 0 else 0))) else (if t.val<21 then (if t.val<19 then 85 else (if t.val<20 then 0 else 85)) else (if t.val<22 then 85 else (if t.val<23 then 85 else 85))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 2 else (if t.val<26 then 2 else 2)) else (if t.val<28 then 2 else (if t.val<29 then 87 else 2))) else (if t.val<33 then (if t.val<31 then 87 else (if t.val<32 then 87 else 0)) else (if t.val<34 then 85 else (if t.val<35 then 0 else 0)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 0 else (if t.val<38 then 0 else 85)) else (if t.val<40 then 87 else (if t.val<41 then 87 else 2))) else (if t.val<45 then (if t.val<43 then 2 else (if t.val<44 then 2 else 85)) else (if t.val<46 then 85 else (if t.val<47 then 0 else 87))))))
def C3 : Image (b:=true) MixedVertex73M0S07.base 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  physical := MixedFan73T10.checked
  separate := MixedFan73T10Sep.separated
  back := by decide
  held := rfl
  image := p3
  tags := by decide
  fixed := by decide
def slot3 (s : Fin 88) (t : Fin 48) (h : p3 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C3.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1ffff800000000000000000 (by decide) s t h
private def p4 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 1 else 3)) else (if t.val<4 then 4 else (if t.val<5 then 3 else 4))) else (if t.val<9 then (if t.val<7 then 3 else (if t.val<8 then 6 else 10)) else (if t.val<10 then 3 else (if t.val<11 then 6 else 10)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 1 else (if t.val<14 then 6 else 12)) else (if t.val<16 then 10 else (if t.val<17 then 1 else 6))) else (if t.val<21 then (if t.val<19 then 12 else (if t.val<20 then 10 else 4)) else (if t.val<22 then 12 else (if t.val<23 then 12 else 4))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 4 else (if t.val<26 then 12 else 12)) else (if t.val<28 then 4 else (if t.val<29 then 10 else 12))) else (if t.val<33 then (if t.val<31 then 6 else (if t.val<32 then 1 else 10)) else (if t.val<34 then 12 else (if t.val<35 then 6 else 1)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 10 else (if t.val<38 then 6 else 3)) else (if t.val<40 then 10 else (if t.val<41 then 6 else 3))) else (if t.val<45 then (if t.val<43 then 4 else (if t.val<44 then 3 else 4)) else (if t.val<46 then 3 else (if t.val<47 then 1 else 1))))))
def C4 : Image (b:=true) MixedVertex73M0S07.base 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  physical := MixedFan73T10.checked
  separate := MixedFan73T10Sep.separated
  back := by decide
  held := rfl
  image := p4
  tags := by decide
  fixed := by decide
def slot4 (s : Fin 88) (t : Fin 48) (h : p4 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C4.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x7f0007f (by decide) s t h
private def p5 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 1 else 3)) else (if t.val<4 then 4 else (if t.val<5 then 3 else 4))) else (if t.val<9 then (if t.val<7 then 3 else (if t.val<8 then 6 else 10)) else (if t.val<10 then 3 else (if t.val<11 then 6 else 10)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 1 else (if t.val<14 then 6 else 12)) else (if t.val<16 then 12 else (if t.val<17 then 1 else 6))) else (if t.val<21 then (if t.val<19 then 12 else (if t.val<20 then 12 else 4)) else (if t.val<22 then 12 else (if t.val<23 then 10 else 6))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 4 else (if t.val<26 then 12 else 10)) else (if t.val<28 then 6 else (if t.val<29 then 10 else 10))) else (if t.val<33 then (if t.val<31 then 4 else (if t.val<32 then 3 else 10)) else (if t.val<34 then 10 else (if t.val<35 then 4 else 3)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 12 else (if t.val<38 then 4 else 1)) else (if t.val<40 then 12 else (if t.val<41 then 4 else 1))) else (if t.val<45 then (if t.val<43 then 6 else (if t.val<44 then 1 else 6)) else (if t.val<46 then 1 else (if t.val<47 then 3 else 3))))))
def C5 : Image (b:=true) MixedVertex73M0S07.base 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  physical := MixedFan73T10.checked
  separate := MixedFan73T10Sep.separated
  back := by decide
  held := rfl
  image := p5
  tags := by decide
  fixed := by decide
def slot5 (s : Fin 88) (t : Fin 48) (h : p5 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C5.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1f8000780 (by decide) s t h
private def p6 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 1 else 3)) else (if t.val<4 then 4 else (if t.val<5 then 3 else 4))) else (if t.val<9 then (if t.val<7 then 3 else (if t.val<8 then 6 else 10)) else (if t.val<10 then 3 else (if t.val<11 then 6 else 10)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 1 else (if t.val<14 then 6 else 12)) else (if t.val<16 then 75 else (if t.val<17 then 1 else 6))) else (if t.val<21 then (if t.val<19 then 12 else (if t.val<20 then 75 else 4)) else (if t.val<22 then 12 else (if t.val<23 then 77 else 81))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 4 else (if t.val<26 then 12 else 77)) else (if t.val<28 then 81 else (if t.val<29 then 10 else 77))) else (if t.val<33 then (if t.val<31 then 83 else (if t.val<32 then 84 else 10)) else (if t.val<34 then 77 else (if t.val<35 then 83 else 84)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 75 else (if t.val<38 then 83 else 86)) else (if t.val<40 then 75 else (if t.val<41 then 83 else 86))) else (if t.val<45 then (if t.val<43 then 81 else (if t.val<44 then 86 else 81)) else (if t.val<46 then 86 else (if t.val<47 then 84 else 84))))))
def C6 : Image (b:=true) MixedVertex73M0S07.base 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  physical := MixedFan73T10.checked
  separate := MixedFan73T10Sep.separated
  back := by decide
  held := rfl
  image := p6
  tags := by decide
  fixed := by decide
def slot6 (s : Fin 88) (t : Fin 48) (h : p6 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C6.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xf800 (by decide) s t h
private def p7 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 1 else 3)) else (if t.val<4 then 4 else (if t.val<5 then 3 else 4))) else (if t.val<9 then (if t.val<7 then 3 else (if t.val<8 then 6 else 10)) else (if t.val<10 then 3 else (if t.val<11 then 6 else 10)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 1 else (if t.val<14 then 6 else 12)) else (if t.val<16 then 77 else (if t.val<17 then 1 else 6))) else (if t.val<21 then (if t.val<19 then 12 else (if t.val<20 then 77 else 4)) else (if t.val<22 then 12 else (if t.val<23 then 75 else 83))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 4 else (if t.val<26 then 12 else 75)) else (if t.val<28 then 83 else (if t.val<29 then 10 else 75))) else (if t.val<33 then (if t.val<31 then 81 else (if t.val<32 then 86 else 10)) else (if t.val<34 then 75 else (if t.val<35 then 81 else 86)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 77 else (if t.val<38 then 81 else 84)) else (if t.val<40 then 77 else (if t.val<41 then 81 else 84))) else (if t.val<45 then (if t.val<43 then 83 else (if t.val<44 then 84 else 83)) else (if t.val<46 then 84 else (if t.val<47 then 86 else 86))))))
def C7 : Image (b:=true) MixedVertex73M0S07.base 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  physical := MixedFan73T10.checked
  separate := MixedFan73T10Sep.separated
  back := by decide
  held := rfl
  image := p7
  tags := by decide
  fixed := by decide
def slot7 (s : Fin 88) (t : Fin 48) (h : p7 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C7.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xf0000 (by decide) s t h
private def p8 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 3 else 3)) else (if t.val<4 then 4 else (if t.val<5 then 1 else 6))) else (if t.val<9 then (if t.val<7 then 1 else (if t.val<8 then 6 else 10)) else (if t.val<10 then 3 else (if t.val<11 then 4 else 12)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 3 else (if t.val<14 then 4 else 12)) else (if t.val<16 then 10 else (if t.val<17 then 1 else 6))) else (if t.val<21 then (if t.val<19 then 10 else (if t.val<20 then 12 else 6)) else (if t.val<22 then 10 else (if t.val<23 then 12 else 4))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 4 else (if t.val<26 then 12 else 10)) else (if t.val<28 then 6 else (if t.val<29 then 12 else 10))) else (if t.val<33 then (if t.val<31 then 6 else (if t.val<32 then 1 else 10)) else (if t.val<34 then 12 else (if t.val<35 then 4 else 3)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 12 else (if t.val<38 then 4 else 3)) else (if t.val<40 then 10 else (if t.val<41 then 6 else 1))) else (if t.val<45 then (if t.val<43 then 6 else (if t.val<44 then 1 else 4)) else (if t.val<46 then 3 else (if t.val<47 then 3 else 1))))))
def C8 : Image (b:=true) MixedVertex73M0S07.base 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  physical := MixedFan73T10.checked
  separate := MixedFan73T10Sep.separated
  back := by decide
  held := rfl
  image := p8
  tags := by decide
  fixed := by decide
def slot8 (s : Fin 88) (t : Fin 48) (h : p8 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C8.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xfe00000000 (by decide) s t h
private def p9 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 3 else 3)) else (if t.val<4 then 4 else (if t.val<5 then 1 else 6))) else (if t.val<9 then (if t.val<7 then 1 else (if t.val<8 then 6 else 10)) else (if t.val<10 then 3 else (if t.val<11 then 4 else 12)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 3 else (if t.val<14 then 4 else 12)) else (if t.val<16 then 12 else (if t.val<17 then 1 else 6))) else (if t.val<21 then (if t.val<19 then 10 else (if t.val<20 then 10 else 6)) else (if t.val<22 then 10 else (if t.val<23 then 10 else 6))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 4 else (if t.val<26 then 12 else 12)) else (if t.val<28 then 4 else (if t.val<29 then 12 else 12))) else (if t.val<33 then (if t.val<31 then 4 else (if t.val<32 then 3 else 10)) else (if t.val<34 then 10 else (if t.val<35 then 6 else 1)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 10 else (if t.val<38 then 6 else 1)) else (if t.val<40 then 12 else (if t.val<41 then 4 else 3))) else (if t.val<45 then (if t.val<43 then 4 else (if t.val<44 then 3 else 6)) else (if t.val<46 then 1 else (if t.val<47 then 1 else 3))))))
def C9 : Image (b:=true) MixedVertex73M0S07.base 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  physical := MixedFan73T10.checked
  separate := MixedFan73T10Sep.separated
  back := by decide
  held := rfl
  image := p9
  tags := by decide
  fixed := by decide
def slot9 (s : Fin 88) (t : Fin 48) (h : p9 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C9.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xf0000000000 (by decide) s t h
private def p10 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 3 else 3)) else (if t.val<4 then 4 else (if t.val<5 then 1 else 6))) else (if t.val<9 then (if t.val<7 then 1 else (if t.val<8 then 6 else 10)) else (if t.val<10 then 3 else (if t.val<11 then 4 else 12)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 3 else (if t.val<14 then 4 else 12)) else (if t.val<16 then 75 else (if t.val<17 then 1 else 6))) else (if t.val<21 then (if t.val<19 then 10 else (if t.val<20 then 77 else 6)) else (if t.val<22 then 10 else (if t.val<23 then 77 else 81))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 4 else (if t.val<26 then 12 else 75)) else (if t.val<28 then 83 else (if t.val<29 then 12 else 75))) else (if t.val<33 then (if t.val<31 then 83 else (if t.val<32 then 84 else 10)) else (if t.val<34 then 77 else (if t.val<35 then 81 else 86)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 77 else (if t.val<38 then 81 else 86)) else (if t.val<40 then 75 else (if t.val<41 then 83 else 84))) else (if t.val<45 then (if t.val<43 then 83 else (if t.val<44 then 84 else 81)) else (if t.val<46 then 86 else (if t.val<47 then 86 else 84))))))
def C10 : Image (b:=true) MixedVertex73M0S07.base 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  physical := MixedFan73T10.checked
  separate := MixedFan73T10Sep.separated
  back := by decide
  held := rfl
  image := p10
  tags := by decide
  fixed := by decide
def slot10 (s : Fin 88) (t : Fin 48) (h : p10 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C10.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1f00000000000 (by decide) s t h
private def p11 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 3 else 3)) else (if t.val<4 then 4 else (if t.val<5 then 1 else 6))) else (if t.val<9 then (if t.val<7 then 1 else (if t.val<8 then 6 else 10)) else (if t.val<10 then 3 else (if t.val<11 then 4 else 12)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 3 else (if t.val<14 then 4 else 12)) else (if t.val<16 then 77 else (if t.val<17 then 1 else 6))) else (if t.val<21 then (if t.val<19 then 10 else (if t.val<20 then 75 else 6)) else (if t.val<22 then 10 else (if t.val<23 then 75 else 83))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 4 else (if t.val<26 then 12 else 77)) else (if t.val<28 then 81 else (if t.val<29 then 12 else 77))) else (if t.val<33 then (if t.val<31 then 81 else (if t.val<32 then 86 else 10)) else (if t.val<34 then 75 else (if t.val<35 then 83 else 84)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 75 else (if t.val<38 then 83 else 84)) else (if t.val<40 then 77 else (if t.val<41 then 81 else 86))) else (if t.val<45 then (if t.val<43 then 81 else (if t.val<44 then 86 else 83)) else (if t.val<46 then 84 else (if t.val<47 then 84 else 86))))))
def C11 : Image (b:=true) MixedVertex73M0S07.base 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  physical := MixedFan73T10.checked
  separate := MixedFan73T10Sep.separated
  back := by decide
  held := rfl
  image := p11
  tags := by decide
  fixed := by decide
def slot11 (s : Fin 88) (t : Fin 48) (h : p11 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C11.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1e000000000000 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S07R3P0000
