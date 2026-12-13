import MixedBatch73M0S07Cols
import MixedFan73T10Sep
import MixedFan73T11Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S07R3P0001
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 84 else 3)) else (if t.val<4 then 4 else (if t.val<5 then 86 else 81))) else (if t.val<9 then (if t.val<7 then 86 else (if t.val<8 then 6 else 10)) else (if t.val<10 then 3 else (if t.val<11 then 83 else 75)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 84 else (if t.val<14 then 83 else 12)) else (if t.val<16 then 10 else (if t.val<17 then 1 else 6))) else (if t.val<21 then (if t.val<19 then 77 else (if t.val<20 then 75 else 81)) else (if t.val<22 then 77 else (if t.val<23 then 12 else 4))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 4 else (if t.val<26 then 12 else 77)) else (if t.val<28 then 81 else (if t.val<29 then 75 else 77))) else (if t.val<33 then (if t.val<31 then 6 else (if t.val<32 then 1 else 10)) else (if t.val<34 then 12 else (if t.val<35 then 83 else 84)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 75 else (if t.val<38 then 83 else 3)) else (if t.val<40 then 10 else (if t.val<41 then 6 else 86))) else (if t.val<45 then (if t.val<43 then 81 else (if t.val<44 then 86 else 4)) else (if t.val<46 then 3 else (if t.val<47 then 84 else 1))))))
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
  C0.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x3e0000000000000 (by decide) s t h
private def p1 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 84 else 3)) else (if t.val<4 then 4 else (if t.val<5 then 86 else 81))) else (if t.val<9 then (if t.val<7 then 86 else (if t.val<8 then 6 else 10)) else (if t.val<10 then 3 else (if t.val<11 then 83 else 75)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 84 else (if t.val<14 then 83 else 12)) else (if t.val<16 then 12 else (if t.val<17 then 1 else 6))) else (if t.val<21 then (if t.val<19 then 77 else (if t.val<20 then 77 else 81)) else (if t.val<22 then 77 else (if t.val<23 then 10 else 6))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 4 else (if t.val<26 then 12 else 75)) else (if t.val<28 then 83 else (if t.val<29 then 75 else 75))) else (if t.val<33 then (if t.val<31 then 4 else (if t.val<32 then 3 else 10)) else (if t.val<34 then 10 else (if t.val<35 then 81 else 86)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 77 else (if t.val<38 then 81 else 1)) else (if t.val<40 then 12 else (if t.val<41 then 4 else 84))) else (if t.val<45 then (if t.val<43 then 83 else (if t.val<44 then 84 else 6)) else (if t.val<46 then 1 else (if t.val<47 then 86 else 3))))))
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
  C1.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x3c00000000000000 (by decide) s t h
private def p2 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 84 else 3)) else (if t.val<4 then 4 else (if t.val<5 then 86 else 81))) else (if t.val<9 then (if t.val<7 then 86 else (if t.val<8 then 6 else 10)) else (if t.val<10 then 3 else (if t.val<11 then 83 else 75)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 84 else (if t.val<14 then 83 else 12)) else (if t.val<16 then 75 else (if t.val<17 then 1 else 6))) else (if t.val<21 then (if t.val<19 then 77 else (if t.val<20 then 10 else 81)) else (if t.val<22 then 77 else (if t.val<23 then 77 else 81))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 4 else (if t.val<26 then 12 else 12)) else (if t.val<28 then 4 else (if t.val<29 then 75 else 12))) else (if t.val<33 then (if t.val<31 then 83 else (if t.val<32 then 84 else 10)) else (if t.val<34 then 77 else (if t.val<35 then 6 else 1)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 10 else (if t.val<38 then 6 else 86)) else (if t.val<40 then 75 else (if t.val<41 then 83 else 3))) else (if t.val<45 then (if t.val<43 then 4 else (if t.val<44 then 3 else 81)) else (if t.val<46 then 86 else (if t.val<47 then 1 else 84))))))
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
  C2.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x7c000000000000000 (by decide) s t h
private def p3 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 84 else 3)) else (if t.val<4 then 4 else (if t.val<5 then 86 else 81))) else (if t.val<9 then (if t.val<7 then 86 else (if t.val<8 then 6 else 10)) else (if t.val<10 then 3 else (if t.val<11 then 83 else 75)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 84 else (if t.val<14 then 83 else 12)) else (if t.val<16 then 77 else (if t.val<17 then 1 else 6))) else (if t.val<21 then (if t.val<19 then 77 else (if t.val<20 then 12 else 81)) else (if t.val<22 then 77 else (if t.val<23 then 75 else 83))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 4 else (if t.val<26 then 12 else 10)) else (if t.val<28 then 6 else (if t.val<29 then 75 else 10))) else (if t.val<33 then (if t.val<31 then 81 else (if t.val<32 then 86 else 10)) else (if t.val<34 then 75 else (if t.val<35 then 4 else 3)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 12 else (if t.val<38 then 4 else 84)) else (if t.val<40 then 77 else (if t.val<41 then 81 else 1))) else (if t.val<45 then (if t.val<43 then 6 else (if t.val<44 then 1 else 83)) else (if t.val<46 then 84 else (if t.val<47 then 3 else 86))))))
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
  C3.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x780000000000000000 (by decide) s t h
private def p4 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 86 else 3)) else (if t.val<4 then 4 else (if t.val<5 then 84 else 83))) else (if t.val<9 then (if t.val<7 then 84 else (if t.val<8 then 6 else 10)) else (if t.val<10 then 3 else (if t.val<11 then 81 else 77)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 86 else (if t.val<14 then 81 else 12)) else (if t.val<16 then 10 else (if t.val<17 then 1 else 6))) else (if t.val<21 then (if t.val<19 then 75 else (if t.val<20 then 77 else 83)) else (if t.val<22 then 75 else (if t.val<23 then 12 else 4))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 4 else (if t.val<26 then 12 else 75)) else (if t.val<28 then 83 else (if t.val<29 then 77 else 75))) else (if t.val<33 then (if t.val<31 then 6 else (if t.val<32 then 1 else 10)) else (if t.val<34 then 12 else (if t.val<35 then 81 else 86)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 77 else (if t.val<38 then 81 else 3)) else (if t.val<40 then 10 else (if t.val<41 then 6 else 84))) else (if t.val<45 then (if t.val<43 then 83 else (if t.val<44 then 84 else 4)) else (if t.val<46 then 3 else (if t.val<47 then 86 else 1))))))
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
  C4.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xf800000000000000000 (by decide) s t h
private def p5 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 86 else 3)) else (if t.val<4 then 4 else (if t.val<5 then 84 else 83))) else (if t.val<9 then (if t.val<7 then 84 else (if t.val<8 then 6 else 10)) else (if t.val<10 then 3 else (if t.val<11 then 81 else 77)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 86 else (if t.val<14 then 81 else 12)) else (if t.val<16 then 12 else (if t.val<17 then 1 else 6))) else (if t.val<21 then (if t.val<19 then 75 else (if t.val<20 then 75 else 83)) else (if t.val<22 then 75 else (if t.val<23 then 10 else 6))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 4 else (if t.val<26 then 12 else 77)) else (if t.val<28 then 81 else (if t.val<29 then 77 else 77))) else (if t.val<33 then (if t.val<31 then 4 else (if t.val<32 then 3 else 10)) else (if t.val<34 then 10 else (if t.val<35 then 83 else 84)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 75 else (if t.val<38 then 83 else 1)) else (if t.val<40 then 12 else (if t.val<41 then 4 else 86))) else (if t.val<45 then (if t.val<43 then 81 else (if t.val<44 then 86 else 6)) else (if t.val<46 then 1 else (if t.val<47 then 84 else 3))))))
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
  C5.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xf0000000000000000000 (by decide) s t h
private def p6 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 86 else 3)) else (if t.val<4 then 4 else (if t.val<5 then 84 else 83))) else (if t.val<9 then (if t.val<7 then 84 else (if t.val<8 then 6 else 10)) else (if t.val<10 then 3 else (if t.val<11 then 81 else 77)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 86 else (if t.val<14 then 81 else 12)) else (if t.val<16 then 75 else (if t.val<17 then 1 else 6))) else (if t.val<21 then (if t.val<19 then 75 else (if t.val<20 then 12 else 83)) else (if t.val<22 then 75 else (if t.val<23 then 77 else 81))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 4 else (if t.val<26 then 12 else 10)) else (if t.val<28 then 6 else (if t.val<29 then 77 else 10))) else (if t.val<33 then (if t.val<31 then 83 else (if t.val<32 then 84 else 10)) else (if t.val<34 then 77 else (if t.val<35 then 4 else 3)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 12 else (if t.val<38 then 4 else 86)) else (if t.val<40 then 75 else (if t.val<41 then 83 else 1))) else (if t.val<45 then (if t.val<43 then 6 else (if t.val<44 then 1 else 81)) else (if t.val<46 then 86 else (if t.val<47 then 3 else 84))))))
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
  C6.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1f00000000000000000000 (by decide) s t h
private def p7 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 86 else 3)) else (if t.val<4 then 4 else (if t.val<5 then 84 else 83))) else (if t.val<9 then (if t.val<7 then 84 else (if t.val<8 then 6 else 10)) else (if t.val<10 then 3 else (if t.val<11 then 81 else 77)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 86 else (if t.val<14 then 81 else 12)) else (if t.val<16 then 77 else (if t.val<17 then 1 else 6))) else (if t.val<21 then (if t.val<19 then 75 else (if t.val<20 then 10 else 83)) else (if t.val<22 then 75 else (if t.val<23 then 75 else 83))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 4 else (if t.val<26 then 12 else 12)) else (if t.val<28 then 4 else (if t.val<29 then 77 else 12))) else (if t.val<33 then (if t.val<31 then 81 else (if t.val<32 then 86 else 10)) else (if t.val<34 then 75 else (if t.val<35 then 6 else 1)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 10 else (if t.val<38 then 6 else 84)) else (if t.val<40 then 77 else (if t.val<41 then 81 else 3))) else (if t.val<45 then (if t.val<43 then 4 else (if t.val<44 then 3 else 83)) else (if t.val<46 then 84 else (if t.val<47 then 1 else 86))))))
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
  C7.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1e000000000000000000000 (by decide) s t h
private def p8 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 14 else 14) else (if t.val<3 then 24 else 11)) else (if t.val<6 then (if t.val<5 then 24 else 11) else (if t.val<7 then 24 else (if t.val<8 then 22 else 5)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 24 else 22) else (if t.val<12 then 5 else 14)) else (if t.val<15 then (if t.val<14 then 22 else 8) else (if t.val<16 then 5 else (if t.val<17 then 14 else 22))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 8 else 5) else (if t.val<21 then 14 else 11)) else (if t.val<24 then (if t.val<23 then 8 else 8) else (if t.val<25 then 11 else (if t.val<26 then 14 else 11)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 8 else 8) else (if t.val<30 then 11 else 24)) else (if t.val<33 then (if t.val<32 then 11 else 5) else (if t.val<34 then 8 else (if t.val<35 then 22 else 14)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 24 else 11) else (if t.val<39 then 5 else 8)) else (if t.val<42 then (if t.val<41 then 22 else 14) else (if t.val<43 then 22 else (if t.val<44 then 5 else 5)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 22 else 24) else (if t.val<48 then 22 else 5)) else (if t.val<51 then (if t.val<50 then 5 else 22) else (if t.val<52 then 24 else (if t.val<53 then 8 else 5))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 11 else 24) else (if t.val<57 then 8 else 5)) else (if t.val<60 then (if t.val<59 then 11 else 24) else (if t.val<61 then 8 else (if t.val<62 then 11 else 14)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 8 else 11) else (if t.val<66 then 14 else 22)) else (if t.val<69 then (if t.val<68 then 14 else 22) else (if t.val<70 then 14 else (if t.val<71 then 24 else 24)))))))
def C8 : Image (b:=true) MixedVertex73M0S07.base 3 where
  size := 72
  width := _
  atlas := MixedFan73T11.atlas
  bank := MixedFan73T11Sep.bank
  physical := MixedFan73T11.checked
  separate := MixedFan73T11Sep.separated
  back := by decide
  held := rfl
  image := p8
  tags := by decide
  fixed := by decide
def slot8 (s : Fin 88) (t : Fin 72) (h : p8 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C8.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x7f0007f (by decide) s t h
private def p9 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 14 else 16) else (if t.val<3 then 24 else 11)) else (if t.val<6 then (if t.val<5 then 26 else 13) else (if t.val<7 then 26 else (if t.val<8 then 22 else 5)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 24 else 23) else (if t.val<12 then 7 else 16)) else (if t.val<15 then (if t.val<14 then 23 else 8) else (if t.val<16 then 5 else (if t.val<17 then 14 else 22))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 9 else 7) else (if t.val<21 then 14 else 13)) else (if t.val<24 then (if t.val<23 then 9 else 8) else (if t.val<25 then 11 else (if t.val<26 then 16 else 11)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 8 else 9) else (if t.val<30 then 13 else 24)) else (if t.val<33 then (if t.val<32 then 11 else 7) else (if t.val<34 then 9 else (if t.val<35 then 22 else 14)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 26 else 13) else (if t.val<39 then 5 else 8)) else (if t.val<42 then (if t.val<41 then 23 else 16) else (if t.val<43 then 22 else (if t.val<44 then 5 else 7)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 23 else 24) else (if t.val<48 then 23 else 7)) else (if t.val<51 then (if t.val<50 then 5 else 22) else (if t.val<52 then 26 else (if t.val<53 then 8 else 5))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 13 else 26) else (if t.val<57 then 9 else 7)) else (if t.val<60 then (if t.val<59 then 11 else 24) else (if t.val<61 then 8 else (if t.val<62 then 11 else 16)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 9 else 13) else (if t.val<66 then 14 else 22)) else (if t.val<69 then (if t.val<68 then 14 else 23) else (if t.val<70 then 16 else (if t.val<71 then 24 else 26)))))))
def C9 : Image (b:=true) MixedVertex73M0S07.base 3 where
  size := 72
  width := _
  atlas := MixedFan73T11.atlas
  bank := MixedFan73T11Sep.bank
  physical := MixedFan73T11.checked
  separate := MixedFan73T11Sep.separated
  back := by decide
  held := rfl
  image := p9
  tags := by decide
  fixed := by decide
def slot9 (s : Fin 88) (t : Fin 72) (h : p9 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C9.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1f8000780 (by decide) s t h
private def p10 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 14 else 71) else (if t.val<3 then 24 else 11)) else (if t.val<6 then (if t.val<5 then 61 else 74) else (if t.val<7 then 61 else (if t.val<8 then 22 else 5)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 24 else 64) else (if t.val<12 then 80 else 71)) else (if t.val<15 then (if t.val<14 then 64 else 8) else (if t.val<16 then 5 else (if t.val<17 then 14 else 22))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 78 else 80) else (if t.val<21 then 14 else 74)) else (if t.val<24 then (if t.val<23 then 78 else 8) else (if t.val<25 then 11 else (if t.val<26 then 71 else 11)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 8 else 78) else (if t.val<30 then 74 else 24)) else (if t.val<33 then (if t.val<32 then 11 else 80) else (if t.val<34 then 78 else (if t.val<35 then 22 else 14)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 61 else 74) else (if t.val<39 then 5 else 8)) else (if t.val<42 then (if t.val<41 then 64 else 71) else (if t.val<43 then 22 else (if t.val<44 then 5 else 80)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 64 else 24) else (if t.val<48 then 64 else 80)) else (if t.val<51 then (if t.val<50 then 5 else 22) else (if t.val<52 then 61 else (if t.val<53 then 8 else 5))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 74 else 61) else (if t.val<57 then 78 else 80)) else (if t.val<60 then (if t.val<59 then 11 else 24) else (if t.val<61 then 8 else (if t.val<62 then 11 else 71)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 78 else 74) else (if t.val<66 then 14 else 22)) else (if t.val<69 then (if t.val<68 then 14 else 64) else (if t.val<70 then 71 else (if t.val<71 then 24 else 61)))))))
def C10 : Image (b:=true) MixedVertex73M0S07.base 3 where
  size := 72
  width := _
  atlas := MixedFan73T11.atlas
  bank := MixedFan73T11Sep.bank
  physical := MixedFan73T11.checked
  separate := MixedFan73T11Sep.separated
  back := by decide
  held := rfl
  image := p10
  tags := by decide
  fixed := by decide
def slot10 (s : Fin 88) (t : Fin 72) (h : p10 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C10.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xf800 (by decide) s t h
private def p11 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 14 else 73) else (if t.val<3 then 24 else 11)) else (if t.val<6 then (if t.val<5 then 63 else 76) else (if t.val<7 then 63 else (if t.val<8 then 22 else 5)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 24 else 65) else (if t.val<12 then 82 else 73)) else (if t.val<15 then (if t.val<14 then 65 else 8) else (if t.val<16 then 5 else (if t.val<17 then 14 else 22))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 79 else 82) else (if t.val<21 then 14 else 76)) else (if t.val<24 then (if t.val<23 then 79 else 8) else (if t.val<25 then 11 else (if t.val<26 then 73 else 11)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 8 else 79) else (if t.val<30 then 76 else 24)) else (if t.val<33 then (if t.val<32 then 11 else 82) else (if t.val<34 then 79 else (if t.val<35 then 22 else 14)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 63 else 76) else (if t.val<39 then 5 else 8)) else (if t.val<42 then (if t.val<41 then 65 else 73) else (if t.val<43 then 22 else (if t.val<44 then 5 else 82)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 65 else 24) else (if t.val<48 then 65 else 82)) else (if t.val<51 then (if t.val<50 then 5 else 22) else (if t.val<52 then 63 else (if t.val<53 then 8 else 5))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 76 else 63) else (if t.val<57 then 79 else 82)) else (if t.val<60 then (if t.val<59 then 11 else 24) else (if t.val<61 then 8 else (if t.val<62 then 11 else 73)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 79 else 76) else (if t.val<66 then 14 else 22)) else (if t.val<69 then (if t.val<68 then 14 else 65) else (if t.val<70 then 73 else (if t.val<71 then 24 else 63)))))))
def C11 : Image (b:=true) MixedVertex73M0S07.base 3 where
  size := 72
  width := _
  atlas := MixedFan73T11.atlas
  bank := MixedFan73T11Sep.bank
  physical := MixedFan73T11.checked
  separate := MixedFan73T11Sep.separated
  back := by decide
  held := rfl
  image := p11
  tags := by decide
  fixed := by decide
def slot11 (s : Fin 88) (t : Fin 72) (h : p11 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C11.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xf0000 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S07R3P0001
