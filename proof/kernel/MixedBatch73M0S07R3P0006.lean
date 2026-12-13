import MixedBatch73M0S07Cols
import MixedFan73T10Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S07R3P0006
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 21 else 35)) else (if t.val<4 then 21 else (if t.val<5 then 45 else 19))) else (if t.val<9 then (if t.val<7 then 42 else (if t.val<8 then 38 else 45)) else (if t.val<10 then 52 else (if t.val<11 then 48 else 35)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 66 else (if t.val<14 then 39 else 48)) else (if t.val<16 then 52 else (if t.val<17 then 68 else 49))) else (if t.val<21 then (if t.val<19 then 38 else (if t.val<20 then 42 else 68)) else (if t.val<22 then 49 else (if t.val<23 then 49 else 68))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 66 else (if t.val<26 then 39 else 39)) else (if t.val<28 then 66 else (if t.val<29 then 52 else 48))) else (if t.val<33 then (if t.val<31 then 39 else (if t.val<32 then 66 else 42)) else (if t.val<34 then 38 else (if t.val<35 then 49 else 68)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 45 else (if t.val<38 then 38 else 42)) else (if t.val<40 then 35 else (if t.val<41 then 48 else 52))) else (if t.val<45 then (if t.val<43 then 21 else (if t.val<44 then 35 else 19)) else (if t.val<46 then 45 else (if t.val<47 then 19 else 21))))))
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
  C0.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x20000800020040000100 (by decide) s t h
private def p1 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 21 else 35)) else (if t.val<4 then 21 else (if t.val<5 then 45 else 19))) else (if t.val<9 then (if t.val<7 then 45 else (if t.val<8 then 38 else 45)) else (if t.val<10 then 35 else (if t.val<11 then 48 else 35)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 21 else (if t.val<14 then 48 else 48)) else (if t.val<16 then 35 else (if t.val<17 then 19 else 38))) else (if t.val<21 then (if t.val<19 then 38 else (if t.val<20 then 45 else 19)) else (if t.val<22 then 38 else (if t.val<23 then 38 else 19))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 21 else (if t.val<26 then 48 else 48)) else (if t.val<28 then 21 else (if t.val<29 then 35 else 48))) else (if t.val<33 then (if t.val<31 then 48 else (if t.val<32 then 21 else 45)) else (if t.val<34 then 38 else (if t.val<35 then 38 else 19)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 45 else (if t.val<38 then 38 else 45)) else (if t.val<40 then 35 else (if t.val<41 then 48 else 35))) else (if t.val<45 then (if t.val<43 then 21 else (if t.val<44 then 35 else 19)) else (if t.val<46 then 45 else (if t.val<47 then 19 else 21))))))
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
  C1.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x40001000040088000200 (by decide) s t h
private def p2 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 21 else 35)) else (if t.val<4 then 21 else (if t.val<5 then 45 else 19))) else (if t.val<9 then (if t.val<7 then 52 else (if t.val<8 then 38 else 45)) else (if t.val<10 then 42 else (if t.val<11 then 48 else 35)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 68 else (if t.val<14 then 49 else 48)) else (if t.val<16 then 42 else (if t.val<17 then 66 else 39))) else (if t.val<21 then (if t.val<19 then 38 else (if t.val<20 then 52 else 66)) else (if t.val<22 then 39 else (if t.val<23 then 39 else 66))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 68 else (if t.val<26 then 49 else 49)) else (if t.val<28 then 68 else (if t.val<29 then 42 else 48))) else (if t.val<33 then (if t.val<31 then 49 else (if t.val<32 then 68 else 52)) else (if t.val<34 then 38 else (if t.val<35 then 39 else 66)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 45 else (if t.val<38 then 38 else 52)) else (if t.val<40 then 35 else (if t.val<41 then 48 else 42))) else (if t.val<45 then (if t.val<43 then 21 else (if t.val<44 then 35 else 19)) else (if t.val<46 then 45 else (if t.val<47 then 19 else 21))))))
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
  C2.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x80002000080100000400 (by decide) s t h
private def p3 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 66 else 35)) else (if t.val<4 then 21 else (if t.val<5 then 42 else 68))) else (if t.val<9 then (if t.val<7 then 35 else (if t.val<8 then 38 else 45)) else (if t.val<10 then 42 else (if t.val<11 then 39 else 52)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 19 else (if t.val<14 then 38 else 48)) else (if t.val<16 then 45 else (if t.val<17 then 66 else 39))) else (if t.val<21 then (if t.val<19 then 49 else (if t.val<20 then 52 else 21)) else (if t.val<22 then 48 else (if t.val<23 then 48 else 21))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 68 else (if t.val<26 then 49 else 49)) else (if t.val<28 then 68 else (if t.val<29 then 45 else 48))) else (if t.val<33 then (if t.val<31 then 38 else (if t.val<32 then 19 else 52)) else (if t.val<34 then 49 else (if t.val<35 then 39 else 66)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 45 else (if t.val<38 then 38 else 35)) else (if t.val<40 then 52 else (if t.val<41 then 39 else 42))) else (if t.val<45 then (if t.val<43 then 21 else (if t.val<44 then 35 else 68)) else (if t.val<46 then 42 else (if t.val<47 then 19 else 66))))))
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
  C3.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x100004000100000000800 (by decide) s t h
private def p4 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 66 else 35)) else (if t.val<4 then 21 else (if t.val<5 then 42 else 68))) else (if t.val<9 then (if t.val<7 then 35 else (if t.val<8 then 38 else 45)) else (if t.val<10 then 42 else (if t.val<11 then 39 else 52)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 19 else (if t.val<14 then 38 else 48)) else (if t.val<16 then 52 else (if t.val<17 then 66 else 39))) else (if t.val<21 then (if t.val<19 then 49 else (if t.val<20 then 45 else 21)) else (if t.val<22 then 48 else (if t.val<23 then 49 else 68))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 68 else (if t.val<26 then 49 else 48)) else (if t.val<28 then 21 else (if t.val<29 then 45 else 49))) else (if t.val<33 then (if t.val<31 then 39 else (if t.val<32 then 66 else 52)) else (if t.val<34 then 48 else (if t.val<35 then 38 else 19)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 52 else (if t.val<38 then 39 else 42)) else (if t.val<40 then 45 else (if t.val<41 then 38 else 35))) else (if t.val<45 then (if t.val<43 then 68 else (if t.val<44 then 42 else 21)) else (if t.val<46 then 35 else (if t.val<47 then 66 else 19))))))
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
  C4.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x200008000200000001000 (by decide) s t h
private def p5 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 66 else 35)) else (if t.val<4 then 21 else (if t.val<5 then 42 else 68))) else (if t.val<9 then (if t.val<7 then 42 else (if t.val<8 then 38 else 45)) else (if t.val<10 then 35 else (if t.val<11 then 39 else 52)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 66 else (if t.val<14 then 39 else 48)) else (if t.val<16 then 52 else (if t.val<17 then 19 else 38))) else (if t.val<21 then (if t.val<19 then 49 else (if t.val<20 then 45 else 68)) else (if t.val<22 then 49 else (if t.val<23 then 49 else 68))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 21 else (if t.val<26 then 48 else 48)) else (if t.val<28 then 21 else (if t.val<29 then 52 else 48))) else (if t.val<33 then (if t.val<31 then 39 else (if t.val<32 then 66 else 45)) else (if t.val<34 then 49 else (if t.val<35 then 38 else 19)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 45 else (if t.val<38 then 38 else 42)) else (if t.val<40 then 52 else (if t.val<41 then 39 else 35))) else (if t.val<45 then (if t.val<43 then 21 else (if t.val<44 then 35 else 68)) else (if t.val<46 then 42 else (if t.val<47 then 19 else 66))))))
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
  C5.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x400010000400000002000 (by decide) s t h
private def p6 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 66 else 35)) else (if t.val<4 then 21 else (if t.val<5 then 42 else 68))) else (if t.val<9 then (if t.val<7 then 45 else (if t.val<8 then 38 else 45)) else (if t.val<10 then 52 else (if t.val<11 then 39 else 52)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 21 else (if t.val<14 then 48 else 48)) else (if t.val<16 then 35 else (if t.val<17 then 68 else 49))) else (if t.val<21 then (if t.val<19 then 49 else (if t.val<20 then 42 else 19)) else (if t.val<22 then 38 else (if t.val<23 then 38 else 19))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 66 else (if t.val<26 then 39 else 39)) else (if t.val<28 then 66 else (if t.val<29 then 35 else 48))) else (if t.val<33 then (if t.val<31 then 48 else (if t.val<32 then 21 else 42)) else (if t.val<34 then 49 else (if t.val<35 then 49 else 68)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 45 else (if t.val<38 then 38 else 45)) else (if t.val<40 then 52 else (if t.val<41 then 39 else 52))) else (if t.val<45 then (if t.val<43 then 21 else (if t.val<44 then 35 else 68)) else (if t.val<46 then 42 else (if t.val<47 then 19 else 66))))))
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
  C6.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x800020000800000004000 (by decide) s t h
private def p7 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 66 else 35)) else (if t.val<4 then 21 else (if t.val<5 then 42 else 68))) else (if t.val<9 then (if t.val<7 then 52 else (if t.val<8 then 38 else 45)) else (if t.val<10 then 45 else (if t.val<11 then 39 else 52)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 68 else (if t.val<14 then 49 else 48)) else (if t.val<16 then 42 else (if t.val<17 then 21 else 48))) else (if t.val<21 then (if t.val<19 then 49 else (if t.val<20 then 35 else 66)) else (if t.val<22 then 39 else (if t.val<23 then 39 else 66))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 19 else (if t.val<26 then 38 else 38)) else (if t.val<28 then 19 else (if t.val<29 then 42 else 48))) else (if t.val<33 then (if t.val<31 then 49 else (if t.val<32 then 68 else 35)) else (if t.val<34 then 49 else (if t.val<35 then 48 else 21)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 45 else (if t.val<38 then 38 else 52)) else (if t.val<40 then 52 else (if t.val<41 then 39 else 45))) else (if t.val<45 then (if t.val<43 then 21 else (if t.val<44 then 35 else 68)) else (if t.val<46 then 42 else (if t.val<47 then 19 else 66))))))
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
  C7.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1000040001000000008000 (by decide) s t h
private def p8 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 68 else 35)) else (if t.val<4 then 21 else (if t.val<5 then 52 else 66))) else (if t.val<9 then (if t.val<7 then 35 else (if t.val<8 then 38 else 45)) else (if t.val<10 then 52 else (if t.val<11 then 49 else 42)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 19 else (if t.val<14 then 38 else 48)) else (if t.val<16 then 45 else (if t.val<17 then 68 else 49))) else (if t.val<21 then (if t.val<19 then 39 else (if t.val<20 then 42 else 21)) else (if t.val<22 then 48 else (if t.val<23 then 48 else 21))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 66 else (if t.val<26 then 39 else 39)) else (if t.val<28 then 66 else (if t.val<29 then 45 else 48))) else (if t.val<33 then (if t.val<31 then 38 else (if t.val<32 then 19 else 42)) else (if t.val<34 then 39 else (if t.val<35 then 49 else 68)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 45 else (if t.val<38 then 38 else 35)) else (if t.val<40 then 42 else (if t.val<41 then 49 else 52))) else (if t.val<45 then (if t.val<43 then 21 else (if t.val<44 then 35 else 66)) else (if t.val<46 then 52 else (if t.val<47 then 19 else 68))))))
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
  C8.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x2000080002000000010000 (by decide) s t h
private def p9 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 68 else 35)) else (if t.val<4 then 21 else (if t.val<5 then 52 else 66))) else (if t.val<9 then (if t.val<7 then 42 else (if t.val<8 then 38 else 45)) else (if t.val<10 then 45 else (if t.val<11 then 49 else 42)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 66 else (if t.val<14 then 39 else 48)) else (if t.val<16 then 52 else (if t.val<17 then 21 else 48))) else (if t.val<21 then (if t.val<19 then 39 else (if t.val<20 then 35 else 68)) else (if t.val<22 then 49 else (if t.val<23 then 49 else 68))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 19 else (if t.val<26 then 38 else 38)) else (if t.val<28 then 19 else (if t.val<29 then 52 else 48))) else (if t.val<33 then (if t.val<31 then 39 else (if t.val<32 then 66 else 35)) else (if t.val<34 then 39 else (if t.val<35 then 48 else 21)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 45 else (if t.val<38 then 38 else 42)) else (if t.val<40 then 42 else (if t.val<41 then 49 else 45))) else (if t.val<45 then (if t.val<43 then 21 else (if t.val<44 then 35 else 66)) else (if t.val<46 then 52 else (if t.val<47 then 19 else 68))))))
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
  C9.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x4000100004000000020000 (by decide) s t h
private def p10 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 68 else 35)) else (if t.val<4 then 21 else (if t.val<5 then 52 else 66))) else (if t.val<9 then (if t.val<7 then 45 else (if t.val<8 then 38 else 45)) else (if t.val<10 then 42 else (if t.val<11 then 49 else 42)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 21 else (if t.val<14 then 48 else 48)) else (if t.val<16 then 35 else (if t.val<17 then 66 else 39))) else (if t.val<21 then (if t.val<19 then 39 else (if t.val<20 then 52 else 19)) else (if t.val<22 then 38 else (if t.val<23 then 38 else 19))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 68 else (if t.val<26 then 49 else 49)) else (if t.val<28 then 68 else (if t.val<29 then 35 else 48))) else (if t.val<33 then (if t.val<31 then 48 else (if t.val<32 then 21 else 52)) else (if t.val<34 then 39 else (if t.val<35 then 39 else 66)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 45 else (if t.val<38 then 38 else 45)) else (if t.val<40 then 42 else (if t.val<41 then 49 else 42))) else (if t.val<45 then (if t.val<43 then 21 else (if t.val<44 then 35 else 66)) else (if t.val<46 then 52 else (if t.val<47 then 19 else 68))))))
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
  C10.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x8000200008000000040000 (by decide) s t h
private def p11 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 68 else 35)) else (if t.val<4 then 21 else (if t.val<5 then 52 else 66))) else (if t.val<9 then (if t.val<7 then 52 else (if t.val<8 then 38 else 45)) else (if t.val<10 then 35 else (if t.val<11 then 49 else 42)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 68 else (if t.val<14 then 49 else 48)) else (if t.val<16 then 42 else (if t.val<17 then 19 else 38))) else (if t.val<21 then (if t.val<19 then 39 else (if t.val<20 then 45 else 66)) else (if t.val<22 then 39 else (if t.val<23 then 39 else 66))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 21 else (if t.val<26 then 48 else 48)) else (if t.val<28 then 21 else (if t.val<29 then 42 else 48))) else (if t.val<33 then (if t.val<31 then 49 else (if t.val<32 then 68 else 45)) else (if t.val<34 then 39 else (if t.val<35 then 38 else 19)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 45 else (if t.val<38 then 38 else 52)) else (if t.val<40 then 42 else (if t.val<41 then 49 else 35))) else (if t.val<45 then (if t.val<43 then 21 else (if t.val<44 then 35 else 66)) else (if t.val<46 then 52 else (if t.val<47 then 19 else 68))))))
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
  C11.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x10000400010000000080000 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S07R3P0006
