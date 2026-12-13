import MixedBatch73M0S08Cols
import MixedFan73T10Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S08R3P0001
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 1 else 6)) else (if t.val<4 then 2 else (if t.val<5 then 6 else 2))) else (if t.val<9 then (if t.val<7 then 6 else (if t.val<8 then 9 else 15)) else (if t.val<10 then 6 else (if t.val<11 then 9 else 15)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 1 else (if t.val<14 then 9 else 17)) else (if t.val<16 then 108 else (if t.val<17 then 1 else 9))) else (if t.val<21 then (if t.val<19 then 17 else (if t.val<20 then 108 else 2)) else (if t.val<22 then 17 else (if t.val<23 then 110 else 119))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 2 else (if t.val<26 then 17 else 110)) else (if t.val<28 then 119 else (if t.val<29 then 15 else 110))) else (if t.val<33 then (if t.val<31 then 125 else (if t.val<32 then 120 else 15)) else (if t.val<34 then 110 else (if t.val<35 then 125 else 120)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 108 else (if t.val<38 then 125 else 128)) else (if t.val<40 then 108 else (if t.val<41 then 125 else 128))) else (if t.val<45 then (if t.val<43 then 119 else (if t.val<44 then 128 else 119)) else (if t.val<46 then 128 else (if t.val<47 then 120 else 120))))))
def C0 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot0 (s : Fin 132) (t : Fin 48) (h : p0 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C0.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3ffc00300000000000000 (by decide) s t h
private def p1 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 1 else 6)) else (if t.val<4 then 2 else (if t.val<5 then 6 else 2))) else (if t.val<9 then (if t.val<7 then 128 else (if t.val<8 then 9 else 15)) else (if t.val<10 then 128 else (if t.val<11 then 9 else 15)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 120 else (if t.val<14 then 125 else 17)) else (if t.val<16 then 108 else (if t.val<17 then 120 else 125))) else (if t.val<21 then (if t.val<19 then 17 else (if t.val<20 then 108 else 119)) else (if t.val<22 then 110 else (if t.val<23 then 110 else 119))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 119 else (if t.val<26 then 110 else 110)) else (if t.val<28 then 119 else (if t.val<29 then 108 else 17))) else (if t.val<33 then (if t.val<31 then 125 else (if t.val<32 then 120 else 108)) else (if t.val<34 then 17 else (if t.val<35 then 125 else 120)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 15 else (if t.val<38 then 9 else 128)) else (if t.val<40 then 15 else (if t.val<41 then 9 else 128))) else (if t.val<45 then (if t.val<43 then 2 else (if t.val<44 then 6 else 2)) else (if t.val<46 then 6 else (if t.val<47 then 1 else 1))))))
def C1 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot1 (s : Fin 132) (t : Fin 48) (h : p1 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C1.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3ffc0000000000000000000000 (by decide) s t h
private def p2 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 120 else 6)) else (if t.val<4 then 2 else (if t.val<5 then 128 else 119))) else (if t.val<9 then (if t.val<7 then 128 else (if t.val<8 then 9 else 15)) else (if t.val<10 then 6 else (if t.val<11 then 125 else 108)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 120 else (if t.val<14 then 125 else 17)) else (if t.val<16 then 15 else (if t.val<17 then 1 else 9))) else (if t.val<21 then (if t.val<19 then 110 else (if t.val<20 then 108 else 119)) else (if t.val<22 then 110 else (if t.val<23 then 17 else 2))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 2 else (if t.val<26 then 17 else 110)) else (if t.val<28 then 119 else (if t.val<29 then 108 else 110))) else (if t.val<33 then (if t.val<31 then 9 else (if t.val<32 then 1 else 15)) else (if t.val<34 then 17 else (if t.val<35 then 125 else 120)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 108 else (if t.val<38 then 125 else 6)) else (if t.val<40 then 15 else (if t.val<41 then 9 else 128))) else (if t.val<45 then (if t.val<43 then 119 else (if t.val<44 then 128 else 2)) else (if t.val<46 then 6 else (if t.val<47 then 120 else 1))))))
def C2 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot2 (s : Fin 132) (t : Fin 48) (h : p2 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C2.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfff00000000000000000000000000 (by decide) s t h
private def p3 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 120 else 6)) else (if t.val<4 then 2 else (if t.val<5 then 128 else 119))) else (if t.val<9 then (if t.val<7 then 128 else (if t.val<8 then 9 else 15)) else (if t.val<10 then 6 else (if t.val<11 then 125 else 108)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 120 else (if t.val<14 then 125 else 17)) else (if t.val<16 then 110 else (if t.val<17 then 1 else 9))) else (if t.val<21 then (if t.val<19 then 110 else (if t.val<20 then 17 else 119)) else (if t.val<22 then 110 else (if t.val<23 then 108 else 125))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 2 else (if t.val<26 then 17 else 15)) else (if t.val<28 then 9 else (if t.val<29 then 108 else 15))) else (if t.val<33 then (if t.val<31 then 119 else (if t.val<32 then 128 else 15)) else (if t.val<34 then 108 else (if t.val<35 then 2 else 6)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 17 else (if t.val<38 then 2 else 120)) else (if t.val<40 then 110 else (if t.val<41 then 119 else 1))) else (if t.val<45 then (if t.val<43 then 9 else (if t.val<44 then 1 else 125)) else (if t.val<46 then 120 else (if t.val<47 then 6 else 128))))))
def C3 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot3 (s : Fin 132) (t : Fin 48) (h : p3 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C3.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x8400210000086100000000000000000000000000000 (by decide) s t h
private def p4 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 120 else 6)) else (if t.val<4 then 2 else (if t.val<5 then 128 else 119))) else (if t.val<9 then (if t.val<7 then 128 else (if t.val<8 then 9 else 15)) else (if t.val<10 then 6 else (if t.val<11 then 125 else 108)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 120 else (if t.val<14 then 125 else 17)) else (if t.val<16 then 17 else (if t.val<17 then 1 else 9))) else (if t.val<21 then (if t.val<19 then 110 else (if t.val<20 then 110 else 119)) else (if t.val<22 then 110 else (if t.val<23 then 15 else 9))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 2 else (if t.val<26 then 17 else 108)) else (if t.val<28 then 125 else (if t.val<29 then 108 else 108))) else (if t.val<33 then (if t.val<31 then 2 else (if t.val<32 then 6 else 15)) else (if t.val<34 then 15 else (if t.val<35 then 119 else 128)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 110 else (if t.val<38 then 119 else 1)) else (if t.val<40 then 17 else (if t.val<41 then 2 else 120))) else (if t.val<45 then (if t.val<43 then 125 else (if t.val<44 then 120 else 9)) else (if t.val<46 then 1 else (if t.val<47 then 128 else 6))))))
def C4 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot4 (s : Fin 132) (t : Fin 48) (h : p4 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C4.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x1800060000018600000000000000000000000000000 (by decide) s t h
private def p5 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 120 else 6)) else (if t.val<4 then 2 else (if t.val<5 then 128 else 119))) else (if t.val<9 then (if t.val<7 then 128 else (if t.val<8 then 9 else 15)) else (if t.val<10 then 6 else (if t.val<11 then 125 else 108)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 120 else (if t.val<14 then 125 else 17)) else (if t.val<16 then 26 else (if t.val<17 then 1 else 9))) else (if t.val<21 then (if t.val<19 then 110 else (if t.val<20 then 101 else 119)) else (if t.val<22 then 110 else (if t.val<23 then 24 else 62))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 2 else (if t.val<26 then 17 else 99)) else (if t.val<28 then 69 else (if t.val<29 then 108 else 99))) else (if t.val<33 then (if t.val<31 then 52 else (if t.val<32 then 65 else 15)) else (if t.val<34 then 24 else (if t.val<35 then 59 else 66)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 101 else (if t.val<38 then 59 else 55)) else (if t.val<40 then 26 else (if t.val<41 then 52 else 56))) else (if t.val<45 then (if t.val<43 then 69 else (if t.val<44 then 56 else 62)) else (if t.val<46 then 55 else (if t.val<47 then 66 else 65))))))
def C5 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot5 (s : Fin 132) (t : Fin 48) (h : p5 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C5.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x2000080000020800000000000000000000000000000 (by decide) s t h
private def p6 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 120 else 6)) else (if t.val<4 then 2 else (if t.val<5 then 128 else 119))) else (if t.val<9 then (if t.val<7 then 128 else (if t.val<8 then 9 else 15)) else (if t.val<10 then 6 else (if t.val<11 then 125 else 108)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 120 else (if t.val<14 then 125 else 17)) else (if t.val<16 then 101 else (if t.val<17 then 1 else 9))) else (if t.val<21 then (if t.val<19 then 110 else (if t.val<20 then 26 else 119)) else (if t.val<22 then 110 else (if t.val<23 then 99 else 69))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 2 else (if t.val<26 then 17 else 24)) else (if t.val<28 then 62 else (if t.val<29 then 108 else 24))) else (if t.val<33 then (if t.val<31 then 59 else (if t.val<32 then 66 else 15)) else (if t.val<34 then 99 else (if t.val<35 then 52 else 65)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 26 else (if t.val<38 then 52 else 56)) else (if t.val<40 then 101 else (if t.val<41 then 59 else 55))) else (if t.val<45 then (if t.val<43 then 62 else (if t.val<44 then 55 else 69)) else (if t.val<46 then 56 else (if t.val<47 then 65 else 66))))))
def C6 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot6 (s : Fin 132) (t : Fin 48) (h : p6 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C6.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x4000100000041000000000000000000000000000000 (by decide) s t h
private def p7 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 120 else 6)) else (if t.val<4 then 2 else (if t.val<5 then 128 else 119))) else (if t.val<9 then (if t.val<7 then 6 else (if t.val<8 then 9 else 15)) else (if t.val<10 then 128 else (if t.val<11 then 125 else 108)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 1 else (if t.val<14 then 9 else 17)) else (if t.val<16 then 15 else (if t.val<17 then 120 else 125))) else (if t.val<21 then (if t.val<19 then 110 else (if t.val<20 then 108 else 2)) else (if t.val<22 then 17 else (if t.val<23 then 17 else 2))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 119 else (if t.val<26 then 110 else 110)) else (if t.val<28 then 119 else (if t.val<29 then 15 else 17))) else (if t.val<33 then (if t.val<31 then 9 else (if t.val<32 then 1 else 108)) else (if t.val<34 then 110 else (if t.val<35 then 125 else 120)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 15 else (if t.val<38 then 9 else 6)) else (if t.val<40 then 108 else (if t.val<41 then 125 else 128))) else (if t.val<45 then (if t.val<43 then 2 else (if t.val<44 then 6 else 119)) else (if t.val<46 then 128 else (if t.val<47 then 1 else 120))))))
def C7 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot7 (s : Fin 132) (t : Fin 48) (h : p7 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C7.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xf0fff00000000000000000000000000000000 (by decide) s t h
private def p8 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 120 else 6)) else (if t.val<4 then 2 else (if t.val<5 then 128 else 119))) else (if t.val<9 then (if t.val<7 then 6 else (if t.val<8 then 9 else 15)) else (if t.val<10 then 128 else (if t.val<11 then 125 else 108)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 1 else (if t.val<14 then 9 else 17)) else (if t.val<16 then 101 else (if t.val<17 then 120 else 125))) else (if t.val<21 then (if t.val<19 then 110 else (if t.val<20 then 26 else 2)) else (if t.val<22 then 17 else (if t.val<23 then 99 else 69))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 119 else (if t.val<26 then 110 else 24)) else (if t.val<28 then 62 else (if t.val<29 then 15 else 99))) else (if t.val<33 then (if t.val<31 then 59 else (if t.val<32 then 66 else 108)) else (if t.val<34 then 24 else (if t.val<35 then 52 else 65)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 101 else (if t.val<38 then 59 else 56)) else (if t.val<40 then 26 else (if t.val<41 then 52 else 55))) else (if t.val<45 then (if t.val<43 then 69 else (if t.val<44 then 56 else 62)) else (if t.val<46 then 55 else (if t.val<47 then 66 else 65))))))
def C8 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot8 (s : Fin 132) (t : Fin 48) (h : p8 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C8.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x100040000000500000000000000000000000000000000000 (by decide) s t h
private def p9 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 120 else 6)) else (if t.val<4 then 2 else (if t.val<5 then 128 else 119))) else (if t.val<9 then (if t.val<7 then 6 else (if t.val<8 then 9 else 15)) else (if t.val<10 then 128 else (if t.val<11 then 125 else 108)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 1 else (if t.val<14 then 9 else 17)) else (if t.val<16 then 26 else (if t.val<17 then 120 else 125))) else (if t.val<21 then (if t.val<19 then 110 else (if t.val<20 then 101 else 2)) else (if t.val<22 then 17 else (if t.val<23 then 24 else 62))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 119 else (if t.val<26 then 110 else 99)) else (if t.val<28 then 69 else (if t.val<29 then 15 else 24))) else (if t.val<33 then (if t.val<31 then 52 else (if t.val<32 then 65 else 108)) else (if t.val<34 then 99 else (if t.val<35 then 59 else 66)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 26 else (if t.val<38 then 52 else 55)) else (if t.val<40 then 101 else (if t.val<41 then 59 else 56))) else (if t.val<45 then (if t.val<43 then 62 else (if t.val<44 then 55 else 69)) else (if t.val<46 then 56 else (if t.val<47 then 65 else 66))))))
def C9 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot9 (s : Fin 132) (t : Fin 48) (h : p9 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C9.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x200080000000a00000000000000000000000000000000000 (by decide) s t h
private def p10 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 120 else 6)) else (if t.val<4 then 2 else (if t.val<5 then 128 else 119))) else (if t.val<9 then (if t.val<7 then 128 else (if t.val<8 then 9 else 15)) else (if t.val<10 then 6 else (if t.val<11 then 125 else 108)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 120 else (if t.val<14 then 125 else 17)) else (if t.val<16 then 108 else (if t.val<17 then 1 else 9))) else (if t.val<21 then (if t.val<19 then 110 else (if t.val<20 then 15 else 119)) else (if t.val<22 then 110 else (if t.val<23 then 110 else 119))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 2 else (if t.val<26 then 17 else 17)) else (if t.val<28 then 2 else (if t.val<29 then 108 else 17))) else (if t.val<33 then (if t.val<31 then 125 else (if t.val<32 then 120 else 15)) else (if t.val<34 then 110 else (if t.val<35 then 9 else 1)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 15 else (if t.val<38 then 9 else 128)) else (if t.val<40 then 108 else (if t.val<41 then 125 else 6))) else (if t.val<45 then (if t.val<43 then 2 else (if t.val<44 then 6 else 119)) else (if t.val<46 then 128 else (if t.val<47 then 1 else 120))))))
def C10 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot10 (s : Fin 132) (t : Fin 48) (h : p10 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C10.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3ffc00000000000000000000000000000000000000 (by decide) s t h
private def p11 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 120 else 6)) else (if t.val<4 then 2 else (if t.val<5 then 128 else 119))) else (if t.val<9 then (if t.val<7 then 6 else (if t.val<8 then 9 else 15)) else (if t.val<10 then 128 else (if t.val<11 then 125 else 108)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 1 else (if t.val<14 then 9 else 17)) else (if t.val<16 then 108 else (if t.val<17 then 120 else 125))) else (if t.val<21 then (if t.val<19 then 110 else (if t.val<20 then 15 else 2)) else (if t.val<22 then 17 else (if t.val<23 then 110 else 119))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 119 else (if t.val<26 then 110 else 17)) else (if t.val<28 then 2 else (if t.val<29 then 15 else 110))) else (if t.val<33 then (if t.val<31 then 125 else (if t.val<32 then 120 else 108)) else (if t.val<34 then 17 else (if t.val<35 then 9 else 1)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 108 else (if t.val<38 then 125 else 128)) else (if t.val<40 then 15 else (if t.val<41 then 9 else 6))) else (if t.val<45 then (if t.val<43 then 119 else (if t.val<44 then 128 else 2)) else (if t.val<46 then 6 else (if t.val<47 then 120 else 1))))))
def C11 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot11 (s : Fin 132) (t : Fin 48) (h : p11 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C11.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfff30000000000000000000000000000000000000000000 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S08R3P0001
