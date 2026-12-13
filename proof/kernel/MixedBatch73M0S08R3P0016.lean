import MixedBatch73M0S08Cols
import MixedFan73T10Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S08R3P0016
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 46 else (if t.val<2 then 91 else 64)) else (if t.val<4 then 49 else (if t.val<5 then 77 else 88))) else (if t.val<9 then (if t.val<7 then 67 else (if t.val<8 then 67 else 87)) else (if t.val<10 then 74 else (if t.val<11 then 74 else 50)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 89 else (if t.val<14 then 64 else 89)) else (if t.val<16 then 50 else (if t.val<17 then 48 else 77))) else (if t.val<21 then (if t.val<19 then 48 else (if t.val<20 then 87 else 87)) else (if t.val<22 then 46 else (if t.val<23 then 48 else 88))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 50 else (if t.val<26 then 91 else 89)) else (if t.val<28 then 49 else (if t.val<29 then 49 else 91))) else (if t.val<33 then (if t.val<31 then 74 else (if t.val<32 then 91 else 88)) else (if t.val<34 then 46 else (if t.val<35 then 67 else 46)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 88 else (if t.val<38 then 77 else 77)) else (if t.val<40 then 49 else (if t.val<41 then 64 else 64))) else (if t.val<45 then (if t.val<43 then 50 else (if t.val<44 then 74 else 87)) else (if t.val<46 then 67 else (if t.val<47 then 48 else 89))))))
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
  C0.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x30000f000000c000f000000000c00000000000000c000000 (by decide) s t h
private def p1 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 46 else (if t.val<2 then 89 else 64)) else (if t.val<4 then 49 else (if t.val<5 then 67 else 87))) else (if t.val<9 then (if t.val<7 then 64 else (if t.val<8 then 67 else 87)) else (if t.val<10 then 67 else (if t.val<11 then 64 else 49)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 46 else (if t.val<14 then 67 else 89)) else (if t.val<16 then 49 else (if t.val<17 then 89 else 64))) else (if t.val<21 then (if t.val<19 then 46 else (if t.val<20 then 87 else 49)) else (if t.val<22 then 89 else (if t.val<23 then 46 else 87))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 87 else (if t.val<26 then 46 else 89)) else (if t.val<28 then 49 else (if t.val<29 then 87 else 46))) else (if t.val<33 then (if t.val<31 then 64 else (if t.val<32 then 89 else 49)) else (if t.val<34 then 89 else (if t.val<35 then 67 else 46)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 49 else (if t.val<38 then 64 else 67)) else (if t.val<40 then 87 else (if t.val<41 then 67 else 64))) else (if t.val<45 then (if t.val<43 then 87 else (if t.val<44 then 67 else 49)) else (if t.val<46 then 64 else (if t.val<47 then 89 else 46))))))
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
  C1.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x330000cc00000000000000cc000cc00000000f00000000 (by decide) s t h
private def p2 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 46 else (if t.val<2 then 48 else 64)) else (if t.val<4 then 49 else (if t.val<5 then 74 else 50))) else (if t.val<9 then (if t.val<7 then 64 else (if t.val<8 then 67 else 87)) else (if t.val<10 then 74 else (if t.val<11 then 77 else 88)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 46 else (if t.val<14 then 67 else 89)) else (if t.val<16 then 87 else (if t.val<17 then 48 else 77))) else (if t.val<21 then (if t.val<19 then 91 else (if t.val<20 then 88 else 49)) else (if t.val<22 then 89 else (if t.val<23 then 89 else 49))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 50 else (if t.val<26 then 91 else 91)) else (if t.val<28 then 50 else (if t.val<29 then 87 else 89))) else (if t.val<33 then (if t.val<31 then 67 else (if t.val<32 then 46 else 88)) else (if t.val<34 then 91 else (if t.val<35 then 77 else 48)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 87 else (if t.val<38 then 67 else 64)) else (if t.val<40 then 88 else (if t.val<41 then 77 else 74))) else (if t.val<45 then (if t.val<43 then 49 else (if t.val<44 then 64 else 50)) else (if t.val<46 then 74 else (if t.val<47 then 46 else 48))))))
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
  C2.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xcc00000000000000 (by decide) s t h
private def p3 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 46 else (if t.val<2 then 89 else 64)) else (if t.val<4 then 49 else (if t.val<5 then 67 else 87))) else (if t.val<9 then (if t.val<7 then 67 else (if t.val<8 then 67 else 87)) else (if t.val<10 then 64 else (if t.val<11 then 64 else 49)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 89 else (if t.val<14 then 64 else 89)) else (if t.val<16 then 49 else (if t.val<17 then 46 else 67))) else (if t.val<21 then (if t.val<19 then 46 else (if t.val<20 then 87 else 87)) else (if t.val<22 then 46 else (if t.val<23 then 46 else 87))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 49 else (if t.val<26 then 89 else 89)) else (if t.val<28 then 49 else (if t.val<29 then 49 else 89))) else (if t.val<33 then (if t.val<31 then 64 else (if t.val<32 then 89 else 87)) else (if t.val<34 then 46 else (if t.val<35 then 67 else 46)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 87 else (if t.val<38 then 67 else 67)) else (if t.val<40 then 49 else (if t.val<41 then 64 else 64))) else (if t.val<45 then (if t.val<43 then 49 else (if t.val<44 then 64 else 87)) else (if t.val<46 then 67 else (if t.val<47 then 46 else 89))))))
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
  C3.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xcc00033000000000000003300033000000000000000000 (by decide) s t h
private def p4 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 48 else (if t.val<2 then 48 else 74)) else (if t.val<4 then 50 else (if t.val<5 then 74 else 50))) else (if t.val<9 then (if t.val<7 then 74 else (if t.val<8 then 77 else 88)) else (if t.val<10 then 74 else (if t.val<11 then 77 else 88)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 48 else (if t.val<14 then 77 else 91)) else (if t.val<16 then 88 else (if t.val<17 then 48 else 77))) else (if t.val<21 then (if t.val<19 then 91 else (if t.val<20 then 88 else 50)) else (if t.val<22 then 91 else (if t.val<23 then 91 else 50))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 50 else (if t.val<26 then 91 else 91)) else (if t.val<28 then 50 else (if t.val<29 then 88 else 91))) else (if t.val<33 then (if t.val<31 then 77 else (if t.val<32 then 48 else 88)) else (if t.val<34 then 91 else (if t.val<35 then 77 else 48)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 88 else (if t.val<38 then 77 else 74)) else (if t.val<40 then 88 else (if t.val<41 then 77 else 74))) else (if t.val<45 then (if t.val<43 then 50 else (if t.val<44 then 74 else 50)) else (if t.val<46 then 74 else (if t.val<47 then 48 else 48))))))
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
  C4.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x55500055500000000000030555000000555 (by decide) s t h
private def p5 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 48 else (if t.val<2 then 48 else 74)) else (if t.val<4 then 50 else (if t.val<5 then 74 else 50))) else (if t.val<9 then (if t.val<7 then 77 else (if t.val<8 then 77 else 88)) else (if t.val<10 then 77 else (if t.val<11 then 77 else 88)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 91 else (if t.val<14 then 74 else 91)) else (if t.val<16 then 88 else (if t.val<17 then 91 else 74))) else (if t.val<21 then (if t.val<19 then 91 else (if t.val<20 then 88 else 88)) else (if t.val<22 then 48 else (if t.val<23 then 91 else 50))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 88 else (if t.val<26 then 48 else 91)) else (if t.val<28 then 50 else (if t.val<29 then 50 else 48))) else (if t.val<33 then (if t.val<31 then 77 else (if t.val<32 then 48 else 50)) else (if t.val<34 then 48 else (if t.val<35 then 77 else 48)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 50 else (if t.val<38 then 74 else 74)) else (if t.val<40 then 50 else (if t.val<41 then 74 else 74))) else (if t.val<45 then (if t.val<43 then 88 else (if t.val<44 then 77 else 88)) else (if t.val<46 then 77 else (if t.val<47 then 91 else 91))))))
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
  C5.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xaaa000aaa000000000000c0aaa000000aaa (by decide) s t h
private def p6 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 48 else (if t.val<2 then 91 else 74)) else (if t.val<4 then 50 else (if t.val<5 then 77 else 88))) else (if t.val<9 then (if t.val<7 then 74 else (if t.val<8 then 77 else 88)) else (if t.val<10 then 77 else (if t.val<11 then 74 else 50)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 48 else (if t.val<14 then 77 else 91)) else (if t.val<16 then 50 else (if t.val<17 then 91 else 74))) else (if t.val<21 then (if t.val<19 then 48 else (if t.val<20 then 88 else 50)) else (if t.val<22 then 91 else (if t.val<23 then 48 else 88))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 88 else (if t.val<26 then 48 else 91)) else (if t.val<28 then 50 else (if t.val<29 then 88 else 48))) else (if t.val<33 then (if t.val<31 then 74 else (if t.val<32 then 91 else 50)) else (if t.val<34 then 91 else (if t.val<35 then 77 else 48)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 50 else (if t.val<38 then 74 else 77)) else (if t.val<40 then 88 else (if t.val<41 then 77 else 74))) else (if t.val<45 then (if t.val<43 then 88 else (if t.val<44 then 77 else 50)) else (if t.val<46 then 74 else (if t.val<47 then 91 else 48))))))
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
  C6.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x55500155400000000000015540155400000000300000000 (by decide) s t h
private def p7 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 48 else (if t.val<2 then 91 else 74)) else (if t.val<4 then 50 else (if t.val<5 then 77 else 88))) else (if t.val<9 then (if t.val<7 then 77 else (if t.val<8 then 77 else 88)) else (if t.val<10 then 74 else (if t.val<11 then 74 else 50)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 91 else (if t.val<14 then 74 else 91)) else (if t.val<16 then 50 else (if t.val<17 then 48 else 77))) else (if t.val<21 then (if t.val<19 then 48 else (if t.val<20 then 88 else 88)) else (if t.val<22 then 48 else (if t.val<23 then 48 else 88))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 50 else (if t.val<26 then 91 else 91)) else (if t.val<28 then 50 else (if t.val<29 then 50 else 91))) else (if t.val<33 then (if t.val<31 then 74 else (if t.val<32 then 91 else 88)) else (if t.val<34 then 48 else (if t.val<35 then 77 else 48)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 88 else (if t.val<38 then 77 else 77)) else (if t.val<40 then 50 else (if t.val<41 then 74 else 74))) else (if t.val<45 then (if t.val<43 then 50 else (if t.val<44 then 74 else 88)) else (if t.val<46 then 77 else (if t.val<47 then 48 else 91))))))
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
  C7.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xaaa002aa80000000000002aa802aa800000000c00000000 (by decide) s t h
private def p8 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 56 else (if t.val<2 then 56 else 66)) else (if t.val<4 then 59 else (if t.val<5 then 66 else 59))) else (if t.val<9 then (if t.val<7 then 66 else (if t.val<8 then 69 else 99)) else (if t.val<10 then 66 else (if t.val<11 then 69 else 99)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 56 else (if t.val<14 then 69 else 101)) else (if t.val<16 then 99 else (if t.val<17 then 56 else 69))) else (if t.val<21 then (if t.val<19 then 101 else (if t.val<20 then 99 else 59)) else (if t.val<22 then 101 else (if t.val<23 then 101 else 59))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 59 else (if t.val<26 then 101 else 101)) else (if t.val<28 then 59 else (if t.val<29 then 99 else 101))) else (if t.val<33 then (if t.val<31 then 69 else (if t.val<32 then 56 else 99)) else (if t.val<34 then 101 else (if t.val<35 then 69 else 56)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 99 else (if t.val<38 then 69 else 66)) else (if t.val<40 then 99 else (if t.val<41 then 69 else 66))) else (if t.val<45 then (if t.val<43 then 59 else (if t.val<44 then 66 else 59)) else (if t.val<46 then 66 else (if t.val<47 then 56 else 56))))))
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
  C8.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x5000300000300000000000000003050000003 (by decide) s t h
private def p9 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 56 else (if t.val<2 then 66 else 66)) else (if t.val<4 then 59 else (if t.val<5 then 56 else 69))) else (if t.val<9 then (if t.val<7 then 56 else (if t.val<8 then 69 else 99)) else (if t.val<10 then 66 else (if t.val<11 then 59 else 101)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 66 else (if t.val<14 then 59 else 101)) else (if t.val<16 then 99 else (if t.val<17 then 56 else 69))) else (if t.val<21 then (if t.val<19 then 99 else (if t.val<20 then 101 else 69)) else (if t.val<22 then 99 else (if t.val<23 then 101 else 59))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 59 else (if t.val<26 then 101 else 99)) else (if t.val<28 then 69 else (if t.val<29 then 101 else 99))) else (if t.val<33 then (if t.val<31 then 69 else (if t.val<32 then 56 else 99)) else (if t.val<34 then 101 else (if t.val<35 then 59 else 66)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 101 else (if t.val<38 then 59 else 66)) else (if t.val<40 then 99 else (if t.val<41 then 69 else 56))) else (if t.val<45 then (if t.val<43 then 69 else (if t.val<44 then 56 else 59)) else (if t.val<46 then 66 else (if t.val<47 then 66 else 56))))))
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
  C9.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x30000030000000000000000300000000300 (by decide) s t h
private def p10 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 56 else (if t.val<2 then 56 else 66)) else (if t.val<4 then 59 else (if t.val<5 then 66 else 59))) else (if t.val<9 then (if t.val<7 then 66 else (if t.val<8 then 69 else 99)) else (if t.val<10 then 66 else (if t.val<11 then 69 else 99)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 56 else (if t.val<14 then 69 else 101)) else (if t.val<16 then 101 else (if t.val<17 then 56 else 69))) else (if t.val<21 then (if t.val<19 then 101 else (if t.val<20 then 101 else 59)) else (if t.val<22 then 101 else (if t.val<23 then 99 else 69))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 59 else (if t.val<26 then 101 else 99)) else (if t.val<28 then 69 else (if t.val<29 then 99 else 99))) else (if t.val<33 then (if t.val<31 then 59 else (if t.val<32 then 66 else 99)) else (if t.val<34 then 99 else (if t.val<35 then 59 else 66)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 101 else (if t.val<38 then 59 else 56)) else (if t.val<40 then 101 else (if t.val<41 then 59 else 56))) else (if t.val<45 then (if t.val<43 then 69 else (if t.val<44 then 56 else 69)) else (if t.val<46 then 56 else (if t.val<47 then 66 else 66))))))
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
  C10.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x800020000008200000000400014450000500205000 (by decide) s t h
private def p11 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 56 else (if t.val<2 then 56 else 66)) else (if t.val<4 then 59 else (if t.val<5 then 66 else 59))) else (if t.val<9 then (if t.val<7 then 66 else (if t.val<8 then 69 else 99)) else (if t.val<10 then 66 else (if t.val<11 then 69 else 99)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 56 else (if t.val<14 then 69 else 101)) else (if t.val<16 then 110 else (if t.val<17 then 56 else 69))) else (if t.val<21 then (if t.val<19 then 101 else (if t.val<20 then 110 else 59)) else (if t.val<22 then 101 else (if t.val<23 then 108 else 125))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 59 else (if t.val<26 then 101 else 108)) else (if t.val<28 then 125 else (if t.val<29 then 99 else 108))) else (if t.val<33 then (if t.val<31 then 119 else (if t.val<32 then 128 else 99)) else (if t.val<34 then 108 else (if t.val<35 then 119 else 128)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 110 else (if t.val<38 then 119 else 120)) else (if t.val<40 then 110 else (if t.val<41 then 119 else 120))) else (if t.val<45 then (if t.val<43 then 125 else (if t.val<44 then 120 else 125)) else (if t.val<46 then 120 else (if t.val<47 then 128 else 128))))))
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
  C11.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x80002b8a0000a00c1a000 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S08R3P0016
