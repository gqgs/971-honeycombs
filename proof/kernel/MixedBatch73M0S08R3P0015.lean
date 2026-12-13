import MixedBatch73M0S08Cols
import MixedFan73T10Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S08R3P0015
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 37 else (if t.val<2 then 37 else 54)) else (if t.val<4 then 38 else (if t.val<5 then 54 else 38))) else (if t.val<9 then (if t.val<7 then 64 else (if t.val<8 then 57 else 81)) else (if t.val<10 then 64 else (if t.val<11 then 57 else 81)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 46 else (if t.val<14 then 67 else 82)) else (if t.val<16 then 81 else (if t.val<17 then 46 else 67))) else (if t.val<21 then (if t.val<19 then 82 else (if t.val<20 then 81 else 49)) else (if t.val<22 then 89 else (if t.val<23 then 82 else 38))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 49 else (if t.val<26 then 89 else 82)) else (if t.val<28 then 38 else (if t.val<29 then 87 else 89))) else (if t.val<33 then (if t.val<31 then 57 else (if t.val<32 then 37 else 87)) else (if t.val<34 then 89 else (if t.val<35 then 57 else 37)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 87 else (if t.val<38 then 67 else 54)) else (if t.val<40 then 87 else (if t.val<41 then 67 else 54))) else (if t.val<45 then (if t.val<43 then 49 else (if t.val<44 then 64 else 49)) else (if t.val<46 then 64 else (if t.val<47 then 46 else 46))))))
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
  C0.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x30000030000000000000000300000000300 (by decide) s t h
private def p1 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 37 else (if t.val<2 then 37 else 54)) else (if t.val<4 then 38 else (if t.val<5 then 54 else 38))) else (if t.val<9 then (if t.val<7 then 67 else (if t.val<8 then 57 else 81)) else (if t.val<10 then 67 else (if t.val<11 then 57 else 81)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 89 else (if t.val<14 then 64 else 82)) else (if t.val<16 then 81 else (if t.val<17 then 89 else 64))) else (if t.val<21 then (if t.val<19 then 82 else (if t.val<20 then 81 else 87)) else (if t.val<22 then 46 else (if t.val<23 then 82 else 38))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 87 else (if t.val<26 then 46 else 82)) else (if t.val<28 then 38 else (if t.val<29 then 49 else 46))) else (if t.val<33 then (if t.val<31 then 57 else (if t.val<32 then 37 else 49)) else (if t.val<34 then 46 else (if t.val<35 then 57 else 37)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 49 else (if t.val<38 then 64 else 54)) else (if t.val<40 then 49 else (if t.val<41 then 64 else 54))) else (if t.val<45 then (if t.val<43 then 87 else (if t.val<44 then 67 else 87)) else (if t.val<46 then 67 else (if t.val<47 then 89 else 89))))))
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
  C1.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc00000c0000000000000000c00000000c00 (by decide) s t h
private def p2 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 37 else (if t.val<2 then 82 else 54)) else (if t.val<4 then 38 else (if t.val<5 then 57 else 81))) else (if t.val<9 then (if t.val<7 then 54 else (if t.val<8 then 57 else 81)) else (if t.val<10 then 57 else (if t.val<11 then 54 else 38)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 37 else (if t.val<14 then 57 else 82)) else (if t.val<16 then 38 else (if t.val<17 then 82 else 54))) else (if t.val<21 then (if t.val<19 then 37 else (if t.val<20 then 81 else 38)) else (if t.val<22 then 82 else (if t.val<23 then 37 else 81))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 81 else (if t.val<26 then 37 else 82)) else (if t.val<28 then 38 else (if t.val<29 then 81 else 37))) else (if t.val<33 then (if t.val<31 then 54 else (if t.val<32 then 82 else 38)) else (if t.val<34 then 82 else (if t.val<35 then 57 else 37)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 38 else (if t.val<38 then 54 else 57)) else (if t.val<40 then 81 else (if t.val<41 then 57 else 54))) else (if t.val<45 then (if t.val<43 then 81 else (if t.val<44 then 57 else 38)) else (if t.val<46 then 54 else (if t.val<47 then 82 else 37))))))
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
  C2.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x300fd0c03c300000000000003c3c03cffdf0000000000000 (by decide) s t h
private def p3 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 37 else (if t.val<2 then 82 else 54)) else (if t.val<4 then 38 else (if t.val<5 then 57 else 81))) else (if t.val<9 then (if t.val<7 then 57 else (if t.val<8 then 57 else 81)) else (if t.val<10 then 54 else (if t.val<11 then 54 else 38)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 82 else (if t.val<14 then 54 else 82)) else (if t.val<16 then 38 else (if t.val<17 then 37 else 57))) else (if t.val<21 then (if t.val<19 then 37 else (if t.val<20 then 81 else 81)) else (if t.val<22 then 37 else (if t.val<23 then 37 else 81))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 38 else (if t.val<26 then 82 else 82)) else (if t.val<28 then 38 else (if t.val<29 then 38 else 82))) else (if t.val<33 then (if t.val<31 then 54 else (if t.val<32 then 82 else 81)) else (if t.val<34 then 37 else (if t.val<35 then 57 else 37)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 81 else (if t.val<38 then 57 else 57)) else (if t.val<40 then 38 else (if t.val<41 then 54 else 54))) else (if t.val<45 then (if t.val<43 then 38 else (if t.val<44 then 54 else 81)) else (if t.val<46 then 57 else (if t.val<47 then 37 else 82))))))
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
  C3.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xf02f03c3c00000000000c3c3c03c300200000000000000 (by decide) s t h
private def p4 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 37 else (if t.val<2 then 82 else 54)) else (if t.val<4 then 38 else (if t.val<5 then 57 else 81))) else (if t.val<9 then (if t.val<7 then 64 else (if t.val<8 then 57 else 81)) else (if t.val<10 then 67 else (if t.val<11 then 54 else 38)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 46 else (if t.val<14 then 67 else 82)) else (if t.val<16 then 38 else (if t.val<17 then 89 else 64))) else (if t.val<21 then (if t.val<19 then 37 else (if t.val<20 then 81 else 49)) else (if t.val<22 then 89 else (if t.val<23 then 37 else 81))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 87 else (if t.val<26 then 46 else 82)) else (if t.val<28 then 38 else (if t.val<29 then 87 else 46))) else (if t.val<33 then (if t.val<31 then 54 else (if t.val<32 then 82 else 49)) else (if t.val<34 then 89 else (if t.val<35 then 57 else 37)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 49 else (if t.val<38 then 64 else 57)) else (if t.val<40 then 87 else (if t.val<41 then 67 else 54))) else (if t.val<45 then (if t.val<43 then 87 else (if t.val<44 then 67 else 49)) else (if t.val<46 then 64 else (if t.val<47 then 89 else 46))))))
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
  C4.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x300000c000000000000000c0000c0000000000000000000 (by decide) s t h
private def p5 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 37 else (if t.val<2 then 82 else 54)) else (if t.val<4 then 38 else (if t.val<5 then 57 else 81))) else (if t.val<9 then (if t.val<7 then 67 else (if t.val<8 then 57 else 81)) else (if t.val<10 then 64 else (if t.val<11 then 54 else 38)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 89 else (if t.val<14 then 64 else 82)) else (if t.val<16 then 38 else (if t.val<17 then 46 else 67))) else (if t.val<21 then (if t.val<19 then 37 else (if t.val<20 then 81 else 87)) else (if t.val<22 then 46 else (if t.val<23 then 37 else 81))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 49 else (if t.val<26 then 89 else 82)) else (if t.val<28 then 38 else (if t.val<29 then 49 else 89))) else (if t.val<33 then (if t.val<31 then 54 else (if t.val<32 then 82 else 87)) else (if t.val<34 then 46 else (if t.val<35 then 57 else 37)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 87 else (if t.val<38 then 67 else 57)) else (if t.val<40 then 49 else (if t.val<41 then 64 else 54))) else (if t.val<45 then (if t.val<43 then 49 else (if t.val<44 then 64 else 87)) else (if t.val<46 then 67 else (if t.val<47 then 46 else 89))))))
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
  C5.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc0000300000000000000030000300000000000000000000 (by decide) s t h
private def p6 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 46 else (if t.val<2 then 46 else 64)) else (if t.val<4 then 49 else (if t.val<5 then 64 else 49))) else (if t.val<9 then (if t.val<7 then 64 else (if t.val<8 then 67 else 87)) else (if t.val<10 then 64 else (if t.val<11 then 67 else 87)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 46 else (if t.val<14 then 67 else 89)) else (if t.val<16 then 87 else (if t.val<17 then 46 else 67))) else (if t.val<21 then (if t.val<19 then 89 else (if t.val<20 then 87 else 49)) else (if t.val<22 then 89 else (if t.val<23 then 89 else 49))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 49 else (if t.val<26 then 89 else 89)) else (if t.val<28 then 49 else (if t.val<29 then 87 else 89))) else (if t.val<33 then (if t.val<31 then 67 else (if t.val<32 then 46 else 87)) else (if t.val<34 then 89 else (if t.val<35 then 67 else 46)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 87 else (if t.val<38 then 67 else 64)) else (if t.val<40 then 87 else (if t.val<41 then 67 else 64))) else (if t.val<45 then (if t.val<43 then 49 else (if t.val<44 then 64 else 49)) else (if t.val<46 then 64 else (if t.val<47 then 46 else 46))))))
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
  C6.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x33000033000000000000f0033000000033 (by decide) s t h
private def p7 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 46 else (if t.val<2 then 46 else 64)) else (if t.val<4 then 49 else (if t.val<5 then 64 else 49))) else (if t.val<9 then (if t.val<7 then 67 else (if t.val<8 then 67 else 87)) else (if t.val<10 then 67 else (if t.val<11 then 67 else 87)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 89 else (if t.val<14 then 64 else 89)) else (if t.val<16 then 87 else (if t.val<17 then 89 else 64))) else (if t.val<21 then (if t.val<19 then 89 else (if t.val<20 then 87 else 87)) else (if t.val<22 then 46 else (if t.val<23 then 89 else 49))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 87 else (if t.val<26 then 46 else 89)) else (if t.val<28 then 49 else (if t.val<29 then 49 else 46))) else (if t.val<33 then (if t.val<31 then 67 else (if t.val<32 then 46 else 49)) else (if t.val<34 then 46 else (if t.val<35 then 67 else 46)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 49 else (if t.val<38 then 64 else 64)) else (if t.val<40 then 49 else (if t.val<41 then 64 else 64))) else (if t.val<45 then (if t.val<43 then 87 else (if t.val<44 then 67 else 87)) else (if t.val<46 then 67 else (if t.val<47 then 89 else 89))))))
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
  C7.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xcc0000cc000000000000000cc0000000cc (by decide) s t h
private def p8 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 46 else (if t.val<2 then 46 else 64)) else (if t.val<4 then 49 else (if t.val<5 then 64 else 49))) else (if t.val<9 then (if t.val<7 then 64 else (if t.val<8 then 67 else 87)) else (if t.val<10 then 64 else (if t.val<11 then 67 else 87)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 46 else (if t.val<14 then 67 else 89)) else (if t.val<16 then 88 else (if t.val<17 then 46 else 67))) else (if t.val<21 then (if t.val<19 then 89 else (if t.val<20 then 88 else 49)) else (if t.val<22 then 89 else (if t.val<23 then 91 else 50))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 49 else (if t.val<26 then 89 else 91)) else (if t.val<28 then 50 else (if t.val<29 then 87 else 91))) else (if t.val<33 then (if t.val<31 then 77 else (if t.val<32 then 48 else 87)) else (if t.val<34 then 91 else (if t.val<35 then 77 else 48)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 88 else (if t.val<38 then 77 else 74)) else (if t.val<40 then 88 else (if t.val<41 then 77 else 74))) else (if t.val<45 then (if t.val<43 then 50 else (if t.val<44 then 74 else 50)) else (if t.val<46 then 74 else (if t.val<47 then 48 else 48))))))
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
  C8.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3000000f0000000000000000000003000000f0003000 (by decide) s t h
private def p9 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 46 else (if t.val<2 then 48 else 64)) else (if t.val<4 then 49 else (if t.val<5 then 74 else 50))) else (if t.val<9 then (if t.val<7 then 64 else (if t.val<8 then 67 else 87)) else (if t.val<10 then 74 else (if t.val<11 then 77 else 88)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 46 else (if t.val<14 then 67 else 89)) else (if t.val<16 then 88 else (if t.val<17 then 48 else 77))) else (if t.val<21 then (if t.val<19 then 91 else (if t.val<20 then 87 else 49)) else (if t.val<22 then 89 else (if t.val<23 then 91 else 50))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 50 else (if t.val<26 then 91 else 89)) else (if t.val<28 then 49 else (if t.val<29 then 87 else 91))) else (if t.val<33 then (if t.val<31 then 77 else (if t.val<32 then 48 else 88)) else (if t.val<34 then 89 else (if t.val<35 then 67 else 46)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 88 else (if t.val<38 then 77 else 74)) else (if t.val<40 then 87 else (if t.val<41 then 67 else 64))) else (if t.val<45 then (if t.val<43 then 50 else (if t.val<44 then 74 else 49)) else (if t.val<46 then 64 else (if t.val<47 then 48 else 46))))))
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
  C9.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x300000003000000300000f100300000007c000 (by decide) s t h
private def p10 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 46 else (if t.val<2 then 48 else 64)) else (if t.val<4 then 49 else (if t.val<5 then 74 else 50))) else (if t.val<9 then (if t.val<7 then 67 else (if t.val<8 then 67 else 87)) else (if t.val<10 then 77 else (if t.val<11 then 77 else 88)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 89 else (if t.val<14 then 64 else 89)) else (if t.val<16 then 88 else (if t.val<17 then 91 else 74))) else (if t.val<21 then (if t.val<19 then 91 else (if t.val<20 then 87 else 87)) else (if t.val<22 then 46 else (if t.val<23 then 91 else 50))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 88 else (if t.val<26 then 48 else 89)) else (if t.val<28 then 49 else (if t.val<29 then 49 else 48))) else (if t.val<33 then (if t.val<31 then 77 else (if t.val<32 then 48 else 50)) else (if t.val<34 then 46 else (if t.val<35 then 67 else 46)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 50 else (if t.val<38 then 74 else 74)) else (if t.val<40 then 49 else (if t.val<41 then 64 else 64))) else (if t.val<45 then (if t.val<43 then 88 else (if t.val<44 then 77 else 87)) else (if t.val<46 then 67 else (if t.val<47 then 91 else 89))))))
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
  C10.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc00003c0300003c00000000000300000000000180000 (by decide) s t h
private def p11 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 46 else (if t.val<2 then 91 else 64)) else (if t.val<4 then 49 else (if t.val<5 then 77 else 88))) else (if t.val<9 then (if t.val<7 then 64 else (if t.val<8 then 67 else 87)) else (if t.val<10 then 77 else (if t.val<11 then 74 else 50)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 46 else (if t.val<14 then 67 else 89)) else (if t.val<16 then 50 else (if t.val<17 then 91 else 74))) else (if t.val<21 then (if t.val<19 then 48 else (if t.val<20 then 87 else 49)) else (if t.val<22 then 89 else (if t.val<23 then 48 else 88))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 88 else (if t.val<26 then 48 else 89)) else (if t.val<28 then 49 else (if t.val<29 then 87 else 48))) else (if t.val<33 then (if t.val<31 then 74 else (if t.val<32 then 91 else 50)) else (if t.val<34 then 89 else (if t.val<35 then 67 else 46)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 50 else (if t.val<38 then 74 else 77)) else (if t.val<40 then 87 else (if t.val<41 then 67 else 64))) else (if t.val<45 then (if t.val<43 then 88 else (if t.val<44 then 77 else 49)) else (if t.val<46 then 64 else (if t.val<47 then 91 else 46))))))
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
  C11.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc0000000000c0000c0003c0000200c000003e00000 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S08R3P0015
