import MixedBatch40M1S08Cols
import MixedFan40T09Sep
import MixedFan40T10Sep
namespace SquareHex.MixedMoves.MixedBatch40M1S08R3P0000
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 72) : Fin 30 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 0 else 0) else (if t.val<3 then 5 else 1)) else (if t.val<6 then (if t.val<5 then 5 else 1) else (if t.val<7 then 5 else (if t.val<8 then 6 else 10)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 5 else 6) else (if t.val<12 then 10 else 0)) else (if t.val<15 then (if t.val<14 then 6 else 12) else (if t.val<16 then 10 else (if t.val<17 then 0 else 6))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 12 else 10) else (if t.val<21 then 0 else 1)) else (if t.val<24 then (if t.val<23 then 12 else 12) else (if t.val<25 then 1 else (if t.val<26 then 0 else 1)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 12 else 12) else (if t.val<30 then 1 else 5)) else (if t.val<33 then (if t.val<32 then 1 else 10) else (if t.val<34 then 12 else (if t.val<35 then 6 else 0)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 5 else 1) else (if t.val<39 then 10 else 12)) else (if t.val<42 then (if t.val<41 then 6 else 0) else (if t.val<43 then 6 else (if t.val<44 then 10 else 10)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 6 else 5) else (if t.val<48 then 6 else 10)) else (if t.val<51 then (if t.val<50 then 10 else 6) else (if t.val<52 then 5 else (if t.val<53 then 12 else 10))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 1 else 5) else (if t.val<57 then 12 else 10)) else (if t.val<60 then (if t.val<59 then 1 else 5) else (if t.val<61 then 12 else (if t.val<62 then 1 else 0)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 12 else 1) else (if t.val<66 then 0 else 6)) else (if t.val<69 then (if t.val<68 then 0 else 6) else (if t.val<70 then 0 else (if t.val<71 then 5 else 5)))))))
def C0 : Image (b:=false) MixedVertex40M1S08.base 3 where
  size := 72
  width := _
  atlas := MixedFan40T10.atlas
  bank := MixedFan40T10Sep.bank
  physical := MixedFan40T10.checked
  separate := MixedFan40T10Sep.separated
  back := by decide
  held := rfl
  image := p0
  tags := by decide
  fixed := by decide
def slot0 (s : Fin 30) (t : Fin 72) (h : p0 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 3 false :=
  C0.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x3 (by decide) s t h
private def p1 (t : Fin 72) : Fin 30 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 0 else 0) else (if t.val<3 then 5 else 1)) else (if t.val<6 then (if t.val<5 then 5 else 1) else (if t.val<7 then 5 else (if t.val<8 then 6 else 10)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 5 else 6) else (if t.val<12 then 10 else 0)) else (if t.val<15 then (if t.val<14 then 6 else 12) else (if t.val<16 then 12 else (if t.val<17 then 0 else 6))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 12 else 12) else (if t.val<21 then 0 else 1)) else (if t.val<24 then (if t.val<23 then 12 else 10) else (if t.val<25 then 6 else (if t.val<26 then 0 else 1)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 12 else 10) else (if t.val<30 then 6 else 5)) else (if t.val<33 then (if t.val<32 then 1 else 10) else (if t.val<34 then 10 else (if t.val<35 then 1 else 5)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 5 else 1) else (if t.val<39 then 10 else 10)) else (if t.val<42 then (if t.val<41 then 1 else 5) else (if t.val<43 then 6 else (if t.val<44 then 10 else 12)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 1 else 0) else (if t.val<48 then 6 else 10)) else (if t.val<51 then (if t.val<50 then 12 else 1) else (if t.val<52 then 0 else (if t.val<53 then 12 else 12))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 6 else 0) else (if t.val<57 then 12 else 12)) else (if t.val<60 then (if t.val<59 then 6 else 0) else (if t.val<61 then 10 else (if t.val<62 then 6 else 5)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 10 else 6) else (if t.val<66 then 5 else 1)) else (if t.val<69 then (if t.val<68 then 5 else 1) else (if t.val<70 then 5 else (if t.val<71 then 0 else 0)))))))
def C1 : Image (b:=false) MixedVertex40M1S08.base 3 where
  size := 72
  width := _
  atlas := MixedFan40T10.atlas
  bank := MixedFan40T10Sep.bank
  physical := MixedFan40T10.checked
  separate := MixedFan40T10Sep.separated
  back := by decide
  held := rfl
  image := p1
  tags := by decide
  fixed := by decide
def slot1 (s : Fin 30) (t : Fin 72) (h : p1 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 3 false :=
  C1.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0xc (by decide) s t h
private def p2 (t : Fin 72) : Fin 30 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 0 else 5) else (if t.val<3 then 5 else 1)) else (if t.val<6 then (if t.val<5 then 0 else 6) else (if t.val<7 then 0 else (if t.val<8 then 6 else 10)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 5 else 1) else (if t.val<12 then 12 else 5)) else (if t.val<15 then (if t.val<14 then 1 else 12) else (if t.val<16 then 10 else (if t.val<17 then 0 else 6))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 10 else 12) else (if t.val<21 then 0 else 6)) else (if t.val<24 then (if t.val<23 then 10 else 12) else (if t.val<25 then 1 else (if t.val<26 then 5 else 1)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 12 else 10) else (if t.val<30 then 6 else 5)) else (if t.val<33 then (if t.val<32 then 1 else 12) else (if t.val<34 then 10 else (if t.val<35 then 6 else 0)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 0 else 6) else (if t.val<39 then 10 else 12)) else (if t.val<42 then (if t.val<41 then 1 else 5) else (if t.val<43 then 6 else (if t.val<44 then 10 else 12)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 1 else 5) else (if t.val<48 then 1 else 12)) else (if t.val<51 then (if t.val<50 then 10 else 6) else (if t.val<52 then 0 else (if t.val<53 then 12 else 10))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 6 else 0) else (if t.val<57 then 10 else 12)) else (if t.val<60 then (if t.val<59 then 1 else 5) else (if t.val<61 then 12 else (if t.val<62 then 1 else 5)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 10 else 6) else (if t.val<66 then 0 else 6)) else (if t.val<69 then (if t.val<68 then 0 else 1) else (if t.val<70 then 5 else (if t.val<71 then 5 else 0)))))))
def C2 : Image (b:=false) MixedVertex40M1S08.base 3 where
  size := 72
  width := _
  atlas := MixedFan40T10.atlas
  bank := MixedFan40T10Sep.bank
  physical := MixedFan40T10.checked
  separate := MixedFan40T10Sep.separated
  back := by decide
  held := rfl
  image := p2
  tags := by decide
  fixed := by decide
def slot2 (s : Fin 30) (t : Fin 72) (h : p2 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 3 false :=
  C2.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x30 (by decide) s t h
private def p3 (t : Fin 72) : Fin 30 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 0 else 5) else (if t.val<3 then 5 else 1)) else (if t.val<6 then (if t.val<5 then 0 else 6) else (if t.val<7 then 0 else (if t.val<8 then 6 else 10)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 5 else 1) else (if t.val<12 then 12 else 5)) else (if t.val<15 then (if t.val<14 then 1 else 12) else (if t.val<16 then 12 else (if t.val<17 then 0 else 6))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 10 else 10) else (if t.val<21 then 0 else 6)) else (if t.val<24 then (if t.val<23 then 10 else 10) else (if t.val<25 then 6 else (if t.val<26 then 5 else 1)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 12 else 12) else (if t.val<30 then 1 else 5)) else (if t.val<33 then (if t.val<32 then 1 else 12) else (if t.val<34 then 12 else (if t.val<35 then 1 else 5)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 0 else 6) else (if t.val<39 then 10 else 10)) else (if t.val<42 then (if t.val<41 then 6 else 0) else (if t.val<43 then 6 else (if t.val<44 then 10 else 10)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 6 else 0) else (if t.val<48 then 1 else 12)) else (if t.val<51 then (if t.val<50 then 12 else 1) else (if t.val<52 then 5 else (if t.val<53 then 12 else 12))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 1 else 5) else (if t.val<57 then 10 else 10)) else (if t.val<60 then (if t.val<59 then 6 else 0) else (if t.val<61 then 10 else (if t.val<62 then 6 else 0)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 12 else 1) else (if t.val<66 then 5 else 1)) else (if t.val<69 then (if t.val<68 then 5 else 6) else (if t.val<70 then 0 else (if t.val<71 then 0 else 5)))))))
def C3 : Image (b:=false) MixedVertex40M1S08.base 3 where
  size := 72
  width := _
  atlas := MixedFan40T10.atlas
  bank := MixedFan40T10Sep.bank
  physical := MixedFan40T10.checked
  separate := MixedFan40T10Sep.separated
  back := by decide
  held := rfl
  image := p3
  tags := by decide
  fixed := by decide
def slot3 (s : Fin 30) (t : Fin 72) (h : p3 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 3 false :=
  C3.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0xc0 (by decide) s t h
private def p4 (t : Fin 48) : Fin 30 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 2 else (if t.val<2 then 2 else 11)) else (if t.val<4 then 3 else (if t.val<5 then 11 else 3))) else (if t.val<9 then (if t.val<7 then 11 else (if t.val<8 then 16 else 29)) else (if t.val<10 then 11 else (if t.val<11 then 16 else 29)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 2 else (if t.val<14 then 16 else 27)) else (if t.val<16 then 29 else (if t.val<17 then 2 else 16))) else (if t.val<21 then (if t.val<19 then 27 else (if t.val<20 then 29 else 3)) else (if t.val<22 then 27 else (if t.val<23 then 27 else 3))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 3 else (if t.val<26 then 27 else 27)) else (if t.val<28 then 3 else (if t.val<29 then 29 else 27))) else (if t.val<33 then (if t.val<31 then 16 else (if t.val<32 then 2 else 29)) else (if t.val<34 then 27 else (if t.val<35 then 16 else 2)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 29 else (if t.val<38 then 16 else 11)) else (if t.val<40 then 29 else (if t.val<41 then 16 else 11))) else (if t.val<45 then (if t.val<43 then 3 else (if t.val<44 then 11 else 3)) else (if t.val<46 then 11 else (if t.val<47 then 2 else 2))))))
def C4 : Image (b:=false) MixedVertex40M1S08.base 3 where
  size := 48
  width := _
  atlas := MixedFan40T09.atlas
  bank := MixedFan40T09Sep.bank
  physical := MixedFan40T09.checked
  separate := MixedFan40T09Sep.separated
  back := by decide
  held := rfl
  image := p4
  tags := by decide
  fixed := by decide
def slot4 (s : Fin 30) (t : Fin 48) (h : p4 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 3 false :=
  C4.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x1 (by decide) s t h
private def p5 (t : Fin 48) : Fin 30 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 2 else (if t.val<2 then 2 else 11)) else (if t.val<4 then 3 else (if t.val<5 then 11 else 3))) else (if t.val<9 then (if t.val<7 then 11 else (if t.val<8 then 16 else 29)) else (if t.val<10 then 11 else (if t.val<11 then 16 else 29)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 2 else (if t.val<14 then 16 else 27)) else (if t.val<16 then 20 else (if t.val<17 then 2 else 16))) else (if t.val<21 then (if t.val<19 then 27 else (if t.val<20 then 20 else 3)) else (if t.val<22 then 27 else (if t.val<23 then 22 else 8))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 3 else (if t.val<26 then 27 else 22)) else (if t.val<28 then 8 else (if t.val<29 then 29 else 22))) else (if t.val<33 then (if t.val<31 then 14 else (if t.val<32 then 7 else 29)) else (if t.val<34 then 22 else (if t.val<35 then 14 else 7)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 20 else (if t.val<38 then 14 else 13)) else (if t.val<40 then 20 else (if t.val<41 then 14 else 13))) else (if t.val<45 then (if t.val<43 then 8 else (if t.val<44 then 13 else 8)) else (if t.val<46 then 13 else (if t.val<47 then 7 else 7))))))
def C5 : Image (b:=false) MixedVertex40M1S08.base 3 where
  size := 48
  width := _
  atlas := MixedFan40T09.atlas
  bank := MixedFan40T09Sep.bank
  physical := MixedFan40T09.checked
  separate := MixedFan40T09Sep.separated
  back := by decide
  held := rfl
  image := p5
  tags := by decide
  fixed := by decide
def slot5 (s : Fin 30) (t : Fin 48) (h : p5 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 3 false :=
  C5.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x2 (by decide) s t h
private def p6 (t : Fin 48) : Fin 30 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 2 else (if t.val<2 then 2 else 11)) else (if t.val<4 then 3 else (if t.val<5 then 11 else 3))) else (if t.val<9 then (if t.val<7 then 13 else (if t.val<8 then 16 else 29)) else (if t.val<10 then 13 else (if t.val<11 then 16 else 29)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 7 else (if t.val<14 then 14 else 27)) else (if t.val<16 then 29 else (if t.val<17 then 7 else 14))) else (if t.val<21 then (if t.val<19 then 27 else (if t.val<20 then 29 else 8)) else (if t.val<22 then 22 else (if t.val<23 then 27 else 3))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 8 else (if t.val<26 then 22 else 27)) else (if t.val<28 then 3 else (if t.val<29 then 20 else 22))) else (if t.val<33 then (if t.val<31 then 16 else (if t.val<32 then 2 else 20)) else (if t.val<34 then 22 else (if t.val<35 then 16 else 2)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 20 else (if t.val<38 then 14 else 11)) else (if t.val<40 then 20 else (if t.val<41 then 14 else 11))) else (if t.val<45 then (if t.val<43 then 8 else (if t.val<44 then 13 else 8)) else (if t.val<46 then 13 else (if t.val<47 then 7 else 7))))))
def C6 : Image (b:=false) MixedVertex40M1S08.base 3 where
  size := 48
  width := _
  atlas := MixedFan40T09.atlas
  bank := MixedFan40T09Sep.bank
  physical := MixedFan40T09.checked
  separate := MixedFan40T09Sep.separated
  back := by decide
  held := rfl
  image := p6
  tags := by decide
  fixed := by decide
def slot6 (s : Fin 30) (t : Fin 48) (h : p6 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 3 false :=
  C6.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x4 (by decide) s t h
private def p7 (t : Fin 48) : Fin 30 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 2 else (if t.val<2 then 2 else 11)) else (if t.val<4 then 3 else (if t.val<5 then 11 else 3))) else (if t.val<9 then (if t.val<7 then 13 else (if t.val<8 then 16 else 29)) else (if t.val<10 then 13 else (if t.val<11 then 16 else 29)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 7 else (if t.val<14 then 14 else 27)) else (if t.val<16 then 20 else (if t.val<17 then 7 else 14))) else (if t.val<21 then (if t.val<19 then 27 else (if t.val<20 then 20 else 8)) else (if t.val<22 then 22 else (if t.val<23 then 22 else 8))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 8 else (if t.val<26 then 22 else 22)) else (if t.val<28 then 8 else (if t.val<29 then 20 else 27))) else (if t.val<33 then (if t.val<31 then 14 else (if t.val<32 then 7 else 20)) else (if t.val<34 then 27 else (if t.val<35 then 14 else 7)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 29 else (if t.val<38 then 16 else 13)) else (if t.val<40 then 29 else (if t.val<41 then 16 else 13))) else (if t.val<45 then (if t.val<43 then 3 else (if t.val<44 then 11 else 3)) else (if t.val<46 then 11 else (if t.val<47 then 2 else 2))))))
def C7 : Image (b:=false) MixedVertex40M1S08.base 3 where
  size := 48
  width := _
  atlas := MixedFan40T09.atlas
  bank := MixedFan40T09Sep.bank
  physical := MixedFan40T09.checked
  separate := MixedFan40T09Sep.separated
  back := by decide
  held := rfl
  image := p7
  tags := by decide
  fixed := by decide
def slot7 (s : Fin 30) (t : Fin 48) (h : p7 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 3 false :=
  C7.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x8 (by decide) s t h
private def p8 (t : Fin 48) : Fin 30 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 2 else (if t.val<2 then 7 else 11)) else (if t.val<4 then 3 else (if t.val<5 then 13 else 8))) else (if t.val<9 then (if t.val<7 then 11 else (if t.val<8 then 16 else 29)) else (if t.val<10 then 13 else (if t.val<11 then 14 else 20)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 2 else (if t.val<14 then 16 else 27)) else (if t.val<16 then 29 else (if t.val<17 then 7 else 14))) else (if t.val<21 then (if t.val<19 then 22 else (if t.val<20 then 20 else 3)) else (if t.val<22 then 27 else (if t.val<23 then 27 else 3))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 8 else (if t.val<26 then 22 else 22)) else (if t.val<28 then 8 else (if t.val<29 then 29 else 27))) else (if t.val<33 then (if t.val<31 then 16 else (if t.val<32 then 2 else 20)) else (if t.val<34 then 22 else (if t.val<35 then 14 else 7)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 29 else (if t.val<38 then 16 else 11)) else (if t.val<40 then 20 else (if t.val<41 then 14 else 13))) else (if t.val<45 then (if t.val<43 then 3 else (if t.val<44 then 11 else 8)) else (if t.val<46 then 13 else (if t.val<47 then 2 else 7))))))
def C8 : Image (b:=false) MixedVertex40M1S08.base 3 where
  size := 48
  width := _
  atlas := MixedFan40T09.atlas
  bank := MixedFan40T09Sep.bank
  physical := MixedFan40T09.checked
  separate := MixedFan40T09Sep.separated
  back := by decide
  held := rfl
  image := p8
  tags := by decide
  fixed := by decide
def slot8 (s : Fin 30) (t : Fin 48) (h : p8 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 3 false :=
  C8.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x10 (by decide) s t h
private def p9 (t : Fin 48) : Fin 30 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 2 else (if t.val<2 then 7 else 11)) else (if t.val<4 then 3 else (if t.val<5 then 13 else 8))) else (if t.val<9 then (if t.val<7 then 11 else (if t.val<8 then 16 else 29)) else (if t.val<10 then 13 else (if t.val<11 then 14 else 20)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 2 else (if t.val<14 then 16 else 27)) else (if t.val<16 then 20 else (if t.val<17 then 7 else 14))) else (if t.val<21 then (if t.val<19 then 22 else (if t.val<20 then 29 else 3)) else (if t.val<22 then 27 else (if t.val<23 then 22 else 8))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 8 else (if t.val<26 then 22 else 27)) else (if t.val<28 then 3 else (if t.val<29 then 29 else 22))) else (if t.val<33 then (if t.val<31 then 14 else (if t.val<32 then 7 else 20)) else (if t.val<34 then 27 else (if t.val<35 then 16 else 2)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 20 else (if t.val<38 then 14 else 13)) else (if t.val<40 then 29 else (if t.val<41 then 16 else 11))) else (if t.val<45 then (if t.val<43 then 8 else (if t.val<44 then 13 else 3)) else (if t.val<46 then 11 else (if t.val<47 then 7 else 2))))))
def C9 : Image (b:=false) MixedVertex40M1S08.base 3 where
  size := 48
  width := _
  atlas := MixedFan40T09.atlas
  bank := MixedFan40T09Sep.bank
  physical := MixedFan40T09.checked
  separate := MixedFan40T09Sep.separated
  back := by decide
  held := rfl
  image := p9
  tags := by decide
  fixed := by decide
def slot9 (s : Fin 30) (t : Fin 48) (h : p9 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 3 false :=
  C9.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x20 (by decide) s t h
private def p10 (t : Fin 48) : Fin 30 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 2 else (if t.val<2 then 7 else 11)) else (if t.val<4 then 3 else (if t.val<5 then 13 else 8))) else (if t.val<9 then (if t.val<7 then 13 else (if t.val<8 then 16 else 29)) else (if t.val<10 then 11 else (if t.val<11 then 14 else 20)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 7 else (if t.val<14 then 14 else 27)) else (if t.val<16 then 29 else (if t.val<17 then 2 else 16))) else (if t.val<21 then (if t.val<19 then 22 else (if t.val<20 then 20 else 8)) else (if t.val<22 then 22 else (if t.val<23 then 27 else 3))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 3 else (if t.val<26 then 27 else 22)) else (if t.val<28 then 8 else (if t.val<29 then 20 else 22))) else (if t.val<33 then (if t.val<31 then 16 else (if t.val<32 then 2 else 29)) else (if t.val<34 then 27 else (if t.val<35 then 14 else 7)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 20 else (if t.val<38 then 14 else 11)) else (if t.val<40 then 29 else (if t.val<41 then 16 else 13))) else (if t.val<45 then (if t.val<43 then 8 else (if t.val<44 then 13 else 3)) else (if t.val<46 then 11 else (if t.val<47 then 7 else 2))))))
def C10 : Image (b:=false) MixedVertex40M1S08.base 3 where
  size := 48
  width := _
  atlas := MixedFan40T09.atlas
  bank := MixedFan40T09Sep.bank
  physical := MixedFan40T09.checked
  separate := MixedFan40T09Sep.separated
  back := by decide
  held := rfl
  image := p10
  tags := by decide
  fixed := by decide
def slot10 (s : Fin 30) (t : Fin 48) (h : p10 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 3 false :=
  C10.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x40 (by decide) s t h
private def p11 (t : Fin 48) : Fin 30 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 2 else (if t.val<2 then 7 else 11)) else (if t.val<4 then 3 else (if t.val<5 then 13 else 8))) else (if t.val<9 then (if t.val<7 then 13 else (if t.val<8 then 16 else 29)) else (if t.val<10 then 11 else (if t.val<11 then 14 else 20)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 7 else (if t.val<14 then 14 else 27)) else (if t.val<16 then 20 else (if t.val<17 then 2 else 16))) else (if t.val<21 then (if t.val<19 then 22 else (if t.val<20 then 29 else 8)) else (if t.val<22 then 22 else (if t.val<23 then 22 else 8))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 3 else (if t.val<26 then 27 else 27)) else (if t.val<28 then 3 else (if t.val<29 then 20 else 27))) else (if t.val<33 then (if t.val<31 then 14 else (if t.val<32 then 7 else 29)) else (if t.val<34 then 22 else (if t.val<35 then 16 else 2)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 29 else (if t.val<38 then 16 else 13)) else (if t.val<40 then 20 else (if t.val<41 then 14 else 11))) else (if t.val<45 then (if t.val<43 then 3 else (if t.val<44 then 11 else 8)) else (if t.val<46 then 13 else (if t.val<47 then 2 else 7))))))
def C11 : Image (b:=false) MixedVertex40M1S08.base 3 where
  size := 48
  width := _
  atlas := MixedFan40T09.atlas
  bank := MixedFan40T09Sep.bank
  physical := MixedFan40T09.checked
  separate := MixedFan40T09Sep.separated
  back := by decide
  held := rfl
  image := p11
  tags := by decide
  fixed := by decide
def slot11 (s : Fin 30) (t : Fin 48) (h : p11 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 3 false :=
  C11.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x80 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch40M1S08R3P0000
