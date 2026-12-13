import MixedBatch40M1S08Cols
import MixedFan40T09Sep
import MixedFan40T10Sep
namespace SquareHex.MixedMoves.MixedBatch40M1S08R3P0001
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 72) : Fin 30 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 25 else 25) else (if t.val<3 then 25 else 28)) else (if t.val<6 then (if t.val<5 then 25 else 28) else (if t.val<7 then 25 else (if t.val<8 then 28 else 4)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 28) else (if t.val<12 then 4 else 25)) else (if t.val<15 then (if t.val<14 then 28 else 4) else (if t.val<16 then 4 else (if t.val<17 then 25 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 4 else 4) else (if t.val<21 then 25 else 28)) else (if t.val<24 then (if t.val<23 then 4 else 4) else (if t.val<25 then 28 else (if t.val<26 then 25 else 28)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 4 else 4) else (if t.val<30 then 28 else 25)) else (if t.val<33 then (if t.val<32 then 28 else 4) else (if t.val<34 then 4 else (if t.val<35 then 28 else 25)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 25 else 28) else (if t.val<39 then 4 else 4)) else (if t.val<42 then (if t.val<41 then 28 else 25) else (if t.val<43 then 28 else (if t.val<44 then 4 else 4)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 28 else 25) else (if t.val<48 then 28 else 4)) else (if t.val<51 then (if t.val<50 then 4 else 28) else (if t.val<52 then 25 else (if t.val<53 then 4 else 4))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 28 else 25) else (if t.val<57 then 4 else 4)) else (if t.val<60 then (if t.val<59 then 28 else 25) else (if t.val<61 then 4 else (if t.val<62 then 28 else 25)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 4 else 28) else (if t.val<66 then 25 else 28)) else (if t.val<69 then (if t.val<68 then 25 else 28) else (if t.val<70 then 25 else (if t.val<71 then 25 else 25)))))))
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
  C0.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x5 (by decide) s t h
private def p1 (t : Fin 72) : Fin 30 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 25 else 24) else (if t.val<3 then 25 else 28)) else (if t.val<6 then (if t.val<5 then 24 else 21) else (if t.val<7 then 24 else (if t.val<8 then 28 else 4)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 21) else (if t.val<12 then 9 else 24)) else (if t.val<15 then (if t.val<14 then 21 else 4) else (if t.val<16 then 4 else (if t.val<17 then 25 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 9 else 9) else (if t.val<21 then 25 else 21)) else (if t.val<24 then (if t.val<23 then 9 else 4) else (if t.val<25 then 28 else (if t.val<26 then 24 else 28)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 4 else 9) else (if t.val<30 then 21 else 25)) else (if t.val<33 then (if t.val<32 then 28 else 9) else (if t.val<34 then 9 else (if t.val<35 then 28 else 25)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 24 else 21) else (if t.val<39 then 4 else 4)) else (if t.val<42 then (if t.val<41 then 21 else 24) else (if t.val<43 then 28 else (if t.val<44 then 4 else 9)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 21 else 25) else (if t.val<48 then 21 else 9)) else (if t.val<51 then (if t.val<50 then 4 else 28) else (if t.val<52 then 24 else (if t.val<53 then 4 else 4))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 21 else 24) else (if t.val<57 then 9 else 9)) else (if t.val<60 then (if t.val<59 then 28 else 25) else (if t.val<61 then 4 else (if t.val<62 then 28 else 24)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 9 else 21) else (if t.val<66 then 25 else 28)) else (if t.val<69 then (if t.val<68 then 25 else 21) else (if t.val<70 then 24 else (if t.val<71 then 25 else 24)))))))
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
  C1.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0xa (by decide) s t h
private def p2 (t : Fin 72) : Fin 30 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 25 else 25) else (if t.val<3 then 25 else 28)) else (if t.val<6 then (if t.val<5 then 25 else 28) else (if t.val<7 then 25 else (if t.val<8 then 28 else 4)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 28) else (if t.val<12 then 4 else 25)) else (if t.val<15 then (if t.val<14 then 28 else 4) else (if t.val<16 then 9 else (if t.val<17 then 25 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 4 else 9) else (if t.val<21 then 25 else 28)) else (if t.val<24 then (if t.val<23 then 4 else 9) else (if t.val<25 then 21 else (if t.val<26 then 25 else 28)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 4 else 9) else (if t.val<30 then 21 else 25)) else (if t.val<33 then (if t.val<32 then 28 else 4) else (if t.val<34 then 9 else (if t.val<35 then 21 else 24)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 25 else 28) else (if t.val<39 then 4 else 9)) else (if t.val<42 then (if t.val<41 then 21 else 24) else (if t.val<43 then 28 else (if t.val<44 then 4 else 9)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 21 else 24) else (if t.val<48 then 28 else 4)) else (if t.val<51 then (if t.val<50 then 9 else 21) else (if t.val<52 then 24 else (if t.val<53 then 4 else 9))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 21 else 24) else (if t.val<57 then 4 else 9)) else (if t.val<60 then (if t.val<59 then 21 else 24) else (if t.val<61 then 9 else (if t.val<62 then 21 else 24)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 9 else 21) else (if t.val<66 then 24 else 21)) else (if t.val<69 then (if t.val<68 then 24 else 21) else (if t.val<70 then 24 else (if t.val<71 then 24 else 24)))))))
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
  C2.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x50 (by decide) s t h
private def p3 (t : Fin 72) : Fin 30 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 25 else 24) else (if t.val<3 then 25 else 28)) else (if t.val<6 then (if t.val<5 then 24 else 21) else (if t.val<7 then 24 else (if t.val<8 then 28 else 4)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 21) else (if t.val<12 then 9 else 24)) else (if t.val<15 then (if t.val<14 then 21 else 4) else (if t.val<16 then 9 else (if t.val<17 then 25 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 9 else 4) else (if t.val<21 then 25 else 21)) else (if t.val<24 then (if t.val<23 then 9 else 9) else (if t.val<25 then 21 else (if t.val<26 then 24 else 28)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 4 else 4) else (if t.val<30 then 28 else 25)) else (if t.val<33 then (if t.val<32 then 28 else 9) else (if t.val<34 then 4 else (if t.val<35 then 21 else 24)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 24 else 21) else (if t.val<39 then 4 else 9)) else (if t.val<42 then (if t.val<41 then 28 else 25) else (if t.val<43 then 28 else (if t.val<44 then 4 else 4)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 28 else 24) else (if t.val<48 then 21 else 9)) else (if t.val<51 then (if t.val<50 then 9 else 21) else (if t.val<52 then 25 else (if t.val<53 then 4 else 9))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 28 else 25) else (if t.val<57 then 9 else 4)) else (if t.val<60 then (if t.val<59 then 21 else 24) else (if t.val<61 then 9 else (if t.val<62 then 21 else 25)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 4 else 28) else (if t.val<66 then 24 else 21)) else (if t.val<69 then (if t.val<68 then 24 else 28) else (if t.val<70 then 25 else (if t.val<71 then 24 else 25)))))))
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
  C3.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0xa0 (by decide) s t h
private def p4 (t : Fin 48) : Fin 30 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 7 else (if t.val<2 then 7 else 13)) else (if t.val<4 then 8 else (if t.val<5 then 13 else 8))) else (if t.val<9 then (if t.val<7 then 13 else (if t.val<8 then 14 else 20)) else (if t.val<10 then 13 else (if t.val<11 then 14 else 20)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 7 else (if t.val<14 then 14 else 22)) else (if t.val<16 then 20 else (if t.val<17 then 7 else 14))) else (if t.val<21 then (if t.val<19 then 22 else (if t.val<20 then 20 else 8)) else (if t.val<22 then 22 else (if t.val<23 then 22 else 8))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 8 else (if t.val<26 then 22 else 22)) else (if t.val<28 then 8 else (if t.val<29 then 20 else 22))) else (if t.val<33 then (if t.val<31 then 14 else (if t.val<32 then 7 else 20)) else (if t.val<34 then 22 else (if t.val<35 then 14 else 7)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 20 else (if t.val<38 then 14 else 13)) else (if t.val<40 then 20 else (if t.val<41 then 14 else 13))) else (if t.val<45 then (if t.val<43 then 8 else (if t.val<44 then 13 else 8)) else (if t.val<46 then 13 else (if t.val<47 then 7 else 7))))))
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
private def p5 (t : Fin 72) : Fin 30 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 24 else 24) else (if t.val<3 then 24 else 21)) else (if t.val<6 then (if t.val<5 then 24 else 21) else (if t.val<7 then 24 else (if t.val<8 then 21 else 9)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 24 else 21) else (if t.val<12 then 9 else 24)) else (if t.val<15 then (if t.val<14 then 21 else 9) else (if t.val<16 then 9 else (if t.val<17 then 24 else 21))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 9 else 9) else (if t.val<21 then 24 else 21)) else (if t.val<24 then (if t.val<23 then 9 else 9) else (if t.val<25 then 21 else (if t.val<26 then 24 else 21)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 9 else 9) else (if t.val<30 then 21 else 24)) else (if t.val<33 then (if t.val<32 then 21 else 9) else (if t.val<34 then 9 else (if t.val<35 then 21 else 24)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 24 else 21) else (if t.val<39 then 9 else 9)) else (if t.val<42 then (if t.val<41 then 21 else 24) else (if t.val<43 then 21 else (if t.val<44 then 9 else 9)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 21 else 24) else (if t.val<48 then 21 else 9)) else (if t.val<51 then (if t.val<50 then 9 else 21) else (if t.val<52 then 24 else (if t.val<53 then 9 else 9))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 21 else 24) else (if t.val<57 then 9 else 9)) else (if t.val<60 then (if t.val<59 then 21 else 24) else (if t.val<61 then 9 else (if t.val<62 then 21 else 24)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 9 else 21) else (if t.val<66 then 24 else 21)) else (if t.val<69 then (if t.val<68 then 24 else 21) else (if t.val<70 then 24 else (if t.val<71 then 24 else 24)))))))
def C5 : Image (b:=false) MixedVertex40M1S08.base 3 where
  size := 72
  width := _
  atlas := MixedFan40T10.atlas
  bank := MixedFan40T10Sep.bank
  physical := MixedFan40T10.checked
  separate := MixedFan40T10Sep.separated
  back := by decide
  held := rfl
  image := p5
  tags := by decide
  fixed := by decide
def slot5 (s : Fin 30) (t : Fin 72) (h : p5 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 3 false :=
  C5.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x5 (by decide) s t h
private def p6 (t : Fin 72) : Fin 30 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 18 else 18) else (if t.val<3 then 19 else 15)) else (if t.val<6 then (if t.val<5 then 19 else 15) else (if t.val<7 then 19 else (if t.val<8 then 17 else 23)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 19 else 17) else (if t.val<12 then 23 else 18)) else (if t.val<15 then (if t.val<14 then 17 else 26) else (if t.val<16 then 23 else (if t.val<17 then 18 else 17))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 26 else 23) else (if t.val<21 then 18 else 15)) else (if t.val<24 then (if t.val<23 then 26 else 26) else (if t.val<25 then 15 else (if t.val<26 then 18 else 15)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 26 else 26) else (if t.val<30 then 15 else 19)) else (if t.val<33 then (if t.val<32 then 15 else 23) else (if t.val<34 then 26 else (if t.val<35 then 17 else 18)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 19 else 15) else (if t.val<39 then 23 else 26)) else (if t.val<42 then (if t.val<41 then 17 else 18) else (if t.val<43 then 17 else (if t.val<44 then 23 else 23)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 17 else 19) else (if t.val<48 then 17 else 23)) else (if t.val<51 then (if t.val<50 then 23 else 17) else (if t.val<52 then 19 else (if t.val<53 then 26 else 23))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 15 else 19) else (if t.val<57 then 26 else 23)) else (if t.val<60 then (if t.val<59 then 15 else 19) else (if t.val<61 then 26 else (if t.val<62 then 15 else 18)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 26 else 15) else (if t.val<66 then 18 else 17)) else (if t.val<69 then (if t.val<68 then 18 else 17) else (if t.val<70 then 18 else (if t.val<71 then 19 else 19)))))))
def C6 : Image (b:=false) MixedVertex40M1S08.base 3 where
  size := 72
  width := _
  atlas := MixedFan40T10.atlas
  bank := MixedFan40T10Sep.bank
  physical := MixedFan40T10.checked
  separate := MixedFan40T10Sep.separated
  back := by decide
  held := rfl
  image := p6
  tags := by decide
  fixed := by decide
def slot6 (s : Fin 30) (t : Fin 72) (h : p6 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 3 false :=
  C6.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x11 (by decide) s t h
private def p7 (t : Fin 72) : Fin 30 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 18 else 18) else (if t.val<3 then 19 else 15)) else (if t.val<6 then (if t.val<5 then 19 else 15) else (if t.val<7 then 19 else (if t.val<8 then 17 else 23)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 19 else 17) else (if t.val<12 then 23 else 18)) else (if t.val<15 then (if t.val<14 then 17 else 26) else (if t.val<16 then 26 else (if t.val<17 then 18 else 17))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 26 else 26) else (if t.val<21 then 18 else 15)) else (if t.val<24 then (if t.val<23 then 26 else 23) else (if t.val<25 then 17 else (if t.val<26 then 18 else 15)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 26 else 23) else (if t.val<30 then 17 else 19)) else (if t.val<33 then (if t.val<32 then 15 else 23) else (if t.val<34 then 23 else (if t.val<35 then 15 else 19)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 19 else 15) else (if t.val<39 then 23 else 23)) else (if t.val<42 then (if t.val<41 then 15 else 19) else (if t.val<43 then 17 else (if t.val<44 then 23 else 26)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 15 else 18) else (if t.val<48 then 17 else 23)) else (if t.val<51 then (if t.val<50 then 26 else 15) else (if t.val<52 then 18 else (if t.val<53 then 26 else 26))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 17 else 18) else (if t.val<57 then 26 else 26)) else (if t.val<60 then (if t.val<59 then 17 else 18) else (if t.val<61 then 23 else (if t.val<62 then 17 else 19)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 23 else 17) else (if t.val<66 then 19 else 15)) else (if t.val<69 then (if t.val<68 then 19 else 15) else (if t.val<70 then 19 else (if t.val<71 then 18 else 18)))))))
def C7 : Image (b:=false) MixedVertex40M1S08.base 3 where
  size := 72
  width := _
  atlas := MixedFan40T10.atlas
  bank := MixedFan40T10Sep.bank
  physical := MixedFan40T10.checked
  separate := MixedFan40T10Sep.separated
  back := by decide
  held := rfl
  image := p7
  tags := by decide
  fixed := by decide
def slot7 (s : Fin 30) (t : Fin 72) (h : p7 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 3 false :=
  C7.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x22 (by decide) s t h
private def p8 (t : Fin 72) : Fin 30 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 18 else 19) else (if t.val<3 then 19 else 15)) else (if t.val<6 then (if t.val<5 then 18 else 17) else (if t.val<7 then 18 else (if t.val<8 then 17 else 23)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 19 else 15) else (if t.val<12 then 26 else 19)) else (if t.val<15 then (if t.val<14 then 15 else 26) else (if t.val<16 then 23 else (if t.val<17 then 18 else 17))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 23 else 26) else (if t.val<21 then 18 else 17)) else (if t.val<24 then (if t.val<23 then 23 else 26) else (if t.val<25 then 15 else (if t.val<26 then 19 else 15)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 26 else 23) else (if t.val<30 then 17 else 19)) else (if t.val<33 then (if t.val<32 then 15 else 26) else (if t.val<34 then 23 else (if t.val<35 then 17 else 18)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 18 else 17) else (if t.val<39 then 23 else 26)) else (if t.val<42 then (if t.val<41 then 15 else 19) else (if t.val<43 then 17 else (if t.val<44 then 23 else 26)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 15 else 19) else (if t.val<48 then 15 else 26)) else (if t.val<51 then (if t.val<50 then 23 else 17) else (if t.val<52 then 18 else (if t.val<53 then 26 else 23))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 17 else 18) else (if t.val<57 then 23 else 26)) else (if t.val<60 then (if t.val<59 then 15 else 19) else (if t.val<61 then 26 else (if t.val<62 then 15 else 19)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 23 else 17) else (if t.val<66 then 18 else 17)) else (if t.val<69 then (if t.val<68 then 18 else 15) else (if t.val<70 then 19 else (if t.val<71 then 19 else 18)))))))
def C8 : Image (b:=false) MixedVertex40M1S08.base 3 where
  size := 72
  width := _
  atlas := MixedFan40T10.atlas
  bank := MixedFan40T10Sep.bank
  physical := MixedFan40T10.checked
  separate := MixedFan40T10Sep.separated
  back := by decide
  held := rfl
  image := p8
  tags := by decide
  fixed := by decide
def slot8 (s : Fin 30) (t : Fin 72) (h : p8 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 3 false :=
  C8.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x44 (by decide) s t h
private def p9 (t : Fin 72) : Fin 30 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 18 else 19) else (if t.val<3 then 19 else 15)) else (if t.val<6 then (if t.val<5 then 18 else 17) else (if t.val<7 then 18 else (if t.val<8 then 17 else 23)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 19 else 15) else (if t.val<12 then 26 else 19)) else (if t.val<15 then (if t.val<14 then 15 else 26) else (if t.val<16 then 26 else (if t.val<17 then 18 else 17))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 23 else 23) else (if t.val<21 then 18 else 17)) else (if t.val<24 then (if t.val<23 then 23 else 23) else (if t.val<25 then 17 else (if t.val<26 then 19 else 15)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 26 else 26) else (if t.val<30 then 15 else 19)) else (if t.val<33 then (if t.val<32 then 15 else 26) else (if t.val<34 then 26 else (if t.val<35 then 15 else 19)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 18 else 17) else (if t.val<39 then 23 else 23)) else (if t.val<42 then (if t.val<41 then 17 else 18) else (if t.val<43 then 17 else (if t.val<44 then 23 else 23)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 17 else 18) else (if t.val<48 then 15 else 26)) else (if t.val<51 then (if t.val<50 then 26 else 15) else (if t.val<52 then 19 else (if t.val<53 then 26 else 26))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 15 else 19) else (if t.val<57 then 23 else 23)) else (if t.val<60 then (if t.val<59 then 17 else 18) else (if t.val<61 then 23 else (if t.val<62 then 17 else 18)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 26 else 15) else (if t.val<66 then 19 else 15)) else (if t.val<69 then (if t.val<68 then 19 else 17) else (if t.val<70 then 18 else (if t.val<71 then 18 else 19)))))))
def C9 : Image (b:=false) MixedVertex40M1S08.base 3 where
  size := 72
  width := _
  atlas := MixedFan40T10.atlas
  bank := MixedFan40T10Sep.bank
  physical := MixedFan40T10.checked
  separate := MixedFan40T10Sep.separated
  back := by decide
  held := rfl
  image := p9
  tags := by decide
  fixed := by decide
def slot9 (s : Fin 30) (t : Fin 72) (h : p9 t=s) :
    Entry 8 MixedBatch40M1S08Cols.rows s 3 false :=
  C9.entry 8 MixedBatch40M1S08Cols.cols MixedBatch40M1S08Cols.distinct 0x88 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch40M1S08R3P0001
