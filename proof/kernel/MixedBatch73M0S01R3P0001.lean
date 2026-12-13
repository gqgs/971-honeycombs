import MixedBatch73M0S01Cols
import MixedFan73T10Sep
import MixedFan73T11Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S01R3P0001
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 72) : Fin 44 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 8 else 35) else (if t.val<3 then 13 else 9)) else (if t.val<6 then (if t.val<5 then 30 else 34) else (if t.val<7 then 30 else (if t.val<8 then 14 else 17)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 13 else 29) else (if t.val<12 then 26 else 35)) else (if t.val<15 then (if t.val<14 then 29 else 19) else (if t.val<16 then 17 else (if t.val<17 then 8 else 14))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 24 else 26) else (if t.val<21 then 8 else 34)) else (if t.val<24 then (if t.val<23 then 24 else 19) else (if t.val<25 then 9 else (if t.val<26 then 35 else 9)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 19 else 24) else (if t.val<30 then 34 else 13)) else (if t.val<33 then (if t.val<32 then 9 else 26) else (if t.val<34 then 24 else (if t.val<35 then 14 else 8)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 30 else 34) else (if t.val<39 then 17 else 19)) else (if t.val<42 then (if t.val<41 then 29 else 35) else (if t.val<43 then 14 else (if t.val<44 then 17 else 26)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 29 else 13) else (if t.val<48 then 29 else 26)) else (if t.val<51 then (if t.val<50 then 17 else 14) else (if t.val<52 then 30 else (if t.val<53 then 19 else 17))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 34 else 30) else (if t.val<57 then 24 else 26)) else (if t.val<60 then (if t.val<59 then 9 else 13) else (if t.val<61 then 19 else (if t.val<62 then 9 else 35)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 24 else 34) else (if t.val<66 then 8 else 14)) else (if t.val<69 then (if t.val<68 then 8 else 29) else (if t.val<70 then 35 else (if t.val<71 then 13 else 30)))))))
def C0 : Image (b:=true) MixedVertex73M0S01.base 3 where
  size := 72
  width := _
  atlas := MixedFan73T11.atlas
  bank := MixedFan73T11Sep.bank
  physical := MixedFan73T11.checked
  separate := MixedFan73T11Sep.separated
  back := by decide
  held := rfl
  image := p0
  tags := by decide
  fixed := by decide
def slot0 (s : Fin 44) (t : Fin 72) (h : p0 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 3 true :=
  C0.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0x44 (by decide) s t h
private def p1 (t : Fin 72) : Fin 44 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 8 else 35) else (if t.val<3 then 13 else 9)) else (if t.val<6 then (if t.val<5 then 30 else 34) else (if t.val<7 then 30 else (if t.val<8 then 14 else 17)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 13 else 29) else (if t.val<12 then 26 else 35)) else (if t.val<15 then (if t.val<14 then 29 else 19) else (if t.val<16 then 26 else (if t.val<17 then 8 else 14))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 24 else 17) else (if t.val<21 then 8 else 34)) else (if t.val<24 then (if t.val<23 then 24 else 24) else (if t.val<25 then 34 else (if t.val<26 then 35 else 9)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 19 else 19) else (if t.val<30 then 9 else 13)) else (if t.val<33 then (if t.val<32 then 9 else 26) else (if t.val<34 then 19 else (if t.val<35 then 29 else 35)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 30 else 34) else (if t.val<39 then 17 else 24)) else (if t.val<42 then (if t.val<41 then 14 else 8) else (if t.val<43 then 14 else (if t.val<44 then 17 else 17)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 14 else 30) else (if t.val<48 then 29 else 26)) else (if t.val<51 then (if t.val<50 then 26 else 29) else (if t.val<52 then 13 else (if t.val<53 then 19 else 26))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 9 else 13) else (if t.val<57 then 24 else 17)) else (if t.val<60 then (if t.val<59 then 34 else 30) else (if t.val<61 then 24 else (if t.val<62 then 34 else 8)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 19 else 9) else (if t.val<66 then 35 else 29)) else (if t.val<69 then (if t.val<68 then 35 else 14) else (if t.val<70 then 8 else (if t.val<71 then 30 else 13)))))))
def C1 : Image (b:=true) MixedVertex73M0S01.base 3 where
  size := 72
  width := _
  atlas := MixedFan73T11.atlas
  bank := MixedFan73T11Sep.bank
  physical := MixedFan73T11.checked
  separate := MixedFan73T11Sep.separated
  back := by decide
  held := rfl
  image := p1
  tags := by decide
  fixed := by decide
def slot1 (s : Fin 44) (t : Fin 72) (h : p1 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 3 true :=
  C1.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0x88 (by decide) s t h
private def p2 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 10 else (if t.val<2 then 10 else 18)) else (if t.val<4 then 10 else (if t.val<5 then 18 else 10))) else (if t.val<9 then (if t.val<7 then 18 else (if t.val<8 then 21 else 18)) else (if t.val<10 then 18 else (if t.val<11 then 21 else 18)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 10 else (if t.val<14 then 21 else 21)) else (if t.val<16 then 18 else (if t.val<17 then 10 else 21))) else (if t.val<21 then (if t.val<19 then 21 else (if t.val<20 then 18 else 10)) else (if t.val<22 then 21 else (if t.val<23 then 21 else 10))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 10 else (if t.val<26 then 21 else 21)) else (if t.val<28 then 10 else (if t.val<29 then 18 else 21))) else (if t.val<33 then (if t.val<31 then 21 else (if t.val<32 then 10 else 18)) else (if t.val<34 then 21 else (if t.val<35 then 21 else 10)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 18 else (if t.val<38 then 21 else 18)) else (if t.val<40 then 18 else (if t.val<41 then 21 else 18))) else (if t.val<45 then (if t.val<43 then 10 else (if t.val<44 then 18 else 10)) else (if t.val<46 then 18 else (if t.val<47 then 10 else 10))))))
def C2 : Image (b:=true) MixedVertex73M0S01.base 3 where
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
def slot2 (s : Fin 44) (t : Fin 48) (h : p2 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 3 true :=
  C2.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0x11 (by decide) s t h
private def p3 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 10 else (if t.val<2 then 10 else 18)) else (if t.val<4 then 10 else (if t.val<5 then 18 else 10))) else (if t.val<9 then (if t.val<7 then 25 else (if t.val<8 then 21 else 18)) else (if t.val<10 then 25 else (if t.val<11 then 21 else 18)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 33 else (if t.val<14 then 22 else 21)) else (if t.val<16 then 25 else (if t.val<17 then 33 else 22))) else (if t.val<21 then (if t.val<19 then 21 else (if t.val<20 then 25 else 33)) else (if t.val<22 then 22 else (if t.val<23 then 22 else 33))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 33 else (if t.val<26 then 22 else 22)) else (if t.val<28 then 33 else (if t.val<29 then 25 else 21))) else (if t.val<33 then (if t.val<31 then 22 else (if t.val<32 then 33 else 25)) else (if t.val<34 then 21 else (if t.val<35 then 22 else 33)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 18 else (if t.val<38 then 21 else 25)) else (if t.val<40 then 18 else (if t.val<41 then 21 else 25))) else (if t.val<45 then (if t.val<43 then 10 else (if t.val<44 then 18 else 10)) else (if t.val<46 then 18 else (if t.val<47 then 10 else 10))))))
def C3 : Image (b:=true) MixedVertex73M0S01.base 3 where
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
def slot3 (s : Fin 44) (t : Fin 48) (h : p3 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 3 true :=
  C3.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0x22 (by decide) s t h
private def p4 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 10 else (if t.val<2 then 33 else 18)) else (if t.val<4 then 10 else (if t.val<5 then 25 else 33))) else (if t.val<9 then (if t.val<7 then 18 else (if t.val<8 then 21 else 18)) else (if t.val<10 then 25 else (if t.val<11 then 22 else 25)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 10 else (if t.val<14 then 21 else 21)) else (if t.val<16 then 18 else (if t.val<17 then 33 else 22))) else (if t.val<21 then (if t.val<19 then 22 else (if t.val<20 then 25 else 10)) else (if t.val<22 then 21 else (if t.val<23 then 21 else 10))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 33 else (if t.val<26 then 22 else 22)) else (if t.val<28 then 33 else (if t.val<29 then 18 else 21))) else (if t.val<33 then (if t.val<31 then 21 else (if t.val<32 then 10 else 25)) else (if t.val<34 then 22 else (if t.val<35 then 22 else 33)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 18 else (if t.val<38 then 21 else 18)) else (if t.val<40 then 25 else (if t.val<41 then 22 else 25))) else (if t.val<45 then (if t.val<43 then 10 else (if t.val<44 then 18 else 33)) else (if t.val<46 then 25 else (if t.val<47 then 10 else 33))))))
def C4 : Image (b:=true) MixedVertex73M0S01.base 3 where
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
def slot4 (s : Fin 44) (t : Fin 48) (h : p4 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 3 true :=
  C4.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0x44 (by decide) s t h
private def p5 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 10 else (if t.val<2 then 33 else 18)) else (if t.val<4 then 10 else (if t.val<5 then 25 else 33))) else (if t.val<9 then (if t.val<7 then 25 else (if t.val<8 then 21 else 18)) else (if t.val<10 then 18 else (if t.val<11 then 22 else 25)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 33 else (if t.val<14 then 22 else 21)) else (if t.val<16 then 25 else (if t.val<17 then 10 else 21))) else (if t.val<21 then (if t.val<19 then 22 else (if t.val<20 then 18 else 33)) else (if t.val<22 then 22 else (if t.val<23 then 22 else 33))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 10 else (if t.val<26 then 21 else 21)) else (if t.val<28 then 10 else (if t.val<29 then 25 else 21))) else (if t.val<33 then (if t.val<31 then 22 else (if t.val<32 then 33 else 18)) else (if t.val<34 then 22 else (if t.val<35 then 21 else 10)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 18 else (if t.val<38 then 21 else 25)) else (if t.val<40 then 25 else (if t.val<41 then 22 else 18))) else (if t.val<45 then (if t.val<43 then 10 else (if t.val<44 then 18 else 33)) else (if t.val<46 then 25 else (if t.val<47 then 10 else 33))))))
def C5 : Image (b:=true) MixedVertex73M0S01.base 3 where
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
def slot5 (s : Fin 44) (t : Fin 48) (h : p5 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 3 true :=
  C5.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0x88 (by decide) s t h
private def p6 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 15 else (if t.val<2 then 15 else 20)) else (if t.val<4 then 16 else (if t.val<5 then 20 else 16))) else (if t.val<9 then (if t.val<7 then 20 else (if t.val<8 then 23 else 27)) else (if t.val<10 then 20 else (if t.val<11 then 23 else 27)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 15 else (if t.val<14 then 23 else 28)) else (if t.val<16 then 27 else (if t.val<17 then 15 else 23))) else (if t.val<21 then (if t.val<19 then 28 else (if t.val<20 then 27 else 16)) else (if t.val<22 then 28 else (if t.val<23 then 28 else 16))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 16 else (if t.val<26 then 28 else 28)) else (if t.val<28 then 16 else (if t.val<29 then 27 else 28))) else (if t.val<33 then (if t.val<31 then 23 else (if t.val<32 then 15 else 27)) else (if t.val<34 then 28 else (if t.val<35 then 23 else 15)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 27 else (if t.val<38 then 23 else 20)) else (if t.val<40 then 27 else (if t.val<41 then 23 else 20))) else (if t.val<45 then (if t.val<43 then 16 else (if t.val<44 then 20 else 16)) else (if t.val<46 then 20 else (if t.val<47 then 15 else 15))))))
def C6 : Image (b:=true) MixedVertex73M0S01.base 3 where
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
def slot6 (s : Fin 44) (t : Fin 48) (h : p6 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 3 true :=
  C6.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0x11 (by decide) s t h
private def p7 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 15 else (if t.val<2 then 15 else 20)) else (if t.val<4 then 16 else (if t.val<5 then 20 else 16))) else (if t.val<9 then (if t.val<7 then 23 else (if t.val<8 then 23 else 27)) else (if t.val<10 then 23 else (if t.val<11 then 23 else 27)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 28 else (if t.val<14 then 20 else 28)) else (if t.val<16 then 27 else (if t.val<17 then 28 else 20))) else (if t.val<21 then (if t.val<19 then 28 else (if t.val<20 then 27 else 27)) else (if t.val<22 then 15 else (if t.val<23 then 28 else 16))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 27 else (if t.val<26 then 15 else 28)) else (if t.val<28 then 16 else (if t.val<29 then 16 else 15))) else (if t.val<33 then (if t.val<31 then 23 else (if t.val<32 then 15 else 16)) else (if t.val<34 then 15 else (if t.val<35 then 23 else 15)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 16 else (if t.val<38 then 20 else 20)) else (if t.val<40 then 16 else (if t.val<41 then 20 else 20))) else (if t.val<45 then (if t.val<43 then 27 else (if t.val<44 then 23 else 27)) else (if t.val<46 then 23 else (if t.val<47 then 28 else 28))))))
def C7 : Image (b:=true) MixedVertex73M0S01.base 3 where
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
def slot7 (s : Fin 44) (t : Fin 48) (h : p7 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 3 true :=
  C7.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0x22 (by decide) s t h
private def p8 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 15 else (if t.val<2 then 28 else 20)) else (if t.val<4 then 16 else (if t.val<5 then 23 else 27))) else (if t.val<9 then (if t.val<7 then 20 else (if t.val<8 then 23 else 27)) else (if t.val<10 then 23 else (if t.val<11 then 20 else 16)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 15 else (if t.val<14 then 23 else 28)) else (if t.val<16 then 16 else (if t.val<17 then 28 else 20))) else (if t.val<21 then (if t.val<19 then 15 else (if t.val<20 then 27 else 16)) else (if t.val<22 then 28 else (if t.val<23 then 15 else 27))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 27 else (if t.val<26 then 15 else 28)) else (if t.val<28 then 16 else (if t.val<29 then 27 else 15))) else (if t.val<33 then (if t.val<31 then 20 else (if t.val<32 then 28 else 16)) else (if t.val<34 then 28 else (if t.val<35 then 23 else 15)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 16 else (if t.val<38 then 20 else 23)) else (if t.val<40 then 27 else (if t.val<41 then 23 else 20))) else (if t.val<45 then (if t.val<43 then 27 else (if t.val<44 then 23 else 16)) else (if t.val<46 then 20 else (if t.val<47 then 28 else 15))))))
def C8 : Image (b:=true) MixedVertex73M0S01.base 3 where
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
def slot8 (s : Fin 44) (t : Fin 48) (h : p8 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 3 true :=
  C8.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0x44 (by decide) s t h
private def p9 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 15 else (if t.val<2 then 28 else 20)) else (if t.val<4 then 16 else (if t.val<5 then 23 else 27))) else (if t.val<9 then (if t.val<7 then 23 else (if t.val<8 then 23 else 27)) else (if t.val<10 then 20 else (if t.val<11 then 20 else 16)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 28 else (if t.val<14 then 20 else 28)) else (if t.val<16 then 16 else (if t.val<17 then 15 else 23))) else (if t.val<21 then (if t.val<19 then 15 else (if t.val<20 then 27 else 27)) else (if t.val<22 then 15 else (if t.val<23 then 15 else 27))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 16 else (if t.val<26 then 28 else 28)) else (if t.val<28 then 16 else (if t.val<29 then 16 else 28))) else (if t.val<33 then (if t.val<31 then 20 else (if t.val<32 then 28 else 27)) else (if t.val<34 then 15 else (if t.val<35 then 23 else 15)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 27 else (if t.val<38 then 23 else 23)) else (if t.val<40 then 16 else (if t.val<41 then 20 else 20))) else (if t.val<45 then (if t.val<43 then 16 else (if t.val<44 then 20 else 27)) else (if t.val<46 then 23 else (if t.val<47 then 15 else 28))))))
def C9 : Image (b:=true) MixedVertex73M0S01.base 3 where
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
def slot9 (s : Fin 44) (t : Fin 48) (h : p9 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 3 true :=
  C9.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0x88 (by decide) s t h
private def p10 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 22 else (if t.val<2 then 22 else 22)) else (if t.val<4 then 25 else (if t.val<5 then 22 else 25))) else (if t.val<9 then (if t.val<7 then 22 else (if t.val<8 then 25 else 33)) else (if t.val<10 then 22 else (if t.val<11 then 25 else 33)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 22 else (if t.val<14 then 25 else 33)) else (if t.val<16 then 33 else (if t.val<17 then 22 else 25))) else (if t.val<21 then (if t.val<19 then 33 else (if t.val<20 then 33 else 25)) else (if t.val<22 then 33 else (if t.val<23 then 33 else 25))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 25 else (if t.val<26 then 33 else 33)) else (if t.val<28 then 25 else (if t.val<29 then 33 else 33))) else (if t.val<33 then (if t.val<31 then 25 else (if t.val<32 then 22 else 33)) else (if t.val<34 then 33 else (if t.val<35 then 25 else 22)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 33 else (if t.val<38 then 25 else 22)) else (if t.val<40 then 33 else (if t.val<41 then 25 else 22))) else (if t.val<45 then (if t.val<43 then 25 else (if t.val<44 then 22 else 25)) else (if t.val<46 then 22 else (if t.val<47 then 22 else 22))))))
def C10 : Image (b:=true) MixedVertex73M0S01.base 3 where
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
def slot10 (s : Fin 44) (t : Fin 48) (h : p10 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 3 true :=
  C10.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0x11 (by decide) s t h
private def p11 (t : Fin 72) : Fin 44 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 30 else 30) else (if t.val<3 then 35 else 29)) else (if t.val<6 then (if t.val<5 then 35 else 29) else (if t.val<7 then 35 else (if t.val<8 then 34 else 24)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 35 else 34) else (if t.val<12 then 24 else 30)) else (if t.val<15 then (if t.val<14 then 34 else 26) else (if t.val<16 then 24 else (if t.val<17 then 30 else 34))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 26 else 24) else (if t.val<21 then 30 else 29)) else (if t.val<24 then (if t.val<23 then 26 else 26) else (if t.val<25 then 29 else (if t.val<26 then 30 else 29)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 26 else 26) else (if t.val<30 then 29 else 35)) else (if t.val<33 then (if t.val<32 then 29 else 24) else (if t.val<34 then 26 else (if t.val<35 then 34 else 30)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 35 else 29) else (if t.val<39 then 24 else 26)) else (if t.val<42 then (if t.val<41 then 34 else 30) else (if t.val<43 then 34 else (if t.val<44 then 24 else 24)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 34 else 35) else (if t.val<48 then 34 else 24)) else (if t.val<51 then (if t.val<50 then 24 else 34) else (if t.val<52 then 35 else (if t.val<53 then 26 else 24))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 29 else 35) else (if t.val<57 then 26 else 24)) else (if t.val<60 then (if t.val<59 then 29 else 35) else (if t.val<61 then 26 else (if t.val<62 then 29 else 30)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 26 else 29) else (if t.val<66 then 30 else 34)) else (if t.val<69 then (if t.val<68 then 30 else 34) else (if t.val<70 then 30 else (if t.val<71 then 35 else 35)))))))
def C11 : Image (b:=true) MixedVertex73M0S01.base 3 where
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
def slot11 (s : Fin 44) (t : Fin 72) (h : p11 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 3 true :=
  C11.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0x11 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S01R3P0001
