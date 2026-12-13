import MixedBatch73M0S04Cols
import MixedFan73T10Sep
import MixedFan73T11Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S04R3P0000
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 48) : Fin 66 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 0 else (if t.val<2 then 0 else 5)) else (if t.val<4 then 0 else (if t.val<5 then 5 else 0))) else (if t.val<9 then (if t.val<7 then 5 else (if t.val<8 then 7 else 5)) else (if t.val<10 then 5 else (if t.val<11 then 7 else 5)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 0 else (if t.val<14 then 7 else 7)) else (if t.val<16 then 5 else (if t.val<17 then 0 else 7))) else (if t.val<21 then (if t.val<19 then 7 else (if t.val<20 then 5 else 0)) else (if t.val<22 then 7 else (if t.val<23 then 7 else 0))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 0 else (if t.val<26 then 7 else 7)) else (if t.val<28 then 0 else (if t.val<29 then 5 else 7))) else (if t.val<33 then (if t.val<31 then 7 else (if t.val<32 then 0 else 5)) else (if t.val<34 then 7 else (if t.val<35 then 7 else 0)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 5 else (if t.val<38 then 7 else 5)) else (if t.val<40 then 5 else (if t.val<41 then 7 else 5))) else (if t.val<45 then (if t.val<43 then 0 else (if t.val<44 then 5 else 0)) else (if t.val<46 then 5 else (if t.val<47 then 0 else 0))))))
def C0 : Image (b:=true) MixedVertex73M0S04.base 3 where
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
def slot0 (s : Fin 66) (t : Fin 48) (h : p0 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C0.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0xf (by decide) s t h
private def p1 (t : Fin 48) : Fin 66 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 1 else 6)) else (if t.val<4 then 2 else (if t.val<5 then 6 else 2))) else (if t.val<9 then (if t.val<7 then 6 else (if t.val<8 then 9 else 15)) else (if t.val<10 then 6 else (if t.val<11 then 9 else 15)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 1 else (if t.val<14 then 9 else 17)) else (if t.val<16 then 15 else (if t.val<17 then 1 else 9))) else (if t.val<21 then (if t.val<19 then 17 else (if t.val<20 then 15 else 2)) else (if t.val<22 then 17 else (if t.val<23 then 17 else 2))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 2 else (if t.val<26 then 17 else 17)) else (if t.val<28 then 2 else (if t.val<29 then 15 else 17))) else (if t.val<33 then (if t.val<31 then 9 else (if t.val<32 then 1 else 15)) else (if t.val<34 then 17 else (if t.val<35 then 9 else 1)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 15 else (if t.val<38 then 9 else 6)) else (if t.val<40 then 15 else (if t.val<41 then 9 else 6))) else (if t.val<45 then (if t.val<43 then 2 else (if t.val<44 then 6 else 2)) else (if t.val<46 then 6 else (if t.val<47 then 1 else 1))))))
def C1 : Image (b:=true) MixedVertex73M0S04.base 3 where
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
def slot1 (s : Fin 66) (t : Fin 48) (h : p1 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C1.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x3 (by decide) s t h
private def p2 (t : Fin 48) : Fin 66 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 1 else 6)) else (if t.val<4 then 2 else (if t.val<5 then 6 else 2))) else (if t.val<9 then (if t.val<7 then 6 else (if t.val<8 then 9 else 15)) else (if t.val<10 then 6 else (if t.val<11 then 9 else 15)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 1 else (if t.val<14 then 9 else 17)) else (if t.val<16 then 17 else (if t.val<17 then 1 else 9))) else (if t.val<21 then (if t.val<19 then 17 else (if t.val<20 then 17 else 2)) else (if t.val<22 then 17 else (if t.val<23 then 15 else 9))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 2 else (if t.val<26 then 17 else 15)) else (if t.val<28 then 9 else (if t.val<29 then 15 else 15))) else (if t.val<33 then (if t.val<31 then 2 else (if t.val<32 then 6 else 15)) else (if t.val<34 then 15 else (if t.val<35 then 2 else 6)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 17 else (if t.val<38 then 2 else 1)) else (if t.val<40 then 17 else (if t.val<41 then 2 else 1))) else (if t.val<45 then (if t.val<43 then 9 else (if t.val<44 then 1 else 9)) else (if t.val<46 then 1 else (if t.val<47 then 6 else 6))))))
def C2 : Image (b:=true) MixedVertex73M0S04.base 3 where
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
def slot2 (s : Fin 66) (t : Fin 48) (h : p2 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C2.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x4 (by decide) s t h
private def p3 (t : Fin 48) : Fin 66 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 1 else 6)) else (if t.val<4 then 2 else (if t.val<5 then 6 else 2))) else (if t.val<9 then (if t.val<7 then 6 else (if t.val<8 then 9 else 15)) else (if t.val<10 then 6 else (if t.val<11 then 9 else 15)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 1 else (if t.val<14 then 9 else 17)) else (if t.val<16 then 26 else (if t.val<17 then 1 else 9))) else (if t.val<21 then (if t.val<19 then 17 else (if t.val<20 then 26 else 2)) else (if t.val<22 then 17 else (if t.val<23 then 24 else 57))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 2 else (if t.val<26 then 17 else 24)) else (if t.val<28 then 57 else (if t.val<29 then 15 else 24))) else (if t.val<33 then (if t.val<31 then 52 else (if t.val<32 then 60 else 15)) else (if t.val<34 then 24 else (if t.val<35 then 52 else 60)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 26 else (if t.val<38 then 52 else 55)) else (if t.val<40 then 26 else (if t.val<41 then 52 else 55))) else (if t.val<45 then (if t.val<43 then 57 else (if t.val<44 then 55 else 57)) else (if t.val<46 then 55 else (if t.val<47 then 60 else 60))))))
def C3 : Image (b:=true) MixedVertex73M0S04.base 3 where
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
def slot3 (s : Fin 66) (t : Fin 48) (h : p3 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C3.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x8 (by decide) s t h
private def p4 (t : Fin 72) : Fin 66 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 19 else 19) else (if t.val<3 then 34 else 16)) else (if t.val<6 then (if t.val<5 then 34 else 16) else (if t.val<7 then 34 else (if t.val<8 then 33 else 3)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 34 else 33) else (if t.val<12 then 3 else 19)) else (if t.val<15 then (if t.val<14 then 33 else 4) else (if t.val<16 then 3 else (if t.val<17 then 19 else 33))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 4 else 3) else (if t.val<21 then 19 else 16)) else (if t.val<24 then (if t.val<23 then 4 else 4) else (if t.val<25 then 16 else (if t.val<26 then 19 else 16)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 4 else 4) else (if t.val<30 then 16 else 34)) else (if t.val<33 then (if t.val<32 then 16 else 3) else (if t.val<34 then 4 else (if t.val<35 then 33 else 19)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 34 else 16) else (if t.val<39 then 3 else 4)) else (if t.val<42 then (if t.val<41 then 33 else 19) else (if t.val<43 then 33 else (if t.val<44 then 3 else 3)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 33 else 34) else (if t.val<48 then 33 else 3)) else (if t.val<51 then (if t.val<50 then 3 else 33) else (if t.val<52 then 34 else (if t.val<53 then 4 else 3))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 16 else 34) else (if t.val<57 then 4 else 3)) else (if t.val<60 then (if t.val<59 then 16 else 34) else (if t.val<61 then 4 else (if t.val<62 then 16 else 19)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 4 else 16) else (if t.val<66 then 19 else 33)) else (if t.val<69 then (if t.val<68 then 19 else 33) else (if t.val<70 then 19 else (if t.val<71 then 34 else 34)))))))
def C4 : Image (b:=true) MixedVertex73M0S04.base 3 where
  size := 72
  width := _
  atlas := MixedFan73T11.atlas
  bank := MixedFan73T11Sep.bank
  physical := MixedFan73T11.checked
  separate := MixedFan73T11Sep.separated
  back := by decide
  held := rfl
  image := p4
  tags := by decide
  fixed := by decide
def slot4 (s : Fin 66) (t : Fin 72) (h : p4 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C4.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x3 (by decide) s t h
private def p5 (t : Fin 72) : Fin 66 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 19 else 21) else (if t.val<3 then 34 else 16)) else (if t.val<6 then (if t.val<5 then 41 else 18) else (if t.val<7 then 34 else (if t.val<8 then 33 else 3)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 43 else 39) else (if t.val<12 then 10 else 19)) else (if t.val<15 then (if t.val<14 then 33 else 4) else (if t.val<16 then 3 else (if t.val<17 then 29 else 40))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 13 else 10) else (if t.val<21 then 21 else 16)) else (if t.val<24 then (if t.val<23 then 4 else 4) else (if t.val<25 then 16 else (if t.val<26 then 29 else 28)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 14 else 13) else (if t.val<30 then 18 else 41)) else (if t.val<33 then (if t.val<32 then 18 else 3) else (if t.val<34 then 4 else (if t.val<35 then 33 else 19)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 43 else 28) else (if t.val<39 then 12 else 14)) else (if t.val<42 then (if t.val<41 then 39 else 21) else (if t.val<43 then 39 else (if t.val<44 then 10 else 3)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 33 else 34) else (if t.val<48 then 40 else 12)) else (if t.val<51 then (if t.val<50 then 12 else 40) else (if t.val<52 then 41 else (if t.val<53 then 13 else 10))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 16 else 34) else (if t.val<57 then 14 else 12)) else (if t.val<60 then (if t.val<59 then 28 else 43) else (if t.val<61 then 13 else (if t.val<62 then 18 else 19)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 14 else 28) else (if t.val<66 then 29 else 39)) else (if t.val<69 then (if t.val<68 then 21 else 40) else (if t.val<70 then 29 else (if t.val<71 then 41 else 43)))))))
def C5 : Image (b:=true) MixedVertex73M0S04.base 3 where
  size := 72
  width := _
  atlas := MixedFan73T11.atlas
  bank := MixedFan73T11Sep.bank
  physical := MixedFan73T11.checked
  separate := MixedFan73T11Sep.separated
  back := by decide
  held := rfl
  image := p5
  tags := by decide
  fixed := by decide
def slot5 (s : Fin 66) (t : Fin 72) (h : p5 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C5.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x4 (by decide) s t h
private def p6 (t : Fin 72) : Fin 66 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 19 else 22) else (if t.val<3 then 34 else 16)) else (if t.val<6 then (if t.val<5 then 42 else 25) else (if t.val<7 then 34 else (if t.val<8 then 33 else 3)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 44 else 45) else (if t.val<12 then 56 else 19)) else (if t.val<15 then (if t.val<14 then 33 else 4) else (if t.val<16 then 3 else (if t.val<17 then 30 else 47))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 58 else 56) else (if t.val<21 then 22 else 16)) else (if t.val<24 then (if t.val<23 then 4 else 4) else (if t.val<25 then 16 else (if t.val<26 then 30 else 31)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 63 else 58) else (if t.val<30 then 25 else 42)) else (if t.val<33 then (if t.val<32 then 25 else 3) else (if t.val<34 then 4 else (if t.val<35 then 33 else 19)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 44 else 31) else (if t.val<39 then 61 else 63)) else (if t.val<42 then (if t.val<41 then 45 else 22) else (if t.val<43 then 45 else (if t.val<44 then 56 else 3)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 33 else 34) else (if t.val<48 then 47 else 61)) else (if t.val<51 then (if t.val<50 then 61 else 47) else (if t.val<52 then 42 else (if t.val<53 then 58 else 56))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 16 else 34) else (if t.val<57 then 63 else 61)) else (if t.val<60 then (if t.val<59 then 31 else 44) else (if t.val<61 then 58 else (if t.val<62 then 25 else 19)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 63 else 31) else (if t.val<66 then 30 else 45)) else (if t.val<69 then (if t.val<68 then 22 else 47) else (if t.val<70 then 30 else (if t.val<71 then 42 else 44)))))))
def C6 : Image (b:=true) MixedVertex73M0S04.base 3 where
  size := 72
  width := _
  atlas := MixedFan73T11.atlas
  bank := MixedFan73T11Sep.bank
  physical := MixedFan73T11.checked
  separate := MixedFan73T11Sep.separated
  back := by decide
  held := rfl
  image := p6
  tags := by decide
  fixed := by decide
def slot6 (s : Fin 66) (t : Fin 72) (h : p6 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C6.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x8 (by decide) s t h
private def p7 (t : Fin 48) : Fin 66 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 8 else (if t.val<2 then 8 else 8)) else (if t.val<4 then 11 else (if t.val<5 then 8 else 11))) else (if t.val<9 then (if t.val<7 then 8 else (if t.val<8 then 11 else 27)) else (if t.val<10 then 8 else (if t.val<11 then 11 else 27)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 8 else (if t.val<14 then 11 else 27)) else (if t.val<16 then 27 else (if t.val<17 then 8 else 11))) else (if t.val<21 then (if t.val<19 then 27 else (if t.val<20 then 27 else 11)) else (if t.val<22 then 27 else (if t.val<23 then 27 else 11))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 11 else (if t.val<26 then 27 else 27)) else (if t.val<28 then 11 else (if t.val<29 then 27 else 27))) else (if t.val<33 then (if t.val<31 then 11 else (if t.val<32 then 8 else 27)) else (if t.val<34 then 27 else (if t.val<35 then 11 else 8)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 27 else (if t.val<38 then 11 else 8)) else (if t.val<40 then 27 else (if t.val<41 then 11 else 8))) else (if t.val<45 then (if t.val<43 then 11 else (if t.val<44 then 8 else 11)) else (if t.val<46 then 8 else (if t.val<47 then 8 else 8))))))
def C7 : Image (b:=true) MixedVertex73M0S04.base 3 where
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
def slot7 (s : Fin 66) (t : Fin 48) (h : p7 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C7.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0xf (by decide) s t h
private def p8 (t : Fin 72) : Fin 66 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 21 else 21) else (if t.val<3 then 41 else 18)) else (if t.val<6 then (if t.val<5 then 41 else 18) else (if t.val<7 then 41 else (if t.val<8 then 39 else 10)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 41 else 39) else (if t.val<12 then 10 else 21)) else (if t.val<15 then (if t.val<14 then 39 else 13) else (if t.val<16 then 10 else (if t.val<17 then 21 else 39))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 13 else 10) else (if t.val<21 then 21 else 18)) else (if t.val<24 then (if t.val<23 then 13 else 13) else (if t.val<25 then 18 else (if t.val<26 then 21 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 13 else 13) else (if t.val<30 then 18 else 41)) else (if t.val<33 then (if t.val<32 then 18 else 10) else (if t.val<34 then 13 else (if t.val<35 then 39 else 21)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 41 else 18) else (if t.val<39 then 10 else 13)) else (if t.val<42 then (if t.val<41 then 39 else 21) else (if t.val<43 then 39 else (if t.val<44 then 10 else 10)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 39 else 41) else (if t.val<48 then 39 else 10)) else (if t.val<51 then (if t.val<50 then 10 else 39) else (if t.val<52 then 41 else (if t.val<53 then 13 else 10))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 18 else 41) else (if t.val<57 then 13 else 10)) else (if t.val<60 then (if t.val<59 then 18 else 41) else (if t.val<61 then 13 else (if t.val<62 then 18 else 21)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 13 else 18) else (if t.val<66 then 21 else 39)) else (if t.val<69 then (if t.val<68 then 21 else 39) else (if t.val<70 then 21 else (if t.val<71 then 41 else 41)))))))
def C8 : Image (b:=true) MixedVertex73M0S04.base 3 where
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
def slot8 (s : Fin 66) (t : Fin 72) (h : p8 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C8.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x3 (by decide) s t h
private def p9 (t : Fin 72) : Fin 66 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 21 else 20) else (if t.val<3 then 41 else 18)) else (if t.val<6 then (if t.val<5 then 35 else 23) else (if t.val<7 then 43 else (if t.val<8 then 39 else 10)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 35 else 36) else (if t.val<12 then 51 else 29)) else (if t.val<15 then (if t.val<14 then 40 else 13) else (if t.val<16 then 10 else (if t.val<17 then 20 else 36))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 53 else 51) else (if t.val<21 then 29 else 28)) else (if t.val<24 then (if t.val<23 then 14 else 13) else (if t.val<25 then 18 else (if t.val<26 then 21 else 23)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 53 else 53) else (if t.val<30 then 23 else 43)) else (if t.val<33 then (if t.val<32 then 28 else 12) else (if t.val<34 then 14 else (if t.val<35 then 39 else 21)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 41 else 18) else (if t.val<39 then 51 else 53)) else (if t.val<42 then (if t.val<41 then 36 else 20) else (if t.val<43 then 40 else (if t.val<44 then 12 else 12)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 40 else 41) else (if t.val<48 then 39 else 10)) else (if t.val<51 then (if t.val<50 then 51 else 36) else (if t.val<52 then 35 else (if t.val<53 then 14 else 12))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 28 else 43) else (if t.val<57 then 13 else 10)) else (if t.val<60 then (if t.val<59 then 23 else 35) else (if t.val<61 then 14 else (if t.val<62 then 28 else 29)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 13 else 18) else (if t.val<66 then 20 else 40)) else (if t.val<69 then (if t.val<68 then 29 else 39) else (if t.val<70 then 21 else (if t.val<71 then 43 else 41)))))))
def C9 : Image (b:=true) MixedVertex73M0S04.base 3 where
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
def slot9 (s : Fin 66) (t : Fin 72) (h : p9 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C9.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x8 (by decide) s t h
private def p10 (t : Fin 72) : Fin 66 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 29) else (if t.val<3 then 43 else 28)) else (if t.val<6 then (if t.val<5 then 43 else 28) else (if t.val<7 then 43 else (if t.val<8 then 40 else 12)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 43 else 40) else (if t.val<12 then 12 else 29)) else (if t.val<15 then (if t.val<14 then 40 else 14) else (if t.val<16 then 12 else (if t.val<17 then 29 else 40))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 14 else 12) else (if t.val<21 then 29 else 28)) else (if t.val<24 then (if t.val<23 then 14 else 14) else (if t.val<25 then 28 else (if t.val<26 then 29 else 28)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 14 else 14) else (if t.val<30 then 28 else 43)) else (if t.val<33 then (if t.val<32 then 28 else 12) else (if t.val<34 then 14 else (if t.val<35 then 40 else 29)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 43 else 28) else (if t.val<39 then 12 else 14)) else (if t.val<42 then (if t.val<41 then 40 else 29) else (if t.val<43 then 40 else (if t.val<44 then 12 else 12)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 40 else 43) else (if t.val<48 then 40 else 12)) else (if t.val<51 then (if t.val<50 then 12 else 40) else (if t.val<52 then 43 else (if t.val<53 then 14 else 12))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 28 else 43) else (if t.val<57 then 14 else 12)) else (if t.val<60 then (if t.val<59 then 28 else 43) else (if t.val<61 then 14 else (if t.val<62 then 28 else 29)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 14 else 28) else (if t.val<66 then 29 else 40)) else (if t.val<69 then (if t.val<68 then 29 else 40) else (if t.val<70 then 29 else (if t.val<71 then 43 else 43)))))))
def C10 : Image (b:=true) MixedVertex73M0S04.base 3 where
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
def slot10 (s : Fin 66) (t : Fin 72) (h : p10 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C10.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x3 (by decide) s t h
private def p11 (t : Fin 72) : Fin 66 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 20 else 20) else (if t.val<3 then 35 else 23)) else (if t.val<6 then (if t.val<5 then 35 else 23) else (if t.val<7 then 35 else (if t.val<8 then 36 else 51)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 35 else 36) else (if t.val<12 then 51 else 20)) else (if t.val<15 then (if t.val<14 then 36 else 53) else (if t.val<16 then 51 else (if t.val<17 then 20 else 36))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 53 else 51) else (if t.val<21 then 20 else 23)) else (if t.val<24 then (if t.val<23 then 53 else 53) else (if t.val<25 then 23 else (if t.val<26 then 20 else 23)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 53 else 53) else (if t.val<30 then 23 else 35)) else (if t.val<33 then (if t.val<32 then 23 else 51) else (if t.val<34 then 53 else (if t.val<35 then 36 else 20)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 35 else 23) else (if t.val<39 then 51 else 53)) else (if t.val<42 then (if t.val<41 then 36 else 20) else (if t.val<43 then 36 else (if t.val<44 then 51 else 51)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 36 else 35) else (if t.val<48 then 36 else 51)) else (if t.val<51 then (if t.val<50 then 51 else 36) else (if t.val<52 then 35 else (if t.val<53 then 53 else 51))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 23 else 35) else (if t.val<57 then 53 else 51)) else (if t.val<60 then (if t.val<59 then 23 else 35) else (if t.val<61 then 53 else (if t.val<62 then 23 else 20)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 53 else 23) else (if t.val<66 then 20 else 36)) else (if t.val<69 then (if t.val<68 then 20 else 36) else (if t.val<70 then 20 else (if t.val<71 then 35 else 35)))))))
def C11 : Image (b:=true) MixedVertex73M0S04.base 3 where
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
def slot11 (s : Fin 66) (t : Fin 72) (h : p11 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C11.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x1 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S04R3P0000
