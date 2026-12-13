import MixedBatch73M0S07Cols
import MixedFan73T10Sep
import MixedFan73T11Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S07R3P0009
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 39 else (if t.val<2 then 39 else 49)) else (if t.val<4 then 42 else (if t.val<5 then 49 else 42))) else (if t.val<9 then (if t.val<7 then 49 else (if t.val<8 then 52 else 66)) else (if t.val<10 then 49 else (if t.val<11 then 52 else 66)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 39 else (if t.val<14 then 52 else 68)) else (if t.val<16 then 66 else (if t.val<17 then 39 else 52))) else (if t.val<21 then (if t.val<19 then 68 else (if t.val<20 then 66 else 42)) else (if t.val<22 then 68 else (if t.val<23 then 68 else 42))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 42 else (if t.val<26 then 68 else 68)) else (if t.val<28 then 42 else (if t.val<29 then 66 else 68))) else (if t.val<33 then (if t.val<31 then 52 else (if t.val<32 then 39 else 66)) else (if t.val<34 then 68 else (if t.val<35 then 52 else 39)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 66 else (if t.val<38 then 52 else 49)) else (if t.val<40 then 66 else (if t.val<41 then 52 else 49))) else (if t.val<45 then (if t.val<43 then 42 else (if t.val<44 then 49 else 42)) else (if t.val<46 then 49 else (if t.val<47 then 39 else 39))))))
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
  C0.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x800020000210100001 (by decide) s t h
private def p1 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 39 else (if t.val<2 then 49 else 49)) else (if t.val<4 then 42 else (if t.val<5 then 39 else 52))) else (if t.val<9 then (if t.val<7 then 39 else (if t.val<8 then 52 else 66)) else (if t.val<10 then 49 else (if t.val<11 then 42 else 68)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 49 else (if t.val<14 then 42 else 68)) else (if t.val<16 then 66 else (if t.val<17 then 39 else 52))) else (if t.val<21 then (if t.val<19 then 66 else (if t.val<20 then 68 else 52)) else (if t.val<22 then 66 else (if t.val<23 then 68 else 42))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 42 else (if t.val<26 then 68 else 66)) else (if t.val<28 then 52 else (if t.val<29 then 68 else 66))) else (if t.val<33 then (if t.val<31 then 52 else (if t.val<32 then 39 else 66)) else (if t.val<34 then 68 else (if t.val<35 then 42 else 49)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 68 else (if t.val<38 then 42 else 49)) else (if t.val<40 then 66 else (if t.val<41 then 52 else 39))) else (if t.val<45 then (if t.val<43 then 52 else (if t.val<44 then 39 else 42)) else (if t.val<46 then 49 else (if t.val<47 then 49 else 39))))))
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
  C1.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x4000100001008800008 (by decide) s t h
private def p2 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 39 else (if t.val<2 then 39 else 49)) else (if t.val<4 then 42 else (if t.val<5 then 49 else 42))) else (if t.val<9 then (if t.val<7 then 49 else (if t.val<8 then 52 else 66)) else (if t.val<10 then 49 else (if t.val<11 then 52 else 66)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 39 else (if t.val<14 then 52 else 68)) else (if t.val<16 then 68 else (if t.val<17 then 39 else 52))) else (if t.val<21 then (if t.val<19 then 68 else (if t.val<20 then 68 else 42)) else (if t.val<22 then 68 else (if t.val<23 then 66 else 52))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 42 else (if t.val<26 then 68 else 66)) else (if t.val<28 then 52 else (if t.val<29 then 66 else 66))) else (if t.val<33 then (if t.val<31 then 42 else (if t.val<32 then 49 else 66)) else (if t.val<34 then 66 else (if t.val<35 then 42 else 49)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 68 else (if t.val<38 then 42 else 39)) else (if t.val<40 then 68 else (if t.val<41 then 42 else 39))) else (if t.val<45 then (if t.val<43 then 52 else (if t.val<44 then 39 else 52)) else (if t.val<46 then 39 else (if t.val<47 then 49 else 49))))))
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
  C2.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x100004000140220000a0 (by decide) s t h
private def p3 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 39 else (if t.val<2 then 49 else 49)) else (if t.val<4 then 42 else (if t.val<5 then 39 else 52))) else (if t.val<9 then (if t.val<7 then 39 else (if t.val<8 then 52 else 66)) else (if t.val<10 then 49 else (if t.val<11 then 42 else 68)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 49 else (if t.val<14 then 42 else 68)) else (if t.val<16 then 68 else (if t.val<17 then 39 else 52))) else (if t.val<21 then (if t.val<19 then 66 else (if t.val<20 then 66 else 52)) else (if t.val<22 then 66 else (if t.val<23 then 66 else 52))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 42 else (if t.val<26 then 68 else 68)) else (if t.val<28 then 42 else (if t.val<29 then 68 else 68))) else (if t.val<33 then (if t.val<31 then 42 else (if t.val<32 then 49 else 66)) else (if t.val<34 then 66 else (if t.val<35 then 52 else 39)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 66 else (if t.val<38 then 52 else 39)) else (if t.val<40 then 68 else (if t.val<41 then 42 else 49))) else (if t.val<45 then (if t.val<43 then 42 else (if t.val<44 then 49 else 52)) else (if t.val<46 then 39 else (if t.val<47 then 39 else 49))))))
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
  C3.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x40001000048084000240 (by decide) s t h
private def p4 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 60 else 60) else (if t.val<3 then 70 else 57)) else (if t.val<6 then (if t.val<5 then 70 else 57) else (if t.val<7 then 70 else (if t.val<8 then 67 else 41)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 70 else 67) else (if t.val<12 then 41 else 60)) else (if t.val<15 then (if t.val<14 then 67 else 43) else (if t.val<16 then 41 else (if t.val<17 then 60 else 67))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 43 else 41) else (if t.val<21 then 60 else 57)) else (if t.val<24 then (if t.val<23 then 43 else 43) else (if t.val<25 then 57 else (if t.val<26 then 60 else 57)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 43 else 43) else (if t.val<30 then 57 else 70)) else (if t.val<33 then (if t.val<32 then 57 else 41) else (if t.val<34 then 43 else (if t.val<35 then 67 else 60)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 70 else 57) else (if t.val<39 then 41 else 43)) else (if t.val<42 then (if t.val<41 then 67 else 60) else (if t.val<43 then 67 else (if t.val<44 then 41 else 41)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 67 else 70) else (if t.val<48 then 67 else 41)) else (if t.val<51 then (if t.val<50 then 41 else 67) else (if t.val<52 then 70 else (if t.val<53 then 43 else 41))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 57 else 70) else (if t.val<57 then 43 else 41)) else (if t.val<60 then (if t.val<59 then 57 else 70) else (if t.val<61 then 43 else (if t.val<62 then 57 else 60)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 43 else 57) else (if t.val<66 then 60 else 67)) else (if t.val<69 then (if t.val<68 then 60 else 67) else (if t.val<70 then 60 else (if t.val<71 then 70 else 70)))))))
def C4 : Image (b:=true) MixedVertex73M0S07.base 3 where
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
def slot4 (s : Fin 88) (t : Fin 72) (h : p4 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C4.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1800060000610300003 (by decide) s t h
private def p5 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 60 else 60) else (if t.val<3 then 70 else 57)) else (if t.val<6 then (if t.val<5 then 70 else 57) else (if t.val<7 then 70 else (if t.val<8 then 67 else 41)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 70 else 67) else (if t.val<12 then 41 else 60)) else (if t.val<15 then (if t.val<14 then 67 else 43) else (if t.val<16 then 51 else (if t.val<17 then 60 else 67))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 43 else 51) else (if t.val<21 then 60 else 57)) else (if t.val<24 then (if t.val<23 then 43 else 53) else (if t.val<25 then 59 else (if t.val<26 then 60 else 57)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 43 else 53) else (if t.val<30 then 59 else 70)) else (if t.val<33 then (if t.val<32 then 57 else 41) else (if t.val<34 then 53 else (if t.val<35 then 69 else 62)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 70 else 57) else (if t.val<39 then 41 else 53)) else (if t.val<42 then (if t.val<41 then 69 else 62) else (if t.val<43 then 67 else (if t.val<44 then 41 else 51)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 69 else 72) else (if t.val<48 then 67 else 41)) else (if t.val<51 then (if t.val<50 then 51 else 69) else (if t.val<52 then 72 else (if t.val<53 then 43 else 51))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 59 else 72) else (if t.val<57 then 43 else 51)) else (if t.val<60 then (if t.val<59 then 59 else 72) else (if t.val<61 then 53 else (if t.val<62 then 59 else 62)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 53 else 59) else (if t.val<66 then 62 else 69)) else (if t.val<69 then (if t.val<68 then 62 else 69) else (if t.val<70 then 62 else (if t.val<71 then 72 else 72)))))))
def C5 : Image (b:=true) MixedVertex73M0S07.base 3 where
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
def slot5 (s : Fin 88) (t : Fin 72) (h : p5 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C5.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x4000100001008800008 (by decide) s t h
private def p6 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 60 else 62) else (if t.val<3 then 70 else 57)) else (if t.val<6 then (if t.val<5 then 72 else 59) else (if t.val<7 then 72 else (if t.val<8 then 67 else 41)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 70 else 69) else (if t.val<12 then 51 else 62)) else (if t.val<15 then (if t.val<14 then 69 else 43) else (if t.val<16 then 41 else (if t.val<17 then 60 else 67))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 53 else 51) else (if t.val<21 then 60 else 59)) else (if t.val<24 then (if t.val<23 then 53 else 43) else (if t.val<25 then 57 else (if t.val<26 then 62 else 57)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 43 else 53) else (if t.val<30 then 59 else 70)) else (if t.val<33 then (if t.val<32 then 57 else 51) else (if t.val<34 then 53 else (if t.val<35 then 67 else 60)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 72 else 59) else (if t.val<39 then 41 else 43)) else (if t.val<42 then (if t.val<41 then 69 else 62) else (if t.val<43 then 67 else (if t.val<44 then 41 else 51)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 69 else 70) else (if t.val<48 then 69 else 51)) else (if t.val<51 then (if t.val<50 then 41 else 67) else (if t.val<52 then 72 else (if t.val<53 then 43 else 41))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 59 else 72) else (if t.val<57 then 53 else 51)) else (if t.val<60 then (if t.val<59 then 57 else 70) else (if t.val<61 then 43 else (if t.val<62 then 57 else 62)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 53 else 59) else (if t.val<66 then 60 else 67)) else (if t.val<69 then (if t.val<68 then 60 else 69) else (if t.val<70 then 62 else (if t.val<71 then 70 else 72)))))))
def C6 : Image (b:=true) MixedVertex73M0S07.base 3 where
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
def slot6 (s : Fin 88) (t : Fin 72) (h : p6 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C6.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x100004000140220000a0 (by decide) s t h
private def p7 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 60 else 62) else (if t.val<3 then 70 else 57)) else (if t.val<6 then (if t.val<5 then 72 else 59) else (if t.val<7 then 72 else (if t.val<8 then 67 else 41)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 70 else 69) else (if t.val<12 then 51 else 62)) else (if t.val<15 then (if t.val<14 then 69 else 43) else (if t.val<16 then 51 else (if t.val<17 then 60 else 67))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 53 else 41) else (if t.val<21 then 60 else 59)) else (if t.val<24 then (if t.val<23 then 53 else 53) else (if t.val<25 then 59 else (if t.val<26 then 62 else 57)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 43 else 43) else (if t.val<30 then 57 else 70)) else (if t.val<33 then (if t.val<32 then 57 else 51) else (if t.val<34 then 43 else (if t.val<35 then 69 else 62)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 72 else 59) else (if t.val<39 then 41 else 53)) else (if t.val<42 then (if t.val<41 then 67 else 60) else (if t.val<43 then 67 else (if t.val<44 then 41 else 41)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 67 else 72) else (if t.val<48 then 69 else 51)) else (if t.val<51 then (if t.val<50 then 51 else 69) else (if t.val<52 then 70 else (if t.val<53 then 43 else 51))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 57 else 70) else (if t.val<57 then 53 else 41)) else (if t.val<60 then (if t.val<59 then 59 else 72) else (if t.val<61 then 53 else (if t.val<62 then 59 else 60)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 43 else 57) else (if t.val<66 then 62 else 69)) else (if t.val<69 then (if t.val<68 then 62 else 67) else (if t.val<70 then 60 else (if t.val<71 then 72 else 70)))))))
def C7 : Image (b:=true) MixedVertex73M0S07.base 3 where
  size := 72
  width := _
  atlas := MixedFan73T11.atlas
  bank := MixedFan73T11Sep.bank
  physical := MixedFan73T11.checked
  separate := MixedFan73T11Sep.separated
  back := by decide
  held := rfl
  image := p7
  tags := by decide
  fixed := by decide
def slot7 (s : Fin 88) (t : Fin 72) (h : p7 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C7.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x40001000048084000240 (by decide) s t h
private def p8 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 62 else 62) else (if t.val<3 then 72 else 59)) else (if t.val<6 then (if t.val<5 then 72 else 59) else (if t.val<7 then 72 else (if t.val<8 then 69 else 51)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 72 else 69) else (if t.val<12 then 51 else 62)) else (if t.val<15 then (if t.val<14 then 69 else 53) else (if t.val<16 then 51 else (if t.val<17 then 62 else 69))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 53 else 51) else (if t.val<21 then 62 else 59)) else (if t.val<24 then (if t.val<23 then 53 else 53) else (if t.val<25 then 59 else (if t.val<26 then 62 else 59)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 53 else 53) else (if t.val<30 then 59 else 72)) else (if t.val<33 then (if t.val<32 then 59 else 51) else (if t.val<34 then 53 else (if t.val<35 then 69 else 62)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 72 else 59) else (if t.val<39 then 51 else 53)) else (if t.val<42 then (if t.val<41 then 69 else 62) else (if t.val<43 then 69 else (if t.val<44 then 51 else 51)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 69 else 72) else (if t.val<48 then 69 else 51)) else (if t.val<51 then (if t.val<50 then 51 else 69) else (if t.val<52 then 72 else (if t.val<53 then 53 else 51))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 59 else 72) else (if t.val<57 then 53 else 51)) else (if t.val<60 then (if t.val<59 then 59 else 72) else (if t.val<61 then 53 else (if t.val<62 then 59 else 62)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 53 else 59) else (if t.val<66 then 62 else 69)) else (if t.val<69 then (if t.val<68 then 62 else 69) else (if t.val<70 then 62 else (if t.val<71 then 72 else 72)))))))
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
  C8.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x800020000210100001 (by decide) s t h
private def p9 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 61 else 61) else (if t.val<3 then 71 else 64)) else (if t.val<6 then (if t.val<5 then 71 else 64) else (if t.val<7 then 71 else (if t.val<8 then 74 else 78)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 71 else 74) else (if t.val<12 then 78 else 61)) else (if t.val<15 then (if t.val<14 then 74 else 80) else (if t.val<16 then 78 else (if t.val<17 then 61 else 74))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 80 else 78) else (if t.val<21 then 61 else 64)) else (if t.val<24 then (if t.val<23 then 80 else 80) else (if t.val<25 then 64 else (if t.val<26 then 61 else 64)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 80 else 80) else (if t.val<30 then 64 else 71)) else (if t.val<33 then (if t.val<32 then 64 else 78) else (if t.val<34 then 80 else (if t.val<35 then 74 else 61)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 71 else 64) else (if t.val<39 then 78 else 80)) else (if t.val<42 then (if t.val<41 then 74 else 61) else (if t.val<43 then 74 else (if t.val<44 then 78 else 78)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 74 else 71) else (if t.val<48 then 74 else 78)) else (if t.val<51 then (if t.val<50 then 78 else 74) else (if t.val<52 then 71 else (if t.val<53 then 80 else 78))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 64 else 71) else (if t.val<57 then 80 else 78)) else (if t.val<60 then (if t.val<59 then 64 else 71) else (if t.val<61 then 80 else (if t.val<62 then 64 else 61)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 80 else 64) else (if t.val<66 then 61 else 74)) else (if t.val<69 then (if t.val<68 then 61 else 74) else (if t.val<70 then 61 else (if t.val<71 then 71 else 71)))))))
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
  C9.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1f (by decide) s t h
private def p10 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 61 else 63) else (if t.val<3 then 71 else 64)) else (if t.val<6 then (if t.val<5 then 73 else 65) else (if t.val<7 then 73 else (if t.val<8 then 74 else 78)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 71 else 76) else (if t.val<12 then 79 else 63)) else (if t.val<15 then (if t.val<14 then 76 else 80) else (if t.val<16 then 78 else (if t.val<17 then 61 else 74))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 82 else 79) else (if t.val<21 then 61 else 65)) else (if t.val<24 then (if t.val<23 then 82 else 80) else (if t.val<25 then 64 else (if t.val<26 then 63 else 64)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 80 else 82) else (if t.val<30 then 65 else 71)) else (if t.val<33 then (if t.val<32 then 64 else 79) else (if t.val<34 then 82 else (if t.val<35 then 74 else 61)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 73 else 65) else (if t.val<39 then 78 else 80)) else (if t.val<42 then (if t.val<41 then 76 else 63) else (if t.val<43 then 74 else (if t.val<44 then 78 else 79)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 76 else 71) else (if t.val<48 then 76 else 79)) else (if t.val<51 then (if t.val<50 then 78 else 74) else (if t.val<52 then 73 else (if t.val<53 then 80 else 78))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 65 else 73) else (if t.val<57 then 82 else 79)) else (if t.val<60 then (if t.val<59 then 64 else 71) else (if t.val<61 then 80 else (if t.val<62 then 64 else 63)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 82 else 65) else (if t.val<66 then 61 else 74)) else (if t.val<69 then (if t.val<68 then 61 else 76) else (if t.val<70 then 63 else (if t.val<71 then 71 else 73)))))))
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
  C10.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x7e0 (by decide) s t h
private def p11 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 61 else 61) else (if t.val<3 then 71 else 64)) else (if t.val<6 then (if t.val<5 then 71 else 64) else (if t.val<7 then 71 else (if t.val<8 then 74 else 78)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 71 else 74) else (if t.val<12 then 78 else 61)) else (if t.val<15 then (if t.val<14 then 74 else 80) else (if t.val<16 then 79 else (if t.val<17 then 61 else 74))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 80 else 79) else (if t.val<21 then 61 else 64)) else (if t.val<24 then (if t.val<23 then 80 else 82) else (if t.val<25 then 65 else (if t.val<26 then 61 else 64)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 80 else 82) else (if t.val<30 then 65 else 71)) else (if t.val<33 then (if t.val<32 then 64 else 78) else (if t.val<34 then 82 else (if t.val<35 then 76 else 63)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 71 else 64) else (if t.val<39 then 78 else 82)) else (if t.val<42 then (if t.val<41 then 76 else 63) else (if t.val<43 then 74 else (if t.val<44 then 78 else 79)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 76 else 73) else (if t.val<48 then 74 else 78)) else (if t.val<51 then (if t.val<50 then 79 else 76) else (if t.val<52 then 73 else (if t.val<53 then 80 else 79))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 65 else 73) else (if t.val<57 then 80 else 79)) else (if t.val<60 then (if t.val<59 then 65 else 73) else (if t.val<61 then 82 else (if t.val<62 then 65 else 63)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 82 else 65) else (if t.val<66 then 63 else 76)) else (if t.val<69 then (if t.val<68 then 63 else 76) else (if t.val<70 then 63 else (if t.val<71 then 73 else 73)))))))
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
  C11.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x3e19f00000 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S07R3P0009
