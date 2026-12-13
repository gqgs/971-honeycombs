import MixedBatch73M0S08Cols
import MixedFan73T11Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S08R3P0008
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 29) else (if t.val<3 then 43 else 28)) else (if t.val<6 then (if t.val<5 then 43 else 28) else (if t.val<7 then 43 else (if t.val<8 then 40 else 12)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 43 else 40) else (if t.val<12 then 12 else 29)) else (if t.val<15 then (if t.val<14 then 40 else 14) else (if t.val<16 then 12 else (if t.val<17 then 29 else 40))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 14 else 12) else (if t.val<21 then 29 else 28)) else (if t.val<24 then (if t.val<23 then 14 else 14) else (if t.val<25 then 28 else (if t.val<26 then 29 else 28)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 14 else 14) else (if t.val<30 then 28 else 43)) else (if t.val<33 then (if t.val<32 then 28 else 12) else (if t.val<34 then 14 else (if t.val<35 then 40 else 29)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 43 else 28) else (if t.val<39 then 12 else 14)) else (if t.val<42 then (if t.val<41 then 40 else 29) else (if t.val<43 then 40 else (if t.val<44 then 12 else 12)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 40 else 43) else (if t.val<48 then 40 else 12)) else (if t.val<51 then (if t.val<50 then 12 else 40) else (if t.val<52 then 43 else (if t.val<53 then 14 else 12))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 28 else 43) else (if t.val<57 then 14 else 12)) else (if t.val<60 then (if t.val<59 then 28 else 43) else (if t.val<61 then 14 else (if t.val<62 then 28 else 29)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 14 else 28) else (if t.val<66 then 29 else 40)) else (if t.val<69 then (if t.val<68 then 29 else 40) else (if t.val<70 then 29 else (if t.val<71 then 43 else 43)))))))
def C0 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot0 (s : Fin 132) (t : Fin 72) (h : p0 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C0.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x300000000fff000000000000000003f0000000003fff (by decide) s t h
private def p1 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 29) else (if t.val<3 then 43 else 28)) else (if t.val<6 then (if t.val<5 then 43 else 28) else (if t.val<7 then 94 else (if t.val<8 then 40 else 12)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 94 else 40) else (if t.val<12 then 12 else 106)) else (if t.val<15 then (if t.val<14 then 97 else 14) else (if t.val<16 then 12 else (if t.val<17 then 106 else 97))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 14 else 12) else (if t.val<21 then 104 else 109)) else (if t.val<24 then (if t.val<23 then 122 else 14) else (if t.val<25 then 28 else (if t.val<26 then 104 else 109)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 122 else 14) else (if t.val<30 then 28 else 85)) else (if t.val<33 then (if t.val<32 then 107 else 124) else (if t.val<34 then 122 else (if t.val<35 then 40 else 29)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 85 else 107) else (if t.val<39 then 124 else 122)) else (if t.val<42 then (if t.val<41 then 40 else 29) else (if t.val<43 then 86 else (if t.val<44 then 118 else 124)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 97 else 43) else (if t.val<48 then 86 else 118)) else (if t.val<51 then (if t.val<50 then 124 else 97) else (if t.val<52 then 43 else (if t.val<53 then 117 else 118))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 109 else 94) else (if t.val<57 then 117 else 118)) else (if t.val<60 then (if t.val<59 then 109 else 94) else (if t.val<61 then 117 else (if t.val<62 then 107 else 106)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 117 else 107) else (if t.val<66 then 106 else 86)) else (if t.val<69 then (if t.val<68 then 104 else 86) else (if t.val<70 then 104 else (if t.val<71 then 85 else 85)))))))
def C1 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot1 (s : Fin 132) (t : Fin 72) (h : p1 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C1.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x4200000 (by decide) s t h
private def p2 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 29) else (if t.val<3 then 43 else 28)) else (if t.val<6 then (if t.val<5 then 43 else 28) else (if t.val<7 then 94 else (if t.val<8 then 40 else 12)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 94 else 40) else (if t.val<12 then 12 else 106)) else (if t.val<15 then (if t.val<14 then 97 else 14) else (if t.val<16 then 12 else (if t.val<17 then 106 else 97))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 14 else 12) else (if t.val<21 then 103 else 109)) else (if t.val<24 then (if t.val<23 then 122 else 14) else (if t.val<25 then 28 else (if t.val<26 then 103 else 109)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 122 else 14) else (if t.val<30 then 28 else 84)) else (if t.val<33 then (if t.val<32 then 100 else 124) else (if t.val<34 then 122 else (if t.val<35 then 40 else 29)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 84 else 100) else (if t.val<39 then 124 else 122)) else (if t.val<42 then (if t.val<41 then 40 else 29) else (if t.val<43 then 83 else (if t.val<44 then 60 else 124)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 97 else 43) else (if t.val<48 then 83 else 60)) else (if t.val<51 then (if t.val<50 then 124 else 97) else (if t.val<52 then 43 else (if t.val<53 then 58 else 60))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 109 else 94) else (if t.val<57 then 58 else 60)) else (if t.val<60 then (if t.val<59 then 109 else 94) else (if t.val<61 then 58 else (if t.val<62 then 100 else 106)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 58 else 100) else (if t.val<66 then 106 else 83)) else (if t.val<69 then (if t.val<68 then 103 else 83) else (if t.val<70 then 103 else (if t.val<71 then 84 else 84)))))))
def C2 : Image (b:=true) MixedVertex73M0S08.base 3 where
  size := 72
  width := _
  atlas := MixedFan73T11.atlas
  bank := MixedFan73T11Sep.bank
  physical := MixedFan73T11.checked
  separate := MixedFan73T11Sep.separated
  back := by decide
  held := rfl
  image := p2
  tags := by decide
  fixed := by decide
def slot2 (s : Fin 132) (t : Fin 72) (h : p2 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C2.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x800000000000000000000000000000c00000 (by decide) s t h
private def p3 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 29) else (if t.val<3 then 43 else 28)) else (if t.val<6 then (if t.val<5 then 43 else 28) else (if t.val<7 then 94 else (if t.val<8 then 40 else 12)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 94 else 40) else (if t.val<12 then 12 else 106)) else (if t.val<15 then (if t.val<14 then 97 else 14) else (if t.val<16 then 12 else (if t.val<17 then 106 else 97))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 14 else 12) else (if t.val<21 then 20 else 109)) else (if t.val<24 then (if t.val<23 then 122 else 14) else (if t.val<25 then 28 else (if t.val<26 then 20 else 109)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 122 else 14) else (if t.val<30 then 28 else 35)) else (if t.val<33 then (if t.val<32 then 23 else 124) else (if t.val<34 then 122 else (if t.val<35 then 40 else 29)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 35 else 23) else (if t.val<39 then 124 else 122)) else (if t.val<42 then (if t.val<41 then 40 else 29) else (if t.val<43 then 36 else (if t.val<44 then 51 else 124)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 97 else 43) else (if t.val<48 then 36 else 51)) else (if t.val<51 then (if t.val<50 then 124 else 97) else (if t.val<52 then 43 else (if t.val<53 then 53 else 51))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 109 else 94) else (if t.val<57 then 53 else 51)) else (if t.val<60 then (if t.val<59 then 109 else 94) else (if t.val<61 then 53 else (if t.val<62 then 23 else 106)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 53 else 23) else (if t.val<66 then 106 else 36)) else (if t.val<69 then (if t.val<68 then 20 else 36) else (if t.val<70 then 20 else (if t.val<71 then 35 else 35)))))))
def C3 : Image (b:=true) MixedVertex73M0S08.base 3 where
  size := 72
  width := _
  atlas := MixedFan73T11.atlas
  bank := MixedFan73T11Sep.bank
  physical := MixedFan73T11.checked
  separate := MixedFan73T11Sep.separated
  back := by decide
  held := rfl
  image := p3
  tags := by decide
  fixed := by decide
def slot3 (s : Fin 132) (t : Fin 72) (h : p3 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C3.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x400000000000000000000000000001000000 (by decide) s t h
private def p4 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 113) else (if t.val<3 then 43 else 28)) else (if t.val<6 then (if t.val<5 then 95 else 112) else (if t.val<7 then 43 else (if t.val<8 then 40 else 12)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 93 else 92) else (if t.val<12 then 80 else 29)) else (if t.val<15 then (if t.val<14 then 40 else 14) else (if t.val<16 then 12 else (if t.val<17 then 105 else 90))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 78 else 80) else (if t.val<21 then 113 else 28)) else (if t.val<24 then (if t.val<23 then 14 else 14) else (if t.val<25 then 28 else (if t.val<26 then 105 else 102)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 68 else 78) else (if t.val<30 then 112 else 95)) else (if t.val<33 then (if t.val<32 then 112 else 12) else (if t.val<34 then 14 else (if t.val<35 then 40 else 29)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 93 else 102) else (if t.val<39 then 70 else 68)) else (if t.val<42 then (if t.val<41 then 92 else 113) else (if t.val<43 then 92 else (if t.val<44 then 80 else 12)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 40 else 43) else (if t.val<48 then 90 else 70)) else (if t.val<51 then (if t.val<50 then 70 else 90) else (if t.val<52 then 95 else (if t.val<53 then 78 else 80))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 28 else 43) else (if t.val<57 then 68 else 70)) else (if t.val<60 then (if t.val<59 then 102 else 93) else (if t.val<61 then 78 else (if t.val<62 then 112 else 29)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 68 else 102) else (if t.val<66 then 105 else 92)) else (if t.val<69 then (if t.val<68 then 113 else 90) else (if t.val<70 then 105 else (if t.val<71 then 95 else 93)))))))
def C4 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot4 (s : Fin 132) (t : Fin 72) (h : p4 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C4.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3000000000000000000000000000030000000 (by decide) s t h
private def p5 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 114) else (if t.val<3 then 43 else 28)) else (if t.val<6 then (if t.val<5 then 96 else 115) else (if t.val<7 then 43 else (if t.val<8 then 40 else 12)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 94 else 98) else (if t.val<12 then 126 else 29)) else (if t.val<15 then (if t.val<14 then 40 else 14) else (if t.val<16 then 12 else (if t.val<17 then 106 else 97))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 123 else 126) else (if t.val<21 then 114 else 28)) else (if t.val<24 then (if t.val<23 then 14 else 14) else (if t.val<25 then 28 else (if t.val<26 then 106 else 109)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 122 else 123) else (if t.val<30 then 115 else 96)) else (if t.val<33 then (if t.val<32 then 115 else 12) else (if t.val<34 then 14 else (if t.val<35 then 40 else 29)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 94 else 109) else (if t.val<39 then 124 else 122)) else (if t.val<42 then (if t.val<41 then 98 else 114) else (if t.val<43 then 98 else (if t.val<44 then 126 else 12)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 40 else 43) else (if t.val<48 then 97 else 124)) else (if t.val<51 then (if t.val<50 then 124 else 97) else (if t.val<52 then 96 else (if t.val<53 then 123 else 126))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 28 else 43) else (if t.val<57 then 122 else 124)) else (if t.val<60 then (if t.val<59 then 109 else 94) else (if t.val<61 then 123 else (if t.val<62 then 115 else 29)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 122 else 109) else (if t.val<66 then 106 else 98)) else (if t.val<69 then (if t.val<68 then 114 else 97) else (if t.val<70 then 106 else (if t.val<71 then 96 else 94)))))))
def C5 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot5 (s : Fin 132) (t : Fin 72) (h : p5 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C5.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc0000000000000000000000000000c0000000 (by decide) s t h
private def p6 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 114) else (if t.val<3 then 43 else 28)) else (if t.val<6 then (if t.val<5 then 96 else 115) else (if t.val<7 then 96 else (if t.val<8 then 40 else 12)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 43 else 98) else (if t.val<12 then 126 else 114)) else (if t.val<15 then (if t.val<14 then 98 else 14) else (if t.val<16 then 12 else (if t.val<17 then 29 else 40))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 123 else 126) else (if t.val<21 then 29 else 115)) else (if t.val<24 then (if t.val<23 then 123 else 14) else (if t.val<25 then 28 else (if t.val<26 then 114 else 28)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 14 else 123) else (if t.val<30 then 115 else 43)) else (if t.val<33 then (if t.val<32 then 28 else 126) else (if t.val<34 then 123 else (if t.val<35 then 40 else 29)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 96 else 115) else (if t.val<39 then 12 else 14)) else (if t.val<42 then (if t.val<41 then 98 else 114) else (if t.val<43 then 40 else (if t.val<44 then 12 else 126)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 98 else 43) else (if t.val<48 then 98 else 126)) else (if t.val<51 then (if t.val<50 then 12 else 40) else (if t.val<52 then 96 else (if t.val<53 then 14 else 12))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 115 else 96) else (if t.val<57 then 123 else 126)) else (if t.val<60 then (if t.val<59 then 28 else 43) else (if t.val<61 then 14 else (if t.val<62 then 28 else 114)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 123 else 115) else (if t.val<66 then 29 else 40)) else (if t.val<69 then (if t.val<68 then 29 else 98) else (if t.val<70 then 114 else (if t.val<71 then 43 else 96)))))))
def C6 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot6 (s : Fin 132) (t : Fin 72) (h : p6 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C6.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfff000000000000000000000003ffc00000000f00000000 (by decide) s t h
private def p7 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 29) else (if t.val<3 then 43 else 28)) else (if t.val<6 then (if t.val<5 then 43 else 28) else (if t.val<7 then 43 else (if t.val<8 then 40 else 12)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 43 else 40) else (if t.val<12 then 12 else 29)) else (if t.val<15 then (if t.val<14 then 40 else 14) else (if t.val<16 then 126 else (if t.val<17 then 29 else 40))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 14 else 126) else (if t.val<21 then 29 else 28)) else (if t.val<24 then (if t.val<23 then 14 else 123) else (if t.val<25 then 115 else (if t.val<26 then 29 else 28)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 14 else 123) else (if t.val<30 then 115 else 43)) else (if t.val<33 then (if t.val<32 then 28 else 12) else (if t.val<34 then 123 else (if t.val<35 then 98 else 114)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 43 else 28) else (if t.val<39 then 12 else 123)) else (if t.val<42 then (if t.val<41 then 98 else 114) else (if t.val<43 then 40 else (if t.val<44 then 12 else 126)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 98 else 96) else (if t.val<48 then 40 else 12)) else (if t.val<51 then (if t.val<50 then 126 else 98) else (if t.val<52 then 96 else (if t.val<53 then 14 else 126))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 115 else 96) else (if t.val<57 then 14 else 126)) else (if t.val<60 then (if t.val<59 then 115 else 96) else (if t.val<61 then 123 else (if t.val<62 then 115 else 114)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 123 else 115) else (if t.val<66 then 114 else 98)) else (if t.val<69 then (if t.val<68 then 114 else 98) else (if t.val<70 then 114 else (if t.val<71 then 96 else 96)))))))
def C7 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot7 (s : Fin 132) (t : Fin 72) (h : p7 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C7.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfff00000000000000fff000000000 (by decide) s t h
private def p8 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 113) else (if t.val<3 then 43 else 28)) else (if t.val<6 then (if t.val<5 then 95 else 112) else (if t.val<7 then 94 else (if t.val<8 then 40 else 12)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 42 else 92) else (if t.val<12 then 80 else 106)) else (if t.val<15 then (if t.val<14 then 97 else 14) else (if t.val<16 then 12 else (if t.val<17 then 22 else 45))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 78 else 80) else (if t.val<21 then 103 else 109)) else (if t.val<24 then (if t.val<23 then 122 else 14) else (if t.val<25 then 28 else (if t.val<26 then 20 else 25)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 63 else 78) else (if t.val<30 then 112 else 84)) else (if t.val<33 then (if t.val<32 then 100 else 124) else (if t.val<34 then 122 else (if t.val<35 then 40 else 29)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 35 else 23) else (if t.val<39 then 61 else 63)) else (if t.val<42 then (if t.val<41 then 92 else 113) else (if t.val<43 then 83 else (if t.val<44 then 60 else 124)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 97 else 43) else (if t.val<48 then 36 else 51)) else (if t.val<51 then (if t.val<50 then 61 else 45) else (if t.val<52 then 95 else (if t.val<53 then 58 else 60))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 109 else 94) else (if t.val<57 then 53 else 51)) else (if t.val<60 then (if t.val<59 then 25 else 42) else (if t.val<61 then 58 else (if t.val<62 then 100 else 106)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 53 else 23) else (if t.val<66 then 22 else 83)) else (if t.val<69 then (if t.val<68 then 103 else 36) else (if t.val<70 then 20 else (if t.val<71 then 84 else 35)))))))
def C8 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot8 (s : Fin 132) (t : Fin 72) (h : p8 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C8.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x2000000000000000 (by decide) s t h
private def p9 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 29 else 114) else (if t.val<3 then 43 else 28)) else (if t.val<6 then (if t.val<5 then 96 else 115) else (if t.val<7 then 96 else (if t.val<8 then 40 else 12)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 43 else 98) else (if t.val<12 then 126 else 114)) else (if t.val<15 then (if t.val<14 then 98 else 14) else (if t.val<16 then 126 else (if t.val<17 then 29 else 40))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 123 else 12) else (if t.val<21 then 29 else 115)) else (if t.val<24 then (if t.val<23 then 123 else 123) else (if t.val<25 then 115 else (if t.val<26 then 114 else 28)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 14 else 14) else (if t.val<30 then 28 else 43)) else (if t.val<33 then (if t.val<32 then 28 else 126) else (if t.val<34 then 14 else (if t.val<35 then 98 else 114)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 96 else 115) else (if t.val<39 then 12 else 123)) else (if t.val<42 then (if t.val<41 then 40 else 29) else (if t.val<43 then 40 else (if t.val<44 then 12 else 12)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 40 else 96) else (if t.val<48 then 98 else 126)) else (if t.val<51 then (if t.val<50 then 126 else 98) else (if t.val<52 then 43 else (if t.val<53 then 14 else 126))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 28 else 43) else (if t.val<57 then 123 else 12)) else (if t.val<60 then (if t.val<59 then 115 else 96) else (if t.val<61 then 123 else (if t.val<62 then 115 else 29)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 14 else 28) else (if t.val<66 then 114 else 98)) else (if t.val<69 then (if t.val<68 then 114 else 40) else (if t.val<70 then 29 else (if t.val<71 then 96 else 43)))))))
def C9 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot9 (s : Fin 132) (t : Fin 72) (h : p9 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C9.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3ffc0000000000003ffc0000000000000000000000 (by decide) s t h
private def p10 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 20 else 20) else (if t.val<3 then 35 else 23)) else (if t.val<6 then (if t.val<5 then 35 else 23) else (if t.val<7 then 35 else (if t.val<8 then 36 else 51)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 35 else 36) else (if t.val<12 then 51 else 20)) else (if t.val<15 then (if t.val<14 then 36 else 53) else (if t.val<16 then 51 else (if t.val<17 then 20 else 36))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 53 else 51) else (if t.val<21 then 20 else 23)) else (if t.val<24 then (if t.val<23 then 53 else 53) else (if t.val<25 then 23 else (if t.val<26 then 20 else 23)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 53 else 53) else (if t.val<30 then 23 else 35)) else (if t.val<33 then (if t.val<32 then 23 else 51) else (if t.val<34 then 53 else (if t.val<35 then 36 else 20)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 35 else 23) else (if t.val<39 then 51 else 53)) else (if t.val<42 then (if t.val<41 then 36 else 20) else (if t.val<43 then 36 else (if t.val<44 then 51 else 51)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 36 else 35) else (if t.val<48 then 36 else 51)) else (if t.val<51 then (if t.val<50 then 51 else 36) else (if t.val<52 then 35 else (if t.val<53 then 53 else 51))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 23 else 35) else (if t.val<57 then 53 else 51)) else (if t.val<60 then (if t.val<59 then 23 else 35) else (if t.val<61 then 53 else (if t.val<62 then 23 else 20)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 53 else 23) else (if t.val<66 then 20 else 36)) else (if t.val<69 then (if t.val<68 then 20 else 36) else (if t.val<70 then 20 else (if t.val<71 then 35 else 35)))))))
def C10 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot10 (s : Fin 132) (t : Fin 72) (h : p10 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C10.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x5000f00000f0000000000000000ff5000300f (by decide) s t h
private def p11 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 20 else 20) else (if t.val<3 then 35 else 23)) else (if t.val<6 then (if t.val<5 then 35 else 23) else (if t.val<7 then 35 else (if t.val<8 then 36 else 51)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 35 else 36) else (if t.val<12 then 51 else 20)) else (if t.val<15 then (if t.val<14 then 36 else 53) else (if t.val<16 then 60 else (if t.val<17 then 20 else 36))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 53 else 60) else (if t.val<21 then 20 else 23)) else (if t.val<24 then (if t.val<23 then 53 else 58) else (if t.val<25 then 100 else (if t.val<26 then 20 else 23)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 53 else 58) else (if t.val<30 then 100 else 35)) else (if t.val<33 then (if t.val<32 then 23 else 51) else (if t.val<34 then 58 else (if t.val<35 then 83 else 103)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 35 else 23) else (if t.val<39 then 51 else 58)) else (if t.val<42 then (if t.val<41 then 83 else 103) else (if t.val<43 then 36 else (if t.val<44 then 51 else 60)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 83 else 84) else (if t.val<48 then 36 else 51)) else (if t.val<51 then (if t.val<50 then 60 else 83) else (if t.val<52 then 84 else (if t.val<53 then 53 else 60))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 100 else 84) else (if t.val<57 then 53 else 60)) else (if t.val<60 then (if t.val<59 then 100 else 84) else (if t.val<61 then 58 else (if t.val<62 then 100 else 103)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 58 else 100) else (if t.val<66 then 103 else 83)) else (if t.val<69 then (if t.val<68 then 103 else 83) else (if t.val<70 then 103 else (if t.val<71 then 84 else 84)))))))
def C11 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot11 (s : Fin 132) (t : Fin 72) (h : p11 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C11.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xa00f00000f0000000000000000f00a00000f0 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S08R3P0008
