import MixedBatch73M0S08Cols
import MixedFan73T11Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S08R3P0007
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 21 else 21) else (if t.val<3 then 41 else 18)) else (if t.val<6 then (if t.val<5 then 41 else 18) else (if t.val<7 then 43 else (if t.val<8 then 39 else 10)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 43 else 39) else (if t.val<12 then 10 else 29)) else (if t.val<15 then (if t.val<14 then 40 else 13) else (if t.val<16 then 10 else (if t.val<17 then 29 else 40))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 13 else 10) else (if t.val<21 then 113 else 28)) else (if t.val<24 then (if t.val<23 then 14 else 13) else (if t.val<25 then 18 else (if t.val<26 then 113 else 28)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 14 else 13) else (if t.val<30 then 18 else 95)) else (if t.val<33 then (if t.val<32 then 112 else 12) else (if t.val<34 then 14 else (if t.val<35 then 39 else 21)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 95 else 112) else (if t.val<39 then 12 else 14)) else (if t.val<42 then (if t.val<41 then 39 else 21) else (if t.val<43 then 92 else (if t.val<44 then 80 else 12)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 40 else 41) else (if t.val<48 then 92 else 80)) else (if t.val<51 then (if t.val<50 then 12 else 40) else (if t.val<52 then 41 else (if t.val<53 then 78 else 80))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 28 else 43) else (if t.val<57 then 78 else 80)) else (if t.val<60 then (if t.val<59 then 28 else 43) else (if t.val<61 then 78 else (if t.val<62 then 112 else 29)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 78 else 112) else (if t.val<66 then 29 else 92)) else (if t.val<69 then (if t.val<68 then 113 else 92) else (if t.val<70 then 113 else (if t.val<71 then 95 else 95)))))))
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
  C0.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc00000000000000 (by decide) s t h
private def p1 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 21 else 21) else (if t.val<3 then 41 else 18)) else (if t.val<6 then (if t.val<5 then 41 else 18) else (if t.val<7 then 43 else (if t.val<8 then 39 else 10)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 43 else 39) else (if t.val<12 then 10 else 29)) else (if t.val<15 then (if t.val<14 then 40 else 13) else (if t.val<16 then 10 else (if t.val<17 then 29 else 40))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 13 else 10) else (if t.val<21 then 114 else 28)) else (if t.val<24 then (if t.val<23 then 14 else 13) else (if t.val<25 then 18 else (if t.val<26 then 114 else 28)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 14 else 13) else (if t.val<30 then 18 else 96)) else (if t.val<33 then (if t.val<32 then 115 else 12) else (if t.val<34 then 14 else (if t.val<35 then 39 else 21)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 96 else 115) else (if t.val<39 then 12 else 14)) else (if t.val<42 then (if t.val<41 then 39 else 21) else (if t.val<43 then 98 else (if t.val<44 then 126 else 12)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 40 else 41) else (if t.val<48 then 98 else 126)) else (if t.val<51 then (if t.val<50 then 12 else 40) else (if t.val<52 then 41 else (if t.val<53 then 123 else 126))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 28 else 43) else (if t.val<57 then 123 else 126)) else (if t.val<60 then (if t.val<59 then 28 else 43) else (if t.val<61 then 123 else (if t.val<62 then 115 else 29)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 123 else 115) else (if t.val<66 then 29 else 98)) else (if t.val<69 then (if t.val<68 then 114 else 98) else (if t.val<70 then 114 else (if t.val<71 then 96 else 96)))))))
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
  C1.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc000000000000000 (by decide) s t h
private def p2 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 21 else 20) else (if t.val<3 then 41 else 18)) else (if t.val<6 then (if t.val<5 then 35 else 23) else (if t.val<7 then 43 else (if t.val<8 then 39 else 10)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 84 else 36) else (if t.val<12 then 51 else 29)) else (if t.val<15 then (if t.val<14 then 40 else 13) else (if t.val<16 then 10 else (if t.val<17 then 103 else 83))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 53 else 51) else (if t.val<21 then 114 else 28)) else (if t.val<24 then (if t.val<23 then 14 else 13) else (if t.val<25 then 18 else (if t.val<26 then 106 else 100)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 58 else 53) else (if t.val<30 then 23 else 96)) else (if t.val<33 then (if t.val<32 then 115 else 12) else (if t.val<34 then 14 else (if t.val<35 then 39 else 21)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 94 else 109) else (if t.val<39 then 60 else 58)) else (if t.val<42 then (if t.val<41 then 36 else 20) else (if t.val<43 then 98 else (if t.val<44 then 126 else 12)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 40 else 41) else (if t.val<48 then 97 else 124)) else (if t.val<51 then (if t.val<50 then 60 else 83) else (if t.val<52 then 35 else (if t.val<53 then 123 else 126))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 28 else 43) else (if t.val<57 then 122 else 124)) else (if t.val<60 then (if t.val<59 then 100 else 84) else (if t.val<61 then 123 else (if t.val<62 then 115 else 29)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 122 else 109) else (if t.val<66 then 103 else 98)) else (if t.val<69 then (if t.val<68 then 114 else 97) else (if t.val<70 then 106 else (if t.val<71 then 96 else 94)))))))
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
  C2.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x80000000000000000000000000020000000000000000 (by decide) s t h
private def p3 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 21 else 103) else (if t.val<3 then 41 else 18)) else (if t.val<6 then (if t.val<5 then 84 else 100) else (if t.val<7 then 43 else (if t.val<8 then 39 else 10)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 35 else 83) else (if t.val<12 then 60 else 29)) else (if t.val<15 then (if t.val<14 then 40 else 13) else (if t.val<16 then 10 else (if t.val<17 then 20 else 36))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 58 else 60) else (if t.val<21 then 114 else 28)) else (if t.val<24 then (if t.val<23 then 14 else 13) else (if t.val<25 then 18 else (if t.val<26 then 106 else 23)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 53 else 58) else (if t.val<30 then 100 else 96)) else (if t.val<33 then (if t.val<32 then 115 else 12) else (if t.val<34 then 14 else (if t.val<35 then 39 else 21)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 94 else 109) else (if t.val<39 then 51 else 53)) else (if t.val<42 then (if t.val<41 then 83 else 103) else (if t.val<43 then 98 else (if t.val<44 then 126 else 12)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 40 else 41) else (if t.val<48 then 97 else 124)) else (if t.val<51 then (if t.val<50 then 51 else 36) else (if t.val<52 then 84 else (if t.val<53 then 123 else 126))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 28 else 43) else (if t.val<57 then 122 else 124)) else (if t.val<60 then (if t.val<59 then 23 else 35) else (if t.val<61 then 123 else (if t.val<62 then 115 else 29)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 122 else 109) else (if t.val<66 then 20 else 98)) else (if t.val<69 then (if t.val<68 then 114 else 97) else (if t.val<70 then 106 else (if t.val<71 then 96 else 94)))))))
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
  C3.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x40000000000000000000000000040000000000000000 (by decide) s t h
private def p4 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 21 else 106) else (if t.val<3 then 41 else 18)) else (if t.val<6 then (if t.val<5 then 94 else 109) else (if t.val<7 then 94 else (if t.val<8 then 39 else 10)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 41 else 97) else (if t.val<12 then 124 else 106)) else (if t.val<15 then (if t.val<14 then 97 else 13) else (if t.val<16 then 10 else (if t.val<17 then 21 else 39))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 122 else 124) else (if t.val<21 then 21 else 109)) else (if t.val<24 then (if t.val<23 then 122 else 13) else (if t.val<25 then 18 else (if t.val<26 then 106 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 13 else 122) else (if t.val<30 then 109 else 41)) else (if t.val<33 then (if t.val<32 then 18 else 124) else (if t.val<34 then 122 else (if t.val<35 then 39 else 21)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 94 else 109) else (if t.val<39 then 10 else 13)) else (if t.val<42 then (if t.val<41 then 97 else 106) else (if t.val<43 then 39 else (if t.val<44 then 10 else 124)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 97 else 41) else (if t.val<48 then 97 else 124)) else (if t.val<51 then (if t.val<50 then 10 else 39) else (if t.val<52 then 94 else (if t.val<53 then 13 else 10))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 109 else 94) else (if t.val<57 then 122 else 124)) else (if t.val<60 then (if t.val<59 then 18 else 41) else (if t.val<61 then 13 else (if t.val<62 then 18 else 106)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 122 else 109) else (if t.val<66 then 21 else 39)) else (if t.val<69 then (if t.val<68 then 21 else 97) else (if t.val<70 then 106 else (if t.val<71 then 41 else 94)))))))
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
  C4.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfff000000000000000000000003ffc00000000000000000 (by decide) s t h
private def p5 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 21 else 20) else (if t.val<3 then 41 else 18)) else (if t.val<6 then (if t.val<5 then 35 else 23) else (if t.val<7 then 96 else (if t.val<8 then 39 else 10)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 84 else 36) else (if t.val<12 then 51 else 114)) else (if t.val<15 then (if t.val<14 then 98 else 13) else (if t.val<16 then 10 else (if t.val<17 then 103 else 83))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 53 else 51) else (if t.val<21 then 29 else 115)) else (if t.val<24 then (if t.val<23 then 123 else 13) else (if t.val<25 then 18 else (if t.val<26 then 106 else 100)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 58 else 53) else (if t.val<30 then 23 else 43)) else (if t.val<33 then (if t.val<32 then 28 else 126) else (if t.val<34 then 123 else (if t.val<35 then 39 else 21)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 94 else 109) else (if t.val<39 then 60 else 58)) else (if t.val<42 then (if t.val<41 then 36 else 20) else (if t.val<43 then 40 else (if t.val<44 then 12 else 126)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 98 else 41) else (if t.val<48 then 97 else 124)) else (if t.val<51 then (if t.val<50 then 60 else 83) else (if t.val<52 then 35 else (if t.val<53 then 14 else 12))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 115 else 96) else (if t.val<57 then 122 else 124)) else (if t.val<60 then (if t.val<59 then 100 else 84) else (if t.val<61 then 14 else (if t.val<62 then 28 else 114)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 122 else 109) else (if t.val<66 then 103 else 40)) else (if t.val<69 then (if t.val<68 then 29 else 97) else (if t.val<70 then 106 else (if t.val<71 then 43 else 94)))))))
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
  C5.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x200000000000000000000000000800000000000000000000 (by decide) s t h
private def p6 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 21 else 103) else (if t.val<3 then 41 else 18)) else (if t.val<6 then (if t.val<5 then 84 else 100) else (if t.val<7 then 96 else (if t.val<8 then 39 else 10)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 35 else 83) else (if t.val<12 then 60 else 114)) else (if t.val<15 then (if t.val<14 then 98 else 13) else (if t.val<16 then 10 else (if t.val<17 then 20 else 36))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 58 else 60) else (if t.val<21 then 29 else 115)) else (if t.val<24 then (if t.val<23 then 123 else 13) else (if t.val<25 then 18 else (if t.val<26 then 106 else 23)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 53 else 58) else (if t.val<30 then 100 else 43)) else (if t.val<33 then (if t.val<32 then 28 else 126) else (if t.val<34 then 123 else (if t.val<35 then 39 else 21)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 94 else 109) else (if t.val<39 then 51 else 53)) else (if t.val<42 then (if t.val<41 then 83 else 103) else (if t.val<43 then 40 else (if t.val<44 then 12 else 126)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 98 else 41) else (if t.val<48 then 97 else 124)) else (if t.val<51 then (if t.val<50 then 51 else 36) else (if t.val<52 then 84 else (if t.val<53 then 14 else 12))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 115 else 96) else (if t.val<57 then 122 else 124)) else (if t.val<60 then (if t.val<59 then 23 else 35) else (if t.val<61 then 14 else (if t.val<62 then 28 else 114)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 122 else 109) else (if t.val<66 then 20 else 40)) else (if t.val<69 then (if t.val<68 then 29 else 97) else (if t.val<70 then 106 else (if t.val<71 then 43 else 94)))))))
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
  C6.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x100000000000000000000000001000000000000000000000 (by decide) s t h
private def p7 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 21 else 20) else (if t.val<3 then 41 else 18)) else (if t.val<6 then (if t.val<5 then 35 else 23) else (if t.val<7 then 43 else (if t.val<8 then 39 else 10)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 84 else 36) else (if t.val<12 then 51 else 29)) else (if t.val<15 then (if t.val<14 then 40 else 13) else (if t.val<16 then 124 else (if t.val<17 then 103 else 83))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 53 else 60) else (if t.val<21 then 114 else 28)) else (if t.val<24 then (if t.val<23 then 14 else 122) else (if t.val<25 then 109 else (if t.val<26 then 106 else 100)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 58 else 58) else (if t.val<30 then 100 else 96)) else (if t.val<33 then (if t.val<32 then 115 else 12) else (if t.val<34 then 123 else (if t.val<35 then 97 else 106)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 94 else 109) else (if t.val<39 then 60 else 53)) else (if t.val<42 then (if t.val<41 then 83 else 103) else (if t.val<43 then 98 else (if t.val<44 then 126 else 126)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 98 else 94) else (if t.val<48 then 97 else 124)) else (if t.val<51 then (if t.val<50 then 51 else 36) else (if t.val<52 then 84 else (if t.val<53 then 123 else 12))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 115 else 96) else (if t.val<57 then 122 else 10)) else (if t.val<60 then (if t.val<59 then 23 else 35) else (if t.val<61 then 14 else (if t.val<62 then 28 else 114)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 13 else 18) else (if t.val<66 then 20 else 40)) else (if t.val<69 then (if t.val<68 then 29 else 39) else (if t.val<70 then 21 else (if t.val<71 then 43 else 41)))))))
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
  C7.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x80000000000000010000000000000000000000 (by decide) s t h
private def p8 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 21 else 103) else (if t.val<3 then 41 else 18)) else (if t.val<6 then (if t.val<5 then 84 else 100) else (if t.val<7 then 43 else (if t.val<8 then 39 else 10)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 35 else 83) else (if t.val<12 then 60 else 29)) else (if t.val<15 then (if t.val<14 then 40 else 13) else (if t.val<16 then 124 else (if t.val<17 then 20 else 36))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 58 else 51) else (if t.val<21 then 114 else 28)) else (if t.val<24 then (if t.val<23 then 14 else 122) else (if t.val<25 then 109 else (if t.val<26 then 106 else 23)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 53 else 53) else (if t.val<30 then 23 else 96)) else (if t.val<33 then (if t.val<32 then 115 else 12) else (if t.val<34 then 123 else (if t.val<35 then 97 else 106)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 94 else 109) else (if t.val<39 then 51 else 58)) else (if t.val<42 then (if t.val<41 then 36 else 20) else (if t.val<43 then 98 else (if t.val<44 then 126 else 126)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 98 else 94) else (if t.val<48 then 97 else 124)) else (if t.val<51 then (if t.val<50 then 60 else 83) else (if t.val<52 then 35 else (if t.val<53 then 123 else 12))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 115 else 96) else (if t.val<57 then 122 else 10)) else (if t.val<60 then (if t.val<59 then 100 else 84) else (if t.val<61 then 14 else (if t.val<62 then 28 else 114)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 13 else 18) else (if t.val<66 then 103 else 40)) else (if t.val<69 then (if t.val<68 then 29 else 39) else (if t.val<70 then 21 else (if t.val<71 then 43 else 41)))))))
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
  C8.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x100000000000000020000000000000000000000 (by decide) s t h
private def p9 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 21 else 106) else (if t.val<3 then 41 else 18)) else (if t.val<6 then (if t.val<5 then 94 else 109) else (if t.val<7 then 94 else (if t.val<8 then 39 else 10)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 41 else 97) else (if t.val<12 then 124 else 106)) else (if t.val<15 then (if t.val<14 then 97 else 13) else (if t.val<16 then 124 else (if t.val<17 then 21 else 39))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 122 else 10) else (if t.val<21 then 21 else 109)) else (if t.val<24 then (if t.val<23 then 122 else 122) else (if t.val<25 then 109 else (if t.val<26 then 106 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 13 else 13) else (if t.val<30 then 18 else 41)) else (if t.val<33 then (if t.val<32 then 18 else 124) else (if t.val<34 then 13 else (if t.val<35 then 97 else 106)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 94 else 109) else (if t.val<39 then 10 else 122)) else (if t.val<42 then (if t.val<41 then 39 else 21) else (if t.val<43 then 39 else (if t.val<44 then 10 else 10)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 39 else 94) else (if t.val<48 then 97 else 124)) else (if t.val<51 then (if t.val<50 then 124 else 97) else (if t.val<52 then 41 else (if t.val<53 then 13 else 124))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 18 else 41) else (if t.val<57 then 122 else 10)) else (if t.val<60 then (if t.val<59 then 109 else 94) else (if t.val<61 then 122 else (if t.val<62 then 109 else 21)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 13 else 18) else (if t.val<66 then 106 else 97)) else (if t.val<69 then (if t.val<68 then 106 else 39) else (if t.val<70 then 21 else (if t.val<71 then 94 else 41)))))))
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
private def p10 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 21 else 20) else (if t.val<3 then 41 else 18)) else (if t.val<6 then (if t.val<5 then 35 else 23) else (if t.val<7 then 96 else (if t.val<8 then 39 else 10)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 84 else 36) else (if t.val<12 then 51 else 114)) else (if t.val<15 then (if t.val<14 then 98 else 13) else (if t.val<16 then 124 else (if t.val<17 then 103 else 83))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 53 else 60) else (if t.val<21 then 29 else 115)) else (if t.val<24 then (if t.val<23 then 123 else 122) else (if t.val<25 then 109 else (if t.val<26 then 106 else 100)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 58 else 58) else (if t.val<30 then 100 else 43)) else (if t.val<33 then (if t.val<32 then 28 else 126) else (if t.val<34 then 14 else (if t.val<35 then 97 else 106)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 94 else 109) else (if t.val<39 then 60 else 53)) else (if t.val<42 then (if t.val<41 then 83 else 103) else (if t.val<43 then 40 else (if t.val<44 then 12 else 12)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 40 else 94) else (if t.val<48 then 97 else 124)) else (if t.val<51 then (if t.val<50 then 51 else 36) else (if t.val<52 then 84 else (if t.val<53 then 14 else 126))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 28 else 43) else (if t.val<57 then 122 else 10)) else (if t.val<60 then (if t.val<59 then 23 else 35) else (if t.val<61 then 123 else (if t.val<62 then 115 else 29)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 13 else 18) else (if t.val<66 then 20 else 98)) else (if t.val<69 then (if t.val<68 then 114 else 39) else (if t.val<70 then 21 else (if t.val<71 then 96 else 41)))))))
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
  C10.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x2000000000000000040000000000000000000000000 (by decide) s t h
private def p11 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 21 else 103) else (if t.val<3 then 41 else 18)) else (if t.val<6 then (if t.val<5 then 84 else 100) else (if t.val<7 then 96 else (if t.val<8 then 39 else 10)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 35 else 83) else (if t.val<12 then 60 else 114)) else (if t.val<15 then (if t.val<14 then 98 else 13) else (if t.val<16 then 124 else (if t.val<17 then 20 else 36))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 58 else 51) else (if t.val<21 then 29 else 115)) else (if t.val<24 then (if t.val<23 then 123 else 122) else (if t.val<25 then 109 else (if t.val<26 then 106 else 23)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 53 else 53) else (if t.val<30 then 23 else 43)) else (if t.val<33 then (if t.val<32 then 28 else 126) else (if t.val<34 then 14 else (if t.val<35 then 97 else 106)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 94 else 109) else (if t.val<39 then 51 else 58)) else (if t.val<42 then (if t.val<41 then 36 else 20) else (if t.val<43 then 40 else (if t.val<44 then 12 else 12)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 40 else 94) else (if t.val<48 then 97 else 124)) else (if t.val<51 then (if t.val<50 then 60 else 83) else (if t.val<52 then 35 else (if t.val<53 then 14 else 126))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 28 else 43) else (if t.val<57 then 122 else 10)) else (if t.val<60 then (if t.val<59 then 100 else 84) else (if t.val<61 then 123 else (if t.val<62 then 115 else 29)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 13 else 18) else (if t.val<66 then 103 else 98)) else (if t.val<69 then (if t.val<68 then 114 else 39) else (if t.val<70 then 21 else (if t.val<71 then 96 else 41)))))))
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
  C11.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x4000000000000000080000000000000000000000000 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S08R3P0007
