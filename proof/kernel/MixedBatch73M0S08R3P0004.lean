import MixedBatch73M0S08Cols
import MixedFan73T11Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S08R3P0004
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 19 else 21) else (if t.val<3 then 34 else 16)) else (if t.val<6 then (if t.val<5 then 41 else 18) else (if t.val<7 then 34 else (if t.val<8 then 33 else 3)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 43 else 39) else (if t.val<12 then 10 else 19)) else (if t.val<15 then (if t.val<14 then 33 else 4) else (if t.val<16 then 118 else (if t.val<17 then 29 else 40))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 13 else 124) else (if t.val<21 then 21 else 16)) else (if t.val<24 then (if t.val<23 then 4 else 117) else (if t.val<25 then 107 else (if t.val<26 then 29 else 28)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 14 else 122) else (if t.val<30 then 109 else 41)) else (if t.val<33 then (if t.val<32 then 18 else 3) else (if t.val<34 then 117 else (if t.val<35 then 86 else 104)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 43 else 28) else (if t.val<39 then 12 else 123)) else (if t.val<42 then (if t.val<41 then 97 else 106) else (if t.val<43 then 39 else (if t.val<44 then 10 else 118)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 86 else 85) else (if t.val<48 then 40 else 12)) else (if t.val<51 then (if t.val<50 then 126 else 98) else (if t.val<52 then 94 else (if t.val<53 then 13 else 124))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 107 else 85) else (if t.val<57 then 14 else 126)) else (if t.val<60 then (if t.val<59 then 115 else 96) else (if t.val<61 then 122 else (if t.val<62 then 109 else 104)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 123 else 115) else (if t.val<66 then 114 else 97)) else (if t.val<69 then (if t.val<68 then 106 else 98) else (if t.val<70 then 114 else (if t.val<71 then 94 else 96)))))))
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
  C0.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x600000000000000000000000000000 (by decide) s t h
private def p1 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 19 else 22) else (if t.val<3 then 34 else 16)) else (if t.val<6 then (if t.val<5 then 42 else 25) else (if t.val<7 then 34 else (if t.val<8 then 33 else 3)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 44 else 45) else (if t.val<12 then 61 else 19)) else (if t.val<15 then (if t.val<14 then 33 else 4) else (if t.val<16 then 118 else (if t.val<17 then 30 else 47))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 63 else 70) else (if t.val<21 then 22 else 16)) else (if t.val<24 then (if t.val<23 then 4 else 117) else (if t.val<25 then 107 else (if t.val<26 then 30 else 31)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 73 else 68) else (if t.val<30 then 102 else 42)) else (if t.val<33 then (if t.val<32 then 25 else 3) else (if t.val<34 then 117 else (if t.val<35 then 86 else 104)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 44 else 31) else (if t.val<39 then 71 else 78)) else (if t.val<42 then (if t.val<41 then 90 else 105) else (if t.val<43 then 45 else (if t.val<44 then 61 else 118)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 86 else 85) else (if t.val<48 then 47 else 71)) else (if t.val<51 then (if t.val<50 then 80 else 92) else (if t.val<52 then 93 else (if t.val<53 then 63 else 70))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 107 else 85) else (if t.val<57 then 73 else 80)) else (if t.val<60 then (if t.val<59 then 112 else 95) else (if t.val<61 then 68 else (if t.val<62 then 102 else 104)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 78 else 112) else (if t.val<66 then 113 else 90)) else (if t.val<69 then (if t.val<68 then 105 else 92) else (if t.val<70 then 113 else (if t.val<71 then 93 else 95)))))))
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
  C1.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x200000800000000000000000000000000000 (by decide) s t h
private def p2 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 19 else 105) else (if t.val<3 then 34 else 16)) else (if t.val<6 then (if t.val<5 then 93 else 102) else (if t.val<7 then 34 else (if t.val<8 then 33 else 3)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 95 else 90) else (if t.val<12 then 70 else 19)) else (if t.val<15 then (if t.val<14 then 33 else 4) else (if t.val<16 then 118 else (if t.val<17 then 113 else 92))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 68 else 61) else (if t.val<21 then 105 else 16)) else (if t.val<24 then (if t.val<23 then 4 else 117) else (if t.val<25 then 107 else (if t.val<26 then 113 else 112)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 78 else 63) else (if t.val<30 then 25 else 93)) else (if t.val<33 then (if t.val<32 then 102 else 3) else (if t.val<34 then 117 else (if t.val<35 then 86 else 104)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 95 else 112) else (if t.val<39 then 80 else 73)) else (if t.val<42 then (if t.val<41 then 45 else 22) else (if t.val<43 then 90 else (if t.val<44 then 70 else 118)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 86 else 85) else (if t.val<48 then 92 else 80)) else (if t.val<51 then (if t.val<50 then 71 else 47) else (if t.val<52 then 42 else (if t.val<53 then 68 else 61))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 107 else 85) else (if t.val<57 then 78 else 71)) else (if t.val<60 then (if t.val<59 then 31 else 44) else (if t.val<61 then 63 else (if t.val<62 then 25 else 104)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 73 else 31) else (if t.val<66 then 30 else 45)) else (if t.val<69 then (if t.val<68 then 22 else 47) else (if t.val<70 then 30 else (if t.val<71 then 42 else 44)))))))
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
  C2.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x100001000000000000000000000000000000 (by decide) s t h
private def p3 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 19 else 106) else (if t.val<3 then 34 else 16)) else (if t.val<6 then (if t.val<5 then 94 else 109) else (if t.val<7 then 34 else (if t.val<8 then 33 else 3)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 43 else 97) else (if t.val<12 then 124 else 19)) else (if t.val<15 then (if t.val<14 then 33 else 4) else (if t.val<16 then 118 else (if t.val<17 then 29 else 40))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 122 else 10) else (if t.val<21 then 106 else 16)) else (if t.val<24 then (if t.val<23 then 4 else 117) else (if t.val<25 then 107 else (if t.val<26 then 29 else 28)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 14 else 13) else (if t.val<30 then 18 else 94)) else (if t.val<33 then (if t.val<32 then 109 else 3) else (if t.val<34 then 117 else (if t.val<35 then 86 else 104)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 43 else 28) else (if t.val<39 then 12 else 123)) else (if t.val<42 then (if t.val<41 then 39 else 21) else (if t.val<43 then 97 else (if t.val<44 then 124 else 118)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 86 else 85) else (if t.val<48 then 40 else 12)) else (if t.val<51 then (if t.val<50 then 126 else 98) else (if t.val<52 then 41 else (if t.val<53 then 122 else 10))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 107 else 85) else (if t.val<57 then 14 else 126)) else (if t.val<60 then (if t.val<59 then 115 else 96) else (if t.val<61 then 13 else (if t.val<62 then 18 else 104)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 123 else 115) else (if t.val<66 then 114 else 39)) else (if t.val<69 then (if t.val<68 then 21 else 98) else (if t.val<70 then 114 else (if t.val<71 then 41 else 96)))))))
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
  C3.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x84000000000000000000000000000000 (by decide) s t h
private def p4 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 19 else 21) else (if t.val<3 then 34 else 16)) else (if t.val<6 then (if t.val<5 then 41 else 18) else (if t.val<7 then 34 else (if t.val<8 then 33 else 3)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 96 else 39) else (if t.val<12 then 10 else 19)) else (if t.val<15 then (if t.val<14 then 33 else 4) else (if t.val<16 then 118 else (if t.val<17 then 114 else 98))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 13 else 124) else (if t.val<21 then 21 else 16)) else (if t.val<24 then (if t.val<23 then 4 else 117) else (if t.val<25 then 107 else (if t.val<26 then 114 else 115)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 123 else 122) else (if t.val<30 then 109 else 41)) else (if t.val<33 then (if t.val<32 then 18 else 3) else (if t.val<34 then 117 else (if t.val<35 then 86 else 104)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 96 else 115) else (if t.val<39 then 126 else 14)) else (if t.val<42 then (if t.val<41 then 97 else 106) else (if t.val<43 then 39 else (if t.val<44 then 10 else 118)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 86 else 85) else (if t.val<48 then 98 else 126)) else (if t.val<51 then (if t.val<50 then 12 else 40) else (if t.val<52 then 94 else (if t.val<53 then 13 else 124))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 107 else 85) else (if t.val<57 then 123 else 12)) else (if t.val<60 then (if t.val<59 then 28 else 43) else (if t.val<61 then 122 else (if t.val<62 then 109 else 104)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 14 else 28) else (if t.val<66 then 29 else 97)) else (if t.val<69 then (if t.val<68 then 106 else 40) else (if t.val<70 then 29 else (if t.val<71 then 94 else 43)))))))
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
  C4.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x18000000000000000000000000000000 (by decide) s t h
private def p5 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 19 else 22) else (if t.val<3 then 34 else 16)) else (if t.val<6 then (if t.val<5 then 42 else 25) else (if t.val<7 then 34 else (if t.val<8 then 33 else 3)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 95 else 45) else (if t.val<12 then 61 else 19)) else (if t.val<15 then (if t.val<14 then 33 else 4) else (if t.val<16 then 118 else (if t.val<17 then 113 else 92))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 63 else 70) else (if t.val<21 then 22 else 16)) else (if t.val<24 then (if t.val<23 then 4 else 117) else (if t.val<25 then 107 else (if t.val<26 then 113 else 112)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 78 else 68) else (if t.val<30 then 102 else 42)) else (if t.val<33 then (if t.val<32 then 25 else 3) else (if t.val<34 then 117 else (if t.val<35 then 86 else 104)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 95 else 112) else (if t.val<39 then 80 else 73)) else (if t.val<42 then (if t.val<41 then 90 else 105) else (if t.val<43 then 45 else (if t.val<44 then 61 else 118)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 86 else 85) else (if t.val<48 then 92 else 80)) else (if t.val<51 then (if t.val<50 then 71 else 47) else (if t.val<52 then 93 else (if t.val<53 then 63 else 70))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 107 else 85) else (if t.val<57 then 78 else 71)) else (if t.val<60 then (if t.val<59 then 31 else 44) else (if t.val<61 then 68 else (if t.val<62 then 102 else 104)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 73 else 31) else (if t.val<66 then 30 else 90)) else (if t.val<69 then (if t.val<68 then 105 else 47) else (if t.val<70 then 30 else (if t.val<71 then 93 else 44)))))))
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
  C5.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x800020000000000000000000000000000000 (by decide) s t h
private def p6 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 19 else 105) else (if t.val<3 then 34 else 16)) else (if t.val<6 then (if t.val<5 then 93 else 102) else (if t.val<7 then 34 else (if t.val<8 then 33 else 3)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 44 else 90) else (if t.val<12 then 70 else 19)) else (if t.val<15 then (if t.val<14 then 33 else 4) else (if t.val<16 then 118 else (if t.val<17 then 30 else 47))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 68 else 61) else (if t.val<21 then 105 else 16)) else (if t.val<24 then (if t.val<23 then 4 else 117) else (if t.val<25 then 107 else (if t.val<26 then 30 else 31)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 73 else 63) else (if t.val<30 then 25 else 93)) else (if t.val<33 then (if t.val<32 then 102 else 3) else (if t.val<34 then 117 else (if t.val<35 then 86 else 104)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 44 else 31) else (if t.val<39 then 71 else 78)) else (if t.val<42 then (if t.val<41 then 45 else 22) else (if t.val<43 then 90 else (if t.val<44 then 70 else 118)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 86 else 85) else (if t.val<48 then 47 else 71)) else (if t.val<51 then (if t.val<50 then 80 else 92) else (if t.val<52 then 42 else (if t.val<53 then 68 else 61))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 107 else 85) else (if t.val<57 then 73 else 80)) else (if t.val<60 then (if t.val<59 then 112 else 95) else (if t.val<61 then 63 else (if t.val<62 then 25 else 104)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 78 else 112) else (if t.val<66 then 113 else 45)) else (if t.val<69 then (if t.val<68 then 22 else 92) else (if t.val<70 then 113 else (if t.val<71 then 42 else 95)))))))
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
  C6.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x400040000000000000000000000000000000 (by decide) s t h
private def p7 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 19 else 106) else (if t.val<3 then 34 else 16)) else (if t.val<6 then (if t.val<5 then 94 else 109) else (if t.val<7 then 85 else (if t.val<8 then 33 else 3)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 96 else 97) else (if t.val<12 then 124 else 104)) else (if t.val<15 then (if t.val<14 then 86 else 4) else (if t.val<16 then 118 else (if t.val<17 then 114 else 98))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 122 else 10) else (if t.val<21 then 21 else 107)) else (if t.val<24 then (if t.val<23 then 117 else 117) else (if t.val<25 then 107 else (if t.val<26 then 29 else 115)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 123 else 13) else (if t.val<30 then 18 else 41)) else (if t.val<33 then (if t.val<32 then 18 else 118) else (if t.val<34 then 4 else (if t.val<35 then 86 else 104)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 43 else 28) else (if t.val<39 then 126 else 14)) else (if t.val<42 then (if t.val<41 then 39 else 21) else (if t.val<43 then 39 else (if t.val<44 then 10 else 3)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 33 else 85) else (if t.val<48 then 40 else 12)) else (if t.val<51 then (if t.val<50 then 12 else 40) else (if t.val<52 then 41 else (if t.val<53 then 13 else 124))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 16 else 34) else (if t.val<57 then 14 else 126)) else (if t.val<60 then (if t.val<59 then 28 else 43) else (if t.val<61 then 122 else (if t.val<62 then 109 else 19)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 123 else 115) else (if t.val<66 then 29 else 97)) else (if t.val<69 then (if t.val<68 then 106 else 98) else (if t.val<70 then 114 else (if t.val<71 then 94 else 96)))))))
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
  C7.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x210000000000000000000000000000000000000 (by decide) s t h
private def p8 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 19 else 21) else (if t.val<3 then 34 else 16)) else (if t.val<6 then (if t.val<5 then 41 else 18) else (if t.val<7 then 85 else (if t.val<8 then 33 else 3)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 43 else 39) else (if t.val<12 then 10 else 104)) else (if t.val<15 then (if t.val<14 then 86 else 4) else (if t.val<16 then 118 else (if t.val<17 then 29 else 40))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 13 else 124) else (if t.val<21 then 106 else 107)) else (if t.val<24 then (if t.val<23 then 117 else 117) else (if t.val<25 then 107 else (if t.val<26 then 114 else 28)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 14 else 122) else (if t.val<30 then 109 else 94)) else (if t.val<33 then (if t.val<32 then 109 else 118) else (if t.val<34 then 4 else (if t.val<35 then 86 else 104)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 96 else 115) else (if t.val<39 then 12 else 123)) else (if t.val<42 then (if t.val<41 then 97 else 106) else (if t.val<43 then 97 else (if t.val<44 then 124 else 3)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 33 else 85) else (if t.val<48 then 98 else 126)) else (if t.val<51 then (if t.val<50 then 126 else 98) else (if t.val<52 then 94 else (if t.val<53 then 122 else 10))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 16 else 34) else (if t.val<57 then 123 else 12)) else (if t.val<60 then (if t.val<59 then 115 else 96) else (if t.val<61 then 13 else (if t.val<62 then 18 else 19)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 14 else 28) else (if t.val<66 then 114 else 39)) else (if t.val<69 then (if t.val<68 then 21 else 40) else (if t.val<70 then 29 else (if t.val<71 then 41 else 43)))))))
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
  C8.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x60000000000000000000000000000000000000 (by decide) s t h
private def p9 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 19 else 22) else (if t.val<3 then 34 else 16)) else (if t.val<6 then (if t.val<5 then 42 else 25) else (if t.val<7 then 85 else (if t.val<8 then 33 else 3)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 44 else 45) else (if t.val<12 then 61 else 104)) else (if t.val<15 then (if t.val<14 then 86 else 4) else (if t.val<16 then 118 else (if t.val<17 then 30 else 47))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 63 else 70) else (if t.val<21 then 105 else 107)) else (if t.val<24 then (if t.val<23 then 117 else 117) else (if t.val<25 then 107 else (if t.val<26 then 113 else 31)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 73 else 68) else (if t.val<30 then 102 else 93)) else (if t.val<33 then (if t.val<32 then 102 else 118) else (if t.val<34 then 4 else (if t.val<35 then 86 else 104)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 95 else 112) else (if t.val<39 then 71 else 78)) else (if t.val<42 then (if t.val<41 then 90 else 105) else (if t.val<43 then 90 else (if t.val<44 then 70 else 3)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 33 else 85) else (if t.val<48 then 92 else 80)) else (if t.val<51 then (if t.val<50 then 80 else 92) else (if t.val<52 then 93 else (if t.val<53 then 68 else 61))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 16 else 34) else (if t.val<57 then 78 else 71)) else (if t.val<60 then (if t.val<59 then 112 else 95) else (if t.val<61 then 63 else (if t.val<62 then 25 else 19)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 73 else 31) else (if t.val<66 then 113 else 45)) else (if t.val<69 then (if t.val<68 then 22 else 47) else (if t.val<70 then 30 else (if t.val<71 then 42 else 44)))))))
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
  C9.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x80000080000000000000000000000000000000000000 (by decide) s t h
private def p10 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 19 else 105) else (if t.val<3 then 34 else 16)) else (if t.val<6 then (if t.val<5 then 93 else 102) else (if t.val<7 then 85 else (if t.val<8 then 33 else 3)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 95 else 90) else (if t.val<12 then 70 else 104)) else (if t.val<15 then (if t.val<14 then 86 else 4) else (if t.val<16 then 118 else (if t.val<17 then 113 else 92))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 68 else 61) else (if t.val<21 then 22 else 107)) else (if t.val<24 then (if t.val<23 then 117 else 117) else (if t.val<25 then 107 else (if t.val<26 then 30 else 112)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 78 else 63) else (if t.val<30 then 25 else 42)) else (if t.val<33 then (if t.val<32 then 25 else 118) else (if t.val<34 then 4 else (if t.val<35 then 86 else 104)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 44 else 31) else (if t.val<39 then 80 else 73)) else (if t.val<42 then (if t.val<41 then 45 else 22) else (if t.val<43 then 45 else (if t.val<44 then 61 else 3)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 33 else 85) else (if t.val<48 then 47 else 71)) else (if t.val<51 then (if t.val<50 then 71 else 47) else (if t.val<52 then 42 else (if t.val<53 then 63 else 70))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 16 else 34) else (if t.val<57 then 73 else 80)) else (if t.val<60 then (if t.val<59 then 31 else 44) else (if t.val<61 then 68 else (if t.val<62 then 102 else 19)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 78 else 112) else (if t.val<66 then 30 else 90)) else (if t.val<69 then (if t.val<68 then 105 else 92) else (if t.val<70 then 113 else (if t.val<71 then 93 else 95)))))))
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
  C10.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x40000100000000000000000000000000000000000000 (by decide) s t h
private def p11 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 19 else 104) else (if t.val<3 then 34 else 16)) else (if t.val<6 then (if t.val<5 then 85 else 107) else (if t.val<7 then 85 else (if t.val<8 then 33 else 3)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 34 else 86) else (if t.val<12 then 118 else 104)) else (if t.val<15 then (if t.val<14 then 86 else 4) else (if t.val<16 then 118 else (if t.val<17 then 19 else 33))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 117 else 3) else (if t.val<21 then 19 else 107)) else (if t.val<24 then (if t.val<23 then 117 else 117) else (if t.val<25 then 107 else (if t.val<26 then 104 else 16)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 4 else 4) else (if t.val<30 then 16 else 34)) else (if t.val<33 then (if t.val<32 then 16 else 118) else (if t.val<34 then 4 else (if t.val<35 then 86 else 104)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 85 else 107) else (if t.val<39 then 3 else 117)) else (if t.val<42 then (if t.val<41 then 33 else 19) else (if t.val<43 then 33 else (if t.val<44 then 3 else 3)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 33 else 85) else (if t.val<48 then 86 else 118)) else (if t.val<51 then (if t.val<50 then 118 else 86) else (if t.val<52 then 34 else (if t.val<53 then 4 else 118))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 16 else 34) else (if t.val<57 then 117 else 3)) else (if t.val<60 then (if t.val<59 then 107 else 85) else (if t.val<61 then 117 else (if t.val<62 then 107 else 19)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 4 else 16) else (if t.val<66 then 104 else 86)) else (if t.val<69 then (if t.val<68 then 104 else 33) else (if t.val<70 then 19 else (if t.val<71 then 85 else 34)))))))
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
  C11.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfff303ffc00000000000000000000000000000000000000 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S08R3P0004
