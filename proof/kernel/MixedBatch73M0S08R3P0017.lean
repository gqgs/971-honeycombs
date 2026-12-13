import MixedBatch73M0S08Cols
import MixedFan73T10Sep
import MixedFan73T11Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S08R3P0017
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 84 else 84) else (if t.val<3 then 103 else 83)) else (if t.val<6 then (if t.val<5 then 103 else 83) else (if t.val<7 then 103 else (if t.val<8 then 100 else 58)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 103 else 100) else (if t.val<12 then 58 else 84)) else (if t.val<15 then (if t.val<14 then 100 else 60) else (if t.val<16 then 58 else (if t.val<17 then 84 else 100))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 60 else 58) else (if t.val<21 then 84 else 83)) else (if t.val<24 then (if t.val<23 then 60 else 60) else (if t.val<25 then 83 else (if t.val<26 then 84 else 83)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 60 else 60) else (if t.val<30 then 83 else 103)) else (if t.val<33 then (if t.val<32 then 83 else 58) else (if t.val<34 then 60 else (if t.val<35 then 100 else 84)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 103 else 83) else (if t.val<39 then 58 else 60)) else (if t.val<42 then (if t.val<41 then 100 else 84) else (if t.val<43 then 100 else (if t.val<44 then 58 else 58)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 100 else 103) else (if t.val<48 then 100 else 58)) else (if t.val<51 then (if t.val<50 then 58 else 100) else (if t.val<52 then 103 else (if t.val<53 then 60 else 58))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 83 else 103) else (if t.val<57 then 60 else 58)) else (if t.val<60 then (if t.val<59 then 83 else 103) else (if t.val<61 then 60 else (if t.val<62 then 83 else 84)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 60 else 83) else (if t.val<66 then 84 else 100)) else (if t.val<69 then (if t.val<68 then 84 else 100) else (if t.val<70 then 84 else (if t.val<71 then 103 else 103)))))))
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
  C0.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x5000f00000f0000000000000000f05000000f (by decide) s t h
private def p1 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 84 else 84) else (if t.val<3 then 103 else 83)) else (if t.val<6 then (if t.val<5 then 103 else 83) else (if t.val<7 then 103 else (if t.val<8 then 100 else 58)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 103 else 100) else (if t.val<12 then 58 else 84)) else (if t.val<15 then (if t.val<14 then 100 else 60) else (if t.val<16 then 68 else (if t.val<17 then 84 else 100))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 60 else 68) else (if t.val<21 then 84 else 83)) else (if t.val<24 then (if t.val<23 then 60 else 70) else (if t.val<25 then 90 else (if t.val<26 then 84 else 83)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 60 else 70) else (if t.val<30 then 90 else 103)) else (if t.val<33 then (if t.val<32 then 83 else 58) else (if t.val<34 then 70 else (if t.val<35 then 102 else 93)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 103 else 83) else (if t.val<39 then 58 else 70)) else (if t.val<42 then (if t.val<41 then 102 else 93) else (if t.val<43 then 100 else (if t.val<44 then 58 else 68)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 102 else 105) else (if t.val<48 then 100 else 58)) else (if t.val<51 then (if t.val<50 then 68 else 102) else (if t.val<52 then 105 else (if t.val<53 then 60 else 68))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 90 else 105) else (if t.val<57 then 60 else 68)) else (if t.val<60 then (if t.val<59 then 90 else 105) else (if t.val<61 then 70 else (if t.val<62 then 90 else 93)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 70 else 90) else (if t.val<66 then 93 else 102)) else (if t.val<69 then (if t.val<68 then 93 else 102) else (if t.val<70 then 93 else (if t.val<71 then 105 else 105)))))))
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
  C1.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x30000030000000000000000300000000300 (by decide) s t h
private def p2 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 84 else 84) else (if t.val<3 then 103 else 83)) else (if t.val<6 then (if t.val<5 then 103 else 83) else (if t.val<7 then 105 else (if t.val<8 then 100 else 58)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 105 else 100) else (if t.val<12 then 58 else 93)) else (if t.val<15 then (if t.val<14 then 102 else 60) else (if t.val<16 then 58 else (if t.val<17 then 93 else 102))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 60 else 58) else (if t.val<21 then 95 else 90)) else (if t.val<24 then (if t.val<23 then 70 else 60) else (if t.val<25 then 83 else (if t.val<26 then 95 else 90)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 70 else 60) else (if t.val<30 then 83 else 113)) else (if t.val<33 then (if t.val<32 then 92 else 68) else (if t.val<34 then 70 else (if t.val<35 then 100 else 84)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 113 else 92) else (if t.val<39 then 68 else 70)) else (if t.val<42 then (if t.val<41 then 100 else 84) else (if t.val<43 then 112 else (if t.val<44 then 78 else 68)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 102 else 103) else (if t.val<48 then 112 else 78)) else (if t.val<51 then (if t.val<50 then 68 else 102) else (if t.val<52 then 103 else (if t.val<53 then 80 else 78))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 90 else 105) else (if t.val<57 then 80 else 78)) else (if t.val<60 then (if t.val<59 then 90 else 105) else (if t.val<61 then 80 else (if t.val<62 then 92 else 93)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 80 else 92) else (if t.val<66 then 93 else 112)) else (if t.val<69 then (if t.val<68 then 95 else 112) else (if t.val<70 then 95 else (if t.val<71 then 113 else 113)))))))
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
  C2.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x200000000000000000000000005000 (by decide) s t h
private def p3 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 84 else 84) else (if t.val<3 then 103 else 83)) else (if t.val<6 then (if t.val<5 then 103 else 83) else (if t.val<7 then 106 else (if t.val<8 then 100 else 58)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 106 else 100) else (if t.val<12 then 58 else 94)) else (if t.val<15 then (if t.val<14 then 109 else 60) else (if t.val<16 then 58 else (if t.val<17 then 94 else 109))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 60 else 58) else (if t.val<21 then 96 else 97)) else (if t.val<24 then (if t.val<23 then 124 else 60) else (if t.val<25 then 83 else (if t.val<26 then 96 else 97)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 124 else 60) else (if t.val<30 then 83 else 114)) else (if t.val<33 then (if t.val<32 then 98 else 122) else (if t.val<34 then 124 else (if t.val<35 then 100 else 84)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 114 else 98) else (if t.val<39 then 122 else 124)) else (if t.val<42 then (if t.val<41 then 100 else 84) else (if t.val<43 then 115 else (if t.val<44 then 123 else 122)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 109 else 103) else (if t.val<48 then 115 else 123)) else (if t.val<51 then (if t.val<50 then 122 else 109) else (if t.val<52 then 103 else (if t.val<53 then 126 else 123))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 97 else 106) else (if t.val<57 then 126 else 123)) else (if t.val<60 then (if t.val<59 then 97 else 106) else (if t.val<61 then 126 else (if t.val<62 then 98 else 94)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 126 else 98) else (if t.val<66 then 94 else 115)) else (if t.val<69 then (if t.val<68 then 96 else 115) else (if t.val<70 then 96 else (if t.val<71 then 114 else 114)))))))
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
  C3.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x20000000000000000000000000000001a000 (by decide) s t h
private def p4 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 93 else 93) else (if t.val<3 then 105 else 90)) else (if t.val<6 then (if t.val<5 then 105 else 90) else (if t.val<7 then 105 else (if t.val<8 then 102 else 68)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 105 else 102) else (if t.val<12 then 68 else 93)) else (if t.val<15 then (if t.val<14 then 102 else 70) else (if t.val<16 then 68 else (if t.val<17 then 93 else 102))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 70 else 68) else (if t.val<21 then 93 else 90)) else (if t.val<24 then (if t.val<23 then 70 else 70) else (if t.val<25 then 90 else (if t.val<26 then 93 else 90)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 70 else 70) else (if t.val<30 then 90 else 105)) else (if t.val<33 then (if t.val<32 then 90 else 68) else (if t.val<34 then 70 else (if t.val<35 then 102 else 93)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 105 else 90) else (if t.val<39 then 68 else 70)) else (if t.val<42 then (if t.val<41 then 102 else 93) else (if t.val<43 then 102 else (if t.val<44 then 68 else 68)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 102 else 105) else (if t.val<48 then 102 else 68)) else (if t.val<51 then (if t.val<50 then 68 else 102) else (if t.val<52 then 105 else (if t.val<53 then 70 else 68))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 90 else 105) else (if t.val<57 then 70 else 68)) else (if t.val<60 then (if t.val<59 then 90 else 105) else (if t.val<61 then 70 else (if t.val<62 then 90 else 93)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 70 else 90) else (if t.val<66 then 93 else 102)) else (if t.val<69 then (if t.val<68 then 93 else 102) else (if t.val<70 then 93 else (if t.val<71 then 105 else 105)))))))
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
  C4.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3300003300000000000000033000000033 (by decide) s t h
private def p5 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 93 else 95) else (if t.val<3 then 105 else 90)) else (if t.val<6 then (if t.val<5 then 113 else 92) else (if t.val<7 then 104 else (if t.val<8 then 102 else 68)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 113 else 112) else (if t.val<12 then 78 else 85)) else (if t.val<15 then (if t.val<14 then 107 else 70) else (if t.val<16 then 68 else (if t.val<17 then 95 else 112))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 80 else 78) else (if t.val<21 then 85 else 86)) else (if t.val<24 then (if t.val<23 then 118 else 70) else (if t.val<25 then 90 else (if t.val<26 then 93 else 92)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 80 else 80) else (if t.val<30 then 92 else 104)) else (if t.val<33 then (if t.val<32 then 86 else 117) else (if t.val<34 then 118 else (if t.val<35 then 102 else 93)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 105 else 90) else (if t.val<39 then 78 else 80)) else (if t.val<42 then (if t.val<41 then 112 else 95) else (if t.val<43 then 107 else (if t.val<44 then 117 else 117)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 107 else 105) else (if t.val<48 then 102 else 68)) else (if t.val<51 then (if t.val<50 then 78 else 112) else (if t.val<52 then 113 else (if t.val<53 then 118 else 117))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 86 else 104) else (if t.val<57 then 70 else 68)) else (if t.val<60 then (if t.val<59 then 92 else 113) else (if t.val<61 then 118 else (if t.val<62 then 86 else 85)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 70 else 90) else (if t.val<66 then 95 else 107)) else (if t.val<69 then (if t.val<68 then 85 else 102) else (if t.val<70 then 93 else (if t.val<71 then 104 else 105)))))))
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
  C5.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x100000001a000 (by decide) s t h
private def p6 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 76 else (if t.val<2 then 76 else 76)) else (if t.val<4 then 79 else (if t.val<5 then 76 else 79))) else (if t.val<9 then (if t.val<7 then 76 else (if t.val<8 then 79 else 111)) else (if t.val<10 then 76 else (if t.val<11 then 79 else 111)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 76 else (if t.val<14 then 79 else 111)) else (if t.val<16 then 111 else (if t.val<17 then 76 else 79))) else (if t.val<21 then (if t.val<19 then 111 else (if t.val<20 then 111 else 79)) else (if t.val<22 then 111 else (if t.val<23 then 111 else 79))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 79 else (if t.val<26 then 111 else 111)) else (if t.val<28 then 79 else (if t.val<29 then 111 else 111))) else (if t.val<33 then (if t.val<31 then 79 else (if t.val<32 then 76 else 111)) else (if t.val<34 then 111 else (if t.val<35 then 79 else 76)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 111 else (if t.val<38 then 79 else 76)) else (if t.val<40 then 111 else (if t.val<41 then 79 else 76))) else (if t.val<45 then (if t.val<43 then 79 else (if t.val<44 then 76 else 79)) else (if t.val<46 then 76 else (if t.val<47 then 76 else 76))))))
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
  C6.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x3000000005550c35550000000000033f555003e7f555 (by decide) s t h
private def p7 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 95 else 95) else (if t.val<3 then 113 else 92)) else (if t.val<6 then (if t.val<5 then 113 else 92) else (if t.val<7 then 113 else (if t.val<8 then 112 else 78)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 113 else 112) else (if t.val<12 then 78 else 95)) else (if t.val<15 then (if t.val<14 then 112 else 80) else (if t.val<16 then 78 else (if t.val<17 then 95 else 112))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 80 else 78) else (if t.val<21 then 95 else 92)) else (if t.val<24 then (if t.val<23 then 80 else 80) else (if t.val<25 then 92 else (if t.val<26 then 95 else 92)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 80 else 80) else (if t.val<30 then 92 else 113)) else (if t.val<33 then (if t.val<32 then 92 else 78) else (if t.val<34 then 80 else (if t.val<35 then 112 else 95)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 113 else 92) else (if t.val<39 then 78 else 80)) else (if t.val<42 then (if t.val<41 then 112 else 95) else (if t.val<43 then 112 else (if t.val<44 then 78 else 78)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 112 else 113) else (if t.val<48 then 112 else 78)) else (if t.val<51 then (if t.val<50 then 78 else 112) else (if t.val<52 then 113 else (if t.val<53 then 80 else 78))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 92 else 113) else (if t.val<57 then 80 else 78)) else (if t.val<60 then (if t.val<59 then 92 else 113) else (if t.val<61 then 80 else (if t.val<62 then 92 else 95)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 80 else 92) else (if t.val<66 then 95 else 112)) else (if t.val<69 then (if t.val<68 then 95 else 112) else (if t.val<70 then 95 else (if t.val<71 then 113 else 113)))))))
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
  C7.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x55500055500000000000030555000000555 (by decide) s t h
private def p8 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 85 else 85) else (if t.val<3 then 104 else 86)) else (if t.val<6 then (if t.val<5 then 104 else 86) else (if t.val<7 then 104 else (if t.val<8 then 107 else 117)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 104 else 107) else (if t.val<12 then 117 else 85)) else (if t.val<15 then (if t.val<14 then 107 else 118) else (if t.val<16 then 117 else (if t.val<17 then 85 else 107))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 118 else 117) else (if t.val<21 then 85 else 86)) else (if t.val<24 then (if t.val<23 then 118 else 118) else (if t.val<25 then 86 else (if t.val<26 then 85 else 86)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 118 else 118) else (if t.val<30 then 86 else 104)) else (if t.val<33 then (if t.val<32 then 86 else 117) else (if t.val<34 then 118 else (if t.val<35 then 107 else 85)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 104 else 86) else (if t.val<39 then 117 else 118)) else (if t.val<42 then (if t.val<41 then 107 else 85) else (if t.val<43 then 107 else (if t.val<44 then 117 else 117)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 107 else 104) else (if t.val<48 then 107 else 117)) else (if t.val<51 then (if t.val<50 then 117 else 107) else (if t.val<52 then 104 else (if t.val<53 then 118 else 117))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 86 else 104) else (if t.val<57 then 118 else 117)) else (if t.val<60 then (if t.val<59 then 86 else 104) else (if t.val<61 then 118 else (if t.val<62 then 86 else 85)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 118 else 86) else (if t.val<66 then 85 else 107)) else (if t.val<69 then (if t.val<68 then 85 else 107) else (if t.val<70 then 85 else (if t.val<71 then 104 else 104)))))))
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
  C8.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfff0f0000fff (by decide) s t h
private def p9 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 85 else 85) else (if t.val<3 then 104 else 86)) else (if t.val<6 then (if t.val<5 then 104 else 86) else (if t.val<7 then 106 else (if t.val<8 then 107 else 117)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 106 else 107) else (if t.val<12 then 117 else 94)) else (if t.val<15 then (if t.val<14 then 109 else 118) else (if t.val<16 then 117 else (if t.val<17 then 94 else 109))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 118 else 117) else (if t.val<21 then 96 else 97)) else (if t.val<24 then (if t.val<23 then 124 else 118) else (if t.val<25 then 86 else (if t.val<26 then 96 else 97)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 124 else 118) else (if t.val<30 then 86 else 114)) else (if t.val<33 then (if t.val<32 then 98 else 122) else (if t.val<34 then 124 else (if t.val<35 then 107 else 85)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 114 else 98) else (if t.val<39 then 122 else 124)) else (if t.val<42 then (if t.val<41 then 107 else 85) else (if t.val<43 then 115 else (if t.val<44 then 123 else 122)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 109 else 104) else (if t.val<48 then 115 else 123)) else (if t.val<51 then (if t.val<50 then 122 else 109) else (if t.val<52 then 104 else (if t.val<53 then 126 else 123))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 97 else 106) else (if t.val<57 then 126 else 123)) else (if t.val<60 then (if t.val<59 then 97 else 106) else (if t.val<61 then 126 else (if t.val<62 then 98 else 94)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 126 else 98) else (if t.val<66 then 94 else 115)) else (if t.val<69 then (if t.val<68 then 96 else 115) else (if t.val<70 then 96 else (if t.val<71 then 114 else 114)))))))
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
  C9.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x85000 (by decide) s t h
private def p10 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 94 else 94) else (if t.val<3 then 106 else 97)) else (if t.val<6 then (if t.val<5 then 106 else 97) else (if t.val<7 then 106 else (if t.val<8 then 109 else 122)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 106 else 109) else (if t.val<12 then 122 else 94)) else (if t.val<15 then (if t.val<14 then 109 else 124) else (if t.val<16 then 122 else (if t.val<17 then 94 else 109))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 124 else 122) else (if t.val<21 then 94 else 97)) else (if t.val<24 then (if t.val<23 then 124 else 124) else (if t.val<25 then 97 else (if t.val<26 then 94 else 97)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 124 else 124) else (if t.val<30 then 97 else 106)) else (if t.val<33 then (if t.val<32 then 97 else 122) else (if t.val<34 then 124 else (if t.val<35 then 109 else 94)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 106 else 97) else (if t.val<39 then 122 else 124)) else (if t.val<42 then (if t.val<41 then 109 else 94) else (if t.val<43 then 109 else (if t.val<44 then 122 else 122)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 109 else 106) else (if t.val<48 then 109 else 122)) else (if t.val<51 then (if t.val<50 then 122 else 109) else (if t.val<52 then 106 else (if t.val<53 then 124 else 122))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 97 else 106) else (if t.val<57 then 124 else 122)) else (if t.val<60 then (if t.val<59 then 97 else 106) else (if t.val<61 then 124 else (if t.val<62 then 97 else 94)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 124 else 97) else (if t.val<66 then 94 else 109)) else (if t.val<69 then (if t.val<68 then 94 else 109) else (if t.val<70 then 94 else (if t.val<71 then 106 else 106)))))))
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
  C10.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfff00000000000000000000000000000fff (by decide) s t h
private def p11 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 96 else 96) else (if t.val<3 then 114 else 98)) else (if t.val<6 then (if t.val<5 then 114 else 98) else (if t.val<7 then 114 else (if t.val<8 then 115 else 123)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 114 else 115) else (if t.val<12 then 123 else 96)) else (if t.val<15 then (if t.val<14 then 115 else 126) else (if t.val<16 then 123 else (if t.val<17 then 96 else 115))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 126 else 123) else (if t.val<21 then 96 else 98)) else (if t.val<24 then (if t.val<23 then 126 else 126) else (if t.val<25 then 98 else (if t.val<26 then 96 else 98)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 126 else 126) else (if t.val<30 then 98 else 114)) else (if t.val<33 then (if t.val<32 then 98 else 123) else (if t.val<34 then 126 else (if t.val<35 then 115 else 96)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 114 else 98) else (if t.val<39 then 123 else 126)) else (if t.val<42 then (if t.val<41 then 115 else 96) else (if t.val<43 then 115 else (if t.val<44 then 123 else 123)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 115 else 114) else (if t.val<48 then 115 else 123)) else (if t.val<51 then (if t.val<50 then 123 else 115) else (if t.val<52 then 114 else (if t.val<53 then 126 else 123))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 98 else 114) else (if t.val<57 then 126 else 123)) else (if t.val<60 then (if t.val<59 then 98 else 114) else (if t.val<61 then 126 else (if t.val<62 then 98 else 96)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 126 else 98) else (if t.val<66 then 96 else 115)) else (if t.val<69 then (if t.val<68 then 96 else 115) else (if t.val<70 then 96 else (if t.val<71 then 114 else 114)))))))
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
  C11.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfff000000000000000000f0000000000fff (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S08R3P0017
