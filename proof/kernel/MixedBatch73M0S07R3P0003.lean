import MixedBatch73M0S07Cols
import MixedFan73T11Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S07R3P0003
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 16 else 16) else (if t.val<3 then 26 else 13)) else (if t.val<6 then (if t.val<5 then 26 else 13) else (if t.val<7 then 26 else (if t.val<8 then 23 else 7)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 26 else 23) else (if t.val<12 then 7 else 16)) else (if t.val<15 then (if t.val<14 then 23 else 9) else (if t.val<16 then 7 else (if t.val<17 then 16 else 23))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 9 else 7) else (if t.val<21 then 16 else 13)) else (if t.val<24 then (if t.val<23 then 9 else 9) else (if t.val<25 then 13 else (if t.val<26 then 16 else 13)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 9 else 9) else (if t.val<30 then 13 else 26)) else (if t.val<33 then (if t.val<32 then 13 else 7) else (if t.val<34 then 9 else (if t.val<35 then 23 else 16)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 26 else 13) else (if t.val<39 then 7 else 9)) else (if t.val<42 then (if t.val<41 then 23 else 16) else (if t.val<43 then 23 else (if t.val<44 then 7 else 7)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 23 else 26) else (if t.val<48 then 23 else 7)) else (if t.val<51 then (if t.val<50 then 7 else 23) else (if t.val<52 then 26 else (if t.val<53 then 9 else 7))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 13 else 26) else (if t.val<57 then 9 else 7)) else (if t.val<60 then (if t.val<59 then 13 else 26) else (if t.val<61 then 9 else (if t.val<62 then 13 else 16)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 9 else 13) else (if t.val<66 then 16 else 23)) else (if t.val<69 then (if t.val<68 then 16 else 23) else (if t.val<70 then 16 else (if t.val<71 then 26 else 26)))))))
def C0 : Image (b:=true) MixedVertex73M0S07.base 3 where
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
def slot0 (s : Fin 88) (t : Fin 72) (h : p0 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C0.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x7f0007f (by decide) s t h
private def p1 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 16 else 73) else (if t.val<3 then 26 else 13)) else (if t.val<6 then (if t.val<5 then 63 else 76) else (if t.val<7 then 63 else (if t.val<8 then 23 else 7)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 26 else 65) else (if t.val<12 then 82 else 73)) else (if t.val<15 then (if t.val<14 then 65 else 9) else (if t.val<16 then 7 else (if t.val<17 then 16 else 23))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 79 else 82) else (if t.val<21 then 16 else 76)) else (if t.val<24 then (if t.val<23 then 79 else 9) else (if t.val<25 then 13 else (if t.val<26 then 73 else 13)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 9 else 79) else (if t.val<30 then 76 else 26)) else (if t.val<33 then (if t.val<32 then 13 else 82) else (if t.val<34 then 79 else (if t.val<35 then 23 else 16)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 63 else 76) else (if t.val<39 then 7 else 9)) else (if t.val<42 then (if t.val<41 then 65 else 73) else (if t.val<43 then 23 else (if t.val<44 then 7 else 82)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 65 else 26) else (if t.val<48 then 65 else 82)) else (if t.val<51 then (if t.val<50 then 7 else 23) else (if t.val<52 then 63 else (if t.val<53 then 9 else 7))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 76 else 63) else (if t.val<57 then 79 else 82)) else (if t.val<60 then (if t.val<59 then 13 else 26) else (if t.val<61 then 9 else (if t.val<62 then 13 else 73)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 79 else 76) else (if t.val<66 then 16 else 23)) else (if t.val<69 then (if t.val<68 then 16 else 65) else (if t.val<70 then 73 else (if t.val<71 then 26 else 63)))))))
def C1 : Image (b:=true) MixedVertex73M0S07.base 3 where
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
def slot1 (s : Fin 88) (t : Fin 72) (h : p1 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C1.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xf800 (by decide) s t h
private def p2 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 16 else 71) else (if t.val<3 then 26 else 13)) else (if t.val<6 then (if t.val<5 then 61 else 74) else (if t.val<7 then 61 else (if t.val<8 then 23 else 7)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 26 else 64) else (if t.val<12 then 80 else 71)) else (if t.val<15 then (if t.val<14 then 64 else 9) else (if t.val<16 then 7 else (if t.val<17 then 16 else 23))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 78 else 80) else (if t.val<21 then 16 else 74)) else (if t.val<24 then (if t.val<23 then 78 else 9) else (if t.val<25 then 13 else (if t.val<26 then 71 else 13)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 9 else 78) else (if t.val<30 then 74 else 26)) else (if t.val<33 then (if t.val<32 then 13 else 80) else (if t.val<34 then 78 else (if t.val<35 then 23 else 16)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 61 else 74) else (if t.val<39 then 7 else 9)) else (if t.val<42 then (if t.val<41 then 64 else 71) else (if t.val<43 then 23 else (if t.val<44 then 7 else 80)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 64 else 26) else (if t.val<48 then 64 else 80)) else (if t.val<51 then (if t.val<50 then 7 else 23) else (if t.val<52 then 61 else (if t.val<53 then 9 else 7))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 74 else 61) else (if t.val<57 then 78 else 80)) else (if t.val<60 then (if t.val<59 then 13 else 26) else (if t.val<61 then 9 else (if t.val<62 then 13 else 71)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 78 else 74) else (if t.val<66 then 16 else 23)) else (if t.val<69 then (if t.val<68 then 16 else 64) else (if t.val<70 then 71 else (if t.val<71 then 26 else 61)))))))
def C2 : Image (b:=true) MixedVertex73M0S07.base 3 where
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
def slot2 (s : Fin 88) (t : Fin 72) (h : p2 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C2.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xf0000 (by decide) s t h
private def p3 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 16 else 16) else (if t.val<3 then 26 else 13)) else (if t.val<6 then (if t.val<5 then 26 else 13) else (if t.val<7 then 26 else (if t.val<8 then 23 else 7)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 26 else 23) else (if t.val<12 then 7 else 16)) else (if t.val<15 then (if t.val<14 then 23 else 9) else (if t.val<16 then 82 else (if t.val<17 then 16 else 23))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 9 else 82) else (if t.val<21 then 16 else 13)) else (if t.val<24 then (if t.val<23 then 9 else 79) else (if t.val<25 then 76 else (if t.val<26 then 16 else 13)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 9 else 79) else (if t.val<30 then 76 else 26)) else (if t.val<33 then (if t.val<32 then 13 else 7) else (if t.val<34 then 79 else (if t.val<35 then 65 else 73)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 26 else 13) else (if t.val<39 then 7 else 79)) else (if t.val<42 then (if t.val<41 then 65 else 73) else (if t.val<43 then 23 else (if t.val<44 then 7 else 82)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 65 else 63) else (if t.val<48 then 23 else 7)) else (if t.val<51 then (if t.val<50 then 82 else 65) else (if t.val<52 then 63 else (if t.val<53 then 9 else 82))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 76 else 63) else (if t.val<57 then 9 else 82)) else (if t.val<60 then (if t.val<59 then 76 else 63) else (if t.val<61 then 79 else (if t.val<62 then 76 else 73)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 79 else 76) else (if t.val<66 then 73 else 65)) else (if t.val<69 then (if t.val<68 then 73 else 65) else (if t.val<70 then 73 else (if t.val<71 then 63 else 63)))))))
def C3 : Image (b:=true) MixedVertex73M0S07.base 3 where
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
def slot3 (s : Fin 88) (t : Fin 72) (h : p3 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C3.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x3e0000000000000 (by decide) s t h
private def p4 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 16 else 73) else (if t.val<3 then 26 else 13)) else (if t.val<6 then (if t.val<5 then 63 else 76) else (if t.val<7 then 63 else (if t.val<8 then 23 else 7)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 26 else 65) else (if t.val<12 then 82 else 73)) else (if t.val<15 then (if t.val<14 then 65 else 9) else (if t.val<16 then 82 else (if t.val<17 then 16 else 23))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 79 else 7) else (if t.val<21 then 16 else 76)) else (if t.val<24 then (if t.val<23 then 79 else 79) else (if t.val<25 then 76 else (if t.val<26 then 73 else 13)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 9 else 9) else (if t.val<30 then 13 else 26)) else (if t.val<33 then (if t.val<32 then 13 else 82) else (if t.val<34 then 9 else (if t.val<35 then 65 else 73)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 63 else 76) else (if t.val<39 then 7 else 79)) else (if t.val<42 then (if t.val<41 then 23 else 16) else (if t.val<43 then 23 else (if t.val<44 then 7 else 7)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 23 else 63) else (if t.val<48 then 65 else 82)) else (if t.val<51 then (if t.val<50 then 82 else 65) else (if t.val<52 then 26 else (if t.val<53 then 9 else 82))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 13 else 26) else (if t.val<57 then 79 else 7)) else (if t.val<60 then (if t.val<59 then 76 else 63) else (if t.val<61 then 79 else (if t.val<62 then 76 else 16)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 9 else 13) else (if t.val<66 then 73 else 65)) else (if t.val<69 then (if t.val<68 then 73 else 23) else (if t.val<70 then 16 else (if t.val<71 then 63 else 26)))))))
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
  C4.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x7c000000000000000 (by decide) s t h
private def p5 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 16 else 16) else (if t.val<3 then 26 else 13)) else (if t.val<6 then (if t.val<5 then 26 else 13) else (if t.val<7 then 26 else (if t.val<8 then 23 else 7)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 26 else 23) else (if t.val<12 then 7 else 16)) else (if t.val<15 then (if t.val<14 then 23 else 9) else (if t.val<16 then 80 else (if t.val<17 then 16 else 23))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 9 else 80) else (if t.val<21 then 16 else 13)) else (if t.val<24 then (if t.val<23 then 9 else 78) else (if t.val<25 then 74 else (if t.val<26 then 16 else 13)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 9 else 78) else (if t.val<30 then 74 else 26)) else (if t.val<33 then (if t.val<32 then 13 else 7) else (if t.val<34 then 78 else (if t.val<35 then 64 else 71)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 26 else 13) else (if t.val<39 then 7 else 78)) else (if t.val<42 then (if t.val<41 then 64 else 71) else (if t.val<43 then 23 else (if t.val<44 then 7 else 80)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 64 else 61) else (if t.val<48 then 23 else 7)) else (if t.val<51 then (if t.val<50 then 80 else 64) else (if t.val<52 then 61 else (if t.val<53 then 9 else 80))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 74 else 61) else (if t.val<57 then 9 else 80)) else (if t.val<60 then (if t.val<59 then 74 else 61) else (if t.val<61 then 78 else (if t.val<62 then 74 else 71)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 78 else 74) else (if t.val<66 then 71 else 64)) else (if t.val<69 then (if t.val<68 then 71 else 64) else (if t.val<70 then 71 else (if t.val<71 then 61 else 61)))))))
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
  C5.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xf800000000000000000 (by decide) s t h
private def p6 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 16 else 71) else (if t.val<3 then 26 else 13)) else (if t.val<6 then (if t.val<5 then 61 else 74) else (if t.val<7 then 61 else (if t.val<8 then 23 else 7)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 26 else 64) else (if t.val<12 then 80 else 71)) else (if t.val<15 then (if t.val<14 then 64 else 9) else (if t.val<16 then 80 else (if t.val<17 then 16 else 23))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 78 else 7) else (if t.val<21 then 16 else 74)) else (if t.val<24 then (if t.val<23 then 78 else 78) else (if t.val<25 then 74 else (if t.val<26 then 71 else 13)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 9 else 9) else (if t.val<30 then 13 else 26)) else (if t.val<33 then (if t.val<32 then 13 else 80) else (if t.val<34 then 9 else (if t.val<35 then 64 else 71)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 61 else 74) else (if t.val<39 then 7 else 78)) else (if t.val<42 then (if t.val<41 then 23 else 16) else (if t.val<43 then 23 else (if t.val<44 then 7 else 7)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 23 else 61) else (if t.val<48 then 64 else 80)) else (if t.val<51 then (if t.val<50 then 80 else 64) else (if t.val<52 then 26 else (if t.val<53 then 9 else 80))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 13 else 26) else (if t.val<57 then 78 else 7)) else (if t.val<60 then (if t.val<59 then 74 else 61) else (if t.val<61 then 78 else (if t.val<62 then 74 else 16)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 9 else 13) else (if t.val<66 then 71 else 64)) else (if t.val<69 then (if t.val<68 then 71 else 23) else (if t.val<70 then 16 else (if t.val<71 then 61 else 26)))))))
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
  C6.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1e000000000000000000000 (by decide) s t h
private def p7 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 15) else (if t.val<3 then 25 else 18)) else (if t.val<6 then (if t.val<5 then 25 else 18) else (if t.val<7 then 25 else (if t.val<8 then 28 else 34)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 28) else (if t.val<12 then 34 else 15)) else (if t.val<15 then (if t.val<14 then 28 else 36) else (if t.val<16 then 34 else (if t.val<17 then 15 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 36 else 34) else (if t.val<21 then 15 else 18)) else (if t.val<24 then (if t.val<23 then 36 else 36) else (if t.val<25 then 18 else (if t.val<26 then 15 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 36 else 36) else (if t.val<30 then 18 else 25)) else (if t.val<33 then (if t.val<32 then 18 else 34) else (if t.val<34 then 36 else (if t.val<35 then 28 else 15)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 25 else 18) else (if t.val<39 then 34 else 36)) else (if t.val<42 then (if t.val<41 then 28 else 15) else (if t.val<43 then 28 else (if t.val<44 then 34 else 34)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 28 else 25) else (if t.val<48 then 28 else 34)) else (if t.val<51 then (if t.val<50 then 34 else 28) else (if t.val<52 then 25 else (if t.val<53 then 36 else 34))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 18 else 25) else (if t.val<57 then 36 else 34)) else (if t.val<60 then (if t.val<59 then 18 else 25) else (if t.val<61 then 36 else (if t.val<62 then 18 else 15)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 36 else 18) else (if t.val<66 then 15 else 28)) else (if t.val<69 then (if t.val<68 then 15 else 28) else (if t.val<70 then 15 else (if t.val<71 then 25 else 25)))))))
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
  C7.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1800060004602300023 (by decide) s t h
private def p8 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 15) else (if t.val<3 then 25 else 18)) else (if t.val<6 then (if t.val<5 then 25 else 18) else (if t.val<7 then 25 else (if t.val<8 then 28 else 34)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 28) else (if t.val<12 then 34 else 15)) else (if t.val<15 then (if t.val<14 then 28 else 36) else (if t.val<16 then 43 else (if t.val<17 then 15 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 36 else 43) else (if t.val<21 then 15 else 18)) else (if t.val<24 then (if t.val<23 then 36 else 41) else (if t.val<25 then 67 else (if t.val<26 then 15 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 36 else 41) else (if t.val<30 then 67 else 25)) else (if t.val<33 then (if t.val<32 then 18 else 34) else (if t.val<34 then 41 else (if t.val<35 then 57 else 70)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 25 else 18) else (if t.val<39 then 34 else 41)) else (if t.val<42 then (if t.val<41 then 57 else 70) else (if t.val<43 then 28 else (if t.val<44 then 34 else 43)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 57 else 60) else (if t.val<48 then 28 else 34)) else (if t.val<51 then (if t.val<50 then 43 else 57) else (if t.val<52 then 60 else (if t.val<53 then 36 else 43))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 67 else 60) else (if t.val<57 then 36 else 43)) else (if t.val<60 then (if t.val<59 then 67 else 60) else (if t.val<61 then 41 else (if t.val<62 then 67 else 70)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 41 else 67) else (if t.val<66 then 70 else 57)) else (if t.val<69 then (if t.val<68 then 70 else 57) else (if t.val<70 then 70 else (if t.val<71 then 60 else 60)))))))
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
  C8.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x2000080000800400004 (by decide) s t h
private def p9 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 15) else (if t.val<3 then 25 else 18)) else (if t.val<6 then (if t.val<5 then 25 else 18) else (if t.val<7 then 25 else (if t.val<8 then 28 else 34)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 28) else (if t.val<12 then 34 else 15)) else (if t.val<15 then (if t.val<14 then 28 else 36) else (if t.val<16 then 44 else (if t.val<17 then 15 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 36 else 44) else (if t.val<21 then 15 else 18)) else (if t.val<24 then (if t.val<23 then 36 else 46) else (if t.val<25 then 20 else (if t.val<26 then 15 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 36 else 46) else (if t.val<30 then 20 else 25)) else (if t.val<33 then (if t.val<32 then 18 else 34) else (if t.val<34 then 46 else (if t.val<35 then 30 else 17)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 25 else 18) else (if t.val<39 then 34 else 46)) else (if t.val<42 then (if t.val<41 then 30 else 17) else (if t.val<43 then 28 else (if t.val<44 then 34 else 44)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 30 else 27) else (if t.val<48 then 28 else 34)) else (if t.val<51 then (if t.val<50 then 44 else 30) else (if t.val<52 then 27 else (if t.val<53 then 36 else 44))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 20 else 27) else (if t.val<57 then 36 else 44)) else (if t.val<60 then (if t.val<59 then 20 else 27) else (if t.val<61 then 46 else (if t.val<62 then 20 else 17)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 46 else 20) else (if t.val<66 then 17 else 30)) else (if t.val<69 then (if t.val<68 then 17 else 30) else (if t.val<70 then 17 else (if t.val<71 then 27 else 27)))))))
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
  C9.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x4000100009004800048 (by decide) s t h
private def p10 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 15) else (if t.val<3 then 25 else 18)) else (if t.val<6 then (if t.val<5 then 25 else 18) else (if t.val<7 then 25 else (if t.val<8 then 28 else 34)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 28) else (if t.val<12 then 34 else 15)) else (if t.val<15 then (if t.val<14 then 28 else 36) else (if t.val<16 then 53 else (if t.val<17 then 15 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 36 else 53) else (if t.val<21 then 15 else 18)) else (if t.val<24 then (if t.val<23 then 36 else 51) else (if t.val<25 then 69 else (if t.val<26 then 15 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 36 else 51) else (if t.val<30 then 69 else 25)) else (if t.val<33 then (if t.val<32 then 18 else 34) else (if t.val<34 then 51 else (if t.val<35 then 59 else 72)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 25 else 18) else (if t.val<39 then 34 else 51)) else (if t.val<42 then (if t.val<41 then 59 else 72) else (if t.val<43 then 28 else (if t.val<44 then 34 else 53)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 59 else 62) else (if t.val<48 then 28 else 34)) else (if t.val<51 then (if t.val<50 then 53 else 59) else (if t.val<52 then 62 else (if t.val<53 then 36 else 53))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 69 else 62) else (if t.val<57 then 36 else 53)) else (if t.val<60 then (if t.val<59 then 69 else 62) else (if t.val<61 then 51 else (if t.val<62 then 69 else 72)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 51 else 69) else (if t.val<66 then 72 else 59)) else (if t.val<69 then (if t.val<68 then 72 else 59) else (if t.val<70 then 72 else (if t.val<71 then 62 else 62)))))))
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
  C10.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x8000200002001000010 (by decide) s t h
private def p11 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 17) else (if t.val<3 then 25 else 18)) else (if t.val<6 then (if t.val<5 then 27 else 20) else (if t.val<7 then 27 else (if t.val<8 then 28 else 34)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 30) else (if t.val<12 then 44 else 17)) else (if t.val<15 then (if t.val<14 then 30 else 36) else (if t.val<16 then 34 else (if t.val<17 then 15 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 46 else 44) else (if t.val<21 then 15 else 20)) else (if t.val<24 then (if t.val<23 then 46 else 36) else (if t.val<25 then 18 else (if t.val<26 then 17 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 36 else 46) else (if t.val<30 then 20 else 25)) else (if t.val<33 then (if t.val<32 then 18 else 44) else (if t.val<34 then 46 else (if t.val<35 then 28 else 15)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 27 else 20) else (if t.val<39 then 34 else 36)) else (if t.val<42 then (if t.val<41 then 30 else 17) else (if t.val<43 then 28 else (if t.val<44 then 34 else 44)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 30 else 25) else (if t.val<48 then 30 else 44)) else (if t.val<51 then (if t.val<50 then 34 else 28) else (if t.val<52 then 27 else (if t.val<53 then 36 else 34))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 20 else 27) else (if t.val<57 then 46 else 44)) else (if t.val<60 then (if t.val<59 then 18 else 25) else (if t.val<61 then 36 else (if t.val<62 then 18 else 17)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 46 else 20) else (if t.val<66 then 15 else 28)) else (if t.val<69 then (if t.val<68 then 15 else 30) else (if t.val<70 then 17 else (if t.val<71 then 25 else 27)))))))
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
  C11.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x10000400010030000080 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S07R3P0003
