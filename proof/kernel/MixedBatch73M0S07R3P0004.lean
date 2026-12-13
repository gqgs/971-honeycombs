import MixedBatch73M0S07Cols
import MixedFan73T11Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S07R3P0004
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 17) else (if t.val<3 then 25 else 18)) else (if t.val<6 then (if t.val<5 then 27 else 20) else (if t.val<7 then 27 else (if t.val<8 then 28 else 34)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 30) else (if t.val<12 then 44 else 17)) else (if t.val<15 then (if t.val<14 then 30 else 36) else (if t.val<16 then 43 else (if t.val<17 then 15 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 46 else 53) else (if t.val<21 then 15 else 20)) else (if t.val<24 then (if t.val<23 then 46 else 41) else (if t.val<25 then 67 else (if t.val<26 then 17 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 36 else 51) else (if t.val<30 then 69 else 25)) else (if t.val<33 then (if t.val<32 then 18 else 44) else (if t.val<34 then 51 else (if t.val<35 then 57 else 70)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 27 else 20) else (if t.val<39 then 34 else 41)) else (if t.val<42 then (if t.val<41 then 59 else 72) else (if t.val<43 then 28 else (if t.val<44 then 34 else 53)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 59 else 60) else (if t.val<48 then 30 else 44)) else (if t.val<51 then (if t.val<50 then 43 else 57) else (if t.val<52 then 62 else (if t.val<53 then 36 else 43))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 69 else 62) else (if t.val<57 then 46 else 53)) else (if t.val<60 then (if t.val<59 then 67 else 60) else (if t.val<61 then 41 else (if t.val<62 then 67 else 72)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 51 else 69) else (if t.val<66 then 70 else 57)) else (if t.val<69 then (if t.val<68 then 70 else 59) else (if t.val<70 then 72 else (if t.val<71 then 60 else 62)))))))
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
  C0.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x20000800020040000100 (by decide) s t h
private def p1 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 17) else (if t.val<3 then 25 else 18)) else (if t.val<6 then (if t.val<5 then 27 else 20) else (if t.val<7 then 27 else (if t.val<8 then 28 else 34)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 30) else (if t.val<12 then 44 else 17)) else (if t.val<15 then (if t.val<14 then 30 else 36) else (if t.val<16 then 44 else (if t.val<17 then 15 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 46 else 34) else (if t.val<21 then 15 else 20)) else (if t.val<24 then (if t.val<23 then 46 else 46) else (if t.val<25 then 20 else (if t.val<26 then 17 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 36 else 36) else (if t.val<30 then 18 else 25)) else (if t.val<33 then (if t.val<32 then 18 else 44) else (if t.val<34 then 36 else (if t.val<35 then 30 else 17)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 27 else 20) else (if t.val<39 then 34 else 46)) else (if t.val<42 then (if t.val<41 then 28 else 15) else (if t.val<43 then 28 else (if t.val<44 then 34 else 34)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 28 else 27) else (if t.val<48 then 30 else 44)) else (if t.val<51 then (if t.val<50 then 44 else 30) else (if t.val<52 then 25 else (if t.val<53 then 36 else 44))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 18 else 25) else (if t.val<57 then 46 else 34)) else (if t.val<60 then (if t.val<59 then 20 else 27) else (if t.val<61 then 46 else (if t.val<62 then 20 else 15)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 36 else 18) else (if t.val<66 then 17 else 30)) else (if t.val<69 then (if t.val<68 then 17 else 28) else (if t.val<70 then 15 else (if t.val<71 then 27 else 25)))))))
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
  C1.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x40001000040088000200 (by decide) s t h
private def p2 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 17) else (if t.val<3 then 25 else 18)) else (if t.val<6 then (if t.val<5 then 27 else 20) else (if t.val<7 then 27 else (if t.val<8 then 28 else 34)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 30) else (if t.val<12 then 44 else 17)) else (if t.val<15 then (if t.val<14 then 30 else 36) else (if t.val<16 then 53 else (if t.val<17 then 15 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 46 else 43) else (if t.val<21 then 15 else 20)) else (if t.val<24 then (if t.val<23 then 46 else 51) else (if t.val<25 then 69 else (if t.val<26 then 17 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 36 else 41) else (if t.val<30 then 67 else 25)) else (if t.val<33 then (if t.val<32 then 18 else 44) else (if t.val<34 then 41 else (if t.val<35 then 59 else 72)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 27 else 20) else (if t.val<39 then 34 else 51)) else (if t.val<42 then (if t.val<41 then 57 else 70) else (if t.val<43 then 28 else (if t.val<44 then 34 else 43)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 57 else 62) else (if t.val<48 then 30 else 44)) else (if t.val<51 then (if t.val<50 then 53 else 59) else (if t.val<52 then 60 else (if t.val<53 then 36 else 53))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 67 else 60) else (if t.val<57 then 46 else 43)) else (if t.val<60 then (if t.val<59 then 69 else 62) else (if t.val<61 then 51 else (if t.val<62 then 69 else 70)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 41 else 67) else (if t.val<66 then 72 else 59)) else (if t.val<69 then (if t.val<68 then 72 else 57) else (if t.val<70 then 70 else (if t.val<71 then 62 else 60)))))))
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
  C2.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x80002000080100000400 (by decide) s t h
private def p3 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 70) else (if t.val<3 then 25 else 18)) else (if t.val<6 then (if t.val<5 then 60 else 67) else (if t.val<7 then 60 else (if t.val<8 then 28 else 34)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 57) else (if t.val<12 then 43 else 70)) else (if t.val<15 then (if t.val<14 then 57 else 36) else (if t.val<16 then 34 else (if t.val<17 then 15 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 41 else 43) else (if t.val<21 then 15 else 67)) else (if t.val<24 then (if t.val<23 then 41 else 36) else (if t.val<25 then 18 else (if t.val<26 then 70 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 36 else 41) else (if t.val<30 then 67 else 25)) else (if t.val<33 then (if t.val<32 then 18 else 43) else (if t.val<34 then 41 else (if t.val<35 then 28 else 15)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 60 else 67) else (if t.val<39 then 34 else 36)) else (if t.val<42 then (if t.val<41 then 57 else 70) else (if t.val<43 then 28 else (if t.val<44 then 34 else 43)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 57 else 25) else (if t.val<48 then 57 else 43)) else (if t.val<51 then (if t.val<50 then 34 else 28) else (if t.val<52 then 60 else (if t.val<53 then 36 else 34))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 67 else 60) else (if t.val<57 then 41 else 43)) else (if t.val<60 then (if t.val<59 then 18 else 25) else (if t.val<61 then 36 else (if t.val<62 then 18 else 70)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 41 else 67) else (if t.val<66 then 15 else 28)) else (if t.val<69 then (if t.val<68 then 15 else 57) else (if t.val<70 then 70 else (if t.val<71 then 25 else 60)))))))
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
  C3.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x30000c000300000001800 (by decide) s t h
private def p4 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 70) else (if t.val<3 then 25 else 18)) else (if t.val<6 then (if t.val<5 then 60 else 67) else (if t.val<7 then 60 else (if t.val<8 then 28 else 34)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 57) else (if t.val<12 then 43 else 70)) else (if t.val<15 then (if t.val<14 then 57 else 36) else (if t.val<16 then 43 else (if t.val<17 then 15 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 41 else 34) else (if t.val<21 then 15 else 67)) else (if t.val<24 then (if t.val<23 then 41 else 41) else (if t.val<25 then 67 else (if t.val<26 then 70 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 36 else 36) else (if t.val<30 then 18 else 25)) else (if t.val<33 then (if t.val<32 then 18 else 43) else (if t.val<34 then 36 else (if t.val<35 then 57 else 70)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 60 else 67) else (if t.val<39 then 34 else 41)) else (if t.val<42 then (if t.val<41 then 28 else 15) else (if t.val<43 then 28 else (if t.val<44 then 34 else 34)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 28 else 60) else (if t.val<48 then 57 else 43)) else (if t.val<51 then (if t.val<50 then 43 else 57) else (if t.val<52 then 25 else (if t.val<53 then 36 else 43))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 18 else 25) else (if t.val<57 then 41 else 34)) else (if t.val<60 then (if t.val<59 then 67 else 60) else (if t.val<61 then 41 else (if t.val<62 then 67 else 15)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 36 else 18) else (if t.val<66 then 70 else 57)) else (if t.val<69 then (if t.val<68 then 70 else 28) else (if t.val<70 then 15 else (if t.val<71 then 60 else 25)))))))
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
  C4.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x400010000400000002000 (by decide) s t h
private def p5 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 70) else (if t.val<3 then 25 else 18)) else (if t.val<6 then (if t.val<5 then 60 else 67) else (if t.val<7 then 60 else (if t.val<8 then 28 else 34)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 57) else (if t.val<12 then 43 else 70)) else (if t.val<15 then (if t.val<14 then 57 else 36) else (if t.val<16 then 44 else (if t.val<17 then 15 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 41 else 53) else (if t.val<21 then 15 else 67)) else (if t.val<24 then (if t.val<23 then 41 else 46) else (if t.val<25 then 20 else (if t.val<26 then 70 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 36 else 51) else (if t.val<30 then 69 else 25)) else (if t.val<33 then (if t.val<32 then 18 else 43) else (if t.val<34 then 51 else (if t.val<35 then 30 else 17)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 60 else 67) else (if t.val<39 then 34 else 46)) else (if t.val<42 then (if t.val<41 then 59 else 72) else (if t.val<43 then 28 else (if t.val<44 then 34 else 53)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 59 else 27) else (if t.val<48 then 57 else 43)) else (if t.val<51 then (if t.val<50 then 44 else 30) else (if t.val<52 then 62 else (if t.val<53 then 36 else 44))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 69 else 62) else (if t.val<57 then 41 else 53)) else (if t.val<60 then (if t.val<59 then 20 else 27) else (if t.val<61 then 46 else (if t.val<62 then 20 else 72)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 51 else 69) else (if t.val<66 then 17 else 30)) else (if t.val<69 then (if t.val<68 then 17 else 59) else (if t.val<70 then 72 else (if t.val<71 then 27 else 62)))))))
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
  C5.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x800020000800000004000 (by decide) s t h
private def p6 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 70) else (if t.val<3 then 25 else 18)) else (if t.val<6 then (if t.val<5 then 60 else 67) else (if t.val<7 then 60 else (if t.val<8 then 28 else 34)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 57) else (if t.val<12 then 43 else 70)) else (if t.val<15 then (if t.val<14 then 57 else 36) else (if t.val<16 then 53 else (if t.val<17 then 15 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 41 else 44) else (if t.val<21 then 15 else 67)) else (if t.val<24 then (if t.val<23 then 41 else 51) else (if t.val<25 then 69 else (if t.val<26 then 70 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 36 else 46) else (if t.val<30 then 20 else 25)) else (if t.val<33 then (if t.val<32 then 18 else 43) else (if t.val<34 then 46 else (if t.val<35 then 59 else 72)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 60 else 67) else (if t.val<39 then 34 else 51)) else (if t.val<42 then (if t.val<41 then 30 else 17) else (if t.val<43 then 28 else (if t.val<44 then 34 else 44)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 30 else 62) else (if t.val<48 then 57 else 43)) else (if t.val<51 then (if t.val<50 then 53 else 59) else (if t.val<52 then 27 else (if t.val<53 then 36 else 53))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 20 else 27) else (if t.val<57 then 41 else 44)) else (if t.val<60 then (if t.val<59 then 69 else 62) else (if t.val<61 then 51 else (if t.val<62 then 69 else 17)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 46 else 20) else (if t.val<66 then 72 else 59)) else (if t.val<69 then (if t.val<68 then 72 else 30) else (if t.val<70 then 17 else (if t.val<71 then 62 else 27)))))))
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
  C6.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1000040001000000008000 (by decide) s t h
private def p7 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 72) else (if t.val<3 then 25 else 18)) else (if t.val<6 then (if t.val<5 then 62 else 69) else (if t.val<7 then 62 else (if t.val<8 then 28 else 34)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 59) else (if t.val<12 then 53 else 72)) else (if t.val<15 then (if t.val<14 then 59 else 36) else (if t.val<16 then 34 else (if t.val<17 then 15 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 51 else 53) else (if t.val<21 then 15 else 69)) else (if t.val<24 then (if t.val<23 then 51 else 36) else (if t.val<25 then 18 else (if t.val<26 then 72 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 36 else 51) else (if t.val<30 then 69 else 25)) else (if t.val<33 then (if t.val<32 then 18 else 53) else (if t.val<34 then 51 else (if t.val<35 then 28 else 15)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 62 else 69) else (if t.val<39 then 34 else 36)) else (if t.val<42 then (if t.val<41 then 59 else 72) else (if t.val<43 then 28 else (if t.val<44 then 34 else 53)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 59 else 25) else (if t.val<48 then 59 else 53)) else (if t.val<51 then (if t.val<50 then 34 else 28) else (if t.val<52 then 62 else (if t.val<53 then 36 else 34))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 69 else 62) else (if t.val<57 then 51 else 53)) else (if t.val<60 then (if t.val<59 then 18 else 25) else (if t.val<61 then 36 else (if t.val<62 then 18 else 72)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 51 else 69) else (if t.val<66 then 15 else 28)) else (if t.val<69 then (if t.val<68 then 15 else 59) else (if t.val<70 then 72 else (if t.val<71 then 25 else 62)))))))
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
  C7.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x2000080002000000010000 (by decide) s t h
private def p8 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 72) else (if t.val<3 then 25 else 18)) else (if t.val<6 then (if t.val<5 then 62 else 69) else (if t.val<7 then 62 else (if t.val<8 then 28 else 34)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 59) else (if t.val<12 then 53 else 72)) else (if t.val<15 then (if t.val<14 then 59 else 36) else (if t.val<16 then 43 else (if t.val<17 then 15 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 51 else 44) else (if t.val<21 then 15 else 69)) else (if t.val<24 then (if t.val<23 then 51 else 41) else (if t.val<25 then 67 else (if t.val<26 then 72 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 36 else 46) else (if t.val<30 then 20 else 25)) else (if t.val<33 then (if t.val<32 then 18 else 53) else (if t.val<34 then 46 else (if t.val<35 then 57 else 70)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 62 else 69) else (if t.val<39 then 34 else 41)) else (if t.val<42 then (if t.val<41 then 30 else 17) else (if t.val<43 then 28 else (if t.val<44 then 34 else 44)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 30 else 60) else (if t.val<48 then 59 else 53)) else (if t.val<51 then (if t.val<50 then 43 else 57) else (if t.val<52 then 27 else (if t.val<53 then 36 else 43))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 20 else 27) else (if t.val<57 then 51 else 44)) else (if t.val<60 then (if t.val<59 then 67 else 60) else (if t.val<61 then 41 else (if t.val<62 then 67 else 17)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 46 else 20) else (if t.val<66 then 70 else 57)) else (if t.val<69 then (if t.val<68 then 70 else 30) else (if t.val<70 then 17 else (if t.val<71 then 60 else 27)))))))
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
  C8.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x4000100004000000020000 (by decide) s t h
private def p9 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 72) else (if t.val<3 then 25 else 18)) else (if t.val<6 then (if t.val<5 then 62 else 69) else (if t.val<7 then 62 else (if t.val<8 then 28 else 34)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 59) else (if t.val<12 then 53 else 72)) else (if t.val<15 then (if t.val<14 then 59 else 36) else (if t.val<16 then 44 else (if t.val<17 then 15 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 51 else 43) else (if t.val<21 then 15 else 69)) else (if t.val<24 then (if t.val<23 then 51 else 46) else (if t.val<25 then 20 else (if t.val<26 then 72 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 36 else 41) else (if t.val<30 then 67 else 25)) else (if t.val<33 then (if t.val<32 then 18 else 53) else (if t.val<34 then 41 else (if t.val<35 then 30 else 17)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 62 else 69) else (if t.val<39 then 34 else 46)) else (if t.val<42 then (if t.val<41 then 57 else 70) else (if t.val<43 then 28 else (if t.val<44 then 34 else 43)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 57 else 27) else (if t.val<48 then 59 else 53)) else (if t.val<51 then (if t.val<50 then 44 else 30) else (if t.val<52 then 60 else (if t.val<53 then 36 else 44))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 67 else 60) else (if t.val<57 then 51 else 43)) else (if t.val<60 then (if t.val<59 then 20 else 27) else (if t.val<61 then 46 else (if t.val<62 then 20 else 70)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 41 else 67) else (if t.val<66 then 17 else 30)) else (if t.val<69 then (if t.val<68 then 17 else 57) else (if t.val<70 then 70 else (if t.val<71 then 27 else 60)))))))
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
  C9.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x8000200008000000040000 (by decide) s t h
private def p10 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 72) else (if t.val<3 then 25 else 18)) else (if t.val<6 then (if t.val<5 then 62 else 69) else (if t.val<7 then 62 else (if t.val<8 then 28 else 34)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 59) else (if t.val<12 then 53 else 72)) else (if t.val<15 then (if t.val<14 then 59 else 36) else (if t.val<16 then 53 else (if t.val<17 then 15 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 51 else 34) else (if t.val<21 then 15 else 69)) else (if t.val<24 then (if t.val<23 then 51 else 51) else (if t.val<25 then 69 else (if t.val<26 then 72 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 36 else 36) else (if t.val<30 then 18 else 25)) else (if t.val<33 then (if t.val<32 then 18 else 53) else (if t.val<34 then 36 else (if t.val<35 then 59 else 72)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 62 else 69) else (if t.val<39 then 34 else 51)) else (if t.val<42 then (if t.val<41 then 28 else 15) else (if t.val<43 then 28 else (if t.val<44 then 34 else 34)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 28 else 62) else (if t.val<48 then 59 else 53)) else (if t.val<51 then (if t.val<50 then 53 else 59) else (if t.val<52 then 25 else (if t.val<53 then 36 else 53))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 18 else 25) else (if t.val<57 then 51 else 34)) else (if t.val<60 then (if t.val<59 then 69 else 62) else (if t.val<61 then 51 else (if t.val<62 then 69 else 15)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 36 else 18) else (if t.val<66 then 72 else 59)) else (if t.val<69 then (if t.val<68 then 72 else 28) else (if t.val<70 then 15 else (if t.val<71 then 62 else 25)))))))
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
  C10.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x10000400010000000080000 (by decide) s t h
private def p11 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 17 else 17) else (if t.val<3 then 27 else 20)) else (if t.val<6 then (if t.val<5 then 27 else 20) else (if t.val<7 then 27 else (if t.val<8 then 30 else 44)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 27 else 30) else (if t.val<12 then 44 else 17)) else (if t.val<15 then (if t.val<14 then 30 else 46) else (if t.val<16 then 44 else (if t.val<17 then 17 else 30))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 46 else 44) else (if t.val<21 then 17 else 20)) else (if t.val<24 then (if t.val<23 then 46 else 46) else (if t.val<25 then 20 else (if t.val<26 then 17 else 20)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 46 else 46) else (if t.val<30 then 20 else 27)) else (if t.val<33 then (if t.val<32 then 20 else 44) else (if t.val<34 then 46 else (if t.val<35 then 30 else 17)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 27 else 20) else (if t.val<39 then 44 else 46)) else (if t.val<42 then (if t.val<41 then 30 else 17) else (if t.val<43 then 30 else (if t.val<44 then 44 else 44)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 30 else 27) else (if t.val<48 then 30 else 44)) else (if t.val<51 then (if t.val<50 then 44 else 30) else (if t.val<52 then 27 else (if t.val<53 then 46 else 44))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 20 else 27) else (if t.val<57 then 46 else 44)) else (if t.val<60 then (if t.val<59 then 20 else 27) else (if t.val<61 then 46 else (if t.val<62 then 20 else 17)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 46 else 20) else (if t.val<66 then 17 else 30)) else (if t.val<69 then (if t.val<68 then 17 else 30) else (if t.val<70 then 17 else (if t.val<71 then 27 else 27)))))))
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
  C11.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x800020004202100021 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S07R3P0004
