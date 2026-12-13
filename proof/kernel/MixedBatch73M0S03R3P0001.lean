import MixedBatch73M0S03Cols
import MixedFan73T10Sep
import MixedFan73T11Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S03R3P0001
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 72) : Fin 44 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 15) else (if t.val<3 then 25 else 18)) else (if t.val<6 then (if t.val<5 then 25 else 18) else (if t.val<7 then 25 else (if t.val<8 then 28 else 34)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 28) else (if t.val<12 then 34 else 15)) else (if t.val<15 then (if t.val<14 then 28 else 36) else (if t.val<16 then 43 else (if t.val<17 then 15 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 36 else 43) else (if t.val<21 then 15 else 18)) else (if t.val<24 then (if t.val<23 then 36 else 41) else (if t.val<25 then 20 else (if t.val<26 then 15 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 36 else 41) else (if t.val<30 then 20 else 25)) else (if t.val<33 then (if t.val<32 then 18 else 34) else (if t.val<34 then 41 else (if t.val<35 then 30 else 17)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 25 else 18) else (if t.val<39 then 34 else 41)) else (if t.val<42 then (if t.val<41 then 30 else 17) else (if t.val<43 then 28 else (if t.val<44 then 34 else 43)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 30 else 27) else (if t.val<48 then 28 else 34)) else (if t.val<51 then (if t.val<50 then 43 else 30) else (if t.val<52 then 27 else (if t.val<53 then 36 else 43))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 20 else 27) else (if t.val<57 then 36 else 43)) else (if t.val<60 then (if t.val<59 then 20 else 27) else (if t.val<61 then 41 else (if t.val<62 then 20 else 17)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 41 else 20) else (if t.val<66 then 17 else 30)) else (if t.val<69 then (if t.val<68 then 17 else 30) else (if t.val<70 then 17 else (if t.val<71 then 27 else 27)))))))
def C0 : Image (b:=true) MixedVertex73M0S03.base 3 where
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
    Entry 8 MixedBatch73M0S03Cols.rows s 3 true :=
  C0.entry 8 MixedBatch73M0S03Cols.cols MixedBatch73M0S03Cols.distinct 0x22 (by decide) s t h
private def p1 (t : Fin 72) : Fin 44 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 17) else (if t.val<3 then 25 else 18)) else (if t.val<6 then (if t.val<5 then 27 else 20) else (if t.val<7 then 27 else (if t.val<8 then 28 else 34)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 30) else (if t.val<12 then 43 else 17)) else (if t.val<15 then (if t.val<14 then 30 else 36) else (if t.val<16 then 34 else (if t.val<17 then 15 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 41 else 43) else (if t.val<21 then 15 else 20)) else (if t.val<24 then (if t.val<23 then 41 else 36) else (if t.val<25 then 18 else (if t.val<26 then 17 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 36 else 41) else (if t.val<30 then 20 else 25)) else (if t.val<33 then (if t.val<32 then 18 else 43) else (if t.val<34 then 41 else (if t.val<35 then 28 else 15)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 27 else 20) else (if t.val<39 then 34 else 36)) else (if t.val<42 then (if t.val<41 then 30 else 17) else (if t.val<43 then 28 else (if t.val<44 then 34 else 43)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 30 else 25) else (if t.val<48 then 30 else 43)) else (if t.val<51 then (if t.val<50 then 34 else 28) else (if t.val<52 then 27 else (if t.val<53 then 36 else 34))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 20 else 27) else (if t.val<57 then 41 else 43)) else (if t.val<60 then (if t.val<59 then 18 else 25) else (if t.val<61 then 36 else (if t.val<62 then 18 else 17)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 41 else 20) else (if t.val<66 then 15 else 28)) else (if t.val<69 then (if t.val<68 then 15 else 30) else (if t.val<70 then 17 else (if t.val<71 then 25 else 27)))))))
def C1 : Image (b:=true) MixedVertex73M0S03.base 3 where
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
    Entry 8 MixedBatch73M0S03Cols.rows s 3 true :=
  C1.entry 8 MixedBatch73M0S03Cols.cols MixedBatch73M0S03Cols.distinct 0x44 (by decide) s t h
private def p2 (t : Fin 72) : Fin 44 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 15 else 17) else (if t.val<3 then 25 else 18)) else (if t.val<6 then (if t.val<5 then 27 else 20) else (if t.val<7 then 27 else (if t.val<8 then 28 else 34)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 25 else 30) else (if t.val<12 then 43 else 17)) else (if t.val<15 then (if t.val<14 then 30 else 36) else (if t.val<16 then 43 else (if t.val<17 then 15 else 28))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 41 else 34) else (if t.val<21 then 15 else 20)) else (if t.val<24 then (if t.val<23 then 41 else 41) else (if t.val<25 then 20 else (if t.val<26 then 17 else 18)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 36 else 36) else (if t.val<30 then 18 else 25)) else (if t.val<33 then (if t.val<32 then 18 else 43) else (if t.val<34 then 36 else (if t.val<35 then 30 else 17)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 27 else 20) else (if t.val<39 then 34 else 41)) else (if t.val<42 then (if t.val<41 then 28 else 15) else (if t.val<43 then 28 else (if t.val<44 then 34 else 34)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 28 else 27) else (if t.val<48 then 30 else 43)) else (if t.val<51 then (if t.val<50 then 43 else 30) else (if t.val<52 then 25 else (if t.val<53 then 36 else 43))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 18 else 25) else (if t.val<57 then 41 else 34)) else (if t.val<60 then (if t.val<59 then 20 else 27) else (if t.val<61 then 41 else (if t.val<62 then 20 else 15)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 36 else 18) else (if t.val<66 then 17 else 30)) else (if t.val<69 then (if t.val<68 then 17 else 28) else (if t.val<70 then 15 else (if t.val<71 then 27 else 25)))))))
def C2 : Image (b:=true) MixedVertex73M0S03.base 3 where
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
def slot2 (s : Fin 44) (t : Fin 72) (h : p2 t=s) :
    Entry 8 MixedBatch73M0S03Cols.rows s 3 true :=
  C2.entry 8 MixedBatch73M0S03Cols.cols MixedBatch73M0S03Cols.distinct 0x88 (by decide) s t h
private def p3 (t : Fin 72) : Fin 44 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 17 else 17) else (if t.val<3 then 27 else 20)) else (if t.val<6 then (if t.val<5 then 27 else 20) else (if t.val<7 then 27 else (if t.val<8 then 30 else 43)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 27 else 30) else (if t.val<12 then 43 else 17)) else (if t.val<15 then (if t.val<14 then 30 else 41) else (if t.val<16 then 43 else (if t.val<17 then 17 else 30))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 41 else 43) else (if t.val<21 then 17 else 20)) else (if t.val<24 then (if t.val<23 then 41 else 41) else (if t.val<25 then 20 else (if t.val<26 then 17 else 20)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 41 else 41) else (if t.val<30 then 20 else 27)) else (if t.val<33 then (if t.val<32 then 20 else 43) else (if t.val<34 then 41 else (if t.val<35 then 30 else 17)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 27 else 20) else (if t.val<39 then 43 else 41)) else (if t.val<42 then (if t.val<41 then 30 else 17) else (if t.val<43 then 30 else (if t.val<44 then 43 else 43)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 30 else 27) else (if t.val<48 then 30 else 43)) else (if t.val<51 then (if t.val<50 then 43 else 30) else (if t.val<52 then 27 else (if t.val<53 then 41 else 43))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 20 else 27) else (if t.val<57 then 41 else 43)) else (if t.val<60 then (if t.val<59 then 20 else 27) else (if t.val<61 then 41 else (if t.val<62 then 20 else 17)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 41 else 20) else (if t.val<66 then 17 else 30)) else (if t.val<69 then (if t.val<68 then 17 else 30) else (if t.val<70 then 17 else (if t.val<71 then 27 else 27)))))))
def C3 : Image (b:=true) MixedVertex73M0S03.base 3 where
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
def slot3 (s : Fin 44) (t : Fin 72) (h : p3 t=s) :
    Entry 8 MixedBatch73M0S03Cols.rows s 3 true :=
  C3.entry 8 MixedBatch73M0S03Cols.cols MixedBatch73M0S03Cols.distinct 0x11 (by decide) s t h
private def p4 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 19 else 35)) else (if t.val<4 then 21 else (if t.val<5 then 35 else 21))) else (if t.val<9 then (if t.val<7 then 35 else (if t.val<8 then 38 else 42)) else (if t.val<10 then 35 else (if t.val<11 then 38 else 42)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 19 else (if t.val<14 then 38 else 39)) else (if t.val<16 then 42 else (if t.val<17 then 19 else 38))) else (if t.val<21 then (if t.val<19 then 39 else (if t.val<20 then 42 else 21)) else (if t.val<22 then 39 else (if t.val<23 then 39 else 21))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 21 else (if t.val<26 then 39 else 39)) else (if t.val<28 then 21 else (if t.val<29 then 42 else 39))) else (if t.val<33 then (if t.val<31 then 38 else (if t.val<32 then 19 else 42)) else (if t.val<34 then 39 else (if t.val<35 then 38 else 19)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 42 else (if t.val<38 then 38 else 35)) else (if t.val<40 then 42 else (if t.val<41 then 38 else 35))) else (if t.val<45 then (if t.val<43 then 21 else (if t.val<44 then 35 else 21)) else (if t.val<46 then 35 else (if t.val<47 then 19 else 19))))))
def C4 : Image (b:=true) MixedVertex73M0S03.base 3 where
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
    Entry 8 MixedBatch73M0S03Cols.rows s 3 true :=
  C4.entry 8 MixedBatch73M0S03Cols.cols MixedBatch73M0S03Cols.distinct 0x11 (by decide) s t h
private def p5 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 19 else 35)) else (if t.val<4 then 21 else (if t.val<5 then 35 else 21))) else (if t.val<9 then (if t.val<7 then 42 else (if t.val<8 then 38 else 42)) else (if t.val<10 then 42 else (if t.val<11 then 38 else 42)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 21 else (if t.val<14 then 39 else 39)) else (if t.val<16 then 35 else (if t.val<17 then 21 else 39))) else (if t.val<21 then (if t.val<19 then 39 else (if t.val<20 then 35 else 19)) else (if t.val<22 then 38 else (if t.val<23 then 38 else 19))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 19 else (if t.val<26 then 38 else 38)) else (if t.val<28 then 19 else (if t.val<29 then 35 else 39))) else (if t.val<33 then (if t.val<31 then 39 else (if t.val<32 then 21 else 35)) else (if t.val<34 then 39 else (if t.val<35 then 39 else 21)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 42 else (if t.val<38 then 38 else 42)) else (if t.val<40 then 42 else (if t.val<41 then 38 else 42))) else (if t.val<45 then (if t.val<43 then 21 else (if t.val<44 then 35 else 21)) else (if t.val<46 then 35 else (if t.val<47 then 19 else 19))))))
def C5 : Image (b:=true) MixedVertex73M0S03.base 3 where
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
    Entry 8 MixedBatch73M0S03Cols.rows s 3 true :=
  C5.entry 8 MixedBatch73M0S03Cols.cols MixedBatch73M0S03Cols.distinct 0x22 (by decide) s t h
private def p6 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 21 else 35)) else (if t.val<4 then 21 else (if t.val<5 then 42 else 19))) else (if t.val<9 then (if t.val<7 then 35 else (if t.val<8 then 38 else 42)) else (if t.val<10 then 42 else (if t.val<11 then 39 else 35)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 19 else (if t.val<14 then 38 else 39)) else (if t.val<16 then 42 else (if t.val<17 then 21 else 39))) else (if t.val<21 then (if t.val<19 then 38 else (if t.val<20 then 35 else 21)) else (if t.val<22 then 39 else (if t.val<23 then 39 else 21))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 19 else (if t.val<26 then 38 else 38)) else (if t.val<28 then 19 else (if t.val<29 then 42 else 39))) else (if t.val<33 then (if t.val<31 then 38 else (if t.val<32 then 19 else 35)) else (if t.val<34 then 38 else (if t.val<35 then 39 else 21)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 42 else (if t.val<38 then 38 else 35)) else (if t.val<40 then 35 else (if t.val<41 then 39 else 42))) else (if t.val<45 then (if t.val<43 then 21 else (if t.val<44 then 35 else 19)) else (if t.val<46 then 42 else (if t.val<47 then 19 else 21))))))
def C6 : Image (b:=true) MixedVertex73M0S03.base 3 where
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
    Entry 8 MixedBatch73M0S03Cols.rows s 3 true :=
  C6.entry 8 MixedBatch73M0S03Cols.cols MixedBatch73M0S03Cols.distinct 0x44 (by decide) s t h
private def p7 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 19 else (if t.val<2 then 21 else 35)) else (if t.val<4 then 21 else (if t.val<5 then 42 else 19))) else (if t.val<9 then (if t.val<7 then 42 else (if t.val<8 then 38 else 42)) else (if t.val<10 then 35 else (if t.val<11 then 39 else 35)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 21 else (if t.val<14 then 39 else 39)) else (if t.val<16 then 35 else (if t.val<17 then 19 else 38))) else (if t.val<21 then (if t.val<19 then 38 else (if t.val<20 then 42 else 19)) else (if t.val<22 then 38 else (if t.val<23 then 38 else 19))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 21 else (if t.val<26 then 39 else 39)) else (if t.val<28 then 21 else (if t.val<29 then 35 else 39))) else (if t.val<33 then (if t.val<31 then 39 else (if t.val<32 then 21 else 42)) else (if t.val<34 then 38 else (if t.val<35 then 38 else 19)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 42 else (if t.val<38 then 38 else 42)) else (if t.val<40 then 35 else (if t.val<41 then 39 else 35))) else (if t.val<45 then (if t.val<43 then 21 else (if t.val<44 then 35 else 19)) else (if t.val<46 then 42 else (if t.val<47 then 19 else 21))))))
def C7 : Image (b:=true) MixedVertex73M0S03.base 3 where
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
    Entry 8 MixedBatch73M0S03Cols.rows s 3 true :=
  C7.entry 8 MixedBatch73M0S03Cols.cols MixedBatch73M0S03Cols.distinct 0x88 (by decide) s t h
private def p8 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 29 else (if t.val<2 then 29 else 37)) else (if t.val<4 then 32 else (if t.val<5 then 37 else 32))) else (if t.val<9 then (if t.val<7 then 37 else (if t.val<8 then 40 else 33)) else (if t.val<10 then 37 else (if t.val<11 then 40 else 33)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 29 else (if t.val<14 then 40 else 31)) else (if t.val<16 then 33 else (if t.val<17 then 29 else 40))) else (if t.val<21 then (if t.val<19 then 31 else (if t.val<20 then 33 else 32)) else (if t.val<22 then 31 else (if t.val<23 then 31 else 32))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 32 else (if t.val<26 then 31 else 31)) else (if t.val<28 then 32 else (if t.val<29 then 33 else 31))) else (if t.val<33 then (if t.val<31 then 40 else (if t.val<32 then 29 else 33)) else (if t.val<34 then 31 else (if t.val<35 then 40 else 29)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 33 else (if t.val<38 then 40 else 37)) else (if t.val<40 then 33 else (if t.val<41 then 40 else 37))) else (if t.val<45 then (if t.val<43 then 32 else (if t.val<44 then 37 else 32)) else (if t.val<46 then 37 else (if t.val<47 then 29 else 29))))))
def C8 : Image (b:=true) MixedVertex73M0S03.base 3 where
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
    Entry 8 MixedBatch73M0S03Cols.rows s 3 true :=
  C8.entry 8 MixedBatch73M0S03Cols.cols MixedBatch73M0S03Cols.distinct 0x11 (by decide) s t h
private def p9 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 29 else (if t.val<2 then 29 else 37)) else (if t.val<4 then 32 else (if t.val<5 then 37 else 32))) else (if t.val<9 then (if t.val<7 then 40 else (if t.val<8 then 40 else 33)) else (if t.val<10 then 40 else (if t.val<11 then 40 else 33)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 31 else (if t.val<14 then 37 else 31)) else (if t.val<16 then 33 else (if t.val<17 then 31 else 37))) else (if t.val<21 then (if t.val<19 then 31 else (if t.val<20 then 33 else 33)) else (if t.val<22 then 29 else (if t.val<23 then 31 else 32))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 33 else (if t.val<26 then 29 else 31)) else (if t.val<28 then 32 else (if t.val<29 then 32 else 29))) else (if t.val<33 then (if t.val<31 then 40 else (if t.val<32 then 29 else 32)) else (if t.val<34 then 29 else (if t.val<35 then 40 else 29)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 32 else (if t.val<38 then 37 else 37)) else (if t.val<40 then 32 else (if t.val<41 then 37 else 37))) else (if t.val<45 then (if t.val<43 then 33 else (if t.val<44 then 40 else 33)) else (if t.val<46 then 40 else (if t.val<47 then 31 else 31))))))
def C9 : Image (b:=true) MixedVertex73M0S03.base 3 where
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
    Entry 8 MixedBatch73M0S03Cols.rows s 3 true :=
  C9.entry 8 MixedBatch73M0S03Cols.cols MixedBatch73M0S03Cols.distinct 0x22 (by decide) s t h
private def p10 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 29 else (if t.val<2 then 31 else 37)) else (if t.val<4 then 32 else (if t.val<5 then 40 else 33))) else (if t.val<9 then (if t.val<7 then 37 else (if t.val<8 then 40 else 33)) else (if t.val<10 then 40 else (if t.val<11 then 37 else 32)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 29 else (if t.val<14 then 40 else 31)) else (if t.val<16 then 32 else (if t.val<17 then 31 else 37))) else (if t.val<21 then (if t.val<19 then 29 else (if t.val<20 then 33 else 32)) else (if t.val<22 then 31 else (if t.val<23 then 29 else 33))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 33 else (if t.val<26 then 29 else 31)) else (if t.val<28 then 32 else (if t.val<29 then 33 else 29))) else (if t.val<33 then (if t.val<31 then 37 else (if t.val<32 then 31 else 32)) else (if t.val<34 then 31 else (if t.val<35 then 40 else 29)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 32 else (if t.val<38 then 37 else 40)) else (if t.val<40 then 33 else (if t.val<41 then 40 else 37))) else (if t.val<45 then (if t.val<43 then 33 else (if t.val<44 then 40 else 32)) else (if t.val<46 then 37 else (if t.val<47 then 31 else 29))))))
def C10 : Image (b:=true) MixedVertex73M0S03.base 3 where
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
    Entry 8 MixedBatch73M0S03Cols.rows s 3 true :=
  C10.entry 8 MixedBatch73M0S03Cols.cols MixedBatch73M0S03Cols.distinct 0x44 (by decide) s t h
private def p11 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 29 else (if t.val<2 then 31 else 37)) else (if t.val<4 then 32 else (if t.val<5 then 40 else 33))) else (if t.val<9 then (if t.val<7 then 40 else (if t.val<8 then 40 else 33)) else (if t.val<10 then 37 else (if t.val<11 then 37 else 32)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 31 else (if t.val<14 then 37 else 31)) else (if t.val<16 then 32 else (if t.val<17 then 29 else 40))) else (if t.val<21 then (if t.val<19 then 29 else (if t.val<20 then 33 else 33)) else (if t.val<22 then 29 else (if t.val<23 then 29 else 33))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 32 else (if t.val<26 then 31 else 31)) else (if t.val<28 then 32 else (if t.val<29 then 32 else 31))) else (if t.val<33 then (if t.val<31 then 37 else (if t.val<32 then 31 else 33)) else (if t.val<34 then 29 else (if t.val<35 then 40 else 29)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 33 else (if t.val<38 then 40 else 40)) else (if t.val<40 then 32 else (if t.val<41 then 37 else 37))) else (if t.val<45 then (if t.val<43 then 32 else (if t.val<44 then 37 else 33)) else (if t.val<46 then 40 else (if t.val<47 then 29 else 31))))))
def C11 : Image (b:=true) MixedVertex73M0S03.base 3 where
  size := 48
  width := _
  atlas := MixedFan73T10.atlas
  bank := MixedFan73T10Sep.bank
  physical := MixedFan73T10.checked
  separate := MixedFan73T10Sep.separated
  back := by decide
  held := rfl
  image := p11
  tags := by decide
  fixed := by decide
def slot11 (s : Fin 44) (t : Fin 48) (h : p11 t=s) :
    Entry 8 MixedBatch73M0S03Cols.rows s 3 true :=
  C11.entry 8 MixedBatch73M0S03Cols.cols MixedBatch73M0S03Cols.distinct 0x88 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S03R3P0001
