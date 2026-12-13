import MixedBatch73M0S04Cols
import MixedFan73T10Sep
import MixedFan73T11Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S04R3P0001
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 72) : Fin 66 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 20 else 20) else (if t.val<3 then 35 else 23)) else (if t.val<6 then (if t.val<5 then 35 else 23) else (if t.val<7 then 35 else (if t.val<8 then 36 else 51)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 35 else 36) else (if t.val<12 then 51 else 20)) else (if t.val<15 then (if t.val<14 then 36 else 53) else (if t.val<16 then 56 else (if t.val<17 then 20 else 36))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 53 else 56) else (if t.val<21 then 20 else 23)) else (if t.val<24 then (if t.val<23 then 53 else 58) else (if t.val<25 then 25 else (if t.val<26 then 20 else 23)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 53 else 58) else (if t.val<30 then 25 else 35)) else (if t.val<33 then (if t.val<32 then 23 else 51) else (if t.val<34 then 58 else (if t.val<35 then 45 else 22)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 35 else 23) else (if t.val<39 then 51 else 58)) else (if t.val<42 then (if t.val<41 then 45 else 22) else (if t.val<43 then 36 else (if t.val<44 then 51 else 56)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 45 else 42) else (if t.val<48 then 36 else 51)) else (if t.val<51 then (if t.val<50 then 56 else 45) else (if t.val<52 then 42 else (if t.val<53 then 53 else 56))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 25 else 42) else (if t.val<57 then 53 else 56)) else (if t.val<60 then (if t.val<59 then 25 else 42) else (if t.val<61 then 58 else (if t.val<62 then 25 else 22)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 58 else 25) else (if t.val<66 then 22 else 45)) else (if t.val<69 then (if t.val<68 then 22 else 45) else (if t.val<70 then 22 else (if t.val<71 then 42 else 42)))))))
def C0 : Image (b:=true) MixedVertex73M0S04.base 3 where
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
def slot0 (s : Fin 66) (t : Fin 72) (h : p0 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C0.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x2 (by decide) s t h
private def p1 (t : Fin 72) : Fin 66 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 20 else 22) else (if t.val<3 then 35 else 23)) else (if t.val<6 then (if t.val<5 then 42 else 25) else (if t.val<7 then 35 else (if t.val<8 then 36 else 51)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 44 else 45) else (if t.val<12 then 56 else 20)) else (if t.val<15 then (if t.val<14 then 36 else 53) else (if t.val<16 then 51 else (if t.val<17 then 30 else 47))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 58 else 56) else (if t.val<21 then 22 else 23)) else (if t.val<24 then (if t.val<23 then 53 else 53) else (if t.val<25 then 23 else (if t.val<26 then 30 else 31)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 63 else 58) else (if t.val<30 then 25 else 42)) else (if t.val<33 then (if t.val<32 then 25 else 51) else (if t.val<34 then 53 else (if t.val<35 then 36 else 20)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 44 else 31) else (if t.val<39 then 61 else 63)) else (if t.val<42 then (if t.val<41 then 45 else 22) else (if t.val<43 then 45 else (if t.val<44 then 56 else 51)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 36 else 35) else (if t.val<48 then 47 else 61)) else (if t.val<51 then (if t.val<50 then 61 else 47) else (if t.val<52 then 42 else (if t.val<53 then 58 else 56))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 23 else 35) else (if t.val<57 then 63 else 61)) else (if t.val<60 then (if t.val<59 then 31 else 44) else (if t.val<61 then 58 else (if t.val<62 then 25 else 20)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 63 else 31) else (if t.val<66 then 30 else 45)) else (if t.val<69 then (if t.val<68 then 22 else 47) else (if t.val<70 then 30 else (if t.val<71 then 42 else 44)))))))
def C1 : Image (b:=true) MixedVertex73M0S04.base 3 where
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
def slot1 (s : Fin 66) (t : Fin 72) (h : p1 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C1.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x4 (by decide) s t h
private def p2 (t : Fin 72) : Fin 66 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 22 else 22) else (if t.val<3 then 42 else 25)) else (if t.val<6 then (if t.val<5 then 42 else 25) else (if t.val<7 then 42 else (if t.val<8 then 45 else 56)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 42 else 45) else (if t.val<12 then 56 else 22)) else (if t.val<15 then (if t.val<14 then 45 else 58) else (if t.val<16 then 56 else (if t.val<17 then 22 else 45))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 58 else 56) else (if t.val<21 then 22 else 25)) else (if t.val<24 then (if t.val<23 then 58 else 58) else (if t.val<25 then 25 else (if t.val<26 then 22 else 25)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 58 else 58) else (if t.val<30 then 25 else 42)) else (if t.val<33 then (if t.val<32 then 25 else 56) else (if t.val<34 then 58 else (if t.val<35 then 45 else 22)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 42 else 25) else (if t.val<39 then 56 else 58)) else (if t.val<42 then (if t.val<41 then 45 else 22) else (if t.val<43 then 45 else (if t.val<44 then 56 else 56)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 45 else 42) else (if t.val<48 then 45 else 56)) else (if t.val<51 then (if t.val<50 then 56 else 45) else (if t.val<52 then 42 else (if t.val<53 then 58 else 56))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 25 else 42) else (if t.val<57 then 58 else 56)) else (if t.val<60 then (if t.val<59 then 25 else 42) else (if t.val<61 then 58 else (if t.val<62 then 25 else 22)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 58 else 25) else (if t.val<66 then 22 else 45)) else (if t.val<69 then (if t.val<68 then 22 else 45) else (if t.val<70 then 22 else (if t.val<71 then 42 else 42)))))))
def C2 : Image (b:=true) MixedVertex73M0S04.base 3 where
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
def slot2 (s : Fin 66) (t : Fin 72) (h : p2 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C2.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x1 (by decide) s t h
private def p3 (t : Fin 48) : Fin 66 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 24 else (if t.val<2 then 24 else 52)) else (if t.val<4 then 26 else (if t.val<5 then 52 else 26))) else (if t.val<9 then (if t.val<7 then 52 else (if t.val<8 then 55 else 57)) else (if t.val<10 then 52 else (if t.val<11 then 55 else 57)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 24 else (if t.val<14 then 55 else 60)) else (if t.val<16 then 57 else (if t.val<17 then 24 else 55))) else (if t.val<21 then (if t.val<19 then 60 else (if t.val<20 then 57 else 26)) else (if t.val<22 then 60 else (if t.val<23 then 60 else 26))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 26 else (if t.val<26 then 60 else 60)) else (if t.val<28 then 26 else (if t.val<29 then 57 else 60))) else (if t.val<33 then (if t.val<31 then 55 else (if t.val<32 then 24 else 57)) else (if t.val<34 then 60 else (if t.val<35 then 55 else 24)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 57 else (if t.val<38 then 55 else 52)) else (if t.val<40 then 57 else (if t.val<41 then 55 else 52))) else (if t.val<45 then (if t.val<43 then 26 else (if t.val<44 then 52 else 26)) else (if t.val<46 then 52 else (if t.val<47 then 24 else 24))))))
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
  C3.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x1 (by decide) s t h
private def p4 (t : Fin 48) : Fin 66 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 24 else (if t.val<2 then 24 else 52)) else (if t.val<4 then 26 else (if t.val<5 then 52 else 26))) else (if t.val<9 then (if t.val<7 then 57 else (if t.val<8 then 55 else 57)) else (if t.val<10 then 57 else (if t.val<11 then 55 else 57)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 26 else (if t.val<14 then 60 else 60)) else (if t.val<16 then 52 else (if t.val<17 then 26 else 60))) else (if t.val<21 then (if t.val<19 then 60 else (if t.val<20 then 52 else 24)) else (if t.val<22 then 55 else (if t.val<23 then 55 else 24))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 24 else (if t.val<26 then 55 else 55)) else (if t.val<28 then 24 else (if t.val<29 then 52 else 60))) else (if t.val<33 then (if t.val<31 then 60 else (if t.val<32 then 26 else 52)) else (if t.val<34 then 60 else (if t.val<35 then 60 else 26)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 57 else (if t.val<38 then 55 else 57)) else (if t.val<40 then 57 else (if t.val<41 then 55 else 57))) else (if t.val<45 then (if t.val<43 then 26 else (if t.val<44 then 52 else 26)) else (if t.val<46 then 52 else (if t.val<47 then 24 else 24))))))
def C4 : Image (b:=true) MixedVertex73M0S04.base 3 where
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
def slot4 (s : Fin 66) (t : Fin 48) (h : p4 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C4.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x2 (by decide) s t h
private def p5 (t : Fin 48) : Fin 66 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 24 else (if t.val<2 then 26 else 52)) else (if t.val<4 then 26 else (if t.val<5 then 57 else 24))) else (if t.val<9 then (if t.val<7 then 52 else (if t.val<8 then 55 else 57)) else (if t.val<10 then 57 else (if t.val<11 then 60 else 52)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 24 else (if t.val<14 then 55 else 60)) else (if t.val<16 then 57 else (if t.val<17 then 26 else 60))) else (if t.val<21 then (if t.val<19 then 55 else (if t.val<20 then 52 else 26)) else (if t.val<22 then 60 else (if t.val<23 then 60 else 26))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 24 else (if t.val<26 then 55 else 55)) else (if t.val<28 then 24 else (if t.val<29 then 57 else 60))) else (if t.val<33 then (if t.val<31 then 55 else (if t.val<32 then 24 else 52)) else (if t.val<34 then 55 else (if t.val<35 then 60 else 26)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 57 else (if t.val<38 then 55 else 52)) else (if t.val<40 then 52 else (if t.val<41 then 60 else 57))) else (if t.val<45 then (if t.val<43 then 26 else (if t.val<44 then 52 else 24)) else (if t.val<46 then 57 else (if t.val<47 then 24 else 26))))))
def C5 : Image (b:=true) MixedVertex73M0S04.base 3 where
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
def slot5 (s : Fin 66) (t : Fin 48) (h : p5 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C5.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x4 (by decide) s t h
private def p6 (t : Fin 72) : Fin 66 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 30 else 30) else (if t.val<3 then 44 else 31)) else (if t.val<6 then (if t.val<5 then 44 else 31) else (if t.val<7 then 44 else (if t.val<8 then 47 else 61)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 44 else 47) else (if t.val<12 then 61 else 30)) else (if t.val<15 then (if t.val<14 then 47 else 63) else (if t.val<16 then 61 else (if t.val<17 then 30 else 47))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 63 else 61) else (if t.val<21 then 30 else 31)) else (if t.val<24 then (if t.val<23 then 63 else 63) else (if t.val<25 then 31 else (if t.val<26 then 30 else 31)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 63 else 63) else (if t.val<30 then 31 else 44)) else (if t.val<33 then (if t.val<32 then 31 else 61) else (if t.val<34 then 63 else (if t.val<35 then 47 else 30)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 44 else 31) else (if t.val<39 then 61 else 63)) else (if t.val<42 then (if t.val<41 then 47 else 30) else (if t.val<43 then 47 else (if t.val<44 then 61 else 61)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 47 else 44) else (if t.val<48 then 47 else 61)) else (if t.val<51 then (if t.val<50 then 61 else 47) else (if t.val<52 then 44 else (if t.val<53 then 63 else 61))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 31 else 44) else (if t.val<57 then 63 else 61)) else (if t.val<60 then (if t.val<59 then 31 else 44) else (if t.val<61 then 63 else (if t.val<62 then 31 else 30)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 63 else 31) else (if t.val<66 then 30 else 47)) else (if t.val<69 then (if t.val<68 then 30 else 47) else (if t.val<70 then 30 else (if t.val<71 then 44 else 44)))))))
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
  C6.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x3 (by decide) s t h
private def p7 (t : Fin 48) : Fin 66 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 32 else (if t.val<2 then 32 else 62)) else (if t.val<4 then 32 else (if t.val<5 then 62 else 32))) else (if t.val<9 then (if t.val<7 then 62 else (if t.val<8 then 65 else 62)) else (if t.val<10 then 62 else (if t.val<11 then 65 else 62)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 32 else (if t.val<14 then 65 else 65)) else (if t.val<16 then 62 else (if t.val<17 then 32 else 65))) else (if t.val<21 then (if t.val<19 then 65 else (if t.val<20 then 62 else 32)) else (if t.val<22 then 65 else (if t.val<23 then 65 else 32))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 32 else (if t.val<26 then 65 else 65)) else (if t.val<28 then 32 else (if t.val<29 then 62 else 65))) else (if t.val<33 then (if t.val<31 then 65 else (if t.val<32 then 32 else 62)) else (if t.val<34 then 65 else (if t.val<35 then 65 else 32)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 62 else (if t.val<38 then 65 else 62)) else (if t.val<40 then 62 else (if t.val<41 then 65 else 62))) else (if t.val<45 then (if t.val<43 then 32 else (if t.val<44 then 62 else 32)) else (if t.val<46 then 62 else (if t.val<47 then 32 else 32))))))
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
private def p8 (t : Fin 48) : Fin 66 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 37 else (if t.val<2 then 37 else 54)) else (if t.val<4 then 38 else (if t.val<5 then 54 else 38))) else (if t.val<9 then (if t.val<7 then 54 else (if t.val<8 then 54 else 38)) else (if t.val<10 then 54 else (if t.val<11 then 54 else 38)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 37 else (if t.val<14 then 54 else 37)) else (if t.val<16 then 38 else (if t.val<17 then 37 else 54))) else (if t.val<21 then (if t.val<19 then 37 else (if t.val<20 then 38 else 38)) else (if t.val<22 then 37 else (if t.val<23 then 37 else 38))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 38 else (if t.val<26 then 37 else 37)) else (if t.val<28 then 38 else (if t.val<29 then 38 else 37))) else (if t.val<33 then (if t.val<31 then 54 else (if t.val<32 then 37 else 38)) else (if t.val<34 then 37 else (if t.val<35 then 54 else 37)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 38 else (if t.val<38 then 54 else 54)) else (if t.val<40 then 38 else (if t.val<41 then 54 else 54))) else (if t.val<45 then (if t.val<43 then 38 else (if t.val<44 then 54 else 38)) else (if t.val<46 then 54 else (if t.val<47 then 37 else 37))))))
def C8 : Image (b:=true) MixedVertex73M0S04.base 3 where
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
def slot8 (s : Fin 66) (t : Fin 48) (h : p8 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C8.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0xd (by decide) s t h
private def p9 (t : Fin 48) : Fin 66 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 37 else (if t.val<2 then 37 else 54)) else (if t.val<4 then 38 else (if t.val<5 then 54 else 38))) else (if t.val<9 then (if t.val<7 then 59 else (if t.val<8 then 54 else 38)) else (if t.val<10 then 59 else (if t.val<11 then 54 else 38)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 46 else (if t.val<14 then 59 else 37)) else (if t.val<16 then 38 else (if t.val<17 then 46 else 59))) else (if t.val<21 then (if t.val<19 then 37 else (if t.val<20 then 38 else 49)) else (if t.val<22 then 46 else (if t.val<23 then 37 else 38))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 49 else (if t.val<26 then 46 else 37)) else (if t.val<28 then 38 else (if t.val<29 then 49 else 46))) else (if t.val<33 then (if t.val<31 then 54 else (if t.val<32 then 37 else 49)) else (if t.val<34 then 46 else (if t.val<35 then 54 else 37)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 49 else (if t.val<38 then 59 else 54)) else (if t.val<40 then 49 else (if t.val<41 then 59 else 54))) else (if t.val<45 then (if t.val<43 then 49 else (if t.val<44 then 59 else 49)) else (if t.val<46 then 59 else (if t.val<47 then 46 else 46))))))
def C9 : Image (b:=true) MixedVertex73M0S04.base 3 where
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
def slot9 (s : Fin 66) (t : Fin 48) (h : p9 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C9.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x2 (by decide) s t h
private def p10 (t : Fin 48) : Fin 66 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 46 else (if t.val<2 then 46 else 59)) else (if t.val<4 then 49 else (if t.val<5 then 59 else 49))) else (if t.val<9 then (if t.val<7 then 59 else (if t.val<8 then 59 else 49)) else (if t.val<10 then 59 else (if t.val<11 then 59 else 49)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 46 else (if t.val<14 then 59 else 46)) else (if t.val<16 then 49 else (if t.val<17 then 46 else 59))) else (if t.val<21 then (if t.val<19 then 46 else (if t.val<20 then 49 else 49)) else (if t.val<22 then 46 else (if t.val<23 then 46 else 49))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 49 else (if t.val<26 then 46 else 46)) else (if t.val<28 then 49 else (if t.val<29 then 49 else 46))) else (if t.val<33 then (if t.val<31 then 59 else (if t.val<32 then 46 else 49)) else (if t.val<34 then 46 else (if t.val<35 then 59 else 46)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 49 else (if t.val<38 then 59 else 59)) else (if t.val<40 then 49 else (if t.val<41 then 59 else 59))) else (if t.val<45 then (if t.val<43 then 49 else (if t.val<44 then 59 else 49)) else (if t.val<46 then 59 else (if t.val<47 then 46 else 46))))))
def C10 : Image (b:=true) MixedVertex73M0S04.base 3 where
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
def slot10 (s : Fin 66) (t : Fin 48) (h : p10 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C10.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0x1 (by decide) s t h
private def p11 (t : Fin 48) : Fin 66 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 46 else (if t.val<2 then 48 else 59)) else (if t.val<4 then 49 else (if t.val<5 then 64 else 50))) else (if t.val<9 then (if t.val<7 then 59 else (if t.val<8 then 59 else 49)) else (if t.val<10 then 64 else (if t.val<11 then 64 else 50)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 46 else (if t.val<14 then 59 else 46)) else (if t.val<16 then 50 else (if t.val<17 then 48 else 64))) else (if t.val<21 then (if t.val<19 then 48 else (if t.val<20 then 49 else 49)) else (if t.val<22 then 46 else (if t.val<23 then 48 else 50))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 50 else (if t.val<26 then 48 else 46)) else (if t.val<28 then 49 else (if t.val<29 then 49 else 48))) else (if t.val<33 then (if t.val<31 then 64 else (if t.val<32 then 48 else 50)) else (if t.val<34 then 46 else (if t.val<35 then 59 else 46)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 50 else (if t.val<38 then 64 else 64)) else (if t.val<40 then 49 else (if t.val<41 then 59 else 59))) else (if t.val<45 then (if t.val<43 then 50 else (if t.val<44 then 64 else 49)) else (if t.val<46 then 59 else (if t.val<47 then 48 else 46))))))
def C11 : Image (b:=true) MixedVertex73M0S04.base 3 where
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
def slot11 (s : Fin 66) (t : Fin 48) (h : p11 t=s) :
    Entry 4 MixedBatch73M0S04Cols.rows s 3 true :=
  C11.entry 4 MixedBatch73M0S04Cols.cols MixedBatch73M0S04Cols.distinct 0xc (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S04R3P0001
