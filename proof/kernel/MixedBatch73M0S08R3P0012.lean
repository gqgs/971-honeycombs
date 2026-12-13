import MixedBatch73M0S08Cols
import MixedFan73T10Sep
import MixedFan73T11Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S08R3P0012
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 22 else 22) else (if t.val<3 then 42 else 25)) else (if t.val<6 then (if t.val<5 then 42 else 25) else (if t.val<7 then 44 else (if t.val<8 then 45 else 61)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 44 else 45) else (if t.val<12 then 61 else 30)) else (if t.val<15 then (if t.val<14 then 47 else 63) else (if t.val<16 then 61 else (if t.val<17 then 30 else 47))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 63 else 61) else (if t.val<21 then 114 else 31)) else (if t.val<24 then (if t.val<23 then 73 else 63) else (if t.val<25 then 25 else (if t.val<26 then 114 else 31)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 73 else 63) else (if t.val<30 then 25 else 96)) else (if t.val<33 then (if t.val<32 then 115 else 71) else (if t.val<34 then 73 else (if t.val<35 then 45 else 22)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 96 else 115) else (if t.val<39 then 71 else 73)) else (if t.val<42 then (if t.val<41 then 45 else 22) else (if t.val<43 then 98 else (if t.val<44 then 126 else 71)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 47 else 42) else (if t.val<48 then 98 else 126)) else (if t.val<51 then (if t.val<50 then 71 else 47) else (if t.val<52 then 42 else (if t.val<53 then 123 else 126))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 31 else 44) else (if t.val<57 then 123 else 126)) else (if t.val<60 then (if t.val<59 then 31 else 44) else (if t.val<61 then 123 else (if t.val<62 then 115 else 30)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 123 else 115) else (if t.val<66 then 30 else 98)) else (if t.val<69 then (if t.val<68 then 114 else 98) else (if t.val<70 then 114 else (if t.val<71 then 96 else 96)))))))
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
private def p1 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 22 else 22) else (if t.val<3 then 42 else 25)) else (if t.val<6 then (if t.val<5 then 42 else 25) else (if t.val<7 then 44 else (if t.val<8 then 45 else 61)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 44 else 45) else (if t.val<12 then 61 else 30)) else (if t.val<15 then (if t.val<14 then 47 else 63) else (if t.val<16 then 61 else (if t.val<17 then 30 else 47))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 63 else 61) else (if t.val<21 then 113 else 31)) else (if t.val<24 then (if t.val<23 then 73 else 63) else (if t.val<25 then 25 else (if t.val<26 then 113 else 31)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 73 else 63) else (if t.val<30 then 25 else 95)) else (if t.val<33 then (if t.val<32 then 112 else 71) else (if t.val<34 then 73 else (if t.val<35 then 45 else 22)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 95 else 112) else (if t.val<39 then 71 else 73)) else (if t.val<42 then (if t.val<41 then 45 else 22) else (if t.val<43 then 92 else (if t.val<44 then 80 else 71)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 47 else 42) else (if t.val<48 then 92 else 80)) else (if t.val<51 then (if t.val<50 then 71 else 47) else (if t.val<52 then 42 else (if t.val<53 then 78 else 80))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 31 else 44) else (if t.val<57 then 78 else 80)) else (if t.val<60 then (if t.val<59 then 31 else 44) else (if t.val<61 then 78 else (if t.val<62 then 112 else 30)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 78 else 112) else (if t.val<66 then 30 else 92)) else (if t.val<69 then (if t.val<68 then 113 else 92) else (if t.val<70 then 113 else (if t.val<71 then 95 else 95)))))))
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
private def p2 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 22 else 105) else (if t.val<3 then 42 else 25)) else (if t.val<6 then (if t.val<5 then 93 else 102) else (if t.val<7 then 93 else (if t.val<8 then 45 else 61)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 42 else 90) else (if t.val<12 then 70 else 105)) else (if t.val<15 then (if t.val<14 then 90 else 63) else (if t.val<16 then 61 else (if t.val<17 then 22 else 45))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 68 else 70) else (if t.val<21 then 22 else 102)) else (if t.val<24 then (if t.val<23 then 68 else 63) else (if t.val<25 then 25 else (if t.val<26 then 105 else 25)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 63 else 68) else (if t.val<30 then 102 else 42)) else (if t.val<33 then (if t.val<32 then 25 else 70) else (if t.val<34 then 68 else (if t.val<35 then 45 else 22)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 93 else 102) else (if t.val<39 then 61 else 63)) else (if t.val<42 then (if t.val<41 then 90 else 105) else (if t.val<43 then 45 else (if t.val<44 then 61 else 70)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 90 else 42) else (if t.val<48 then 90 else 70)) else (if t.val<51 then (if t.val<50 then 61 else 45) else (if t.val<52 then 93 else (if t.val<53 then 63 else 61))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 102 else 93) else (if t.val<57 then 68 else 70)) else (if t.val<60 then (if t.val<59 then 25 else 42) else (if t.val<61 then 63 else (if t.val<62 then 25 else 105)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 68 else 102) else (if t.val<66 then 22 else 45)) else (if t.val<69 then (if t.val<68 then 22 else 90) else (if t.val<70 then 105 else (if t.val<71 then 42 else 93)))))))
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
  C2.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x330000cc00000000000000cc000cc00000000000000000 (by decide) s t h
private def p3 (t : Fin 72) : Fin 132 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 22 else 105) else (if t.val<3 then 42 else 25)) else (if t.val<6 then (if t.val<5 then 93 else 102) else (if t.val<7 then 93 else (if t.val<8 then 45 else 61)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 42 else 90) else (if t.val<12 then 70 else 105)) else (if t.val<15 then (if t.val<14 then 90 else 63) else (if t.val<16 then 70 else (if t.val<17 then 22 else 45))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 68 else 61) else (if t.val<21 then 22 else 102)) else (if t.val<24 then (if t.val<23 then 68 else 68) else (if t.val<25 then 102 else (if t.val<26 then 105 else 25)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 63 else 63) else (if t.val<30 then 25 else 42)) else (if t.val<33 then (if t.val<32 then 25 else 70) else (if t.val<34 then 63 else (if t.val<35 then 90 else 105)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 93 else 102) else (if t.val<39 then 61 else 68)) else (if t.val<42 then (if t.val<41 then 45 else 22) else (if t.val<43 then 45 else (if t.val<44 then 61 else 61)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 45 else 93) else (if t.val<48 then 90 else 70)) else (if t.val<51 then (if t.val<50 then 70 else 90) else (if t.val<52 then 42 else (if t.val<53 then 63 else 70))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 25 else 42) else (if t.val<57 then 68 else 61)) else (if t.val<60 then (if t.val<59 then 102 else 93) else (if t.val<61 then 68 else (if t.val<62 then 102 else 22)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 63 else 25) else (if t.val<66 then 105 else 90)) else (if t.val<69 then (if t.val<68 then 105 else 45) else (if t.val<70 then 22 else (if t.val<71 then 93 else 42)))))))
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
  C3.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xcc00033000000000000003300033000000000000000000 (by decide) s t h
private def p4 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 24 else (if t.val<2 then 24 else 52)) else (if t.val<4 then 26 else (if t.val<5 then 52 else 26))) else (if t.val<9 then (if t.val<7 then 52 else (if t.val<8 then 55 else 62)) else (if t.val<10 then 52 else (if t.val<11 then 55 else 62)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 24 else (if t.val<14 then 55 else 65)) else (if t.val<16 then 62 else (if t.val<17 then 24 else 55))) else (if t.val<21 then (if t.val<19 then 65 else (if t.val<20 then 62 else 26)) else (if t.val<22 then 65 else (if t.val<23 then 65 else 26))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 26 else (if t.val<26 then 65 else 65)) else (if t.val<28 then 26 else (if t.val<29 then 62 else 65))) else (if t.val<33 then (if t.val<31 then 55 else (if t.val<32 then 24 else 62)) else (if t.val<34 then 65 else (if t.val<35 then 55 else 24)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 62 else (if t.val<38 then 55 else 52)) else (if t.val<40 then 62 else (if t.val<41 then 55 else 52))) else (if t.val<45 then (if t.val<43 then 26 else (if t.val<44 then 52 else 26)) else (if t.val<46 then 52 else (if t.val<47 then 24 else 24))))))
def C4 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot4 (s : Fin 132) (t : Fin 48) (h : p4 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C4.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x500030000030000000000ccf0003f50003003 (by decide) s t h
private def p5 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 24 else (if t.val<2 then 24 else 52)) else (if t.val<4 then 26 else (if t.val<5 then 52 else 26))) else (if t.val<9 then (if t.val<7 then 52 else (if t.val<8 then 55 else 62)) else (if t.val<10 then 52 else (if t.val<11 then 55 else 62)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 24 else (if t.val<14 then 55 else 65)) else (if t.val<16 then 69 else (if t.val<17 then 24 else 55))) else (if t.val<21 then (if t.val<19 then 65 else (if t.val<20 then 69 else 26)) else (if t.val<22 then 65 else (if t.val<23 then 66 else 101))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 26 else (if t.val<26 then 65 else 66)) else (if t.val<28 then 101 else (if t.val<29 then 62 else 66))) else (if t.val<33 then (if t.val<31 then 56 else (if t.val<32 then 99 else 62)) else (if t.val<34 then 66 else (if t.val<35 then 56 else 99)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 69 else (if t.val<38 then 56 else 59)) else (if t.val<40 then 69 else (if t.val<41 then 56 else 59))) else (if t.val<45 then (if t.val<43 then 101 else (if t.val<44 then 59 else 101)) else (if t.val<46 then 59 else (if t.val<47 then 99 else 99))))))
def C5 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot5 (s : Fin 132) (t : Fin 48) (h : p5 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C5.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc00000c0000000000000000c00000000c (by decide) s t h
private def p6 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 24 else (if t.val<2 then 24 else 52)) else (if t.val<4 then 26 else (if t.val<5 then 52 else 26))) else (if t.val<9 then (if t.val<7 then 59 else (if t.val<8 then 55 else 62)) else (if t.val<10 then 59 else (if t.val<11 then 55 else 62)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 99 else (if t.val<14 then 56 else 65)) else (if t.val<16 then 62 else (if t.val<17 then 99 else 56))) else (if t.val<21 then (if t.val<19 then 65 else (if t.val<20 then 62 else 101)) else (if t.val<22 then 66 else (if t.val<23 then 65 else 26))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 101 else (if t.val<26 then 66 else 65)) else (if t.val<28 then 26 else (if t.val<29 then 69 else 66))) else (if t.val<33 then (if t.val<31 then 55 else (if t.val<32 then 24 else 69)) else (if t.val<34 then 66 else (if t.val<35 then 55 else 24)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 69 else (if t.val<38 then 56 else 52)) else (if t.val<40 then 69 else (if t.val<41 then 56 else 52))) else (if t.val<45 then (if t.val<43 then 101 else (if t.val<44 then 59 else 101)) else (if t.val<46 then 59 else (if t.val<47 then 99 else 99))))))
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
  C6.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xa0030000030000000000000000300a0000030 (by decide) s t h
private def p7 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 24 else (if t.val<2 then 24 else 52)) else (if t.val<4 then 26 else (if t.val<5 then 52 else 26))) else (if t.val<9 then (if t.val<7 then 59 else (if t.val<8 then 55 else 62)) else (if t.val<10 then 59 else (if t.val<11 then 55 else 62)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 99 else (if t.val<14 then 56 else 65)) else (if t.val<16 then 69 else (if t.val<17 then 99 else 56))) else (if t.val<21 then (if t.val<19 then 65 else (if t.val<20 then 69 else 101)) else (if t.val<22 then 66 else (if t.val<23 then 66 else 101))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 101 else (if t.val<26 then 66 else 66)) else (if t.val<28 then 101 else (if t.val<29 then 69 else 65))) else (if t.val<33 then (if t.val<31 then 56 else (if t.val<32 then 99 else 69)) else (if t.val<34 then 65 else (if t.val<35 then 56 else 99)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 62 else (if t.val<38 then 55 else 59)) else (if t.val<40 then 62 else (if t.val<41 then 55 else 59))) else (if t.val<45 then (if t.val<43 then 26 else (if t.val<44 then 52 else 26)) else (if t.val<46 then 52 else (if t.val<47 then 24 else 24))))))
def C7 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot7 (s : Fin 132) (t : Fin 48) (h : p7 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C7.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc00000c0000000000000000c00000000c0 (by decide) s t h
private def p8 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 24 else (if t.val<2 then 24 else 52)) else (if t.val<4 then 26 else (if t.val<5 then 52 else 26))) else (if t.val<9 then (if t.val<7 then 62 else (if t.val<8 then 55 else 62)) else (if t.val<10 then 62 else (if t.val<11 then 55 else 62)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 26 else (if t.val<14 then 65 else 65)) else (if t.val<16 then 52 else (if t.val<17 then 26 else 65))) else (if t.val<21 then (if t.val<19 then 65 else (if t.val<20 then 52 else 24)) else (if t.val<22 then 55 else (if t.val<23 then 55 else 24))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 24 else (if t.val<26 then 55 else 55)) else (if t.val<28 then 24 else (if t.val<29 then 52 else 65))) else (if t.val<33 then (if t.val<31 then 65 else (if t.val<32 then 26 else 52)) else (if t.val<34 then 65 else (if t.val<35 then 65 else 26)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 62 else (if t.val<38 then 55 else 62)) else (if t.val<40 then 62 else (if t.val<41 then 55 else 62))) else (if t.val<45 then (if t.val<43 then 26 else (if t.val<44 then 52 else 26)) else (if t.val<46 then 52 else (if t.val<47 then 24 else 24))))))
def C8 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot8 (s : Fin 132) (t : Fin 48) (h : p8 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C8.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x30000030000000000000000300000000300 (by decide) s t h
private def p9 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 24 else (if t.val<2 then 24 else 52)) else (if t.val<4 then 26 else (if t.val<5 then 52 else 26))) else (if t.val<9 then (if t.val<7 then 69 else (if t.val<8 then 55 else 62)) else (if t.val<10 then 69 else (if t.val<11 then 55 else 62)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 101 else (if t.val<14 then 66 else 65)) else (if t.val<16 then 59 else (if t.val<17 then 101 else 66))) else (if t.val<21 then (if t.val<19 then 65 else (if t.val<20 then 59 else 99)) else (if t.val<22 then 56 else (if t.val<23 then 56 else 99))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 99 else (if t.val<26 then 56 else 56)) else (if t.val<28 then 99 else (if t.val<29 then 59 else 65))) else (if t.val<33 then (if t.val<31 then 66 else (if t.val<32 then 101 else 59)) else (if t.val<34 then 65 else (if t.val<35 then 66 else 101)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 62 else (if t.val<38 then 55 else 69)) else (if t.val<40 then 62 else (if t.val<41 then 55 else 69))) else (if t.val<45 then (if t.val<43 then 26 else (if t.val<44 then 52 else 26)) else (if t.val<46 then 52 else (if t.val<47 then 24 else 24))))))
def C9 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot9 (s : Fin 132) (t : Fin 48) (h : p9 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C9.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xc00000c0000000000000000c00000000c00 (by decide) s t h
private def p10 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 24 else (if t.val<2 then 26 else 52)) else (if t.val<4 then 26 else (if t.val<5 then 62 else 24))) else (if t.val<9 then (if t.val<7 then 52 else (if t.val<8 then 55 else 62)) else (if t.val<10 then 62 else (if t.val<11 then 65 else 52)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 24 else (if t.val<14 then 55 else 65)) else (if t.val<16 then 62 else (if t.val<17 then 26 else 65))) else (if t.val<21 then (if t.val<19 then 55 else (if t.val<20 then 52 else 26)) else (if t.val<22 then 65 else (if t.val<23 then 65 else 26))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 24 else (if t.val<26 then 55 else 55)) else (if t.val<28 then 24 else (if t.val<29 then 62 else 65))) else (if t.val<33 then (if t.val<31 then 55 else (if t.val<32 then 24 else 52)) else (if t.val<34 then 55 else (if t.val<35 then 65 else 26)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 62 else (if t.val<38 then 55 else 52)) else (if t.val<40 then 52 else (if t.val<41 then 65 else 62))) else (if t.val<45 then (if t.val<43 then 26 else (if t.val<44 then 52 else 24)) else (if t.val<46 then 62 else (if t.val<47 then 24 else 26))))))
def C10 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot10 (s : Fin 132) (t : Fin 48) (h : p10 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C10.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x80002000000820000000040001300000000060c000 (by decide) s t h
private def p11 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 24 else (if t.val<2 then 110 else 52)) else (if t.val<4 then 26 else (if t.val<5 then 125 else 108))) else (if t.val<9 then (if t.val<7 then 52 else (if t.val<8 then 55 else 62)) else (if t.val<10 then 125 else (if t.val<11 then 128 else 119)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 24 else (if t.val<14 then 55 else 65)) else (if t.val<16 then 62 else (if t.val<17 then 110 else 128))) else (if t.val<21 then (if t.val<19 then 120 else (if t.val<20 then 119 else 26)) else (if t.val<22 then 65 else (if t.val<23 then 65 else 26))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 108 else (if t.val<26 then 120 else 120)) else (if t.val<28 then 108 else (if t.val<29 then 62 else 65))) else (if t.val<33 then (if t.val<31 then 55 else (if t.val<32 then 24 else 119)) else (if t.val<34 then 120 else (if t.val<35 then 128 else 110)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 62 else (if t.val<38 then 55 else 52)) else (if t.val<40 then 119 else (if t.val<41 then 128 else 125))) else (if t.val<45 then (if t.val<43 then 26 else (if t.val<44 then 52 else 108)) else (if t.val<46 then 125 else (if t.val<47 then 24 else 110))))))
def C11 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot11 (s : Fin 132) (t : Fin 48) (h : p11 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C11.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x1000040000000001020000 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S08R3P0012
