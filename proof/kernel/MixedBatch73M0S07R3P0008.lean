import MixedBatch73M0S07Cols
import MixedFan73T10Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S07R3P0008
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 29 else (if t.val<2 then 56 else 37)) else (if t.val<4 then 32 else (if t.val<5 then 40 else 54))) else (if t.val<9 then (if t.val<7 then 47 else (if t.val<8 then 40 else 54)) else (if t.val<10 then 50 else (if t.val<11 then 37 else 32)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 31 else (if t.val<14 then 50 else 56)) else (if t.val<16 then 32 else (if t.val<17 then 58 else 47))) else (if t.val<21 then (if t.val<19 then 29 else (if t.val<20 then 54 else 33)) else (if t.val<22 then 58 else (if t.val<23 then 29 else 54))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 55 else (if t.val<26 then 31 else 56)) else (if t.val<28 then 32 else (if t.val<29 then 55 else 31))) else (if t.val<33 then (if t.val<31 then 37 else (if t.val<32 then 56 else 33)) else (if t.val<34 then 58 else (if t.val<35 then 40 else 29)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 33 else (if t.val<38 then 47 else 40)) else (if t.val<40 then 55 else (if t.val<41 then 50 else 37))) else (if t.val<45 then (if t.val<43 then 55 else (if t.val<44 then 50 else 33)) else (if t.val<46 then 47 else (if t.val<47 then 58 else 31))))))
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
  C0.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x800020000800000004000 (by decide) s t h
private def p1 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 29 else (if t.val<2 then 56 else 37)) else (if t.val<4 then 32 else (if t.val<5 then 40 else 54))) else (if t.val<9 then (if t.val<7 then 50 else (if t.val<8 then 40 else 54)) else (if t.val<10 then 47 else (if t.val<11 then 37 else 32)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 58 else (if t.val<14 then 47 else 56)) else (if t.val<16 then 32 else (if t.val<17 then 31 else 50))) else (if t.val<21 then (if t.val<19 then 29 else (if t.val<20 then 54 else 55)) else (if t.val<22 then 31 else (if t.val<23 then 29 else 54))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 33 else (if t.val<26 then 58 else 56)) else (if t.val<28 then 32 else (if t.val<29 then 33 else 58))) else (if t.val<33 then (if t.val<31 then 37 else (if t.val<32 then 56 else 55)) else (if t.val<34 then 31 else (if t.val<35 then 40 else 29)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 55 else (if t.val<38 then 50 else 40)) else (if t.val<40 then 33 else (if t.val<41 then 47 else 37))) else (if t.val<45 then (if t.val<43 then 33 else (if t.val<44 then 47 else 55)) else (if t.val<46 then 50 else (if t.val<47 then 31 else 58))))))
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
  C1.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1000040001000000008000 (by decide) s t h
private def p2 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 29 else (if t.val<2 then 58 else 37)) else (if t.val<4 then 32 else (if t.val<5 then 50 else 55))) else (if t.val<9 then (if t.val<7 then 37 else (if t.val<8 then 40 else 54)) else (if t.val<10 then 50 else (if t.val<11 then 47 else 33)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 29 else (if t.val<14 then 40 else 56)) else (if t.val<16 then 33 else (if t.val<17 then 58 else 47))) else (if t.val<21 then (if t.val<19 then 31 else (if t.val<20 then 54 else 32)) else (if t.val<22 then 56 else (if t.val<23 then 31 else 55))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 55 else (if t.val<26 then 31 else 56)) else (if t.val<28 then 32 else (if t.val<29 then 54 else 31))) else (if t.val<33 then (if t.val<31 then 47 else (if t.val<32 then 58 else 33)) else (if t.val<34 then 56 else (if t.val<35 then 40 else 29)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 33 else (if t.val<38 then 47 else 50)) else (if t.val<40 then 54 else (if t.val<41 then 40 else 37))) else (if t.val<45 then (if t.val<43 then 55 else (if t.val<44 then 50 else 32)) else (if t.val<46 then 37 else (if t.val<47 then 58 else 29))))))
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
  C2.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x2000080002000000010000 (by decide) s t h
private def p3 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 29 else (if t.val<2 then 58 else 37)) else (if t.val<4 then 32 else (if t.val<5 then 50 else 55))) else (if t.val<9 then (if t.val<7 then 40 else (if t.val<8 then 40 else 54)) else (if t.val<10 then 47 else (if t.val<11 then 47 else 33)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 56 else (if t.val<14 then 37 else 56)) else (if t.val<16 then 33 else (if t.val<17 then 31 else 50))) else (if t.val<21 then (if t.val<19 then 31 else (if t.val<20 then 54 else 54)) else (if t.val<22 then 29 else (if t.val<23 then 31 else 55))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 33 else (if t.val<26 then 58 else 56)) else (if t.val<28 then 32 else (if t.val<29 then 32 else 58))) else (if t.val<33 then (if t.val<31 then 47 else (if t.val<32 then 58 else 55)) else (if t.val<34 then 29 else (if t.val<35 then 40 else 29)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 55 else (if t.val<38 then 50 else 50)) else (if t.val<40 then 32 else (if t.val<41 then 37 else 37))) else (if t.val<45 then (if t.val<43 then 33 else (if t.val<44 then 47 else 54)) else (if t.val<46 then 40 else (if t.val<47 then 31 else 56))))))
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
  C3.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x4000100004000000020000 (by decide) s t h
private def p4 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 29 else (if t.val<2 then 58 else 37)) else (if t.val<4 then 32 else (if t.val<5 then 50 else 55))) else (if t.val<9 then (if t.val<7 then 47 else (if t.val<8 then 40 else 54)) else (if t.val<10 then 40 else (if t.val<11 then 47 else 33)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 31 else (if t.val<14 then 50 else 56)) else (if t.val<16 then 33 else (if t.val<17 then 56 else 37))) else (if t.val<21 then (if t.val<19 then 31 else (if t.val<20 then 54 else 33)) else (if t.val<22 then 58 else (if t.val<23 then 31 else 55))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 54 else (if t.val<26 then 29 else 56)) else (if t.val<28 then 32 else (if t.val<29 then 55 else 29))) else (if t.val<33 then (if t.val<31 then 47 else (if t.val<32 then 58 else 32)) else (if t.val<34 then 58 else (if t.val<35 then 40 else 29)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 32 else (if t.val<38 then 37 else 50)) else (if t.val<40 then 55 else (if t.val<41 then 50 else 37))) else (if t.val<45 then (if t.val<43 then 54 else (if t.val<44 then 40 else 33)) else (if t.val<46 then 47 else (if t.val<47 then 56 else 31))))))
def C4 : Image (b:=true) MixedVertex73M0S07.base 3 where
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
def slot4 (s : Fin 88) (t : Fin 48) (h : p4 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C4.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x8000200008000000040000 (by decide) s t h
private def p5 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 29 else (if t.val<2 then 58 else 37)) else (if t.val<4 then 32 else (if t.val<5 then 50 else 55))) else (if t.val<9 then (if t.val<7 then 50 else (if t.val<8 then 40 else 54)) else (if t.val<10 then 37 else (if t.val<11 then 47 else 33)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 58 else (if t.val<14 then 47 else 56)) else (if t.val<16 then 33 else (if t.val<17 then 29 else 40))) else (if t.val<21 then (if t.val<19 then 31 else (if t.val<20 then 54 else 55)) else (if t.val<22 then 31 else (if t.val<23 then 31 else 55))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 32 else (if t.val<26 then 56 else 56)) else (if t.val<28 then 32 else (if t.val<29 then 33 else 56))) else (if t.val<33 then (if t.val<31 then 47 else (if t.val<32 then 58 else 54)) else (if t.val<34 then 31 else (if t.val<35 then 40 else 29)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 54 else (if t.val<38 then 40 else 50)) else (if t.val<40 then 33 else (if t.val<41 then 47 else 37))) else (if t.val<45 then (if t.val<43 then 32 else (if t.val<44 then 37 else 55)) else (if t.val<46 then 50 else (if t.val<47 then 29 else 58))))))
def C5 : Image (b:=true) MixedVertex73M0S07.base 3 where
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
def slot5 (s : Fin 88) (t : Fin 48) (h : p5 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C5.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x10000400010000000080000 (by decide) s t h
private def p6 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 29 else (if t.val<2 then 31 else 37)) else (if t.val<4 then 32 else (if t.val<5 then 47 else 33))) else (if t.val<9 then (if t.val<7 then 47 else (if t.val<8 then 40 else 54)) else (if t.val<10 then 37 else (if t.val<11 then 50 else 55)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 31 else (if t.val<14 then 50 else 56)) else (if t.val<16 then 54 else (if t.val<17 then 29 else 40))) else (if t.val<21 then (if t.val<19 then 58 else (if t.val<20 then 55 else 33)) else (if t.val<22 then 58 else (if t.val<23 then 56 else 32))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 32 else (if t.val<26 then 56 else 58)) else (if t.val<28 then 33 else (if t.val<29 then 55 else 58))) else (if t.val<33 then (if t.val<31 then 40 else (if t.val<32 then 29 else 54)) else (if t.val<34 then 56 else (if t.val<35 then 50 else 31)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 55 else (if t.val<38 then 50 else 37)) else (if t.val<40 then 54 else (if t.val<41 then 40 else 47))) else (if t.val<45 then (if t.val<43 then 33 else (if t.val<44 then 47 else 32)) else (if t.val<46 then 37 else (if t.val<47 then 31 else 29))))))
def C6 : Image (b:=true) MixedVertex73M0S07.base 3 where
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
def slot6 (s : Fin 88) (t : Fin 48) (h : p6 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C6.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x8000000 (by decide) s t h
private def p7 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 29 else (if t.val<2 then 31 else 37)) else (if t.val<4 then 32 else (if t.val<5 then 47 else 33))) else (if t.val<9 then (if t.val<7 then 37 else (if t.val<8 then 40 else 54)) else (if t.val<10 then 47 else (if t.val<11 then 50 else 55)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 29 else (if t.val<14 then 40 else 56)) else (if t.val<16 then 54 else (if t.val<17 then 31 else 50))) else (if t.val<21 then (if t.val<19 then 58 else (if t.val<20 then 55 else 32)) else (if t.val<22 then 56 else (if t.val<23 then 56 else 32))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 33 else (if t.val<26 then 58 else 58)) else (if t.val<28 then 33 else (if t.val<29 then 54 else 56))) else (if t.val<33 then (if t.val<31 then 40 else (if t.val<32 then 29 else 55)) else (if t.val<34 then 58 else (if t.val<35 then 50 else 31)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 54 else (if t.val<38 then 40 else 37)) else (if t.val<40 then 55 else (if t.val<41 then 50 else 47))) else (if t.val<45 then (if t.val<43 then 32 else (if t.val<44 then 37 else 33)) else (if t.val<46 then 47 else (if t.val<47 then 29 else 31))))))
def C7 : Image (b:=true) MixedVertex73M0S07.base 3 where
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
def slot7 (s : Fin 88) (t : Fin 48) (h : p7 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C7.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x10000000 (by decide) s t h
private def p8 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 31 else (if t.val<2 then 31 else 47)) else (if t.val<4 then 33 else (if t.val<5 then 47 else 33))) else (if t.val<9 then (if t.val<7 then 47 else (if t.val<8 then 50 else 55)) else (if t.val<10 then 47 else (if t.val<11 then 50 else 55)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 31 else (if t.val<14 then 50 else 58)) else (if t.val<16 then 55 else (if t.val<17 then 31 else 50))) else (if t.val<21 then (if t.val<19 then 58 else (if t.val<20 then 55 else 33)) else (if t.val<22 then 58 else (if t.val<23 then 58 else 33))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 33 else (if t.val<26 then 58 else 58)) else (if t.val<28 then 33 else (if t.val<29 then 55 else 58))) else (if t.val<33 then (if t.val<31 then 50 else (if t.val<32 then 31 else 55)) else (if t.val<34 then 58 else (if t.val<35 then 50 else 31)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 55 else (if t.val<38 then 50 else 47)) else (if t.val<40 then 55 else (if t.val<41 then 50 else 47))) else (if t.val<45 then (if t.val<43 then 33 else (if t.val<44 then 47 else 33)) else (if t.val<46 then 47 else (if t.val<47 then 31 else 31))))))
def C8 : Image (b:=true) MixedVertex73M0S07.base 3 where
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
def slot8 (s : Fin 88) (t : Fin 48) (h : p8 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C8.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x800020000200100001 (by decide) s t h
private def p9 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 31 else (if t.val<2 then 31 else 47)) else (if t.val<4 then 33 else (if t.val<5 then 47 else 33))) else (if t.val<9 then (if t.val<7 then 50 else (if t.val<8 then 50 else 55)) else (if t.val<10 then 50 else (if t.val<11 then 50 else 55)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 58 else (if t.val<14 then 47 else 58)) else (if t.val<16 then 55 else (if t.val<17 then 58 else 47))) else (if t.val<21 then (if t.val<19 then 58 else (if t.val<20 then 55 else 55)) else (if t.val<22 then 31 else (if t.val<23 then 58 else 33))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 55 else (if t.val<26 then 31 else 58)) else (if t.val<28 then 33 else (if t.val<29 then 33 else 31))) else (if t.val<33 then (if t.val<31 then 50 else (if t.val<32 then 31 else 33)) else (if t.val<34 then 31 else (if t.val<35 then 50 else 31)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 33 else (if t.val<38 then 47 else 47)) else (if t.val<40 then 33 else (if t.val<41 then 47 else 47))) else (if t.val<45 then (if t.val<43 then 55 else (if t.val<44 then 50 else 55)) else (if t.val<46 then 50 else (if t.val<47 then 58 else 58))))))
def C9 : Image (b:=true) MixedVertex73M0S07.base 3 where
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
def slot9 (s : Fin 88) (t : Fin 48) (h : p9 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C9.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x30000c0000c00600006 (by decide) s t h
private def p10 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 31 else (if t.val<2 then 58 else 47)) else (if t.val<4 then 33 else (if t.val<5 then 50 else 55))) else (if t.val<9 then (if t.val<7 then 47 else (if t.val<8 then 50 else 55)) else (if t.val<10 then 50 else (if t.val<11 then 47 else 33)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 31 else (if t.val<14 then 50 else 58)) else (if t.val<16 then 33 else (if t.val<17 then 58 else 47))) else (if t.val<21 then (if t.val<19 then 31 else (if t.val<20 then 55 else 33)) else (if t.val<22 then 58 else (if t.val<23 then 31 else 55))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 55 else (if t.val<26 then 31 else 58)) else (if t.val<28 then 33 else (if t.val<29 then 55 else 31))) else (if t.val<33 then (if t.val<31 then 47 else (if t.val<32 then 58 else 33)) else (if t.val<34 then 58 else (if t.val<35 then 50 else 31)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 33 else (if t.val<38 then 47 else 50)) else (if t.val<40 then 55 else (if t.val<41 then 50 else 47))) else (if t.val<45 then (if t.val<43 then 55 else (if t.val<44 then 50 else 33)) else (if t.val<46 then 47 else (if t.val<47 then 58 else 31))))))
def C10 : Image (b:=true) MixedVertex73M0S07.base 3 where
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
def slot10 (s : Fin 88) (t : Fin 48) (h : p10 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C10.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x100004000100000000800 (by decide) s t h
private def p11 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 31 else (if t.val<2 then 58 else 47)) else (if t.val<4 then 33 else (if t.val<5 then 50 else 55))) else (if t.val<9 then (if t.val<7 then 50 else (if t.val<8 then 50 else 55)) else (if t.val<10 then 47 else (if t.val<11 then 47 else 33)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 58 else (if t.val<14 then 47 else 58)) else (if t.val<16 then 33 else (if t.val<17 then 31 else 50))) else (if t.val<21 then (if t.val<19 then 31 else (if t.val<20 then 55 else 55)) else (if t.val<22 then 31 else (if t.val<23 then 31 else 55))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 33 else (if t.val<26 then 58 else 58)) else (if t.val<28 then 33 else (if t.val<29 then 33 else 58))) else (if t.val<33 then (if t.val<31 then 47 else (if t.val<32 then 58 else 55)) else (if t.val<34 then 31 else (if t.val<35 then 50 else 31)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 55 else (if t.val<38 then 50 else 50)) else (if t.val<40 then 33 else (if t.val<41 then 47 else 47))) else (if t.val<45 then (if t.val<43 then 33 else (if t.val<44 then 47 else 55)) else (if t.val<46 then 50 else (if t.val<47 then 31 else 58))))))
def C11 : Image (b:=true) MixedVertex73M0S07.base 3 where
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
def slot11 (s : Fin 88) (t : Fin 48) (h : p11 t=s) :
    Entry 89 MixedBatch73M0S07Cols.rows s 3 true :=
  C11.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x600018000600000003000 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S07R3P0008
