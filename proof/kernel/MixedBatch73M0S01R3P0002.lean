import MixedBatch73M0S01Cols
import MixedFan73T10Sep
import MixedFan73T11Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S01R3P0002
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 72) : Fin 44 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 31 else 31) else (if t.val<3 then 36 else 32)) else (if t.val<6 then (if t.val<5 then 36 else 32) else (if t.val<7 then 36 else (if t.val<8 then 37 else 39)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 36 else 37) else (if t.val<12 then 39 else 31)) else (if t.val<15 then (if t.val<14 then 37 else 40) else (if t.val<16 then 39 else (if t.val<17 then 31 else 37))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 40 else 39) else (if t.val<21 then 31 else 32)) else (if t.val<24 then (if t.val<23 then 40 else 40) else (if t.val<25 then 32 else (if t.val<26 then 31 else 32)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 40 else 40) else (if t.val<30 then 32 else 36)) else (if t.val<33 then (if t.val<32 then 32 else 39) else (if t.val<34 then 40 else (if t.val<35 then 37 else 31)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 36 else 32) else (if t.val<39 then 39 else 40)) else (if t.val<42 then (if t.val<41 then 37 else 31) else (if t.val<43 then 37 else (if t.val<44 then 39 else 39)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 37 else 36) else (if t.val<48 then 37 else 39)) else (if t.val<51 then (if t.val<50 then 39 else 37) else (if t.val<52 then 36 else (if t.val<53 then 40 else 39))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 32 else 36) else (if t.val<57 then 40 else 39)) else (if t.val<60 then (if t.val<59 then 32 else 36) else (if t.val<61 then 40 else (if t.val<62 then 32 else 31)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 40 else 32) else (if t.val<66 then 31 else 37)) else (if t.val<69 then (if t.val<68 then 31 else 37) else (if t.val<70 then 31 else (if t.val<71 then 36 else 36)))))))
def C0 : Image (b:=true) MixedVertex73M0S01.base 3 where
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
    Entry 8 MixedBatch73M0S01Cols.rows s 3 true :=
  C0.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0x3 (by decide) s t h
private def p1 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 38 else (if t.val<2 then 38 else 41)) else (if t.val<4 then 38 else (if t.val<5 then 41 else 38))) else (if t.val<9 then (if t.val<7 then 41 else (if t.val<8 then 42 else 41)) else (if t.val<10 then 41 else (if t.val<11 then 42 else 41)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 38 else (if t.val<14 then 42 else 42)) else (if t.val<16 then 41 else (if t.val<17 then 38 else 42))) else (if t.val<21 then (if t.val<19 then 42 else (if t.val<20 then 41 else 38)) else (if t.val<22 then 42 else (if t.val<23 then 42 else 38))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 38 else (if t.val<26 then 42 else 42)) else (if t.val<28 then 38 else (if t.val<29 then 41 else 42))) else (if t.val<33 then (if t.val<31 then 42 else (if t.val<32 then 38 else 41)) else (if t.val<34 then 42 else (if t.val<35 then 42 else 38)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 41 else (if t.val<38 then 42 else 41)) else (if t.val<40 then 41 else (if t.val<41 then 42 else 41))) else (if t.val<45 then (if t.val<43 then 38 else (if t.val<44 then 41 else 38)) else (if t.val<46 then 41 else (if t.val<47 then 38 else 38))))))
def C1 : Image (b:=true) MixedVertex73M0S01.base 3 where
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
def slot1 (s : Fin 44) (t : Fin 48) (h : p1 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 3 true :=
  C1.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0x3 (by decide) s t h
private def p2 (t : Fin 48) : Fin 44 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 43 else (if t.val<2 then 43 else 43)) else (if t.val<4 then 43 else (if t.val<5 then 43 else 43))) else (if t.val<9 then (if t.val<7 then 43 else (if t.val<8 then 43 else 43)) else (if t.val<10 then 43 else (if t.val<11 then 43 else 43)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 43 else (if t.val<14 then 43 else 43)) else (if t.val<16 then 43 else (if t.val<17 then 43 else 43))) else (if t.val<21 then (if t.val<19 then 43 else (if t.val<20 then 43 else 43)) else (if t.val<22 then 43 else (if t.val<23 then 43 else 43))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 43 else (if t.val<26 then 43 else 43)) else (if t.val<28 then 43 else (if t.val<29 then 43 else 43))) else (if t.val<33 then (if t.val<31 then 43 else (if t.val<32 then 43 else 43)) else (if t.val<34 then 43 else (if t.val<35 then 43 else 43)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 43 else (if t.val<38 then 43 else 43)) else (if t.val<40 then 43 else (if t.val<41 then 43 else 43))) else (if t.val<45 then (if t.val<43 then 43 else (if t.val<44 then 43 else 43)) else (if t.val<46 then 43 else (if t.val<47 then 43 else 43))))))
def C2 : Image (b:=true) MixedVertex73M0S01.base 3 where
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
def slot2 (s : Fin 44) (t : Fin 48) (h : p2 t=s) :
    Entry 8 MixedBatch73M0S01Cols.rows s 3 true :=
  C2.entry 8 MixedBatch73M0S01Cols.cols MixedBatch73M0S01Cols.distinct 0xf (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S01R3P0002
