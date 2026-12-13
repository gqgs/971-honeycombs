import MixedBatch73M0S07Cols
import MixedFan73T10Sep
import MixedFan73T11Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S07R3P0010
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 61 else 63) else (if t.val<3 then 71 else 64)) else (if t.val<6 then (if t.val<5 then 73 else 65) else (if t.val<7 then 73 else (if t.val<8 then 74 else 78)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 71 else 76) else (if t.val<12 then 79 else 63)) else (if t.val<15 then (if t.val<14 then 76 else 80) else (if t.val<16 then 79 else (if t.val<17 then 61 else 74))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 82 else 78) else (if t.val<21 then 61 else 65)) else (if t.val<24 then (if t.val<23 then 82 else 82) else (if t.val<25 then 65 else (if t.val<26 then 63 else 64)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 80 else 80) else (if t.val<30 then 64 else 71)) else (if t.val<33 then (if t.val<32 then 64 else 79) else (if t.val<34 then 80 else (if t.val<35 then 76 else 63)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 73 else 65) else (if t.val<39 then 78 else 82)) else (if t.val<42 then (if t.val<41 then 74 else 61) else (if t.val<43 then 74 else (if t.val<44 then 78 else 78)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 74 else 73) else (if t.val<48 then 76 else 79)) else (if t.val<51 then (if t.val<50 then 79 else 76) else (if t.val<52 then 71 else (if t.val<53 then 80 else 79))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 64 else 71) else (if t.val<57 then 82 else 78)) else (if t.val<60 then (if t.val<59 then 65 else 73) else (if t.val<61 then 82 else (if t.val<62 then 65 else 61)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 80 else 64) else (if t.val<66 then 63 else 76)) else (if t.val<69 then (if t.val<68 then 63 else 74) else (if t.val<70 then 61 else (if t.val<71 then 73 else 71)))))))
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
  C0.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xfc1e6000000 (by decide) s t h
private def p1 (t : Fin 72) : Fin 88 := (if t.val<36 then (if t.val<18 then (if t.val<9 then (if t.val<4 then (if t.val<2 then (if t.val<1 then 63 else 63) else (if t.val<3 then 73 else 65)) else (if t.val<6 then (if t.val<5 then 73 else 65) else (if t.val<7 then 73 else (if t.val<8 then 76 else 79)))) else (if t.val<13 then (if t.val<11 then (if t.val<10 then 73 else 76) else (if t.val<12 then 79 else 63)) else (if t.val<15 then (if t.val<14 then 76 else 82) else (if t.val<16 then 79 else (if t.val<17 then 63 else 76))))) else (if t.val<27 then (if t.val<22 then (if t.val<20 then (if t.val<19 then 82 else 79) else (if t.val<21 then 63 else 65)) else (if t.val<24 then (if t.val<23 then 82 else 82) else (if t.val<25 then 65 else (if t.val<26 then 63 else 65)))) else (if t.val<31 then (if t.val<29 then (if t.val<28 then 82 else 82) else (if t.val<30 then 65 else 73)) else (if t.val<33 then (if t.val<32 then 65 else 79) else (if t.val<34 then 82 else (if t.val<35 then 76 else 63)))))) else (if t.val<54 then (if t.val<45 then (if t.val<40 then (if t.val<38 then (if t.val<37 then 73 else 65) else (if t.val<39 then 79 else 82)) else (if t.val<42 then (if t.val<41 then 76 else 63) else (if t.val<43 then 76 else (if t.val<44 then 79 else 79)))) else (if t.val<49 then (if t.val<47 then (if t.val<46 then 76 else 73) else (if t.val<48 then 76 else 79)) else (if t.val<51 then (if t.val<50 then 79 else 76) else (if t.val<52 then 73 else (if t.val<53 then 82 else 79))))) else (if t.val<63 then (if t.val<58 then (if t.val<56 then (if t.val<55 then 65 else 73) else (if t.val<57 then 82 else 79)) else (if t.val<60 then (if t.val<59 then 65 else 73) else (if t.val<61 then 82 else (if t.val<62 then 65 else 63)))) else (if t.val<67 then (if t.val<65 then (if t.val<64 then 82 else 65) else (if t.val<66 then 63 else 76)) else (if t.val<69 then (if t.val<68 then 63 else 76) else (if t.val<70 then 63 else (if t.val<71 then 73 else 73)))))))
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
  C1.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1f (by decide) s t h
private def p2 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 75 else (if t.val<2 then 75 else 81)) else (if t.val<4 then 77 else (if t.val<5 then 81 else 77))) else (if t.val<9 then (if t.val<7 then 81 else (if t.val<8 then 84 else 83)) else (if t.val<10 then 81 else (if t.val<11 then 84 else 83)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 75 else (if t.val<14 then 84 else 86)) else (if t.val<16 then 83 else (if t.val<17 then 75 else 84))) else (if t.val<21 then (if t.val<19 then 86 else (if t.val<20 then 83 else 77)) else (if t.val<22 then 86 else (if t.val<23 then 86 else 77))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 77 else (if t.val<26 then 86 else 86)) else (if t.val<28 then 77 else (if t.val<29 then 83 else 86))) else (if t.val<33 then (if t.val<31 then 84 else (if t.val<32 then 75 else 83)) else (if t.val<34 then 86 else (if t.val<35 then 84 else 75)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 83 else (if t.val<38 then 84 else 81)) else (if t.val<40 then 83 else (if t.val<41 then 84 else 81))) else (if t.val<45 then (if t.val<43 then 77 else (if t.val<44 then 81 else 77)) else (if t.val<46 then 81 else (if t.val<47 then 75 else 75))))))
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
  C2.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1f (by decide) s t h
private def p3 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 75 else (if t.val<2 then 77 else 81)) else (if t.val<4 then 77 else (if t.val<5 then 83 else 75))) else (if t.val<9 then (if t.val<7 then 81 else (if t.val<8 then 84 else 83)) else (if t.val<10 then 83 else (if t.val<11 then 86 else 81)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 75 else (if t.val<14 then 84 else 86)) else (if t.val<16 then 83 else (if t.val<17 then 77 else 86))) else (if t.val<21 then (if t.val<19 then 84 else (if t.val<20 then 81 else 77)) else (if t.val<22 then 86 else (if t.val<23 then 86 else 77))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 75 else (if t.val<26 then 84 else 84)) else (if t.val<28 then 75 else (if t.val<29 then 83 else 86))) else (if t.val<33 then (if t.val<31 then 84 else (if t.val<32 then 75 else 81)) else (if t.val<34 then 84 else (if t.val<35 then 86 else 77)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 83 else (if t.val<38 then 84 else 81)) else (if t.val<40 then 81 else (if t.val<41 then 86 else 83))) else (if t.val<45 then (if t.val<43 then 77 else (if t.val<44 then 81 else 75)) else (if t.val<46 then 83 else (if t.val<47 then 75 else 77))))))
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
  C3.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x7e0 (by decide) s t h
private def p4 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 75 else (if t.val<2 then 75 else 81)) else (if t.val<4 then 77 else (if t.val<5 then 81 else 77))) else (if t.val<9 then (if t.val<7 then 83 else (if t.val<8 then 84 else 83)) else (if t.val<10 then 83 else (if t.val<11 then 84 else 83)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 77 else (if t.val<14 then 86 else 86)) else (if t.val<16 then 81 else (if t.val<17 then 77 else 86))) else (if t.val<21 then (if t.val<19 then 86 else (if t.val<20 then 81 else 75)) else (if t.val<22 then 84 else (if t.val<23 then 84 else 75))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 75 else (if t.val<26 then 84 else 84)) else (if t.val<28 then 75 else (if t.val<29 then 81 else 86))) else (if t.val<33 then (if t.val<31 then 86 else (if t.val<32 then 77 else 81)) else (if t.val<34 then 86 else (if t.val<35 then 86 else 77)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 83 else (if t.val<38 then 84 else 83)) else (if t.val<40 then 83 else (if t.val<41 then 84 else 83))) else (if t.val<45 then (if t.val<43 then 77 else (if t.val<44 then 81 else 77)) else (if t.val<46 then 81 else (if t.val<47 then 75 else 75))))))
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
  C4.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x3e19f00000 (by decide) s t h
private def p5 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 75 else (if t.val<2 then 77 else 81)) else (if t.val<4 then 77 else (if t.val<5 then 83 else 75))) else (if t.val<9 then (if t.val<7 then 83 else (if t.val<8 then 84 else 83)) else (if t.val<10 then 81 else (if t.val<11 then 86 else 81)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 77 else (if t.val<14 then 86 else 86)) else (if t.val<16 then 81 else (if t.val<17 then 75 else 84))) else (if t.val<21 then (if t.val<19 then 84 else (if t.val<20 then 83 else 75)) else (if t.val<22 then 84 else (if t.val<23 then 84 else 75))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 77 else (if t.val<26 then 86 else 86)) else (if t.val<28 then 77 else (if t.val<29 then 81 else 86))) else (if t.val<33 then (if t.val<31 then 86 else (if t.val<32 then 77 else 83)) else (if t.val<34 then 84 else (if t.val<35 then 84 else 75)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 83 else (if t.val<38 then 84 else 83)) else (if t.val<40 then 81 else (if t.val<41 then 86 else 81))) else (if t.val<45 then (if t.val<43 then 77 else (if t.val<44 then 81 else 75)) else (if t.val<46 then 83 else (if t.val<47 then 75 else 77))))))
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
  C5.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xfc1e6000000 (by decide) s t h
private def p6 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 85 else (if t.val<2 then 85 else 87)) else (if t.val<4 then 87 else (if t.val<5 then 87 else 87))) else (if t.val<9 then (if t.val<7 then 87 else (if t.val<8 then 85 else 85)) else (if t.val<10 then 87 else (if t.val<11 then 85 else 85)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 85 else (if t.val<14 then 85 else 87)) else (if t.val<16 then 85 else (if t.val<17 then 85 else 85))) else (if t.val<21 then (if t.val<19 then 87 else (if t.val<20 then 85 else 87)) else (if t.val<22 then 87 else (if t.val<23 then 87 else 87))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 87 else (if t.val<26 then 87 else 87)) else (if t.val<28 then 87 else (if t.val<29 then 85 else 87))) else (if t.val<33 then (if t.val<31 then 85 else (if t.val<32 then 85 else 85)) else (if t.val<34 then 87 else (if t.val<35 then 85 else 85)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 85 else (if t.val<38 then 85 else 87)) else (if t.val<40 then 85 else (if t.val<41 then 85 else 87))) else (if t.val<45 then (if t.val<43 then 87 else (if t.val<44 then 87 else 87)) else (if t.val<46 then 87 else (if t.val<47 then 85 else 85))))))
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
  C6.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0xfffff (by decide) s t h
private def p7 (t : Fin 48) : Fin 88 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 85 else (if t.val<2 then 87 else 87)) else (if t.val<4 then 87 else (if t.val<5 then 85 else 85))) else (if t.val<9 then (if t.val<7 then 85 else (if t.val<8 then 85 else 85)) else (if t.val<10 then 87 else (if t.val<11 then 87 else 87)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 87 else (if t.val<14 then 87 else 87)) else (if t.val<16 then 87 else (if t.val<17 then 85 else 85))) else (if t.val<21 then (if t.val<19 then 85 else (if t.val<20 then 85 else 85)) else (if t.val<22 then 85 else (if t.val<23 then 85 else 85))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 87 else (if t.val<26 then 87 else 87)) else (if t.val<28 then 87 else (if t.val<29 then 87 else 87))) else (if t.val<33 then (if t.val<31 then 87 else (if t.val<32 then 87 else 85)) else (if t.val<34 then 85 else (if t.val<35 then 85 else 85)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 85 else (if t.val<38 then 85 else 85)) else (if t.val<40 then 87 else (if t.val<41 then 87 else 87))) else (if t.val<45 then (if t.val<43 then 87 else (if t.val<44 then 87 else 85)) else (if t.val<46 then 85 else (if t.val<47 then 85 else 87))))))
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
  C7.entry 89 MixedBatch73M0S07Cols.cols MixedBatch73M0S07Cols.distinct 0x1ffffffff00000 (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S07R3P0010
