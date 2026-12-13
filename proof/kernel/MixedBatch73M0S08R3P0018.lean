import MixedBatch73M0S08Cols
import MixedFan73T10Sep
namespace SquareHex.MixedMoves.MixedBatch73M0S08R3P0018
open Batch Template VertexCompletions EdgeCompletions KleinFans
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
private def p0 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 108 else (if t.val<2 then 108 else 119)) else (if t.val<4 then 110 else (if t.val<5 then 119 else 110))) else (if t.val<9 then (if t.val<7 then 119 else (if t.val<8 then 120 else 125)) else (if t.val<10 then 119 else (if t.val<11 then 120 else 125)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 108 else (if t.val<14 then 120 else 128)) else (if t.val<16 then 125 else (if t.val<17 then 108 else 120))) else (if t.val<21 then (if t.val<19 then 128 else (if t.val<20 then 125 else 110)) else (if t.val<22 then 128 else (if t.val<23 then 128 else 110))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 110 else (if t.val<26 then 128 else 128)) else (if t.val<28 then 110 else (if t.val<29 then 125 else 128))) else (if t.val<33 then (if t.val<31 then 120 else (if t.val<32 then 108 else 125)) else (if t.val<34 then 128 else (if t.val<35 then 120 else 108)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 125 else (if t.val<38 then 120 else 119)) else (if t.val<40 then 125 else (if t.val<41 then 120 else 119))) else (if t.val<45 then (if t.val<43 then 110 else (if t.val<44 then 119 else 110)) else (if t.val<46 then 119 else (if t.val<47 then 108 else 108))))))
def C0 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot0 (s : Fin 132) (t : Fin 48) (h : p0 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C0.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xf0000fff (by decide) s t h
private def p1 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 108 else (if t.val<2 then 110 else 119)) else (if t.val<4 then 110 else (if t.val<5 then 125 else 108))) else (if t.val<9 then (if t.val<7 then 119 else (if t.val<8 then 120 else 125)) else (if t.val<10 then 125 else (if t.val<11 then 128 else 119)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 108 else (if t.val<14 then 120 else 128)) else (if t.val<16 then 125 else (if t.val<17 then 110 else 128))) else (if t.val<21 then (if t.val<19 then 120 else (if t.val<20 then 119 else 110)) else (if t.val<22 then 128 else (if t.val<23 then 128 else 110))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 108 else (if t.val<26 then 120 else 120)) else (if t.val<28 then 108 else (if t.val<29 then 125 else 128))) else (if t.val<33 then (if t.val<31 then 120 else (if t.val<32 then 108 else 119)) else (if t.val<34 then 120 else (if t.val<35 then 128 else 110)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 125 else (if t.val<38 then 120 else 119)) else (if t.val<40 then 119 else (if t.val<41 then 128 else 125))) else (if t.val<45 then (if t.val<43 then 110 else (if t.val<44 then 119 else 108)) else (if t.val<46 then 125 else (if t.val<47 then 108 else 110))))))
def C1 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot1 (s : Fin 132) (t : Fin 48) (h : p1 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C1.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x4400114450000504285000 (by decide) s t h
private def p2 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 116 else (if t.val<2 then 116 else 127)) else (if t.val<4 then 116 else (if t.val<5 then 127 else 116))) else (if t.val<9 then (if t.val<7 then 127 else (if t.val<8 then 130 else 127)) else (if t.val<10 then 127 else (if t.val<11 then 130 else 127)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 116 else (if t.val<14 then 130 else 130)) else (if t.val<16 then 127 else (if t.val<17 then 116 else 130))) else (if t.val<21 then (if t.val<19 then 130 else (if t.val<20 then 127 else 116)) else (if t.val<22 then 130 else (if t.val<23 then 130 else 116))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 116 else (if t.val<26 then 130 else 130)) else (if t.val<28 then 116 else (if t.val<29 then 127 else 130))) else (if t.val<33 then (if t.val<31 then 130 else (if t.val<32 then 116 else 127)) else (if t.val<34 then 130 else (if t.val<35 then 130 else 116)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 127 else (if t.val<38 then 130 else 127)) else (if t.val<40 then 127 else (if t.val<41 then 130 else 127))) else (if t.val<45 then (if t.val<43 then 116 else (if t.val<44 then 127 else 116)) else (if t.val<46 then 127 else (if t.val<47 then 116 else 116))))))
def C2 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot2 (s : Fin 132) (t : Fin 48) (h : p2 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C2.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0x30000000ffff000000000000000003f000000fffffff (by decide) s t h
private def p3 (t : Fin 48) : Fin 132 := (if t.val<24 then (if t.val<12 then (if t.val<6 then (if t.val<3 then (if t.val<1 then 121 else (if t.val<2 then 121 else 129)) else (if t.val<4 then 121 else (if t.val<5 then 129 else 121))) else (if t.val<9 then (if t.val<7 then 129 else (if t.val<8 then 131 else 129)) else (if t.val<10 then 129 else (if t.val<11 then 131 else 129)))) else (if t.val<18 then (if t.val<15 then (if t.val<13 then 121 else (if t.val<14 then 131 else 131)) else (if t.val<16 then 129 else (if t.val<17 then 121 else 131))) else (if t.val<21 then (if t.val<19 then 131 else (if t.val<20 then 129 else 121)) else (if t.val<22 then 131 else (if t.val<23 then 131 else 121))))) else (if t.val<36 then (if t.val<30 then (if t.val<27 then (if t.val<25 then 121 else (if t.val<26 then 131 else 131)) else (if t.val<28 then 121 else (if t.val<29 then 129 else 131))) else (if t.val<33 then (if t.val<31 then 131 else (if t.val<32 then 121 else 129)) else (if t.val<34 then 131 else (if t.val<35 then 131 else 121)))) else (if t.val<42 then (if t.val<39 then (if t.val<37 then 129 else (if t.val<38 then 131 else 129)) else (if t.val<40 then 129 else (if t.val<41 then 131 else 129))) else (if t.val<45 then (if t.val<43 then 121 else (if t.val<44 then 129 else 121)) else (if t.val<46 then 129 else (if t.val<47 then 121 else 121))))))
def C3 : Image (b:=true) MixedVertex73M0S08.base 3 where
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
def slot3 (s : Fin 132) (t : Fin 48) (h : p3 t=s) :
    Entry 190 MixedBatch73M0S08Cols.rows s 3 true :=
  C3.entry 190 MixedBatch73M0S08Cols.cols MixedBatch73M0S08Cols.distinct 0xfffffffff0000fffffffff (by decide) s t h
end
end SquareHex.MixedMoves.MixedBatch73M0S08R3P0018
