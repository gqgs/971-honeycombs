import MixedVertexCompletions
import MixedFan40T01Sep
import MixedProjectedResidues

namespace SquareHex.MixedMoves.MixedVertex40M1S08
open Template
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

open VertexCompletions KleinFans
private def colors (t : Fin 30) : I4 := (if t.val<15 then (if t.val<7 then (if t.val<3 then (if t.val<1 then 1 else (if t.val<2 then 2 else 0)) else (if t.val<5 then (if t.val<4 then 0 else 3) else (if t.val<6 then 1 else 2))) else (if t.val<11 then (if t.val<9 then (if t.val<8 then 0 else 0) else (if t.val<10 then 3 else 3)) else (if t.val<13 then (if t.val<12 then 0 else 3) else (if t.val<14 then 0 else 0)))) else (if t.val<22 then (if t.val<18 then (if t.val<16 then 2 else (if t.val<17 then 0 else 2)) else (if t.val<20 then (if t.val<19 then 1 else 1) else (if t.val<21 then 0 else 2))) else (if t.val<26 then (if t.val<24 then (if t.val<23 then 0 else 3) else (if t.val<25 then 1 else 1)) else (if t.val<28 then (if t.val<27 then 3 else 0) else (if t.val<29 then 2 else 0)))))
private def turns (t : Fin 30) : I4 → Fin 30 := (if t.val<15 then (if t.val<7 then (if t.val<3 then (if t.val<1 then ![0,5,1,0] else (if t.val<2 then ![1,10,0,2] else ![2,11,3,1])) else (if t.val<5 then (if t.val<4 then ![3,29,2,4] else ![4,28,4,3]) else (if t.val<6 then ![5,0,6,5] else ![6,12,5,7]))) else (if t.val<11 then (if t.val<9 then (if t.val<8 then ![7,13,8,6] else ![8,20,7,9]) else (if t.val<10 then ![9,21,9,8] else ![10,1,12,11])) else (if t.val<13 then (if t.val<12 then ![11,2,16,10] else ![12,6,10,13]) else (if t.val<14 then ![13,7,14,12] else ![14,22,13,15])))) else (if t.val<22 then (if t.val<18 then (if t.val<16 then ![15,23,18,14] else (if t.val<17 then ![16,27,11,17] else ![17,26,19,16])) else (if t.val<20 then (if t.val<19 then ![18,19,15,19] else ![19,18,17,18]) else (if t.val<21 then ![20,8,22,21] else ![21,9,24,20]))) else (if t.val<26 then (if t.val<24 then (if t.val<23 then ![22,14,20,23] else ![23,15,26,22]) else (if t.val<25 then ![24,24,21,25] else ![25,25,28,24])) else (if t.val<28 then (if t.val<27 then ![26,17,23,27] else ![27,16,29,26]) else (if t.val<29 then ![28,4,25,29] else ![29,3,27,28])))))
def base : Table (Fin 30) := ⟨colors,turns⟩
private def p0 (t : Fin 120) : Fin 30 := (if t.val<60 then (if t.val<30 then (if t.val<15 then (if t.val<7 then (if t.val<3 then (if t.val<1 then 2 else (if t.val<2 then 11 else 3)) else (if t.val<5 then (if t.val<4 then 1 else 16) else (if t.val<6 then 10 else 29))) else (if t.val<11 then (if t.val<9 then (if t.val<8 then 4 else 0) else (if t.val<10 then 27 else 17)) else (if t.val<13 then (if t.val<12 then 12 else 28) else (if t.val<14 then 4 else 5)))) else (if t.val<22 then (if t.val<18 then (if t.val<16 then 0 else (if t.val<17 then 26 else 19)) else (if t.val<20 then (if t.val<19 then 6 else 13) else (if t.val<21 then 25 else 28))) else (if t.val<26 then (if t.val<24 then (if t.val<23 then 3 else 5) else (if t.val<25 then 1 else 23)) else (if t.val<28 then (if t.val<27 then 18 else 18) else (if t.val<29 then 7 else 14))))) else (if t.val<45 then (if t.val<37 then (if t.val<33 then (if t.val<31 then 25 else (if t.val<32 then 24 else 29)) else (if t.val<35 then (if t.val<34 then 2 else 6) else (if t.val<36 then 10 else 15))) else (if t.val<41 then (if t.val<39 then (if t.val<38 then 22 else 19) else (if t.val<40 then 15 else 8)) else (if t.val<43 then (if t.val<42 then 22 else 24) else (if t.val<44 then 21 else 27)))) else (if t.val<52 then (if t.val<48 then (if t.val<46 then 11 else (if t.val<47 then 12 else 7)) else (if t.val<50 then (if t.val<49 then 14 else 20) else (if t.val<51 then 17 else 23))) else (if t.val<56 then (if t.val<54 then (if t.val<53 then 20 else 9) else (if t.val<55 then 21 else 9)) else (if t.val<58 then (if t.val<57 then 16 else 26) else (if t.val<59 then 13 else 8)))))) else (if t.val<90 then (if t.val<75 then (if t.val<67 then (if t.val<63 then (if t.val<61 then 13 else (if t.val<62 then 8 else 26)) else (if t.val<65 then (if t.val<64 then 16 else 21) else (if t.val<66 then 9 else 9))) else (if t.val<71 then (if t.val<69 then (if t.val<68 then 20 else 17) else (if t.val<70 then 23 else 14)) else (if t.val<73 then (if t.val<72 then 20 else 7) else (if t.val<74 then 12 else 27)))) else (if t.val<82 then (if t.val<78 then (if t.val<76 then 11 else (if t.val<77 then 24 else 21)) else (if t.val<80 then (if t.val<79 then 8 else 22) else (if t.val<81 then 19 else 15))) else (if t.val<86 then (if t.val<84 then (if t.val<83 then 22 else 15) else (if t.val<85 then 6 else 10)) else (if t.val<88 then (if t.val<87 then 29 else 2) else (if t.val<89 then 24 else 25))))) else (if t.val<105 then (if t.val<97 then (if t.val<93 then (if t.val<91 then 7 else (if t.val<92 then 14 else 18)) else (if t.val<95 then (if t.val<94 then 18 else 23) else (if t.val<96 then 5 else 1))) else (if t.val<101 then (if t.val<99 then (if t.val<98 then 3 else 28) else (if t.val<100 then 25 else 13)) else (if t.val<103 then (if t.val<102 then 6 else 19) else (if t.val<104 then 26 else 0)))) else (if t.val<112 then (if t.val<108 then (if t.val<106 then 5 else (if t.val<107 then 4 else 28)) else (if t.val<110 then (if t.val<109 then 12 else 17) else (if t.val<111 then 27 else 0))) else (if t.val<116 then (if t.val<114 then (if t.val<113 then 4 else 29) else (if t.val<115 then 10 else 16)) else (if t.val<118 then (if t.val<117 then 1 else 3) else (if t.val<119 then 11 else 2)))))))
private theorem law0 : projection MixedFan40T01.atlas base p0 := by
  unfold projection; decide
private def pkt0 (a : Fin 120) : Packet false base (p0 a) 0 where
  size := 120
  width := _
  atlas := MixedFan40T01.atlas
  bank := MixedFan40T01Sep.bank
  checked := MixedFan40T01.checked
  separated := MixedFan40T01Sep.separated
  image := p0
  preserves := law0
  back := by decide
  held := rfl
  start := a
  atState := rfl

private def sectionOf (t : Fin 30) : Fin 120 := (if t.val<15 then (if t.val<7 then (if t.val<3 then (if t.val<1 then 8 else (if t.val<2 then 3 else 0)) else (if t.val<5 then (if t.val<4 then 2 else 7) else (if t.val<6 then 14 else 18))) else (if t.val<11 then (if t.val<9 then (if t.val<8 then 28 else 40) else (if t.val<10 then 53 else 5)) else (if t.val<13 then (if t.val<12 then 1 else 11) else (if t.val<14 then 19 else 29)))) else (if t.val<22 then (if t.val<18 then (if t.val<16 then 36 else (if t.val<17 then 4 else 10)) else (if t.val<20 then (if t.val<19 then 26 else 17) else (if t.val<21 then 49 else 43))) else (if t.val<26 then (if t.val<24 then (if t.val<23 then 37 else 25) else (if t.val<25 then 31 else 20)) else (if t.val<28 then (if t.val<27 then 16 else 9) else (if t.val<29 then 12 else 6)))))
private theorem section_ok : ∀ s,p0 (sectionOf s)=s := by decide
def atState (z : Fin 30→Fin 30) (s : Fin 30) : Packet false (withZero base z) s 0 :=
  section_ok s ▸ transfer (pkt0 (sectionOf s)) z
def vertexPacket (z : Fin 30→Fin 30) : Packet false (withZero base z) 0 0 :=
  transfer (pkt0 8) z
theorem charts (z : Fin 30→Fin 30) : ∀ s,Nonempty (Packet false (withZero base z) s 0) :=
  fun s=>⟨atState z s⟩
theorem onto (z : Fin 30→Fin 30) : Function.Surjective (vertexPacket z).image :=
  fun s=>⟨sectionOf s,section_ok s⟩
private theorem size0 : Fintype.card {t : Fin 120 // p0 t=0}=4 := by decide
theorem fiber (z : Fin 30→Fin 30) :
    Fintype.card {t : Fin (vertexPacket z).size // (vertexPacket z).image t=0}=4 := size0
end
end SquareHex.MixedMoves.MixedVertex40M1S08
#print axioms SquareHex.MixedMoves.MixedVertex40M1S08.charts
#print axioms SquareHex.MixedMoves.MixedVertex40M1S08.onto
#print axioms SquareHex.MixedMoves.MixedVertex40M1S08.fiber
